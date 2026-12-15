import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Core.BeatDialytika

/-!
# TwinPrimeMarkov: 2D Scanline Dipole, Left/Right Degeneration, `advance`, `evaluate`, and Non-Exhaustion

Formalizes the `TwinPrimeMarkov` state machine strictly on the dual (`BeatDialytika`):
- Initial wheel at `1` (`supply = 1 : ℚ`, `currentT = 1`, `tracker = BeatDialytika.complexRest`)
- `factorPhase n t` (`(t % n : ℚ) / n`): deterministic `1 / n` rotational advance under `t ↦ t + 1`
- `ScanDipole`: 2D scanline dipole `(left : Bool, right : Bool)` (`0b00`..`0b11`)
- `DegenerateHit`: degenerates independent left-only `(true, false)` and right-only `(false, true)`
  scanline hits into symmetric `either` (`neither | either | both`)
- `advance`: increments `t ↦ t + 1` and deterministically recomputes `(ScanDipole, f1, f2)` at `n = t + 1`
  (`neither` on composites, `either` with `1 / 2` at `2`, `both` with `1 / p, 2 / p` at odd primes `p ≥ 3`)
- `evaluate`: acts via `degenerate scan` over `BeatDialytika` (never forging `twinPrimeNode` or
  `twinPrimeRest` from dual density alone), leaving `supply` unchanged on `neither` and scaling by
  `(1 - f1)` / `(1 - f2)` on `either` / `both`
- Proved `evaluate_swap`, `evaluate_twinBit_false`, `advance_reduction_in_unit_interval`, and
  `markov_loop_never_exhausts` cleanly with zero `sorry`s.
-/

namespace Core

namespace TwinPrimeMarkov

/- ✂️ transits to positions are prohibité, stay on dual my friend ✂️ -/

/-- Normalized phase `(t % n) / n ∈ [0, 1)` of harmonic factor `n` at step `t`. -/
def factorPhase (n t : ℕ) : ℚ :=
  if n = 0 then 0 else ((t % n : ℕ) : ℚ) / (n : ℚ)

/-- Advancing `t ↦ t + 1` rotates harmonic factor `n` by `1 / n` modulo `1`. -/
theorem factorPhase_succ {n : ℕ} (hn : 0 < n) (t : ℕ) :
    factorPhase n (t + 1) =
      if t % n + 1 < n then factorPhase n t + (1 : ℚ) / (n : ℚ) else 0 := by
  unfold factorPhase
  have hn0 : n ≠ 0 := by omega
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  simp only [hn0, ↓reduceIte]
  split_ifs with hlt
  · have hn1 : 1 < n := by omega
    have hmod : (t + 1) % n = t % n + 1 := by
      have h1 : 1 % n = 1 := Nat.mod_eq_of_lt hn1
      calc (t + 1) % n = (t % n + 1 % n) % n := Nat.add_mod t 1 n
        _ = (t % n + 1) % n := by rw [h1]
        _ = t % n + 1 := Nat.mod_eq_of_lt hlt
    rw [hmod]
    push_cast
    rw [add_div]
  · have hmod_lt : t % n < n := Nat.mod_lt t hn
    have heq : t % n + 1 = n := by omega
    have hmod : (t + 1) % n = 0 := by
      by_cases hn1 : n = 1
      · subst hn1; simp [Nat.mod_one]
      · have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        calc (t + 1) % n = (t % n + 1 % n) % n := Nat.add_mod t 1 n
          _ = (t % n + 1) % n := by rw [h1]
          _ = n % n := by rw [heq]
          _ = 0 := Nat.mod_self n
    simp [hmod]

/-- Raw 2D scanline dipole `(left, right)` tracking independent hits on the left
and right scanlines. -/
structure ScanDipole where
  left : Bool
  right : Bool
  deriving DecidableEq, Repr

/-- 2-bit encoding (`BitVec 2`) of the 2D scanline dipole. -/
@[simp]
def ScanDipole.bits (d : ScanDipole) : BitVec 2 :=
  match d.left, d.right with
  | false, false => 0b00#2
  | false, true  => 0b01#2
  | true,  false => 0b10#2
  | true,  true  => 0b11#2

/-- Degenerated scanline outcome collapsing independent left-only `(true, false)` and
right-only `(false, true)` hits into symmetric `either`. -/
inductive DegenerateHit where
  | neither
  | either
  | both
  deriving DecidableEq, Repr

/-- 2D symmetric dipole `(anyHit, bothHit)` representing `DegenerateHit` (`0b01` unreachable). -/
@[simp]
def DegenerateHit.bits : DegenerateHit → BitVec 2
  | .neither => 0b00#2
  | .either  => 0b10#2
  | .both    => 0b11#2

/-- Degenerate the independent left/right scanlines (`(true, false)` and `(false, true)`
both map to `either`). -/
@[simp]
def degenerate (d : ScanDipole) : DegenerateHit :=
  match d.left, d.right with
  | false, false => .neither
  | true,  false => .either
  | false, true  => .either
  | true,  true  => .both

theorem degenerate_swap (l r : Bool) :
    degenerate ⟨l, r⟩ = degenerate ⟨r, l⟩ := by
  cases l <;> cases r <;> rfl

/-- Source node state `T`: stage index `currentT`, remaining wheel `supply`,
and `BeatDialytika` dipole `tracker`. -/
structure MarkovState where
  currentT : ℕ
  supply : ℚ
  tracker : BeatDialytika
  deriving DecidableEq, Repr

/-- Seed the Markov chain at `1` with open `BeatDialytika.complexRest` (`0b01`) tracker. -/
def init : MarkovState :=
  { currentT := 1
    supply := 1
    tracker := BeatDialytika.complexRest }

/-- Evaluate a 2D scanline dipole `scan` via `degenerate scan`, with fractional scalar
reductions `f1` (single-scanline hit) and `f2` (both-scanline hit):
- `neither`: `supply` and `tracker` remain the same (`complexRest`).
- `either`: `supply` scales by `(1 - f1)` and `tracker` folds against `BeatDialytika.hit`.
- `both`: `supply` scales by `(1 - f2)` and `tracker` folds against `BeatDialytika.hit`. -/
def evaluate (st : MarkovState) (scan : ScanDipole) (f1 f2 : ℚ) : MarkovState :=
  match degenerate scan with
  | .neither =>
    { st with currentT := st.currentT + 1 }
  | .either =>
    { currentT := st.currentT + 1
      supply := (1 - f1) * st.supply
      /- ✂️ transits to positions are prohibité, stay on dual my friend ✂️ -/
      tracker := BeatDialytika.fold st.tracker BeatDialytika.hit }
  | .both =>
    { currentT := st.currentT + 1
      supply := (1 - f2) * st.supply
      /- ✂️ transits to positions are prohibité, stay on dual my friend ✂️ -/
      tracker := BeatDialytika.fold st.tracker BeatDialytika.hit }

theorem evaluate_swap (st : MarkovState) (l r : Bool) (f1 f2 : ℚ) :
    evaluate st ⟨l, r⟩ f1 f2 = evaluate st ⟨r, l⟩ f1 f2 := by
  cases l <;> cases r <;> rfl

theorem evaluate_neither_supply (st : MarkovState) (f1 f2 : ℚ) :
    (evaluate st ⟨false, false⟩ f1 f2).supply = st.supply := rfl

theorem evaluate_either_supply (st : MarkovState) (f1 f2 : ℚ) :
    (evaluate st ⟨true, false⟩ f1 f2).supply = (1 - f1) * st.supply := rfl

theorem evaluate_both_supply (st : MarkovState) (f1 f2 : ℚ) :
    (evaluate st ⟨true, true⟩ f1 f2).supply = (1 - f2) * st.supply := rfl

/-- Pure dual evaluation never fabricates certified twin-prime states (`twinPrimeNode` or
`twinPrimeRest`) when `st.tracker.twinBit = false`. -/
theorem evaluate_twinBit_false (st : MarkovState) (scan : ScanDipole) (f1 f2 : ℚ)
    (htwin : st.tracker.twinBit = false) :
    (evaluate st scan f1 f2).tracker.twinBit = false := by
  unfold evaluate
  cases degenerate scan with
  | neither => simpa using htwin
  | either => cases st.tracker <;> simp
  | both => cases st.tracker <;> simp

theorem evaluate_supply_pos (st : MarkovState) (scan : ScanDipole) (f1 f2 : ℚ)
    (hpos : 0 < st.supply)
    (hf1 : degenerate scan = .either → f1 < 1)
    (hf2 : degenerate scan = .both → f2 < 1) :
    0 < (evaluate st scan f1 f2).supply := by
  unfold evaluate
  cases hdeg : degenerate scan with
  | neither => simpa using hpos
  | either =>
    have hrem : 0 < 1 - f1 := sub_pos.mpr (hf1 hdeg)
    simpa using mul_pos hrem hpos
  | both =>
    have hrem : 0 < 1 - f2 := sub_pos.mpr (hf2 hdeg)
    simpa using mul_pos hrem hpos

/-- Step output returned by `advance`: 2D scanline dipole and `(f1, f2)` reduction fractions. -/
abbrev StepOutput := ScanDipole × ℚ × ℚ

/-- Iterate `advance` + `evaluate` for `n` steps, looping back to `MarkovState`. -/
def runSteps (stepOp : MarkovState → StepOutput) : ℕ → MarkovState → MarkovState
  | 0, st => st
  | n + 1, st =>
    let (scan, f1, f2) := stepOp st
    runSteps stepOp n (evaluate st scan f1 f2)

/-- Conditional structural theorem: if every step has reduction factors `f1 < 1` and `f2 < 1`,
any positive starting supply stays strictly positive after `n` loop iterations. -/
theorem runSteps_supply_pos (stepOp : MarkovState → StepOutput)
    (hf : ∀ s, (stepOp s).2.1 < 1 ∧ (stepOp s).2.2 < 1) :
    ∀ n (st : MarkovState), 0 < st.supply → 0 < (runSteps stepOp n st).supply := by
  intro n
  induction n with
  | zero =>
    intro st hpos
    simpa [runSteps] using hpos
  | succ k ih =>
    intro st hpos
    unfold runSteps
    dsimp only
    apply ih
    exact evaluate_supply_pos st (stepOp st).1 (stepOp st).2.1 (stepOp st).2.2 hpos
      (fun _ => (hf st).1) (fun _ => (hf st).2)

theorem runSteps_from_init_pos (stepOp : MarkovState → StepOutput)
    (hf : ∀ s, (stepOp s).2.1 < 1 ∧ (stepOp s).2.2 < 1) (n : ℕ) :
    0 < (runSteps stepOp n init).supply :=
  runSteps_supply_pos stepOp hf n init (by decide)

/-- Deterministic `advance`: increments `t ↦ t + 1` and queries the incoming harmonic
factor `n = st.currentT + 1`. Composites are inert (`⟨false, false⟩`, `0`, `0`), `2` hits
one scanline (`1 / 2`), and odd primes `p ≥ 3` hit both scanlines (`1 / p, 2 / p`). -/
def advance (st : MarkovState) : StepOutput :=
  let n := st.currentT + 1
  if Nat.Prime n then
    if n == 2 then
      (⟨true, false⟩, (1 : ℚ) / 2, 0)
    else
      (⟨true, true⟩, (1 : ℚ) / (n : ℚ), (2 : ℚ) / (n : ℚ))
  else
    (⟨false, false⟩, 0, 0)

/-- Proved unit-interval bound for `advance`: every reduction fraction `(f1, f2)` lies in `[0, 1)`. -/
theorem advance_reduction_in_unit_interval (st : MarkovState) :
    (0 ≤ (advance st).2.1 ∧ (advance st).2.1 < 1) ∧
      (0 ≤ (advance st).2.2 ∧ (advance st).2.2 < 1) := by
  unfold advance
  dsimp only
  set n := st.currentT + 1
  by_cases hp : Nat.Prime n
  · simp only [hp, ↓reduceIte]
    by_cases h2 : n = 2
    · simp [h2]
      norm_num
    · have hb : (n == 2) = false := beq_false_of_ne h2
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hn3 : 3 ≤ n := by
        have := hp.two_le
        omega
      have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
      have hnQ3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn3
      refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
      · rw [div_lt_one hnQ]
        linarith
      · rw [div_lt_one hnQ]
        linarith
  · simp [hp]

/-- Unconditional Markov loop non-exhaustion theorem (zero `sorry`s):
starting at `1`, `0 < supply` for every finite number of `advance` + `evaluate` steps `n`. -/
theorem markov_loop_never_exhausts (n : ℕ) :
    0 < (runSteps advance n init).supply :=
  runSteps_from_init_pos advance
    (fun st => ⟨(advance_reduction_in_unit_interval st).1.2,
      (advance_reduction_in_unit_interval st).2.2⟩) n

theorem test_markov_first_steps :
    (runSteps advance 1 init).supply = 1 / 2 ∧
      (runSteps advance 2 init).supply = 1 / 6 ∧
      (runSteps advance 3 init).supply = 1 / 6 ∧
      (runSteps advance 4 init).supply = 1 / 10 ∧
      (runSteps advance 6 init).supply = 1 / 14 := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp4 : ¬ Nat.Prime 4 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp6 : ¬ Nat.Prime 6 := by decide
  have hp7 : Nat.Prime 7 := by decide
  norm_num [runSteps, advance, evaluate, init, hp2, hp3, hp4, hp5, hp6, hp7]

end TwinPrimeMarkov

end Core
