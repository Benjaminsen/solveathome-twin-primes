import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Core.BeatDialytika

/-!
# TwinPrimeMarkov: 2-Bit `BeatDialytika` State Machine, `advance`, `evaluate`, and Non-Exhaustion

Formalizes the `TwinPrimeMarkov` state machine strictly on the dual using only the 2-bit `BeatDialytika`:
- Initial wheel at `1` (`supply = 1 : ℚ`, `currentT = 1`, `tracker = BeatDialytika.complexRest`)
- `factorPhase n t` (`(t % n : ℚ) / n`): deterministic `1 / n` rotational advance under `t ↦ t + 1`
- `advance`: increments `n = st.currentT + 1` and returns `(BeatDialytika, f : ℚ)`
  (`(complexRest, 0)` on composites, `(hit, 1 / 2)` at `2`, `(hit, 2 / n)` at odd primes `n ≥ 3`)
- `evaluate`: branches on `stepBeat.restBit`, leaving `supply` unchanged when open and scaling by
  `(1 - f)` + folding via `BeatDialytika.fold_twin` on `hit` (never forging `twinPrimeNode` / `twinPrimeRest`)
- Proved `evaluate_twinBit_false`, `advance_reduction_in_unit_interval`, and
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

/- ✂️ deleted ScanDipole / DegenerateHit (2-bit BeatDialytika only) ✂️ -/

/-- Source node state `T`: stage index `currentT`, remaining wheel `supply`,
and 2-bit `BeatDialytika` dipole `tracker`. -/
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

/-- Evaluate a 2-bit `BeatDialytika` encounter `stepBeat` and scalar reduction `f`:
- open (`restBit = true`): `supply` and `tracker` remain the same.
- closed (`restBit = false`): `supply` scales by `(1 - f)` and `tracker` folds via
  `BeatDialytika.fold_twin`. -/
def evaluate (st : MarkovState) (stepBeat : BeatDialytika) (f : ℚ) : MarkovState :=
  if stepBeat.restBit then
    { st with currentT := st.currentT + 1 }
  else
    { currentT := st.currentT + 1
      supply := (1 - f) * st.supply
      /- ✂️ transits to positions are prohibité, stay on dual my friend ✂️ -/
      tracker := BeatDialytika.fold_twin st.tracker stepBeat }

theorem evaluate_open_supply (st : MarkovState) (f : ℚ) :
    (evaluate st BeatDialytika.complexRest f).supply = st.supply := rfl

theorem evaluate_hit_supply (st : MarkovState) (f : ℚ) :
    (evaluate st BeatDialytika.hit f).supply = (1 - f) * st.supply := rfl

/- ✂️ deleted evaluate_swap / neither / either / both supply lemmas ✂️ -/

/-- Pure dual evaluation never fabricates certified twin-prime states (`twinPrimeNode` or
`twinPrimeRest`) when `st.tracker.twinBit = false`. -/
theorem evaluate_twinBit_false (st : MarkovState) (stepBeat : BeatDialytika) (f : ℚ)
    (htwin : st.tracker.twinBit = false) :
    (evaluate st stepBeat f).tracker.twinBit = false := by
  rcases st with ⟨currentT, supply, tracker⟩
  unfold evaluate
  cases stepBeat <;> cases tracker <;> simp_all

theorem evaluate_supply_pos (st : MarkovState) (stepBeat : BeatDialytika) (f : ℚ)
    (hpos : 0 < st.supply) (hf : stepBeat.restBit = false → f < 1) :
    0 < (evaluate st stepBeat f).supply := by
  unfold evaluate
  cases stepBeat <;> simp [BeatDialytika.restBit] at hf ⊢
  · exact mul_pos (sub_pos.mpr hf) hpos
  · exact hpos
  · exact mul_pos (sub_pos.mpr hf) hpos
  · exact hpos

/-- Step output returned by `advance`: 2-bit `BeatDialytika` and reduction fraction `f`. -/
abbrev StepOutput := BeatDialytika × ℚ

/-- Iterate `advance` + `evaluate` for `n` steps, looping back to `MarkovState`. -/
def runSteps (stepOp : MarkovState → StepOutput) : ℕ → MarkovState → MarkovState
  | 0, st => st
  | n + 1, st =>
    let (stepBeat, f) := stepOp st
    runSteps stepOp n (evaluate st stepBeat f)

/-- Conditional structural theorem: if every step has reduction factor `f < 1`,
any positive starting supply stays strictly positive after `n` loop iterations. -/
theorem runSteps_supply_pos (stepOp : MarkovState → StepOutput)
    (hf : ∀ s, (stepOp s).2 < 1) :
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
    exact evaluate_supply_pos st (stepOp st).1 (stepOp st).2 hpos (fun _ => hf st)

theorem runSteps_from_init_pos (stepOp : MarkovState → StepOutput)
    (hf : ∀ s, (stepOp s).2 < 1) (n : ℕ) :
    0 < (runSteps stepOp n init).supply :=
  runSteps_supply_pos stepOp hf n init (by decide)

/-- Deterministic `advance`: increments `n = st.currentT + 1` and returns `(BeatDialytika, f)`.
Composites return `(complexRest, 0)`, `2` returns `(hit, 1 / 2)`, and odd primes `n ≥ 3`
return `(hit, 2 / n)`. -/
def advance (st : MarkovState) : StepOutput :=
  let n := st.currentT + 1
  if Nat.Prime n then
    (BeatDialytika.hit, if n == 2 then (1 : ℚ) / 2 else (2 : ℚ) / (n : ℚ))
  else
    (BeatDialytika.complexRest, 0)

/-- Proved unit-interval bound for `advance`: `0 ≤ f < 1` for every `MarkovState`. -/
theorem advance_reduction_in_unit_interval (st : MarkovState) :
    0 ≤ (advance st).2 ∧ (advance st).2 < 1 := by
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
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hnQ]
      linarith
  · simp [hp]

/-- Unconditional Markov loop non-exhaustion theorem (zero `sorry`s):
starting at `1`, `0 < supply` for every finite number of `advance` + `evaluate` steps `n`. -/
theorem markov_loop_never_exhausts (n : ℕ) :
    0 < (runSteps advance n init).supply :=
  runSteps_from_init_pos advance (fun st => (advance_reduction_in_unit_interval st).2) n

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
