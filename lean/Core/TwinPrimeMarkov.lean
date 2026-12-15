import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Core.Beat

/-!
# TwinPrimeMarkov: Outer Loop, `advance`, `evaluate`, and Non-Exhaustion

Formalizes the `TwinPrimeMarkov` state machine:
- Initial wheel at `1` (`supply = 1 : ℚ`, `currentT = 1`, `tracker = Beat.complexRest`)
- 2-bit dipole quarter-turn rotation `rotateBeat` (`hit -> primeNode -> primeRest -> complexRest -> hit`)
- `Encounter` (`notHit` vs. `hit`)
- `evaluate`: binary decision returning the same supply on `notHit`, or scaling `supply` by
  `(1 - f)` and rotating the 2-bit dipole on `hit`, looping back to `MarkovState`
- Proved non-exhaustion (`runSteps_from_init_pos`): assuming `f < 1` at every step, `0 < supply`
  for all finite step counts `n`
- Undefined `advance` operator and unproved unit-interval bound (`sorry`), intentionally exposing
  the unproven assumption until `advance` is defined.
-/

namespace Core

namespace TwinPrimeMarkov

/-- Quarter-turn (`π / 2`) rotation of the 2-bit dipole `Beat`:
`hit -> primeNode -> primeRest -> complexRest -> hit`. -/
@[simp]
def rotateBeat : Beat → Beat
  | .hit         => .primeNode
  | .primeNode   => .primeRest
  | .primeRest   => .complexRest
  | .complexRest => .hit

theorem rotateBeat_four (b : Beat) :
    rotateBeat (rotateBeat (rotateBeat (rotateBeat b))) = b := by
  cases b <;> rfl

/-- Binary encounter outcome produced by `advance`. -/
inductive Encounter where
  | notHit
  | hit
  deriving DecidableEq, Repr

/-- Source node state `T`: stage index `currentT`, remaining wheel `supply`,
and 2-bit dipole `tracker`. -/
structure MarkovState where
  currentT : ℕ
  supply : ℚ
  tracker : Beat
  deriving DecidableEq, Repr

/-- Seed the Markov chain at `1` with open `complexRest` dipole tracker. -/
def init : MarkovState :=
  { currentT := 1
    supply := 1
    tracker := Beat.complexRest }

/-- Evaluate an encounter and fractional scalar reduction `f` from `st`:
- `notHit`: supply and dipole tracker remain the same, looping back to `MarkovState`.
- `hit`: supply is reduced by `(1 - f)` and the 2-bit dipole rotates one quarter-turn. -/
def evaluate (st : MarkovState) (enc : Encounter) (f : ℚ) : MarkovState :=
  match enc with
  | .notHit =>
    { st with currentT := st.currentT + 1 }
  | .hit =>
    { currentT := st.currentT + 1
      supply := (1 - f) * st.supply
      tracker := rotateBeat st.tracker }

theorem evaluate_notHit_supply (st : MarkovState) (f : ℚ) :
    (evaluate st .notHit f).supply = st.supply := rfl

theorem evaluate_hit_supply (st : MarkovState) (f : ℚ) :
    (evaluate st .hit f).supply = (1 - f) * st.supply := rfl

theorem evaluate_supply_pos (st : MarkovState) (enc : Encounter) (f : ℚ)
    (hpos : 0 < st.supply) (hf : enc = .hit → f < 1) :
    0 < (evaluate st enc f).supply := by
  cases enc with
  | notHit => simpa [evaluate] using hpos
  | hit =>
    have hlt : f < 1 := hf rfl
    have hrem : 0 < 1 - f := sub_pos.mpr hlt
    simpa [evaluate] using mul_pos hrem hpos

/-- Iterate `advance` + `evaluate` for `n` steps, looping back to `MarkovState`. -/
def runSteps (stepOp : MarkovState → Encounter × ℚ) : ℕ → MarkovState → MarkovState
  | 0, st => st
  | n + 1, st =>
    let (enc, f) := stepOp st
    runSteps stepOp n (evaluate st enc f)

/-- Conditional structural theorem (no `sorry`): if every step has reduction factor `f < 1`,
any positive starting supply stays strictly positive after `n` loop iterations. -/
theorem runSteps_supply_pos (stepOp : MarkovState → Encounter × ℚ)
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

theorem runSteps_from_init_pos (stepOp : MarkovState → Encounter × ℚ)
    (hf : ∀ s, (stepOp s).2 < 1) (n : ℕ) :
    0 < (runSteps stepOp n init).supply :=
  runSteps_supply_pos stepOp hf n init (by decide)

/-- Undefined `advance` component connecting source node `T` to `evaluate`. -/
def advance (_st : MarkovState) : Encounter × ℚ :=
  sorry

/-- Stated assumption: `advance` outputs a scalar reduction fraction in `[0, 1)`. -/
theorem advance_reduction_in_unit_interval (st : MarkovState) :
    0 ≤ (advance st).2 ∧ (advance st).2 < 1 :=
  sorry

/-- Main Markov loop non-exhaustion theorem (depends on unproven `advance` / `[0, 1)` bound). -/
theorem markov_loop_never_exhausts (n : ℕ) :
    0 < (runSteps advance n init).supply :=
  runSteps_from_init_pos advance (fun st => (advance_reduction_in_unit_interval st).2) n

end TwinPrimeMarkov

end Core
