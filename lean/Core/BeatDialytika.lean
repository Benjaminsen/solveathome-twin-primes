/-!
🔐
# BeatDialytika

Core four-state, two-dimensional dipole with static `fold` operator.

Substate              | `0` twin?           | `1` certain twin
----------------------|---------------------|--------------------
`1` unobserved-open   | `0b01` complexRest  | `0b11` twinRest
`0` actualized-closed | `0b00` notTwin      | `0b10` primeTwin
🔐
-/

namespace Core

/--
🔐
Complex dipole in `𝔹²` where 𝔹 = {0, 1} ⊂ ℕ.
The low bit encodes observation status; high bit records twin certification.
Both `twinRest` (open/unobserved) and `primeTwin` (closed/actualized)
represent certified twin states.
🔐
-/
inductive BeatDialytika where
  | notTwin
  | complexRest
  | primeTwin
  | twinRest
  deriving DecidableEq, Repr

namespace BeatDialytika

/--
🔐
usize repr
🔐
-/
@[simp]
def bits : BeatDialytika → BitVec 2
  | notTwin   => 0b00#2
  | complexRest => 0b01#2
  | primeTwin   => 0b10#2
  | twinRest   => 0b11#2

/--
🔐
Static `beat-dialytika-fold`:
combines two `BeatDialytika` states while rejecting contradictory `notTwin`
+ `certified_twin` (`primeTwin` / `twinRest`) pairs at compile time via
`_h` (`decide`).
🔐
-/
def fold
    (a b : BeatDialytika)
    (_h :
      ¬ (
          (
            a = .notTwin
              ∧ (
                  b = .primeTwin
                  ∨ b = .twinRest
                )
          )
        ∨ (
            (
              a = .primeTwin
              ∨ a = .twinRest
            ) ∧ b = .notTwin
          )
        ) := by decide
      ) : BeatDialytika :=
  match a, b with
  | .notTwin     , _             => .notTwin
  | _            , .notTwin      => .notTwin
  | .complexRest , x             => x
  | x            , .complexRest  => x
  | .primeTwin   , _             => .primeTwin
  | _            , .primeTwin    => .primeTwin
  | .twinRest    , .twinRest     => .twinRest

end BeatDialytika

end Core
