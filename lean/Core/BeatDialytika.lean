/-!
# BeatDialytika

Centred 4-state, 2-bit dipole `BeatDialytika` (`0b00`..`0b11`) with static
`BeatDialytika.fold` (compile-time validity proof, no mutating operators,
no `Option` unwrapping).

| `rest` (`actualized` / `conferenced`) | `0` (not `certified_twin`) | `1` (`certified_twin`) |
| --- | --- | --- |
| `1` (`conferenced`, open / unobserved) | `complexRest` (`0b01`) | `twinPrimeRest` (`0b11`) |
| `0` (`actualized`, closed / observed) | `hit` (`0b00`) | `twinPrimeNode` (`0b10`) |
-/

namespace Core

/-- Centred 4-state 2-bit dipole beat (`0b00`..`0b11`).
The low (`rest`) bit encodes `actualized` (`0`, observed) vs `conferenced` (`1`, unobserved);
the high bit encodes certified twin-prime status (`1`). -/
inductive BeatDialytika where
  | hit
  | complexRest
  | twinPrimeNode
  | twinPrimeRest
  deriving DecidableEq, Repr

namespace BeatDialytika

/-- Low bit encodes `actualized` (`0`: `hit`, `twinPrimeNode`) vs `conferenced` (`1`: `complexRest`, `twinPrimeRest`).
High bit encodes certified twin-prime status (`1`: `twinPrimeNode`, `twinPrimeRest`). -/
@[simp]
def bits : BeatDialytika → BitVec 2
  | hit           => 0b00#2
  | complexRest   => 0b01#2
  | twinPrimeNode => 0b10#2
  | twinPrimeRest => 0b11#2

/-- Static `BeatDialytika.fold`: combines two `BeatDialytika` states while
rejecting contradictory `hit` + certified twin-prime (`twinPrimeNode` /
`twinPrimeRest`) pairs at compile time via `_h` (`decide`). -/
def fold (a b : BeatDialytika)
    (_h : ¬ ((a = .hit ∧ (b = .twinPrimeNode ∨ b = .twinPrimeRest)) ∨
             ((a = .twinPrimeNode ∨ a = .twinPrimeRest) ∧ b = .hit)) := by decide) :
    BeatDialytika :=
  match a, b with
  | .hit, _                        => .hit
  | _, .hit                        => .hit
  | .complexRest, x                => x
  | x, .complexRest                => x
  | .twinPrimeNode, _              => .twinPrimeNode
  | _, .twinPrimeNode              => .twinPrimeNode
  | .twinPrimeRest, .twinPrimeRest => .twinPrimeRest

end BeatDialytika

end Core
