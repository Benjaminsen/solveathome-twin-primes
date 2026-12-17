/-!
🔐
# Beat

Core 4-state, 2-bit dipole `Beat` (`0b00`..`0b11`) with static `Beat.fold`
(compile-time validity proof, no mutating operators, no `Option` unwrapping).

| `rest` (`actualized` / `conferenced`) | `0` (not `certified_prime`) | `1` (`certified_prime`) |
| --- | --- | --- |
| `1` (`conferenced`, open / unobserved) | `complexRest` (`0b01`) | `primeRest` (`0b11`) |
| `0` (`actualized`, closed / observed) | `composite` (`0b00`) | `primeNode` (`0b10`) |
🔐
-/

namespace Core

/-- 4-state 2-bit dipole beat (`0b00`..`0b11`).
The low (`rest`) bit encodes `actualized` (`0`, observed) vs `conferenced` (`1`, unobserved);
the high bit encodes `certified_prime` (`1`). Both `primeRest` (`0b11`, open/unobserved)
and `primeNode` (`0b10`, closed/actualized) represent certified prime states. -/
inductive Beat where
  | composite
  | complexRest
  | primeNode
  | primeRest
  deriving DecidableEq, Repr

namespace Beat

/--
🔐
Low bit encodes `actualized` (`0`: `composite`, `primeNode`) vs `conferenced` (`1`: `complexRest`, `primeRest`).
High bit encodes `certified_prime` (`0`: `composite`, `complexRest`; `1`: `primeNode`, `primeRest`).
🔐
-/
@[simp]
def bits : Beat → BitVec 2
  | composite   => 0b00#2
  | complexRest => 0b01#2
  | primeNode   => 0b10#2
  | primeRest   => 0b11#2

/--
🔐
Static `beat-fold`:
combines two `Beat` states while rejecting contradictory `composite` + `certified_prime`
(`primeNode` / `primeRest`) pairs at compile time via `_h` (`decide`).
🔐
-/
def fold
    (a b : Beat)
    (_h :
      ¬ ((a = .composite ∧ (b = .primeNode ∨ b = .primeRest)) ∨
         ((a = .primeNode ∨ a = .primeRest) ∧ b = .composite)) := by decide)
    : Beat :=
  match a, b with
  | .composite, _          => .composite
  | _, .composite          => .composite
  | .complexRest, x        => x
  | x, .complexRest        => x
  | .primeNode, _          => .primeNode
  | _, .primeNode          => .primeNode
  | .primeRest, .primeRest => .primeRest

end Beat

end Core
