/-!
🔐 Beat (composite two dipole states) and Pure Static Folds

Core 4-state, 2-bit dipole `Beat`

substate       |  prime-closed   |  prime-open
               |       0         |       1
---------------|-----------------|---------------
rest-open   1  |  `complexRest`  |   `primeRest`
rest-closed 0  |      `hit`      |   `primeNode`

(`hit`, `complexRest`, `primeNode`, `primeRest`)
with static `Beat.fold` and `Beat.fold_twin` operators (no mutating operators).
🔐
-/

namespace Core

/-- 4-state 2-bit dipole beat (`0b00`..`0b11`).
The `rest` bit encodes "uncertainty". -/
inductive Beat where
  | hit
  | complexRest
  | primeNode
  | primeRest
  deriving DecidableEq, Repr

namespace Beat

/--
🔐
Low bit encodes an unobserved state (`complexRest`, `primeRest`);
the high bit encodes whether a state is known to be prime.
A complexRest is an unobserved state in superposition.
🔐
-/
@[simp]
def bits : Beat → BitVec 2
  | hit         => 0b00#2
  | complexRest => 0b01#2
  | primeNode   => 0b10#2
  | primeRest   => 0b11#2

/--
🔐
Static `beat-fold`:
returns `complexRest` iff both beats have their rest bit set (`0b01`).
🔐
-/
@[simp]
def fold (a b : Beat) : Beat :=
  if (a.bits &&& b.bits &&& 0b01#2) == 0b01#2
    then complexRest
    else hit

/--
@TODO - deduplicate, disambiguate folding two single-prime beats into
a BeatDialytika. all twin prime operations must be defined in
`BeatDialytika` and not here.

@TODO -
Static `beat-fold-twin`:
couples two beats (either twin flanks or centred cycles),
returning `complexRest` iff both rest bits are set (`0b01`).
-/
@[simp]
def fold_twin (a b : Beat) : Beat :=
  if (a.bits &&& b.bits &&& 0b01#2) == 0b01#2
    then complexRest
    else hit

theorem fold_twin_eq_fold (a b : Beat) : fold_twin a b = fold a b := rfl

theorem fold_eq_complexRest_iff (a b : Beat) :
    fold a b = complexRest ↔ (a = complexRest ∨ a = primeRest) ∧ (b = complexRest ∨ b = primeRest) := by
  cases a <;> cases b <;> decide

theorem fold_eq_hit_iff (a b : Beat) :
    fold a b = hit ↔ ¬ ((a = complexRest ∨ a = primeRest) ∧ (b = complexRest ∨ b = primeRest)) := by
  cases a <;> cases b <;> decide

theorem fold_comm (a b : Beat) : fold a b = fold b a := by
  cases a <;> cases b <;> decide

theorem fold_twin_eq_complexRest_iff (a b : Beat) :
    fold_twin a b = complexRest ↔
      (a = complexRest ∨ a = primeRest) ∧ (b = complexRest ∨ b = primeRest) := by
  cases a <;> cases b <;> decide

theorem fold_twin_eq_hit_iff (a b : Beat) :
    fold_twin a b = hit ↔
      ¬ ((a = complexRest ∨ a = primeRest) ∧ (b = complexRest ∨ b = primeRest)) := by
  cases a <;> cases b <;> decide

theorem fold_twin_comm (a b : Beat) : fold_twin a b = fold_twin b a := by
  cases a <;> cases b <;> decide

theorem fold_twin_assoc (a b c : Beat) :
    fold_twin (fold_twin a b) c = fold_twin a (fold_twin b c) := by
  cases a <;> cases b <;> cases c <;> decide

end Beat

end Core
