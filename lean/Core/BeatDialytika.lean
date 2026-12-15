import Core.Beat

/-!
# BeatDialytika (Centred 4-State Dipole) and Pure Fold

Centred 4-state, 2-bit dipole `BeatDialytika` for the C-Dialytika second run:
each centre `x` couples radial probes `x - 1` and `x + 1` in a 2-bit state
(`hit`, `complexRest`, `twinPrimeNode`, `twinPrimeRest`), with `hit` when
`x ≡ ±1 (mod n)` and `complexRest` when both probes remain open.
-/

namespace Core

/-- Centred 4-state 2-bit dipole beat (`0b00`..`0b11`) for C-Dialytika. -/
inductive BeatDialytika where
  | hit
  | complexRest
  | twinPrimeNode
  | twinPrimeRest
  deriving DecidableEq, Repr

namespace BeatDialytika

/-- Low bit marks open centres (`complexRest`, `twinPrimeRest`);
high bit marks certified twin-prime states. -/
@[simp]
def bits : BeatDialytika → BitVec 2
  | hit           => 0b00#2
  | complexRest   => 0b01#2
  | twinPrimeNode => 0b10#2
  | twinPrimeRest => 0b11#2

/-- Equivalence with the solo 2-bit `Core.Beat` dipole. -/
@[simp]
def toBeat : BeatDialytika → Beat
  | hit           => .hit
  | complexRest   => .complexRest
  | twinPrimeNode => .primeNode
  | twinPrimeRest => .primeRest

@[simp]
def ofBeat : Beat → BeatDialytika
  | .hit         => hit
  | .complexRest => complexRest
  | .primeNode   => twinPrimeNode
  | .primeRest   => twinPrimeRest

theorem ofBeat_toBeat (b : BeatDialytika) : ofBeat (toBeat b) = b := by
  cases b <;> rfl

theorem toBeat_ofBeat (b : Beat) : toBeat (ofBeat b) = b := by
  cases b <;> rfl

/-- High dipole bit (`true` iff the beat is a certified twin-prime state:
`twinPrimeNode` or `twinPrimeRest`). -/
@[simp]
def primeBit : BeatDialytika → Bool
  | hit           => false
  | complexRest   => false
  | twinPrimeNode => true
  | twinPrimeRest => true

/-- Low dipole bit (`true` iff the centre remains open:
`complexRest` or `twinPrimeRest`). -/
@[simp]
def restBit : BeatDialytika → Bool
  | hit           => false
  | complexRest   => true
  | twinPrimeNode => false
  | twinPrimeRest => true

/-- Declarative constructor from the 2D dipole `(primeBit, restBit)`. -/
@[simp]
def ofDipole : Bool → Bool → BeatDialytika
  | false, false => hit
  | false, true  => complexRest
  | true,  false => twinPrimeNode
  | true,  true  => twinPrimeRest

theorem ofDipole_primeBit_restBit (b : BeatDialytika) :
    ofDipole b.primeBit b.restBit = b := by
  cases b <;> rfl

theorem primeBit_ofDipole (p r : Bool) : (ofDipole p r).primeBit = p := by
  cases p <;> cases r <;> rfl

theorem restBit_ofDipole (p r : Bool) : (ofDipole p r).restBit = r := by
  cases p <;> cases r <;> rfl

/-- Pure `beat-dialytika-fold`: returns `complexRest` iff both beats have
their rest bit set (`0b01`), i.e. neither probe `x - 1` nor `x + 1` is hit. -/
@[simp]
def fold (a b : BeatDialytika) : BeatDialytika :=
  if (a.bits &&& b.bits &&& 0b01#2) == 0b01#2 then complexRest else hit

theorem fold_eq_ofDipole (a b : BeatDialytika) :
    fold a b = ofDipole false (a.restBit && b.restBit) := by
  cases a <;> cases b <;> decide

theorem fold_eq_complexRest_iff (a b : BeatDialytika) :
    fold a b = complexRest ↔
      (a = complexRest ∨ a = twinPrimeRest) ∧
      (b = complexRest ∨ b = twinPrimeRest) := by
  cases a <;> cases b <;> decide

theorem fold_eq_hit_iff (a b : BeatDialytika) :
    fold a b = hit ↔
      ¬ ((a = complexRest ∨ a = twinPrimeRest) ∧
         (b = complexRest ∨ b = twinPrimeRest)) := by
  cases a <;> cases b <;> decide

theorem fold_comm (a b : BeatDialytika) : fold a b = fold b a := by
  cases a <;> cases b <;> decide

theorem fold_assoc (a b c : BeatDialytika) :
    fold (fold a b) c = fold a (fold b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem fold_toBeat (a b : BeatDialytika) :
    (fold a b).toBeat = Beat.fold a.toBeat b.toBeat := by
  cases a <;> cases b <;> decide

/-- Elementary C-Dialytika beat at centre `x` for harmonic factor `n`:
`hit` when `n ∣ (x - 1)` or `n ∣ (x + 1)`, and `complexRest` otherwise. -/
def ofCentre (n x : Nat) : BeatDialytika :=
  if (x - 1) % n == 0 || (x + 1) % n == 0 then hit else complexRest

theorem ofCentre_eq_hit_iff {n x : Nat} (_ : 0 < x) :
    ofCentre n x = hit ↔ n ∣ (x - 1) ∨ n ∣ (x + 1) := by
  unfold ofCentre
  simp only [Nat.dvd_iff_mod_eq_zero, beq_iff_eq, Bool.or_eq_true]
  by_cases h : (x - 1) % n = 0 ∨ (x + 1) % n = 0 <;> simp [h]

theorem ofCentre_eq_complexRest_iff {n x : Nat} (_ : 0 < x) :
    ofCentre n x = complexRest ↔ ¬ (n ∣ (x - 1)) ∧ ¬ (n ∣ (x + 1)) := by
  unfold ofCentre
  simp only [Nat.dvd_iff_mod_eq_zero, beq_iff_eq, Bool.or_eq_true]
  by_cases h1 : (x - 1) % n = 0 <;> by_cases h2 : (x + 1) % n = 0 <;> simp [h1, h2]

end BeatDialytika

end Core
