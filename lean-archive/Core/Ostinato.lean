import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Core.Beat

/-!
# Ostinato, Decomposition, Fold, and Observations 1–7 (Core Proof Spine)

Minimal self-contained formalization of the writeup:
- `Ostinato`, `factor`, `decomposeRight`, and `foldLeft`
- Exact rational `spectralTransmittance` (`1 - 1/n : ℚ`) and `stageTransmittance`
- Observations 1–7: dual surjectivity, beat `1` open, CRT lifted-gap bijection & unique
  closure, concrete fold verifications, non-extinction, antipodal `L - 1` open / `L` hit,
  strictly positive transmittance (`coverage < 1`), and infinite `L ± 1` prime discovery.
-/

namespace Core

/-- Finite nonempty periodic cycle of `Beat`s paired with `largestFoldedRank`. -/
structure Ostinato where
  beats : List Beat
  nonempty : 0 < beats.length
  largestFoldedRank : ℕ
  deriving DecidableEq, Repr

namespace Ostinato

def period (o : Ostinato) : ℕ :=
  o.beats.length

theorem period_pos (o : Ostinato) : 0 < o.period :=
  o.nonempty

/-- 0-based cyclic lookup (`i % period`). -/
def beatAt0 (o : Ostinato) (i : ℕ) : Beat :=
  o.beats[i % o.period]' (Nat.mod_lt i o.nonempty)

/-- 1-based cyclic lookup (`t ≥ 1` maps to `(t - 1) % period`). -/
def beatAt (o : Ostinato) (t : ℕ) : Beat :=
  o.beatAt0 (t - 1)

/-- Elementary harmonic factor ostinato for `n > 1`:
`complexRest` at `1..n-1` and `hit` at beat `n`. -/
def factor (n : ℕ) (hn : 1 < n) : Ostinato where
  beats := (List.range n).map (fun i => if i + 1 == n then Beat.hit else Beat.complexRest)
  nonempty := by simp; omega
  largestFoldedRank := n

theorem factor_period (n : ℕ) (hn : 1 < n) : (factor n hn).period = n := by
  simp [period, factor]

theorem factor_beatAt0 (n : ℕ) (hn : 1 < n) (i : ℕ) :
    (factor n hn).beatAt0 i =
      if i % n + 1 == n then Beat.hit else Beat.complexRest := by
  unfold beatAt0 factor
  have hlen : ((List.range n).map (fun j => if j + 1 == n then Beat.hit else Beat.complexRest)).length = n := by
    simp
  have hmod : i % ((List.range n).map (fun j => if j + 1 == n then Beat.hit else Beat.complexRest)).length < n := by
    rw [hlen]
    exact Nat.mod_lt i (by omega)
  simp only [period, hlen, List.getElem_map, List.getElem_range]

theorem factor_beatAt_eq_hit_iff (n : ℕ) (hn : 1 < n) {t : ℕ} (ht : 0 < t) :
    (factor n hn).beatAt t = Beat.hit ↔ n ∣ t := by
  unfold beatAt
  rw [factor_beatAt0 n hn (t - 1)]
  constructor
  · intro h
    by_cases heq : (t - 1) % n + 1 == n
    · have heq' : (t - 1) % n + 1 = n := by simpa using heq
      have hmod : t % n = 0 := by
        have hsucc : t = (t - 1) + 1 := by omega
        rw [hsucc, ← Nat.mod_add_mod, heq', Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero hmod
    · simp [heq] at h
  · intro hdvd
    have heq : (t - 1) % n + 1 = n := by
      rcases hdvd with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      have hk1 : (k - 1) + 1 = k := by omega
      have htk : t = n * (k - 1) + n := by
        calc t = n * k := hk
          _ = n * ((k - 1) + 1) := by rw [hk1]
          _ = n * (k - 1) + n := by rw [Nat.mul_add, mul_one]
      have hsub : t - 1 = n * (k - 1) + (n - 1) := by omega
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    simp [heq]

theorem factor_beatAt_eq_complexRest_iff (n : ℕ) (hn : 1 < n) {t : ℕ} (ht : 0 < t) :
    (factor n hn).beatAt t = Beat.complexRest ↔ ¬ (n ∣ t) := by
  rw [← factor_beatAt_eq_hit_iff n hn ht]
  unfold beatAt
  rw [factor_beatAt0 n hn (t - 1)]
  split_ifs <;> simp

/-- Number of `complexRest` gaps in one cycle. -/
def gapCount (o : Ostinato) : ℕ :=
  o.beats.count Beat.complexRest

/-- Whether `left` already covers every hit of `right` over `lcm(left.period, right.period)`. -/
def covers (left right : Ostinato) : Bool :=
  let span := Nat.lcm left.period right.period
  (List.range span).all (fun i => Beat.fold (left.beatAt0 i) (right.beatAt0 i) == left.beatAt0 i)

/-- `ostinato-decompose-right`: find least common factor `2 ≤ d < incoming.period`
dividing both periods such that BOTH `factor d` and the cofactor `factor (incoming.period / d)`
are already covered by `object`. -/
def decomposeRightPair (object incoming : Ostinato) : Option (Ostinato × ℕ) :=
  let l := object.period
  let r := incoming.period
  let candidates := (List.range r).drop 2
  match candidates.find? (fun d => l % d == 0 && r % d == 0) with
  | none => none
  | some d =>
    let q := r / d
    if hd : 1 < d then
      if hq : 1 < q then
        let part := factor d hd
        let cofactor := factor q hq
        let pureIncoming := if hr : 1 < r then incoming == factor r hr else false
        if object.covers part && object.covers cofactor &&
            (pureIncoming || object.covers incoming) then
          some (part, q)
        else
          none
      else
        none
    else
      none

def decomposeRight (object incoming : Ostinato) : Ostinato :=
  match decomposeRightPair object incoming with
  | some (unit, _) => unit
  | none => incoming

structure FoldStats where
  subdivisions : ℕ
  gapsCreated : ℕ
  gapsFilled : ℕ
  netGaps : ℤ
  deriving DecidableEq, Repr

/-- Reduce a raw `span`-length cycle to its shortest repeating period `p ∣ span`. -/
def fromCycle (beats : List Beat) (nonempty : 0 < beats.length) (rank : ℕ) : Ostinato :=
  let span := beats.length
  let candidates := (List.range (span - 1)).map (· + 1)
  let p := (candidates.find? (fun n =>
    span % n == 0 && beats.drop n == beats.take (span - n))).getD span
  have hp : 0 < p := by
    dsimp [p]
    cases h : candidates.find? (fun n => span % n == 0 && beats.drop n == beats.take (span - n)) with
    | none => simpa [h] using nonempty
    | some m =>
      have hm := List.mem_of_find?_eq_some h
      simp only [candidates, List.mem_map, List.mem_range] at hm
      rcases hm with ⟨i, _, rfl⟩
      simp
  { beats := beats.take p
    nonempty := by simp; omega
    largestFoldedRank := rank }

/-- `ostinato-fold-left`: decompose `incoming`, tile across `lcm`, fold pairwise,
tally gap counts, and normalize to minimal repeating period. -/
def foldLeft (object incoming : Ostinato) : Ostinato × FoldStats :=
  let unit := decomposeRight object incoming
  let l := object.period
  let r := unit.period
  let span := Nat.lcm l r
  let subdivisions := span / l
  let spanPos : 0 < span := Nat.lcm_pos object.nonempty unit.nonempty
  let rawBeats := (List.range span).map (fun i => Beat.fold (object.beatAt0 i) (unit.beatAt0 i))
  let copiedGaps := (List.range span).countP (fun i => object.beatAt0 i == Beat.complexRest)
  let gapsCreated := copiedGaps - copiedGaps / subdivisions
  let gapsFilled := (List.range span).countP (fun i =>
    object.beatAt0 i == Beat.complexRest && Beat.fold (object.beatAt0 i) (unit.beatAt0 i) == Beat.hit)
  let netGaps : ℤ := (gapsCreated : ℤ) - (gapsFilled : ℤ)
  let rank := max object.largestFoldedRank incoming.period
  let result := fromCycle rawBeats (by simp [rawBeats]; exact spanPos) rank
  (result, ⟨subdivisions, gapsCreated, gapsFilled, netGaps⟩)

/-! ## Observations 1–6 -/

/-- Observation 1: every natural index maps surjectively onto the finite dual `Fin o.period`. -/
theorem obs1_dual_surjective (o : Ostinato) :
    Function.Surjective (fun t : ℕ => (⟨t % o.period, Nat.mod_lt t o.nonempty⟩ : Fin o.period)) := by
  intro ⟨k, hk⟩
  refine ⟨k, ?_⟩
  ext
  exact Nat.mod_eq_of_lt hk

/-- Observation 2: excluding `1`, every factor `n > 1` is `complexRest` at beat `1`,
and `Beat.fold` preserves beat `1`. -/
theorem obs2_factor_beat_one_empty (n : ℕ) (hn : 1 < n) :
    (factor n hn).beatAt 1 = Beat.complexRest := by
  rw [factor_beatAt_eq_complexRest_iff n hn Nat.one_pos]
  exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hn

theorem obs2_fold_preserves_beat_one (object incoming : Ostinato)
    (h1 : object.beatAt 1 = Beat.complexRest)
    (h2 : incoming.beatAt 1 = Beat.complexRest) :
    Beat.fold (object.beatAt 1) (incoming.beatAt 1) = Beat.complexRest := by
  rw [h1, h2]
  rfl

/-- Observation 3: when prime `p` does not divide `L`, the `p` shifted copies
`a + k * L` (`k : Fin p`) hit every residue mod `p` bijectively. -/
theorem obs3_lifted_gaps_bijective_mod_p (p L a : ℕ) (hp : Nat.Prime p) (hndvd : ¬ (p ∣ L)) :
    Function.Bijective (fun k : Fin p => ((a + k.1 * L : ℕ) : ZMod p)) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Function.Injective (fun k : Fin p => ((a + k.1 * L : ℕ) : ZMod p)) := by
    intro k₁ k₂ h
    have hmod : a + k₁.1 * L ≡ a + k₂.1 * L [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mp h
    have hdiff_dvd : ∀ {x y : ℕ}, x < p → y < p → x ≤ y →
        a + x * L ≡ a + y * L [MOD p] → x = y := by
      intro x y hx hy hxy hxy_mod
      have hmul : x * L ≤ y * L := Nat.mul_le_mul_right L hxy
      have hsub : (y - x) * L = (a + y * L) - (a + x * L) := by
        rw [Nat.sub_mul]
        omega
      have hdvd : p ∣ (y - x) * L := by
        rw [hsub]
        exact (Nat.modEq_iff_dvd' (Nat.add_le_add_left hmul a)).mp hxy_mod
      rcases hp.dvd_mul.mp hdvd with hpk | hpL
      · have hlt : y - x < p := by omega
        have : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hpk hlt
        omega
      · exact False.elim (hndvd hpL)
    rcases Nat.le_total k₁.1 k₂.1 with hle | hle
    · exact Fin.ext (hdiff_dvd k₁.2 k₂.2 hle hmod)
    · exact Fin.ext (hdiff_dvd k₂.2 k₁.2 hle hmod.symm).symm
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩

theorem obs3_unique_closure_and_surviving_copies (p L a : ℕ) (hp : Nat.Prime p) (hndvd : ¬ (p ∣ L)) :
    ∃! k : Fin p, p ∣ (a + k.1 * L) := by
  have hbij := obs3_lifted_gaps_bijective_mod_p p L a hp hndvd
  rcases hbij.2 0 with ⟨k, hk⟩
  refine ⟨k, (ZMod.natCast_eq_zero_iff (a + k.1 * L) p).mp hk, ?_⟩
  intro k' hk'
  apply hbij.1
  rw [hk]
  exact (ZMod.natCast_eq_zero_iff (a + k'.1 * L) p).mpr hk'

theorem obs3_surviving_gap_exists (p L a : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hndvd : ¬ (p ∣ L)) :
    ∃ k₁ k₂ : Fin p, k₁ ≠ k₂ ∧ ¬ (p ∣ (a + k₁.1 * L)) ∧ ¬ (p ∣ (a + k₂.1 * L)) := by
  rcases obs3_unique_closure_and_surviving_copies p L a hp hndvd with ⟨k0, _, huniq⟩
  have hcard : 3 ≤ (Finset.univ.erase k0 : Finset (Fin p)).card + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
    omega
  have h2 : 1 < (Finset.univ.erase k0 : Finset (Fin p)).card := by omega
  rcases Finset.one_lt_card.mp h2 with ⟨k₁, hk₁, k₂, hk₂, hne⟩
  have h1ne : k₁ ≠ k0 := (Finset.mem_erase.mp hk₁).1
  have h2ne : k₂ ≠ k0 := (Finset.mem_erase.mp hk₂).1
  refine ⟨k₁, k₂, hne, ?_, ?_⟩
  · intro hd
    exact h1ne (huniq k₁ hd)
  · intro hd
    exact h2ne (huniq k₂ hd)

/-- Observation 4 (concrete verifications: `2 ← 3`, `6 ← 4`, `6 ← 5`). -/
theorem obs4_fold_two_three :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    let res := foldLeft two three
    res.1.period = 6 ∧ res.2 = ⟨3, 2, 1, 1⟩ ∧ res.1.gapCount = 2 := by
  decide

theorem obs4_fold_six_four_decomposes :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    let four := factor 4 (by decide)
    let six := (foldLeft two three).1
    decomposeRightPair six four = some (two, 2) ∧
      (foldLeft six four).2 = ⟨1, 0, 0, 0⟩ := by
  decide

theorem obs4_fold_six_five :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    let five := factor 5 (by decide)
    let six := (foldLeft two three).1
    let res := foldLeft six five
    res.1.period = 30 ∧ res.2 = ⟨5, 8, 2, 6⟩ ∧ res.1.gapCount = 8 := by
  decide

/-- Observation 5: beat `5` survives open on `2 ← 3`. -/
theorem obs5_two_three_beat5_open :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    (foldLeft two three).1.beatAt 5 = Beat.complexRest := by
  decide

/-- Observation 6: `gcd(L - 1, L) = 1`, so `L - 1` is unclosed while `L` is `hit`. -/
theorem obs6_coprime_pred_self (L : ℕ) (hL : 2 ≤ L) : Nat.Coprime (L - 1) L := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd (L - 1) L ∣ L - 1 := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (L - 1) L ∣ L := Nat.gcd_dvd_right _ _
  have hsub : L - (L - 1) = 1 := by omega
  have hdvd1 : Nat.gcd (L - 1) L ∣ 1 := by
    conv_rhs => rw [← hsub]
    exact Nat.dvd_sub hd2 hd1
  exact Nat.eq_one_of_dvd_one hdvd1

theorem obs6_not_dvd_pred {d L : ℕ} (hd : 2 ≤ d) (hL : 0 < L) (hdL : d ∣ L) :
    ¬ (d ∣ L - 1) := by
  have hL2 : 2 ≤ L := Nat.le_trans hd (Nat.le_of_dvd hL hdL)
  intro hdPred
  have hcop := obs6_coprime_pred_self L hL2
  have hdvd1 : d ∣ 1 := hcop.symm ▸ Nat.dvd_gcd hdL hdPred
  have := Nat.le_of_dvd Nat.one_pos hdvd1
  omega

theorem obs6_factor_pred_open {d L : ℕ} (hd : 2 ≤ d) (hL : 0 < L) (hdL : d ∣ L) :
    (factor d (by omega)).beatAt (L - 1) = Beat.complexRest := by
  have hL2 : 2 ≤ L := Nat.le_trans hd (Nat.le_of_dvd hL hdL)
  rw [factor_beatAt_eq_complexRest_iff d (by omega) (by omega)]
  exact obs6_not_dvd_pred hd hL hdL

theorem obs6_factor_period_hit {d L : ℕ} (hd : 2 ≤ d) (hL : 0 < L) (hdL : d ∣ L) :
    (factor d (by omega)).beatAt L = Beat.hit := by
  rw [factor_beatAt_eq_hit_iff d (by omega) hL]
  exact hdL

theorem obs6_two_three_ends :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    let six := (foldLeft two three).1
    six.beatAt 5 = Beat.complexRest ∧ six.beatAt 6 = Beat.hit := by
  decide

theorem obs6_six_five_ends :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    let five := factor 5 (by decide)
    let thirty := (foldLeft (foldLeft two three).1 five).1
    thirty.beatAt 29 = Beat.complexRest ∧ thirty.beatAt 30 = Beat.hit := by
  decide

/-! ## Observation 7: Rational Transmittance, Non-Exhaustion, and Infinite Prime Chain -/

/-- Exact rational spectral transmittance `1 - 1/n` of harmonic factor `n`. -/
def spectralTransmittance (n : ℕ) : ℚ :=
  if n = 0 then 1 else 1 - (1 : ℚ) / n

/-- Stage transmittance product $\rho(ps) = \prod_{p \in ps} (1 - 1/p) \in \mathbb{Q}$. -/
def stageTransmittance (ps : List ℕ) : ℚ :=
  (ps.map spectralTransmittance).prod

/-- Number of surviving open unit residues $\phi(L) = \prod_{p \in ps} (p - 1)$. -/
def openGapCount (ps : List ℕ) : ℕ :=
  (ps.map (fun p => p - 1)).prod

theorem obs7_stage_period_pos (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) : 0 < ps.prod := by
  induction ps with
  | nil => simp
  | cons p qs ih =>
    simp only [List.prod_cons]
    have hp : 0 < p := by have := hps p (by simp); omega
    have hq : 0 < qs.prod := ih (fun q hq => hps q (by simp [hq]))
    exact Nat.mul_pos hp hq

theorem obs7_transmittance_eq_ratio (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) :
    stageTransmittance ps = (openGapCount ps : ℚ) / (ps.prod : ℚ) := by
  induction ps with
  | nil => simp [stageTransmittance, openGapCount]
  | cons p qs ih =>
    have hp2 : 2 ≤ p := hps p (by simp)
    have hq2 : ∀ q ∈ qs, 2 ≤ q := fun q hq => hps q (by simp [hq])
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hqQ : (qs.prod : ℚ) ≠ 0 := by
      exact_mod_cast (obs7_stage_period_pos qs hq2).ne'
    have hst : spectralTransmittance p = ((p - 1 : ℕ) : ℚ) / (p : ℚ) := by
      unfold spectralTransmittance
      have hp0 : p ≠ 0 := by omega
      simp only [hp0, ↓reduceIte]
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      field_simp [hpQ]
    have ih' := ih hq2
    unfold stageTransmittance openGapCount at ih' ⊢
    simp only [List.map_cons, List.prod_cons]
    rw [ih', hst]
    push_cast
    ring

theorem obs7_openGapCount_pos (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) : 0 < openGapCount ps := by
  induction ps with
  | nil => simp [openGapCount]
  | cons p qs ih =>
    simp only [openGapCount, List.map_cons, List.prod_cons]
    have hp : 0 < p - 1 := by have := hps p (by simp); omega
    have hq : 0 < openGapCount qs := ih (fun q hq => hps q (by simp [hq]))
    exact Nat.mul_pos hp hq

theorem obs7_openGapCount_grows (p : ℕ) (ps : List ℕ) (hp : 3 ≤ p)
    (hps : ∀ q ∈ ps, 2 ≤ q) :
    openGapCount (p :: ps) = (p - 1) * openGapCount ps ∧
      openGapCount ps < openGapCount (p :: ps) := by
  have hqpos : 0 < openGapCount ps := obs7_openGapCount_pos ps hps
  have heq : openGapCount (p :: ps) = (p - 1) * openGapCount ps := by
    simp [openGapCount]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hp2 : 2 ≤ p - 1 := by omega
  nlinarith

theorem obs7_transmittance_pos (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) :
    0 < stageTransmittance ps := by
  rw [obs7_transmittance_eq_ratio ps hps]
  have hnum : (0 : ℚ) < openGapCount ps := Nat.cast_pos.mpr (obs7_openGapCount_pos ps hps)
  have hden : (0 : ℚ) < ps.prod := Nat.cast_pos.mpr (obs7_stage_period_pos ps hps)
  exact div_pos hnum hden

theorem obs7_coverage_lt_one (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) :
    1 - stageTransmittance ps < 1 := by
  linarith [obs7_transmittance_pos ps hps]

theorem obs7_transmittance_strict_anti (p : ℕ) (ps : List ℕ) (hp : 2 ≤ p)
    (hps : ∀ q ∈ ps, 2 ≤ q) :
    stageTransmittance (p :: ps) < stageTransmittance ps := by
  have hpos : 0 < stageTransmittance ps := obs7_transmittance_pos ps hps
  have hlt1 : spectralTransmittance p < 1 := by
    unfold spectralTransmittance
    have hp0 : p ≠ 0 := by omega
    have hpQ : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
    simp only [hp0, ↓reduceIte]
    have : (0 : ℚ) < 1 / (p : ℚ) := by positivity
    linarith
  have hprod : stageTransmittance (p :: ps) = spectralTransmittance p * stageTransmittance ps := by
    simp [stageTransmittance]
  rw [hprod]
  nlinarith

theorem obs7_beat_succ_period_eq_one (o : Ostinato) :
    o.beatAt (o.period + 1) = o.beatAt 1 := by
  unfold beatAt beatAt0
  simp [Nat.mod_self]

theorem obs7_decompose_preserves_object_beats (object unit : Ostinato)
    (hcov : object.covers unit = true) (i : ℕ) (hi : i < object.period) :
    Beat.fold (object.beatAt0 i) (unit.beatAt0 i) = object.beatAt0 i := by
  unfold covers at hcov
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hcov
  have hle : object.period ≤ Nat.lcm object.period unit.period :=
    Nat.le_of_dvd (Nat.lcm_pos object.nonempty unit.nonempty) (Nat.dvd_lcm_left _ _)
  exact hcov i (lt_of_lt_of_le hi hle)

theorem obs7_next_prime_via_succ (ps : List ℕ) (hps : ∀ p ∈ ps, Nat.Prime p) :
    let L := ps.prod
    let p := Nat.minFac (L + 1)
    Nat.Prime p ∧ ¬ (p ∣ L) ∧ p ∉ ps := by
  intro L p
  have hpos : 0 < L := obs7_stage_period_pos ps (fun q hq => (hps q hq).two_le)
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hndvd : ¬ (p ∣ L) := by
    intro hdL
    have hd1 : p ∣ L + 1 := Nat.minFac_dvd (L + 1)
    have h1 : p ∣ 1 := by
      have : (L + 1) - L = 1 := by omega
      rw [← this]
      exact Nat.dvd_sub hd1 hdL
    exact hp.not_dvd_one h1
  have hnotmem : p ∉ ps := by
    intro hmem
    exact hndvd (List.dvd_prod hmem)
  exact ⟨hp, hndvd, hnotmem⟩

theorem obs7_next_prime_via_pred (ps : List ℕ) (_ : ∀ p ∈ ps, Nat.Prime p)
    (hL3 : 3 ≤ ps.prod) :
    let L := ps.prod
    let q := Nat.minFac (L - 1)
    Nat.Prime q ∧ ¬ (q ∣ L) ∧ q ∉ ps := by
  intro L q
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hndvd : ¬ (q ∣ L) := by
    intro hdL
    have hdpred : q ∣ L - 1 := Nat.minFac_dvd (L - 1)
    exact obs6_not_dvd_pred hq.two_le (by omega) hdL hdpred
  have hnotmem : q ∉ ps := by
    intro hmem
    exact hndvd (List.dvd_prod hmem)
  exact ⟨hq, hndvd, hnotmem⟩

end Ostinato

end Core
