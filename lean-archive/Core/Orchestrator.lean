import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Core.BeatDialytika
import Core.OstinatoDialytika

/-!
# C-Dialytika Second-Run Orchestrator and Analysis (Observations 1–7)

Runs the second-run analysis using `OstinatoDialytika` for each factor:
- Executable factor orchestrator (`StepReport`, `step`, `runFactors`, `runThrough`)
- Observations 1–7 for C-Dialytika:
  1. Dual surjectivity onto `Fin o.period`
  2. Beat `L` (`0 mod L`) always open (`complexRest`), preserved by `BeatDialytika.fold_twin`
  3. Two-lock CRT lifting: unique left (`-1`) and right (`+1`) closures mod `p`,
     distinct for `p ≥ 3`, leaving exactly `p - 2` surviving open centres
     (`≥ 3` for `p ≥ 5`)
  4. Concrete fold & orchestrator verifications (`2 ← 3`, `6 ← 4`, `6 ← 5`, `2..6`)
  5. Surviving twin-prime witnesses and effective-range twin-prime certificate
  6. Boundary structure on `L`: beat `1` and `L - 1` hit, beat `L` open
  7. Rational C-Dialytika transmittance `(1/2) ∏ (1 - 2/q)`, survivor growth
     `∏ (q - 2)` for `q ≥ 5`, positive transmittance (`coverage < 1`), and
     coprime flank prime chain `L ± 1`
-/

namespace Core

namespace Orchestrator

open OstinatoDialytika

/-! ## Executable Factor Orchestrator -/

inductive StepKind where
  | seed
  | join
  | decompose
  deriving DecidableEq, Repr

structure StepReport where
  incomingRank : ℕ
  kind : StepKind
  effectiveFactor : ℕ
  periodBefore : ℕ
  periodAfter : ℕ
  stats : Ostinato.FoldStats
  openBefore : ℕ
  openAfter : ℕ
  contiguousThrough : ℕ
  beatLOpen : Bool
  deriving DecidableEq, Repr

structure OrchestratorState where
  accumulator : OstinatoDialytika
  contiguousThrough : ℕ
  certifiedCentres : List ℕ
  reports : List StepReport
  deriving DecidableEq, Repr

/-- Seed the orchestrator at factor `2`. -/
def init : OrchestratorState :=
  let two := OstinatoDialytika.factor 2 (by decide)
  let cert0 := ((List.range ((2 + 1) ^ 2 - 1)).drop 1).filter (fun t =>
    (two.beatAt t).restBit)
  { accumulator := two
    contiguousThrough := 2
    certifiedCentres := cert0
    reports :=
      [{ incomingRank := 2
         kind := .seed
         effectiveFactor := 2
         periodBefore := 1
         periodAfter := two.period
         stats := ⟨2, 1, 1, 0⟩
         openBefore := 1
         openAfter := two.gapCount
         contiguousThrough := 2
         beatLOpen := two.beatAt two.period == BeatDialytika.complexRest }] }

/-- Advance the orchestrator by one incoming `OstinatoDialytika` factor `rank > 1`. -/
def step (state : OrchestratorState) (rank : ℕ) (hr : 1 < rank) : OrchestratorState :=
  let incoming := OstinatoDialytika.factor rank hr
  let decomp := OstinatoDialytika.decomposeRightPair state.accumulator incoming
  let (next, stats) := OstinatoDialytika.foldLeft state.accumulator incoming
  let (kind, eff) := match decomp with
    | some (unit, _) => (StepKind.decompose, unit.period)
    | none           => (StepKind.join, incoming.period)
  let nextContiguous :=
    if rank == state.contiguousThrough + 1 then rank else state.contiguousThrough
  let nextCert :=
    if rank == state.contiguousThrough + 1 then
      let newlyOpen := ((List.range ((rank + 1) ^ 2 - 1)).drop 1).filter (fun t =>
        (next.beatAt t).restBit)
      state.certifiedCentres ++ newlyOpen.filter (fun t => !state.certifiedCentres.contains t)
    else
      state.certifiedCentres
  let report : StepReport :=
    { incomingRank := rank
      kind := kind
      effectiveFactor := eff
      periodBefore := state.accumulator.period
      periodAfter := next.period
      stats := stats
      openBefore := state.accumulator.gapCount
      openAfter := next.gapCount
      contiguousThrough := nextContiguous
      beatLOpen := next.beatAt next.period == BeatDialytika.complexRest }
  { accumulator := next
    contiguousThrough := nextContiguous
    certifiedCentres := nextCert
    reports := state.reports ++ [report] }

/-- Run the orchestrator sequentially over a list of candidate factors (ignoring `≤ 1`). -/
def runFactors (ranks : List ℕ) : OrchestratorState :=
  ranks.foldl (fun st r => if hr : 1 < r then step st r hr else st) init

/-- Run the C-Dialytika second-run orchestrator across factors `2..through`. -/
def runThrough (through : ℕ) : OrchestratorState :=
  runFactors ((List.range (through + 1)).drop 3)

/-! ## Observations 1–6 (C-Dialytika) -/

/-- Observation 1: every natural centre maps surjectively onto the dual `Fin o.period`. -/
theorem obs1_dual_surjective (o : OstinatoDialytika) :
    Function.Surjective (fun t : ℕ => (⟨t % o.period, Nat.mod_lt t o.nonempty⟩ : Fin o.period)) := by
  intro ⟨k, hk⟩
  refine ⟨k, ?_⟩
  ext
  exact Nat.mod_eq_of_lt hk

/-- Observation 2: for every factor `n > 1`, beat `n` (`0 mod n`) is `complexRest`,
and `BeatDialytika.fold_twin` preserves `complexRest`. -/
theorem obs2_factor_period_open (n : ℕ) (hn : 1 < n) :
    (factor n hn).beatAt n = BeatDialytika.complexRest := by
  rw [factor_beatAt_eq_complexRest_iff n hn (by omega)]
  constructor
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · intro hd
    have h1 : n ∣ 1 := by
      have : (n + 1) - n = 1 := by omega
      rw [← this]
      exact Nat.dvd_sub hd (dvd_refl n)
    have := Nat.le_of_dvd Nat.one_pos h1
    omega

theorem obs2_fold_preserves_open (object incoming : OstinatoDialytika) {t : ℕ}
    (h1 : object.beatAt t = BeatDialytika.complexRest)
    (h2 : incoming.beatAt t = BeatDialytika.complexRest) :
    BeatDialytika.fold_twin (object.beatAt t) (incoming.beatAt t) = BeatDialytika.complexRest := by
  rw [h1, h2]
  rfl

/-- Observation 3: when prime `p` does not divide `L`, the `p` shifted copies
`a + k * L` (`k : Fin p`) visit every residue mod `p` bijectively. -/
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

/-- Unique left-flank closure (`p ∣ a + k * L - 1`, i.e. `a + k * L ≡ 1 mod p`). -/
theorem obs3_unique_left_closure (p L a : ℕ) (hp : Nat.Prime p) (hndvd : ¬ (p ∣ L))
    (ha : 1 ≤ a) :
    ∃! k : Fin p, p ∣ (a + k.1 * L - 1) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hbij := obs3_lifted_gaps_bijective_mod_p p L a hp hndvd
  rcases hbij.2 (1 : ZMod p) with ⟨k, hk⟩
  dsimp only at hk
  have hsub_cast : ∀ j : Fin p,
      ((a + j.1 * L - 1 : ℕ) : ZMod p) = ((a + j.1 * L : ℕ) : ZMod p) - 1 := by
    intro j
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨k, ?_, ?_⟩
  · apply (ZMod.natCast_eq_zero_iff (a + k.1 * L - 1) p).mp
    rw [hsub_cast k, hk, sub_self]
  · intro k' hk'
    apply hbij.1
    dsimp only
    have h0 : ((a + k'.1 * L - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (a + k'.1 * L - 1) p).mpr hk'
    rw [hsub_cast k', sub_eq_zero] at h0
    rw [hk, h0]

/-- Unique right-flank closure (`p ∣ a + k * L + 1`, i.e. `a + k * L ≡ -1 mod p`). -/
theorem obs3_unique_right_closure (p L a : ℕ) (hp : Nat.Prime p) (hndvd : ¬ (p ∣ L)) :
    ∃! k : Fin p, p ∣ (a + k.1 * L + 1) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hbij := obs3_lifted_gaps_bijective_mod_p p L a hp hndvd
  rcases hbij.2 (-1 : ZMod p) with ⟨k, hk⟩
  dsimp only at hk
  refine ⟨k, ?_, ?_⟩
  · apply (ZMod.natCast_eq_zero_iff (a + k.1 * L + 1) p).mp
    rw [Nat.cast_add, Nat.cast_one, hk, neg_add_cancel]
  · intro k' hk'
    apply hbij.1
    dsimp only
    have h0 : ((a + k'.1 * L + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (a + k'.1 * L + 1) p).mpr hk'
    rw [Nat.cast_add, Nat.cast_one] at h0
    have heq : ((a + k'.1 * L : ℕ) : ZMod p) = -1 := eq_neg_of_add_eq_zero_left h0
    rw [hk, heq]

/-- For odd prime `p ≥ 3` (`p ∤ L`), the left and right closures are distinct, leaving
exactly `p - 2` surviving open lifted copies (`≥ 3` whenever `p ≥ 5`). -/
theorem obs3_surviving_copies_count (p L a : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hndvd : ¬ (p ∣ L)) (ha : 1 ≤ a) :
    (Finset.univ.filter (fun k : Fin p =>
      ¬ (p ∣ (a + k.1 * L - 1)) ∧ ¬ (p ∣ (a + k.1 * L + 1)))).card = p - 2 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rcases obs3_unique_left_closure p L a hp hndvd ha with ⟨kL, hkL_dvd, hkL_uniq⟩
  rcases obs3_unique_right_closure p L a hp hndvd with ⟨kR, hkR_dvd, hkR_uniq⟩
  have hne : kL ≠ kR := by
    intro heq
    subst heq
    have h1 : ((a + kL.1 * L : ℕ) : ZMod p) = 1 := by
      have h0 : ((a + kL.1 * L - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hkL_dvd
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have h2 : ((a + kL.1 * L : ℕ) : ZMod p) = -1 := by
      have h0 : ((a + kL.1 * L + 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hkR_dvd
      rw [Nat.cast_add, Nat.cast_one] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have h12 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) = -1 := h1.symm.trans h2
      calc (2 : ZMod p) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [← this]
        _ = 0 := add_neg_cancel 1
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h12
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have hset : Finset.univ.filter (fun k : Fin p =>
      ¬ (p ∣ (a + k.1 * L - 1)) ∧ ¬ (p ∣ (a + k.1 * L + 1))) =
      (Finset.univ.erase kL).erase kR := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hnl, hnr⟩
      refine ⟨?_, ?_, trivial⟩
      · intro h; subst h; exact hnr hkR_dvd
      · intro h; subst h; exact hnl hkL_dvd
    · rintro ⟨hkR, hkL, _⟩
      exact ⟨fun hd => hkL (hkL_uniq k hd), fun hd => hkR (hkR_uniq k hd)⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ kR⟩),
    Finset.card_erase_of_mem (Finset.mem_univ kL), Finset.card_univ, Fintype.card_fin]
  omega

theorem obs3_surviving_gaps_at_least_three (p L a : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hndvd : ¬ (p ∣ L)) (ha : 1 ≤ a) :
    3 ≤ (Finset.univ.filter (fun k : Fin p =>
      ¬ (p ∣ (a + k.1 * L - 1)) ∧ ¬ (p ∣ (a + k.1 * L + 1)))).card := by
  rw [obs3_surviving_copies_count p L a hp (by omega) hndvd ha]
  omega

/-- Observation 4 (concrete C-Dialytika verifications matching `p-dialytika-fold-counts-through-30.tsv`). -/
theorem obs4_fold_two_three :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    let res := foldLeft two three
    res.1.period = 6 ∧ res.2 = ⟨3, 2, 2, 0⟩ ∧ res.1.gapCount = 1 := by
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
    res.1.period = 30 ∧ res.2 = ⟨5, 4, 2, 2⟩ ∧ res.1.gapCount = 3 := by
  decide

theorem obs4_orchestrator_through_six :
    let st := runThrough 6
    st.accumulator.period = 30 ∧
    st.accumulator.gapCount = 3 ∧
    st.reports.map (fun r => (r.incomingRank, r.kind, r.periodAfter, r.openAfter, r.beatLOpen)) =
      [ (2, StepKind.seed, 2, 1, true),
        (3, StepKind.join, 6, 1, true),
        (4, StepKind.decompose, 6, 1, true),
        (5, StepKind.join, 30, 3, true),
        (6, StepKind.decompose, 30, 3, true) ] := by
  decide

/-- Observation 5 (surviving witnesses and twin-prime certificate inside effective range):
any centre `t ≥ 3` open under every `factor d` for `2 ≤ d ≤ ⌊√(t + 1)⌋` gives a
certified twin-prime pair `(t - 1, t + 1)`. -/
theorem obs5_two_three_beat6_open :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    (foldLeft two three).1.beatAt 6 = BeatDialytika.complexRest := by
  decide

theorem obs5_six_five_open_centres :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    let five := factor 5 (by decide)
    let thirty := (foldLeft (foldLeft two three).1 five).1
    thirty.beatAt 12 = BeatDialytika.complexRest ∧
      thirty.beatAt 18 = BeatDialytika.complexRest ∧
      thirty.beatAt 30 = BeatDialytika.complexRest := by
  decide

private theorem prime_of_no_small_divisor {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ d, 2 ≤ d → d ≤ Nat.sqrt m → ¬ (d ∣ m)) : Nat.Prime m := by
  rw [Nat.prime_def_lt]
  refine ⟨hm, fun d hdlt hdvd => ?_⟩
  by_contra hd1
  by_cases hd0 : d = 0
  · subst hd0; rw [zero_dvd_iff] at hdvd; omega
  · have hd2 : 2 ≤ d := by omega
    rcases hdvd with ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by rcases k with _ | _ | k <;> simp_all
    by_cases hle : d ≤ k
    · have hsqrt : d ≤ Nat.sqrt (d * k) := Nat.le_sqrt.mpr (Nat.mul_le_mul_left d hle)
      exact h d hd2 hsqrt ⟨k, rfl⟩
    · have hle' : k ≤ d := by omega
      have hsqrt : k ≤ Nat.sqrt (d * k) := Nat.le_sqrt.mpr (Nat.mul_le_mul_right k hle')
      exact h k hk2 hsqrt ⟨d, by ring⟩

theorem obs5_twin_prime_certificate (t : ℕ) (ht : 3 ≤ t)
    (hopen : ∀ d (hd : 1 < d), d ≤ Nat.sqrt (t + 1) →
      (factor d hd).beatAt t = BeatDialytika.complexRest) :
    Nat.Prime (t - 1) ∧ Nat.Prime (t + 1) := by
  have h1 : ∀ d, 2 ≤ d → d ≤ Nat.sqrt (t - 1) → ¬ (d ∣ (t - 1)) := by
    intro d hd2 hdsq
    have hsqrt : Nat.sqrt (t - 1) ≤ Nat.sqrt (t + 1) := Nat.sqrt_le_sqrt (by omega)
    have h := (factor_beatAt_eq_complexRest_iff d (by omega) (by omega)).mp
      (hopen d (by omega) (le_trans hdsq hsqrt))
    exact h.1
  have h2 : ∀ d, 2 ≤ d → d ≤ Nat.sqrt (t + 1) → ¬ (d ∣ (t + 1)) := by
    intro d hd2 hdsq
    have h := (factor_beatAt_eq_complexRest_iff d (by omega) (by omega)).mp
      (hopen d (by omega) hdsq)
    exact h.2
  exact ⟨prime_of_no_small_divisor (by omega) h1, prime_of_no_small_divisor (by omega) h2⟩

/-- Observation 6: no factor `d ≥ 2` dividing `L > 0` can divide `L - 1` or `L + 1`,
so beat `L` is always `complexRest` while beats `1` and `L - 1` are `hit`. -/
theorem obs6_not_dvd_pred_succ {d L : ℕ} (hd : 2 ≤ d) (hL : 0 < L) (hdL : d ∣ L) :
    ¬ (d ∣ L - 1) ∧ ¬ (d ∣ L + 1) := by
  have hL2 : 2 ≤ L := Nat.le_trans hd (Nat.le_of_dvd hL hdL)
  constructor
  · intro hdPred
    have h1 : d ∣ 1 := by
      have hsub : L - (L - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdL hdPred
    have := Nat.le_of_dvd Nat.one_pos h1
    omega
  · intro hdSucc
    have h1 : d ∣ 1 := by
      have hsub : (L + 1) - L = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdSucc hdL
    have := Nat.le_of_dvd Nat.one_pos h1
    omega

theorem obs6_factor_period_open {d L : ℕ} (hd : 2 ≤ d) (hL : 0 < L) (hdL : d ∣ L) :
    (factor d (by omega)).beatAt L = BeatDialytika.complexRest := by
  rw [factor_beatAt_eq_complexRest_iff d (by omega) hL]
  exact obs6_not_dvd_pred_succ hd hL hdL

theorem obs6_factor_one_hit {d : ℕ} (hd : 2 ≤ d) :
    (factor d (by omega)).beatAt 1 = BeatDialytika.hit := by
  rw [factor_beatAt_eq_hit_iff d (by omega) Nat.one_pos]
  left
  simp

theorem obs6_factor_pred_hit {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hdL : d ∣ L) :
    (factor d (by omega)).beatAt (L - 1) = BeatDialytika.hit := by
  rw [factor_beatAt_eq_hit_iff d (by omega) (by omega)]
  right
  have hsub : L - 1 + 1 = L := by omega
  rw [hsub]
  exact hdL

theorem obs6_two_three_boundaries :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    let six := (foldLeft two three).1
    six.beatAt 1 = BeatDialytika.hit ∧
      six.beatAt 5 = BeatDialytika.hit ∧
      six.beatAt 6 = BeatDialytika.complexRest := by
  decide

theorem obs6_six_five_boundaries :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    let five := factor 5 (by decide)
    let thirty := (foldLeft (foldLeft two three).1 five).1
    thirty.beatAt 1 = BeatDialytika.hit ∧
      thirty.beatAt 29 = BeatDialytika.hit ∧
      thirty.beatAt 30 = BeatDialytika.complexRest := by
  decide

/-! ## Observation 7: Rational C-Dialytika Transmittance, Survivor Growth, and Flank Chain -/

/-- C-Dialytika spectral shadow of factor `n`: `1/2` for `n = 2`, `2/n` for `n ≥ 3`. -/
def dialytikaShadow (n : ℕ) : ℚ :=
  if n = 0 then 0 else if n ≤ 2 then (1 : ℚ) / n else (2 : ℚ) / n

/-- C-Dialytika spectral transmittance `1 - shadow(n)`. -/
def dialytikaTransmittance (n : ℕ) : ℚ :=
  1 - dialytikaShadow n

/-- Even-carrier transmittance product $\prod_{q \in qs} (1 - 2/q)$ over odd primes `qs`. -/
def evenCarrierTransmittance (qs : List ℕ) : ℚ :=
  (qs.map dialytikaTransmittance).prod

/-- Full C-Dialytika transmittance $(1/2)\prod_{q \in qs} (1 - 2/q)$ including rank `2`. -/
def fullDialytikaTransmittance (qs : List ℕ) : ℚ :=
  dialytikaTransmittance 2 * evenCarrierTransmittance qs

/-- Number of surviving open centres $\prod_{q \in qs} (q - 2)$ per stage period. -/
def openCentreCount (qs : List ℕ) : ℕ :=
  (qs.map (fun q => q - 2)).prod

theorem obs7_stage_period_pos (qs : List ℕ) (hqs : ∀ q ∈ qs, 3 ≤ q) : 0 < qs.prod := by
  induction qs with
  | nil => simp
  | cons q rs ih =>
    simp only [List.prod_cons]
    have hq : 0 < q := by have := hqs q (by simp); omega
    have hr : 0 < rs.prod := ih (fun r hr => hqs r (by simp [hr]))
    exact Nat.mul_pos hq hr

theorem obs7_evenTransmittance_eq_ratio (qs : List ℕ) (hqs : ∀ q ∈ qs, 3 ≤ q) :
    evenCarrierTransmittance qs = (openCentreCount qs : ℚ) / (qs.prod : ℚ) := by
  induction qs with
  | nil => simp [evenCarrierTransmittance, openCentreCount]
  | cons q rs ih =>
    have hq3 : 3 ≤ q := hqs q (by simp)
    have hr3 : ∀ r ∈ rs, 3 ≤ r := fun r hr => hqs r (by simp [hr])
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hrQ : (rs.prod : ℚ) ≠ 0 := by
      exact_mod_cast (obs7_stage_period_pos rs hr3).ne'
    have hdt : dialytikaTransmittance q = ((q - 2 : ℕ) : ℚ) / (q : ℚ) := by
      unfold dialytikaTransmittance dialytikaShadow
      have hq0 : q ≠ 0 := by omega
      have hnotle : ¬ (q ≤ 2) := by omega
      simp only [hq0, hnotle, ↓reduceIte]
      rw [Nat.cast_sub (by omega : 2 ≤ q)]
      push_cast
      field_simp [hqQ]
    have ih' := ih hr3
    unfold evenCarrierTransmittance openCentreCount at ih' ⊢
    simp only [List.map_cons, List.prod_cons]
    rw [ih', hdt]
    push_cast
    ring

theorem obs7_fullTransmittance_eq_ratio (qs : List ℕ) (hqs : ∀ q ∈ qs, 3 ≤ q) :
    fullDialytikaTransmittance qs = (openCentreCount qs : ℚ) / ((2 * qs.prod : ℕ) : ℚ) := by
  unfold fullDialytikaTransmittance
  rw [obs7_evenTransmittance_eq_ratio qs hqs]
  have h2 : dialytikaTransmittance 2 = (1 : ℚ) / 2 := by
    unfold dialytikaTransmittance dialytikaShadow
    norm_num
  rw [h2]
  push_cast
  ring

theorem obs7_openCentreCount_pos (qs : List ℕ) (hqs : ∀ q ∈ qs, 3 ≤ q) :
    0 < openCentreCount qs := by
  induction qs with
  | nil => simp [openCentreCount]
  | cons q rs ih =>
    simp only [openCentreCount, List.map_cons, List.prod_cons]
    have hq : 0 < q - 2 := by have := hqs q (by simp); omega
    have hr : 0 < openCentreCount rs := ih (fun r hr => hqs r (by simp [hr]))
    exact Nat.mul_pos hq hr

theorem obs7_openCentreCount_grows (q : ℕ) (qs : List ℕ) (hq : 5 ≤ q)
    (hqs : ∀ r ∈ qs, 3 ≤ r) :
    openCentreCount (q :: qs) = (q - 2) * openCentreCount qs ∧
      openCentreCount qs < openCentreCount (q :: qs) := by
  have hrpos : 0 < openCentreCount qs := obs7_openCentreCount_pos qs hqs
  have heq : openCentreCount (q :: qs) = (q - 2) * openCentreCount qs := by
    simp [openCentreCount]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hq3 : 3 ≤ q - 2 := by omega
  nlinarith

theorem obs7_fullTransmittance_pos (qs : List ℕ) (hqs : ∀ q ∈ qs, 3 ≤ q) :
    0 < fullDialytikaTransmittance qs := by
  rw [obs7_fullTransmittance_eq_ratio qs hqs]
  have hnum : (0 : ℚ) < openCentreCount qs := Nat.cast_pos.mpr (obs7_openCentreCount_pos qs hqs)
  have hden : (0 : ℚ) < (2 * qs.prod : ℕ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (obs7_stage_period_pos qs hqs)
  exact div_pos hnum hden

theorem obs7_coverage_lt_one (qs : List ℕ) (hqs : ∀ q ∈ qs, 3 ≤ q) :
    1 - fullDialytikaTransmittance qs < 1 := by
  linarith [obs7_fullTransmittance_pos qs hqs]

theorem obs7_evenTransmittance_strict_anti (q : ℕ) (qs : List ℕ) (hq : 3 ≤ q)
    (hqs : ∀ r ∈ qs, 3 ≤ r) :
    evenCarrierTransmittance (q :: qs) < evenCarrierTransmittance qs := by
  have hpos : 0 < evenCarrierTransmittance qs := by
    rw [obs7_evenTransmittance_eq_ratio qs hqs]
    exact div_pos (Nat.cast_pos.mpr (obs7_openCentreCount_pos qs hqs))
      (Nat.cast_pos.mpr (obs7_stage_period_pos qs hqs))
  have hlt1 : dialytikaTransmittance q < 1 := by
    unfold dialytikaTransmittance dialytikaShadow
    have hq0 : q ≠ 0 := by omega
    have hnotle : ¬ (q ≤ 2) := by omega
    have hqQ : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
    simp only [hq0, hnotle, ↓reduceIte]
    have : (0 : ℚ) < 2 / (q : ℚ) := by positivity
    linarith
  have hprod : evenCarrierTransmittance (q :: qs) =
      dialytikaTransmittance q * evenCarrierTransmittance qs := by
    simp [evenCarrierTransmittance]
  rw [hprod]
  nlinarith

/-- Coprime flank prime chain at beat `L = ps.prod`: both `L - 1` (when `3 ≤ L`)
and `L + 1` yield primes outside `ps`. -/
theorem obs7_coprime_flanks (ps : List ℕ) (_ : ∀ p ∈ ps, Nat.Prime p) (hL3 : 3 ≤ ps.prod) :
    let L := ps.prod
    let qL := Nat.minFac (L - 1)
    let qR := Nat.minFac (L + 1)
    (Nat.Prime qL ∧ ¬ (qL ∣ L) ∧ qL ∉ ps) ∧
      (Nat.Prime qR ∧ ¬ (qR ∣ L) ∧ qR ∉ ps) := by
  intro L qL qR
  have hqL : Nat.Prime qL := Nat.minFac_prime (by omega)
  have hqR : Nat.Prime qR := Nat.minFac_prime (by omega)
  have hndL : ¬ (qL ∣ L) := by
    intro hdL
    have hd1 : qL ∣ 1 := by
      have : L - (L - 1) = 1 := by omega
      rw [← this]
      exact Nat.dvd_sub hdL (Nat.minFac_dvd (L - 1))
    exact hqL.not_dvd_one hd1
  have hndR : ¬ (qR ∣ L) := by
    intro hdL
    have hd1 : qR ∣ 1 := by
      have : (L + 1) - L = 1 := by omega
      rw [← this]
      exact Nat.dvd_sub (Nat.minFac_dvd (L + 1)) hdL
    exact hqR.not_dvd_one hd1
  exact ⟨⟨hqL, hndL, fun hmem => hndL (List.dvd_prod hmem)⟩,
    ⟨hqR, hndR, fun hmem => hndR (List.dvd_prod hmem)⟩⟩

/-! ## Twin Effective Range, Model Primes, Permanence, and Declarative `twinPrimeNode` -/

/-- Model primality extending Definition 2 of `pseudocode.md` (`1` is prime; extending
to integers also accepts `0`, so `1` is both model-prime and a twin centre `(0, 2)`). -/
def IsModelPrime (x : ℕ) : Prop :=
  x = 0 ∨ x = 1 ∨ Nat.Prime x

instance (x : ℕ) : Decidable (IsModelPrime x) :=
  inferInstanceAs (Decidable (x = 0 ∨ x = 1 ∨ Nat.Prime x))

/-- Computable boolean version of `IsModelPrime`. -/
def isModelPrime (x : ℕ) : Bool :=
  x == 0 || x == 1 || decide (Nat.Prime x)

theorem isModelPrime_zero : IsModelPrime 0 := Or.inl rfl
theorem isModelPrime_one : IsModelPrime 1 := Or.inr (Or.inl rfl)

theorem isModelPrime_iff (x : ℕ) : isModelPrime x = true ↔ IsModelPrime x := by
  simp [isModelPrime, IsModelPrime, or_assoc]

theorem isModelPrime_eq_natPrime {x : ℕ} (hx : 2 ≤ x) :
    IsModelPrime x ↔ Nat.Prime x := by
  unfold IsModelPrime
  constructor
  · rintro (rfl | rfl | hp)
    · omega
    · omega
    · exact hp
  · intro hp
    exact Or.inr (Or.inr hp)

/-- Declarative model twin-prime centre: `1 ≤ t` with both flanks `(t - 1, t + 1)`
satisfying `IsModelPrime`. Thus `t = 1` (`(0, 2)`), `t = 2` (`(1, 3)`), and all twin-prime
centres `t ≥ 3` satisfy `IsModelTwinCentre t`. -/
def IsModelTwinCentre (t : ℕ) : Prop :=
  1 ≤ t ∧ IsModelPrime (t - 1) ∧ IsModelPrime (t + 1)

instance (t : ℕ) : Decidable (IsModelTwinCentre t) :=
  inferInstanceAs (Decidable (1 ≤ t ∧ IsModelPrime (t - 1) ∧ IsModelPrime (t + 1)))

/-- Computable boolean version of `IsModelTwinCentre`. -/
def isModelTwinCentre (t : ℕ) : Bool :=
  decide (1 ≤ t) && isModelPrime (t - 1) && isModelPrime (t + 1)

theorem isModelTwinCentre_iff (t : ℕ) :
    isModelTwinCentre t = true ↔ IsModelTwinCentre t := by
  simp [isModelTwinCentre, IsModelTwinCentre, isModelPrime_iff, and_assoc]

theorem isModelTwinCentre_one : IsModelPrime 1 ∧ IsModelTwinCentre 1 := by
  exact ⟨isModelPrime_one, ⟨by decide, isModelPrime_zero, Or.inr (Or.inr Nat.prime_two)⟩⟩

theorem isModelTwinCentre_two : IsModelTwinCentre 2 := by
  exact ⟨by decide, isModelPrime_one, Or.inr (Or.inr Nat.prime_three)⟩

theorem isModelTwinCentre_ge_three {t : ℕ} (ht : 3 ≤ t) :
    IsModelTwinCentre t ↔ Nat.Prime (t - 1) ∧ Nat.Prime (t + 1) := by
  unfold IsModelTwinCentre
  rw [isModelPrime_eq_natPrime (by omega), isModelPrime_eq_natPrime (by omega)]
  constructor
  · exact fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩
  · exact fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩

/-- Exact C-Dialytika twin effective range: `1 ≤ t` and `t + 1 < (r + 1)^2`
(`Nat.sqrt (t + 1) ≤ r`, equivalently `1 ≤ t ≤ (r + 1)^2 - 2`). -/
def inTwinEffectiveRange (r t : ℕ) : Prop :=
  1 ≤ t ∧ t + 1 < (r + 1) ^ 2

instance (r t : ℕ) : Decidable (inTwinEffectiveRange r t) :=
  inferInstanceAs (Decidable (1 ≤ t ∧ t + 1 < (r + 1) ^ 2))

theorem inTwinEffectiveRange_iff_sqrt_le {r t : ℕ} :
    inTwinEffectiveRange r t ↔ 1 ≤ t ∧ Nat.sqrt (t + 1) ≤ r := by
  unfold inTwinEffectiveRange
  have hsq : t + 1 < (r + 1) ^ 2 ↔ Nat.sqrt (t + 1) ≤ r := by
    have hlt : Nat.sqrt (t + 1) < r + 1 ↔ t + 1 < (r + 1) ^ 2 := Nat.sqrt_lt'
    rw [← hlt]
    omega
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsq.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsq.mpr h2⟩⟩

theorem inTwinEffectiveRange_mono {r₁ r₂ t : ℕ} (h : r₁ ≤ r₂)
    (hrange : inTwinEffectiveRange r₁ t) : inTwinEffectiveRange r₂ t := by
  refine ⟨hrange.1, lt_of_lt_of_le hrange.2 ?_⟩
  exact Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2

theorem le_sq_add_one_inTwinEffectiveRange {r t : ℕ} (hr : 2 ≤ r) (ht1 : 1 ≤ t)
    (ht : t ≤ r ^ 2 + 1) : inTwinEffectiveRange r t := by
  refine ⟨ht1, ?_⟩
  nlinarith

/-- Contiguous prime coverage invariant for C-Dialytika: every prime `p ≤ r` closes
every centre `t` where `p ∣ (t - 1)` or `p ∣ (t + 1)`. -/
def CoversTwinPrimesThrough (o : OstinatoDialytika) (r : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≤ r →
    ∀ {t : ℕ}, 0 < t → o.beatAt t ≠ BeatDialytika.hit →
      ¬ (p ∣ (t - 1)) ∧ ¬ (p ∣ (t + 1))

theorem decomposeRight_prime_eq (object : OstinatoDialytika) (p : ℕ) (hp : Nat.Prime p) :
    decomposeRight object (factor p hp.one_lt) = factor p hp.one_lt := by
  unfold decomposeRight decomposeRightPair
  simp only [factor_period]
  set candidates := (List.range p).drop 2
  have hnone : candidates.find? (fun d => object.period % d == 0 && p % d == 0) = none := by
    rw [List.find?_eq_none]
    intro d hd hpred
    rcases List.mem_iff_getElem.mp hd with ⟨i, hi, rfl⟩
    simp only [candidates, List.getElem_drop, List.getElem_range] at hpred hi
    have hlt : 2 + i < p := by simp at hi; omega
    have hge2 : 2 ≤ 2 + i := by omega
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hdvd : 2 + i ∣ p := Nat.dvd_of_mod_eq_zero hpred.2
    rcases hp.eq_one_or_self_of_dvd (2 + i) hdvd with h1 | hp' <;> omega
  simp [hnone]

theorem foldLeft_preserves_not_hit (object incoming : OstinatoDialytika) {t : ℕ}
    (h : (foldLeft object incoming).1.beatAt t ≠ BeatDialytika.hit) :
    object.beatAt t ≠ BeatDialytika.hit ∧ (decomposeRight object incoming).beatAt t ≠ BeatDialytika.hit := by
  rw [foldLeft_beatAt] at h
  cases ho : object.beatAt t <;> cases hi : (decomposeRight object incoming).beatAt t <;>
    simp_all [BeatDialytika.fold_twin]

theorem coversTwinPrimesThrough_init :
    CoversTwinPrimesThrough init.accumulator 2 := by
  intro p hp hple t ht hne
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2
  have hnot : ¬ (2 ∣ (t - 1) ∨ 2 ∣ (t + 1)) := by
    intro hd
    exact hne ((factor_beatAt_eq_hit_iff 2 (by decide) ht).mpr hd)
  exact not_or.mp hnot

theorem coversTwinPrimesThrough_step (st : OrchestratorState) (r : ℕ)
    (hcov : CoversTwinPrimesThrough st.accumulator r)
    (hr : 1 < r + 1) :
    CoversTwinPrimesThrough (step st (r + 1) hr).accumulator (r + 1) := by
  unfold step
  dsimp only
  intro q hq hqle t ht hne
  have hsplit := foldLeft_preserves_not_hit st.accumulator (factor (r + 1) hr) hne
  by_cases hqr : q ≤ r
  · exact hcov q hq hqr ht hsplit.1
  · have hqeq : q = r + 1 := by omega
    subst hqeq
    have hdec := decomposeRight_prime_eq st.accumulator (r + 1) hq
    have hnot : ¬ ((r + 1) ∣ (t - 1) ∨ (r + 1) ∣ (t + 1)) := by
      intro hd
      apply hsplit.2
      rw [hdec]
      exact (factor_beatAt_eq_hit_iff (r + 1) hq.one_lt ht).mpr hd
    exact not_or.mp hnot

theorem contiguousThrough_le_step (st : OrchestratorState) (m : ℕ) (hm : 1 < m) :
    st.contiguousThrough ≤ (step st m hm).contiguousThrough := by
  unfold step
  dsimp only
  by_cases h : m = st.contiguousThrough + 1 <;> simp [h]

theorem coversTwinPrimesThrough_step_any (st : OrchestratorState) (m : ℕ) (hm : 1 < m)
    (hcov : CoversTwinPrimesThrough st.accumulator st.contiguousThrough) :
    CoversTwinPrimesThrough (step st m hm).accumulator (step st m hm).contiguousThrough := by
  by_cases hseq : m = st.contiguousThrough + 1
  · subst hseq
    have hstep := coversTwinPrimesThrough_step st st.contiguousThrough hcov hm
    simpa [step] using hstep
  · unfold step
    dsimp only
    have hne : (m == st.contiguousThrough + 1) = false := beq_false_of_ne hseq
    rw [if_neg (by simp [hne])]
    intro p hp hple t ht hopen
    have hsplit := foldLeft_preserves_not_hit st.accumulator (factor m hm) hopen
    exact hcov p hp hple ht hsplit.1

theorem runThrough_zero : runThrough 0 = init := by decide
theorem runThrough_one : runThrough 1 = init := by decide
theorem runThrough_two : runThrough 2 = init := by decide

theorem runThrough_succ (n : ℕ) (hn : 2 ≤ n) :
    runThrough (n + 1) = step (runThrough n) (n + 1) (by omega) := by
  unfold runThrough runFactors
  have hdrop : (List.range (n + 1 + 1)).drop 3 =
      (List.range (n + 1)).drop 3 ++ [n + 1] := by
    rw [List.range_succ, List.drop_append_of_le_length (by simp; omega)]
  rw [hdrop, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hr : 1 < n + 1 := by omega
  simp [hr]

theorem two_le_contiguousThrough_step (st : OrchestratorState) (m : ℕ) (hm : 1 < m)
    (h2 : 2 ≤ st.contiguousThrough) :
    2 ≤ (step st m hm).contiguousThrough :=
  le_trans h2 (contiguousThrough_le_step st m hm)

theorem two_le_contiguousThrough_runFactors (ranks : List ℕ) (st : OrchestratorState)
    (hst : 2 ≤ st.contiguousThrough) :
    2 ≤ (ranks.foldl (fun s r => if hr : 1 < r then step s r hr else s) st).contiguousThrough := by
  induction ranks generalizing st with
  | nil => exact hst
  | cons r rs ih =>
    dsimp only [List.foldl_cons]
    by_cases hr : 1 < r
    · simp only [hr, ↓reduceDIte]
      exact ih (step st r hr) (two_le_contiguousThrough_step st r hr hst)
    · simp only [hr, ↓reduceDIte]
      exact ih st hst

theorem two_le_contiguousThrough_runThrough (r : ℕ) :
    2 ≤ (runThrough r).contiguousThrough :=
  two_le_contiguousThrough_runFactors ((List.range (r + 1)).drop 3) init (by decide)

theorem coversTwinPrimesThrough_runThrough (r : ℕ) (hr : 2 ≤ r) :
    CoversTwinPrimesThrough (runThrough r).accumulator r := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k + 1 = 2 := by omega
      rw [hk1, runThrough_two]
      exact coversTwinPrimesThrough_init
    · have hk2 : 2 ≤ k := by omega
      rw [runThrough_succ k hk2]
      exact coversTwinPrimesThrough_step (runThrough k) k (ih hk2) (by omega)

/-- **Twin-Prime Pair Certificate (`3 ≤ t`):** under `CoversTwinPrimesThrough o r`, any
non-hit centre `3 ≤ t` inside `inTwinEffectiveRange r t` certifies `Nat.Prime (t - 1) ∧ Nat.Prime (t + 1)`. -/
theorem twin_certifies_prime_pair (o : OstinatoDialytika) (r t : ℕ)
    (hcov : CoversTwinPrimesThrough o r)
    (hrange : inTwinEffectiveRange r t)
    (ht3 : 3 ≤ t)
    (hopen : o.beatAt t ≠ BeatDialytika.hit) :
    Nat.Prime (t - 1) ∧ Nat.Prime (t + 1) := by
  rcases (inTwinEffectiveRange_iff_sqrt_le).mp hrange with ⟨_, hsqrtR⟩
  have hsqrtL : Nat.sqrt (t - 1) ≤ r := le_trans (Nat.sqrt_le_sqrt (by omega)) hsqrtR
  constructor
  · by_contra hcomp
    have hsq : (Nat.minFac (t - 1)) ^ 2 ≤ t - 1 := Nat.minFac_sq_le_self (by omega) hcomp
    have hple : Nat.minFac (t - 1) ≤ Nat.sqrt (t - 1) := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
    exact (hcov (Nat.minFac (t - 1)) (Nat.minFac_prime (by omega)) (le_trans hple hsqrtL)
      (by omega) hopen).1 (Nat.minFac_dvd (t - 1))
  · by_contra hcomp
    have hsq : (Nat.minFac (t + 1)) ^ 2 ≤ t + 1 := Nat.minFac_sq_le_self (by omega) hcomp
    have hple : Nat.minFac (t + 1) ≤ Nat.sqrt (t + 1) := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
    exact (hcov (Nat.minFac (t + 1)) (Nat.minFac_prime (by omega)) (le_trans hple hsqrtR)
      (by omega) hopen).2 (Nat.minFac_dvd (t + 1))

/-- **Model Twin-Centre Certificate (all `1 ≤ t`):** under `CoversTwinPrimesThrough o r`,
any non-hit centre inside `inTwinEffectiveRange r t` satisfies `IsModelTwinCentre t`. -/
theorem twin_certifies_model_pair (o : OstinatoDialytika) (r t : ℕ)
    (hcov : CoversTwinPrimesThrough o r)
    (hrange : inTwinEffectiveRange r t)
    (hopen : o.beatAt t ≠ BeatDialytika.hit) :
    IsModelTwinCentre t := by
  have ht1 : 1 ≤ t := hrange.1
  rcases Nat.lt_trichotomy t 2 with ht_lt | rfl | ht_gt
  · have ht_eq : t = 1 := by omega
    subst ht_eq
    exact isModelTwinCentre_one.2
  · exact isModelTwinCentre_two
  · exact (isModelTwinCentre_ge_three (by omega)).mpr
      (twin_certifies_prime_pair o r t hcov hrange (by omega) hopen)

/-- **Twin Permanence (Never Invalidated):** once an open centre `t` is certified inside
`inTwinEffectiveRange r t` at stage `r ≥ 2`, NO factor `m > 1` with `m ≠ t - 1 ∧ m ≠ t + 1`
can divide either flank or close `t` under `BeatDialytika.fold_twin`. Only the twin flanks
`t - 1` and `t + 1` themselves close `t` (turning it into `twinPrimeNode`). -/
theorem twin_certified_never_invalidated {o : OstinatoDialytika} {r t m : ℕ}
    (hr : 2 ≤ r)
    (hcov : CoversTwinPrimesThrough o r)
    (hrange : inTwinEffectiveRange r t)
    (hopen : o.beatAt t = BeatDialytika.complexRest)
    (hm : 1 < m) (hne1 : m ≠ t - 1) (hne2 : m ≠ t + 1) :
    (factor m hm).beatAt t = BeatDialytika.complexRest ∧
      BeatDialytika.fold_twin (o.beatAt t) ((factor m hm).beatAt t) = BeatDialytika.complexRest := by
  have hne_hit : o.beatAt t ≠ BeatDialytika.hit := by rw [hopen]; decide
  have ht1 : 1 ≤ t := hrange.1
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht_eq : t = 1 := by omega
    subst ht_eq
    exact (hcov 2 Nat.prime_two hr Nat.one_pos hne_hit).1 (by simp)
  have hfac : (factor m hm).beatAt t = BeatDialytika.complexRest := by
    rw [factor_beatAt_eq_complexRest_iff m hm (by omega)]
    by_cases ht3 : 3 ≤ t
    · have hp := twin_certifies_prime_pair o r t hcov hrange ht3 hne_hit
      constructor
      · intro hd
        rcases hp.1.eq_one_or_self_of_dvd m hd with rfl | rfl <;> omega
      · intro hd
        rcases hp.2.eq_one_or_self_of_dvd m hd with rfl | rfl <;> omega
    · have ht_eq : t = 2 := by omega
      subst ht_eq
      constructor
      · intro hd
        have hle := Nat.le_of_dvd Nat.one_pos hd
        omega
      · intro hd
        rcases Nat.prime_three.eq_one_or_self_of_dvd m hd with rfl | rfl <;> omega
  exact ⟨hfac, by rw [hopen, hfac]; rfl⟩

/-- Declarative centre classifier using the 2D dipole `(twinBit, restBit)`:
- `rest` tracks whether `o.beatAt t` remains open (`complexRest`/`twinPrimeRest`).
- `prime` holds inside `inTwinEffectiveRange r t` iff either `rest` stays open
  (forecast `twinPrimeRest`, `0b11`) or the centre is an observed model twin centre
  closed solely by its own flanks (`twinPrimeNode`, `0b10`).
- Composite hits remain `hit` (`0b00`), and open centres outside the effective
  range remain `complexRest` (`0b01`). -/
def classifyTwinAt (o : OstinatoDialytika) (r t : ℕ) : BeatDialytika :=
  let effective := decide (inTwinEffectiveRange r t)
  let rest := (o.beatAt t).restBit
  let prime := effective && (rest || isModelTwinCentre t)
  BeatDialytika.ofDipole prime rest

/-- Decidable audit on an `OstinatoDialytika` `o` at watermark `r`: returns `true` iff NO
certified centre `t` (`twinBit = true` in `1 ≤ t < (r + 1)^2 - 1`) fails `isModelTwinCentre t`. -/
def noFutureCompositeTwinCertified (o : OstinatoDialytika) (r : ℕ) : Bool :=
  ((List.range ((r + 1) ^ 2 - 1)).drop 1).all (fun t =>
    !((classifyTwinAt o r t).twinBit && !isModelTwinCentre t))

theorem classifyTwinAt_eq_twinPrimeRest_iff (o : OstinatoDialytika) (r t : ℕ) :
    classifyTwinAt o r t = BeatDialytika.twinPrimeRest ↔
      inTwinEffectiveRange r t ∧
        (o.beatAt t = BeatDialytika.complexRest ∨ o.beatAt t = BeatDialytika.twinPrimeRest) := by
  unfold classifyTwinAt
  by_cases hrange : inTwinEffectiveRange r t <;>
    cases o.beatAt t <;>
    cases isModelTwinCentre t <;>
    simp [hrange]

theorem classifyTwinAt_eq_twinPrimeNode_iff (o : OstinatoDialytika) (r t : ℕ) :
    classifyTwinAt o r t = BeatDialytika.twinPrimeNode ↔
      inTwinEffectiveRange r t ∧
        IsModelTwinCentre t ∧
        (o.beatAt t = BeatDialytika.hit ∨ o.beatAt t = BeatDialytika.twinPrimeNode) := by
  unfold classifyTwinAt
  rw [← isModelTwinCentre_iff]
  by_cases hrange : inTwinEffectiveRange r t <;>
    cases o.beatAt t <;>
    cases isModelTwinCentre t <;>
    simp [hrange]

theorem classifyTwinAt_twinBit_iff (o : OstinatoDialytika) (r t : ℕ) :
    (classifyTwinAt o r t).twinBit = true ↔
      classifyTwinAt o r t = BeatDialytika.twinPrimeRest ∨
        classifyTwinAt o r t = BeatDialytika.twinPrimeNode := by
  cases classifyTwinAt o r t <;> simp

theorem twin_step_preserves_certified
    (st : OrchestratorState) (hr2 : 2 ≤ st.contiguousThrough)
    (hcov : CoversTwinPrimesThrough st.accumulator st.contiguousThrough)
    {t m : ℕ} (hrange : inTwinEffectiveRange st.contiguousThrough t)
    (hopen : st.accumulator.beatAt t = BeatDialytika.complexRest)
    (hm : 1 < m) (hne1 : m ≠ t - 1) (hne2 : m ≠ t + 1) :
    (step st m hm).accumulator.beatAt t = BeatDialytika.complexRest ∧
      classifyTwinAt (step st m hm).accumulator (step st m hm).contiguousThrough t =
        BeatDialytika.twinPrimeRest := by
  have hperm := twin_certified_never_invalidated hr2 hcov hrange hopen hm hne1 hne2
  have hbeat : (step st m hm).accumulator.beatAt t = BeatDialytika.complexRest := by
    unfold step
    dsimp only
    by_cases hdec : ∃ unit q, decomposeRightPair st.accumulator (factor m hm) = some (unit, q)
    · rcases hdec with ⟨unit, q, hsome⟩
      have hfold : (foldLeft st.accumulator (factor m hm)).1.beatAt t = st.accumulator.beatAt t :=
        obs7_decomposeRight_preserves_object_beats st.accumulator (factor m hm) unit q hsome t
      rw [hfold, hopen]
    · have hnone : decomposeRightPair st.accumulator (factor m hm) = none := by
        cases hres : decomposeRightPair st.accumulator (factor m hm) with
        | none => rfl
        | some p => exact False.elim (hdec ⟨p.1, p.2, hres⟩)
      rw [foldLeft_beatAt, hopen]
      unfold decomposeRight
      rw [hnone]
      dsimp only
      rw [hperm.1]
      rfl
  refine ⟨hbeat, ?_⟩
  rw [classifyTwinAt_eq_twinPrimeRest_iff]
  exact ⟨inTwinEffectiveRange_mono (contiguousThrough_le_step st m hm) hrange, Or.inl hbeat⟩

theorem twin_step_transitions_to_node
    (st : OrchestratorState) (hr2 : 2 ≤ st.contiguousThrough)
    (hcov : CoversTwinPrimesThrough st.accumulator st.contiguousThrough)
    {t m : ℕ} (hrange : inTwinEffectiveRange st.contiguousThrough t)
    (hopen : st.accumulator.beatAt t = BeatDialytika.complexRest)
    (hm : 1 < m) (hflank : m = t - 1 ∨ m = t + 1) :
    (step st m hm).accumulator.beatAt t = BeatDialytika.hit ∧
      classifyTwinAt (step st m hm).accumulator (step st m hm).contiguousThrough t =
        BeatDialytika.twinPrimeNode := by
  have hne_hit : st.accumulator.beatAt t ≠ BeatDialytika.hit := by rw [hopen]; decide
  have ht1 : 1 ≤ t := hrange.1
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht_eq : t = 1 := by omega
    subst ht_eq
    exact (hcov 2 Nat.prime_two hr2 Nat.one_pos hne_hit).1 (by simp)
  have hmPrime : Nat.Prime m := by
    by_cases ht3 : 3 ≤ t
    · have hp := twin_certifies_prime_pair st.accumulator st.contiguousThrough t hcov hrange ht3 hne_hit
      rcases hflank with rfl | rfl
      · exact hp.1
      · exact hp.2
    · have ht_eq : t = 2 := by omega
      subst ht_eq
      rcases hflank with h1 | rfl
      · omega
      · exact Nat.prime_three
  have hdec : decomposeRight st.accumulator (factor m hm) = factor m hm := by
    simpa using decomposeRight_prime_eq st.accumulator m hmPrime
  have hhit_fac : (factor m hm).beatAt t = BeatDialytika.hit := by
    rw [factor_beatAt_eq_hit_iff m hm (by omega)]
    rcases hflank with rfl | rfl
    · left; exact dvd_refl _
    · right; exact dvd_refl _
  have hbeat : (step st m hm).accumulator.beatAt t = BeatDialytika.hit := by
    unfold step
    dsimp only
    rw [foldLeft_beatAt, hdec, hopen, hhit_fac]
    rfl
  refine ⟨hbeat, ?_⟩
  rw [classifyTwinAt_eq_twinPrimeNode_iff]
  have hmodel := twin_certifies_model_pair st.accumulator st.contiguousThrough t hcov hrange hne_hit
  exact ⟨inTwinEffectiveRange_mono (contiguousThrough_le_step st m hm) hrange, hmodel, Or.inl hbeat⟩

/-- Universal twin test theorem: for ANY covered state `st` and ANY fold `step st m hm`,
no centre with a composite flank is ever classified as `twinPrimeRest` or `twinPrimeNode`. -/
theorem any_fold_never_certifies_future_composite_twin
    (st : OrchestratorState) (m : ℕ) (hm : 1 < m)
    (hcov : CoversTwinPrimesThrough st.accumulator st.contiguousThrough) (t : ℕ)
    (hcert : (classifyTwinAt (step st m hm).accumulator
      (step st m hm).contiguousThrough t).twinBit = true) :
    IsModelTwinCentre t := by
  rcases (classifyTwinAt_twinBit_iff _ _ _).mp hcert with hrest | hnode
  · rcases (classifyTwinAt_eq_twinPrimeRest_iff _ _ _).mp hrest with ⟨hrange, ho⟩
    have hne : (step st m hm).accumulator.beatAt t ≠ BeatDialytika.hit := by
      rcases ho with h | h <;> rw [h] <;> decide
    exact twin_certifies_model_pair _ _ t (coversTwinPrimesThrough_step_any st m hm hcov) hrange hne
  · rcases (classifyTwinAt_eq_twinPrimeNode_iff _ _ _).mp hnode with ⟨_, hmodel, _⟩
    exact hmodel

theorem any_fold_never_certifies_future_composite_twin_prime
    (st : OrchestratorState) (m : ℕ) (hm : 1 < m)
    (hcov : CoversTwinPrimesThrough st.accumulator st.contiguousThrough) {t : ℕ} (ht3 : 3 ≤ t)
    (hcert : (classifyTwinAt (step st m hm).accumulator
      (step st m hm).contiguousThrough t).twinBit = true) :
    Nat.Prime (t - 1) ∧ Nat.Prime (t + 1) :=
  (isModelTwinCentre_ge_three ht3).mp
    (any_fold_never_certifies_future_composite_twin st m hm hcov t hcert)

theorem any_fold_noFutureCompositeTwinCertified
    (st : OrchestratorState) (m : ℕ) (hm : 1 < m)
    (hcov : CoversTwinPrimesThrough st.accumulator st.contiguousThrough) :
    noFutureCompositeTwinCertified (step st m hm).accumulator
      (step st m hm).contiguousThrough = true := by
  unfold noFutureCompositeTwinCertified
  rw [List.all_eq_true]
  intro t _
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    isModelTwinCentre_iff]
  by_cases hcert :
      (classifyTwinAt (step st m hm).accumulator
        (step st m hm).contiguousThrough t).twinBit = true
  · right
    exact any_fold_never_certifies_future_composite_twin st m hm hcov t hcert
  · left
    exact Bool.eq_false_iff.mpr hcert

theorem runThrough_noFutureCompositeTwinCertified (r : ℕ) (hr : 2 ≤ r) :
    noFutureCompositeTwinCertified (runThrough r).accumulator r = true := by
  unfold noFutureCompositeTwinCertified
  rw [List.all_eq_true]
  intro t _
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    isModelTwinCentre_iff]
  by_cases hcert : (classifyTwinAt (runThrough r).accumulator r t).twinBit = true
  · right
    rcases (classifyTwinAt_twinBit_iff _ _ _).mp hcert with hrest | hnode
    · rcases (classifyTwinAt_eq_twinPrimeRest_iff _ _ _).mp hrest with ⟨hrange, ho⟩
      have hne : (runThrough r).accumulator.beatAt t ≠ BeatDialytika.hit := by
        rcases ho with h | h <;> rw [h] <;> decide
      exact twin_certifies_model_pair _ r t (coversTwinPrimesThrough_runThrough r hr) hrange hne
    · rcases (classifyTwinAt_eq_twinPrimeNode_iff _ _ _).mp hnode with ⟨_, hmodel, _⟩
      exact hmodel
  · left
    exact Bool.eq_false_iff.mpr hcert

theorem obs4_twin_decompose_requires_both_factors :
    let two := factor 2 (by decide)
    let three := factor 3 (by decide)
    let four := factor 4 (by decide)
    let five := factor 5 (by decide)
    let six_fac := factor 6 (by decide)
    let ten := factor 10 (by decide)
    let fourteen := factor 14 (by decide)
    let fifteen := factor 15 (by decide)
    let six := (foldLeft two three).1
    let thirty := (foldLeft six five).1
    decomposeRightPair six four = some (two, 2) ∧
      decomposeRightPair thirty six_fac = some (two, 3) ∧
      decomposeRightPair thirty ten = some (two, 5) ∧
      decomposeRightPair thirty fourteen = none ∧
      decomposeRightPair five fifteen = none := by
  decide

/-- When `210` has NOT covered `11`, `22 = 2 × 11` cannot decompose to `2` in `OstinatoDialytika`. -/
theorem twin_decomposeRightPair_not_covered_cofactor
    (twoTen : OstinatoDialytika) (hopen12 : twoTen.beatAt 12 = BeatDialytika.complexRest) :
    decomposeRightPair twoTen (factor 22 (by decide)) = none := by
  have hcov11 : twoTen.covers (factor 11 (by decide)) = false := by
    let L := Nat.lcm twoTen.period (factor 11 (by decide)).period
    have hLpos : 0 < L := Nat.lcm_pos twoTen.nonempty (factor 11 (by decide)).nonempty
    unfold covers
    simp only [List.all_eq_false, List.mem_range]
    refine ⟨11 % L, Nat.mod_lt 11 hLpos, ?_⟩
    have h12_open : twoTen.beatAt0 (11 % L) = BeatDialytika.complexRest := by
      rw [beatAt0_mod_dvd twoTen (Nat.dvd_lcm_left _ _) 11]
      exact hopen12
    have h11_hit : (factor 11 (by decide)).beatAt0 (11 % L) = BeatDialytika.hit := by
      rw [beatAt0_mod_dvd (factor 11 (by decide)) (Nat.dvd_lcm_right _ _) 11]
      change (factor 11 (by decide)).beatAt 12 = BeatDialytika.hit
      exact (factor_beatAt_eq_hit_iff 11 (by decide) (by decide)).mpr (Or.inl (dvd_refl 11))
    rw [h12_open, h11_hit]
    decide
  unfold decomposeRightPair
  simp only [factor_period]
  by_cases hdiv2 : twoTen.period % 2 == 0
  · have hfind : ((List.range 22).drop 2).find? (fun d => twoTen.period % d == 0 && 22 % d == 0) =
        some 2 := by
      have hhead : ((List.range 22).drop 2) = 2 :: ((List.range 22).drop 3) := by decide
      rw [hhead, List.find?_cons]
      simp [hdiv2]
    rw [hfind]
    simp [hcov11]
  · cases hfind : ((List.range 22).drop 2).find? (fun d => twoTen.period % d == 0 && 22 % d == 0) with
    | none => simp
    | some d =>
      have hm := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      have hmem : d ∈ ([2, 11] : List ℕ) := by
        have h22 : ∀ x ∈ (List.range 22).drop 2, 22 % x = 0 → x = 2 ∨ x = 11 := by decide
        have := h22 d hm hpred.2
        simpa using this
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact absurd (beq_iff_eq.mpr hpred.1) hdiv2
      · have : d = 11 := by simpa using hmem'
        subst this
        simp [hcov11]

/-- Declarative `twinPrimeNode`, `(0, 2)` at `t = 1`, `(1, 3)` at `t = 2`,
sequential / non-sequential fold audits, and effective-range boundaries. -/
theorem test_twin_orchestrator_folds_no_future_composite :
    let st2 := runThrough 2
    let st3 := runThrough 3
    let st4 := step init 4 (by decide)
    let st5 := runThrough 5
    let st10 := step (runThrough 5) 10 (by decide)
    (classifyTwinAt st2.accumulator st2.contiguousThrough 1 = BeatDialytika.twinPrimeNode ∧
      classifyTwinAt st2.accumulator st2.contiguousThrough 2 = BeatDialytika.twinPrimeRest ∧
      classifyTwinAt st3.accumulator st3.contiguousThrough 2 = BeatDialytika.twinPrimeNode ∧
      classifyTwinAt st2.accumulator st2.contiguousThrough 4 = BeatDialytika.twinPrimeRest ∧
      classifyTwinAt st3.accumulator st3.contiguousThrough 4 = BeatDialytika.twinPrimeNode ∧
      classifyTwinAt st3.accumulator st3.contiguousThrough 6 = BeatDialytika.twinPrimeRest ∧
      classifyTwinAt st5.accumulator st5.contiguousThrough 6 = BeatDialytika.twinPrimeNode ∧
      classifyTwinAt st3.accumulator st3.contiguousThrough 8 = BeatDialytika.hit) ∧
      noFutureCompositeTwinCertified st2.accumulator 2 = true ∧
      noFutureCompositeTwinCertified st3.accumulator 3 = true ∧
      noFutureCompositeTwinCertified (runThrough 4).accumulator 4 = true ∧
      noFutureCompositeTwinCertified st5.accumulator 5 = true ∧
      noFutureCompositeTwinCertified (runThrough 7).accumulator 7 = true ∧
      noFutureCompositeTwinCertified st4.accumulator st4.contiguousThrough = true ∧
      noFutureCompositeTwinCertified st4.accumulator st4.accumulator.largestFoldedRank = false ∧
      noFutureCompositeTwinCertified st10.accumulator st10.contiguousThrough = true ∧
      (classifyTwinAt st10.accumulator st10.accumulator.largestFoldedRank 48 =
          BeatDialytika.twinPrimeRest ∧
        ¬ IsModelTwinCentre 48) ∧
      (¬ inTwinEffectiveRange 2 8 ∧ ¬ inTwinEffectiveRange 4 24) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide,
    runThrough_noFutureCompositeTwinCertified 7 (by decide),
    by decide, by decide,
    any_fold_noFutureCompositeTwinCertified (runThrough 5) 10 (by decide)
      (coversTwinPrimesThrough_runThrough 5 (by decide)),
    ⟨by decide, by decide⟩,
    ⟨by norm_num [inTwinEffectiveRange], by norm_num [inTwinEffectiveRange]⟩⟩

/-! ## Head-Coupling and Composite Inertia -/

private def euclidProd : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * euclidProd n

private theorem euclidProd_pos (n : ℕ) : 0 < euclidProd n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

private theorem dvd_euclidProd {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ euclidProd n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

private theorem euclid_nextPrime_exists (r : ℕ) :
    ∃ p : ℕ, r + 1 ≤ p ∧ p ≤ (r + 1) + (euclidProd r + 1) ∧ Nat.Prime p := by
  let N := euclidProd r + 1
  have hNpos : 0 < euclidProd r := euclidProd_pos r
  let p := Nat.minFac N
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ N := Nat.minFac_dvd N
  have hple : p ≤ N := Nat.minFac_le (by omega)
  have hrlt : r < p := by
    by_contra hle
    have hpr : p ≤ r := Nat.le_of_not_lt hle
    have hpe : p ∣ euclidProd r := dvd_euclidProd (Nat.one_le_of_lt hp.one_lt) hpr
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpe).mp hpdvd
    have hle1 : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hp1
    exact absurd hle1 (by have := hp.two_le; omega)
  exact ⟨p, by omega, by omega, hp⟩

private def nextPrimeAux (k bound : ℕ) : ℕ :=
  if Nat.Prime k then k
  else match bound with
    | 0 => k
    | b + 1 => nextPrimeAux (k + 1) b

private theorem nextPrimeAux_spec :
    ∀ (b k : ℕ), (∃ p, k ≤ p ∧ p ≤ k + b ∧ Nat.Prime p) →
      Nat.Prime (nextPrimeAux k b) ∧ k ≤ nextPrimeAux k b ∧
        ∀ m, k ≤ m → m < nextPrimeAux k b → ¬ Nat.Prime m := by
  intro b
  induction b with
  | zero =>
    intro k ⟨p, hkp, hpk, hp⟩
    have hkeq : k = p := by omega
    subst hkeq
    refine ⟨?_, ?_, ?_⟩
    · simp [nextPrimeAux, hp]
    · simp [nextPrimeAux, hp]
    · intro m hm1 hm2
      simp [nextPrimeAux, hp] at hm2
      omega
  | succ b ih =>
    intro k ⟨p, hkp, hpk, hp⟩
    unfold nextPrimeAux
    split_ifs with hk
    · refine ⟨hk, le_rfl, fun m hm1 hm2 => by omega⟩
    · dsimp only
      have hk_ne_p : k ≠ p := fun h => hk (h ▸ hp)
      have ⟨hq1, hq2, hq3⟩ := ih (k + 1) ⟨p, by omega, by omega, hp⟩
      refine ⟨hq1, by omega, fun m hm1 hm2 hm => ?_⟩
      by_cases hmk : m = k
      · exact hk (hmk ▸ hm)
      · exact hq3 m (by omega) hm2 hm

/-- Least prime strictly greater than `r`, bounded purely via Euclid's `euclidProd r + 1`. -/
def nextPrime (r : ℕ) : ℕ :=
  nextPrimeAux (r + 1) (euclidProd r + 1)

theorem nextPrime_zero : nextPrime 0 = 2 := by decide

theorem nextPrime_spec (r : ℕ) :
    Nat.Prime (nextPrime r) ∧ r < nextPrime r ∧
      ∀ m : ℕ, r < m → m < nextPrime r → ¬ Nat.Prime m := by
  change Nat.Prime (nextPrimeAux (r + 1) (euclidProd r + 1)) ∧
      r < nextPrimeAux (r + 1) (euclidProd r + 1) ∧
      ∀ m : ℕ, r < m → m < nextPrimeAux (r + 1) (euclidProd r + 1) → ¬ Nat.Prime m
  have ⟨hq1, hq2, hq3⟩ := nextPrimeAux_spec (euclidProd r + 1) (r + 1) (euclid_nextPrime_exists r)
  exact ⟨hq1, by omega, fun m hm1 hm2 => hq3 m (by omega) hm2⟩

theorem nextPrime_prime (r : ℕ) : Nat.Prime (nextPrime r) :=
  (nextPrime_spec r).1

theorem lt_nextPrime (r : ℕ) : r < nextPrime r :=
  (nextPrime_spec r).2.1

theorem nextPrime_minimal {r m : ℕ} (hrm : r < m) (hmp : m < nextPrime r) : ¬ Nat.Prime m :=
  (nextPrime_spec r).2.2 m hrm hmp

/-- An `OstinatoDialytika` whose cycle contains only `hit` and `complexRest`. -/
def IsCanonical (o : OstinatoDialytika) : Prop :=
  ∀ i : ℕ, o.beatAt0 i = BeatDialytika.hit ∨ o.beatAt0 i = BeatDialytika.complexRest

theorem factor_isCanonical (n : ℕ) (hn : 1 < n) : IsCanonical (factor n hn) := by
  intro i
  rw [factor_beatAt0 n hn i]
  split_ifs <;> simp

theorem foldLeft_isCanonical (object incoming : OstinatoDialytika) :
    IsCanonical (foldLeft object incoming).1 := by
  intro i
  rw [foldLeft_beatAt0]
  cases object.beatAt0 i <;> cases (decomposeRight object incoming).beatAt0 i <;> decide

theorem init_isCanonical : IsCanonical init.accumulator :=
  factor_isCanonical 2 (by decide)

theorem step_isCanonical (st : OrchestratorState) (m : ℕ) (hm : 1 < m) :
    IsCanonical (step st m hm).accumulator :=
  foldLeft_isCanonical st.accumulator (factor m hm)

/-- Any factor `m > 1` whose prime divisors all satisfy `p ≤ r` is already covered
by any canonical `o` satisfying `CoversTwinPrimesThrough o r`. -/
theorem covers_factor_of_primes_le {o : OstinatoDialytika} {r m : ℕ}
    (hcan : IsCanonical o)
    (hcov : CoversTwinPrimesThrough o r) (hm : 1 < m)
    (hfac : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≤ r) :
    o.covers (factor m hm) = true := by
  let q := m.minFac
  have hqPrime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ m := Nat.minFac_dvd m
  have hqr : q ≤ r := hfac q hqPrime hqdvd
  unfold OstinatoDialytika.covers
  rw [List.all_eq_true]
  intro i _
  rw [beq_iff_eq]
  by_cases hhit : (factor m hm).beatAt0 i = BeatDialytika.hit
  · have hpos : 0 < i + 1 := Nat.succ_pos i
    have hmhit : (factor m hm).beatAt (i + 1) = BeatDialytika.hit := by
      simpa [OstinatoDialytika.beatAt] using hhit
    rcases (factor_beatAt_eq_hit_iff m hm hpos).mp hmhit with hd1 | hd2
    · have hqd1 : q ∣ (i + 1 - 1) := Nat.dvd_trans hqdvd hd1
      have hohit : o.beatAt (i + 1) = BeatDialytika.hit := by
        by_contra hne
        exact (hcov q hqPrime hqr hpos hne).1 hqd1
      have ho0 : o.beatAt0 i = BeatDialytika.hit := by
        simpa [OstinatoDialytika.beatAt] using hohit
      rw [ho0, hhit]
      rfl
    · have hqd2 : q ∣ (i + 1 + 1) := Nat.dvd_trans hqdvd hd2
      have hohit : o.beatAt (i + 1) = BeatDialytika.hit := by
        by_contra hne
        exact (hcov q hqPrime hqr hpos hne).2 hqd2
      have ho0 : o.beatAt0 i = BeatDialytika.hit := by
        simpa [OstinatoDialytika.beatAt] using hohit
      rw [ho0, hhit]
      rfl
  · have hrest_fac : (factor m hm).beatAt0 i = BeatDialytika.complexRest := by
      rcases factor_isCanonical m hm i with h | h
      · exact False.elim (hhit h)
      · exact h
    rcases hcan i with ho | ho <;> rw [ho, hrest_fac] <;> decide

/-- **Composite Inertia:** for every `m` strictly between `r := st.contiguousThrough`
and `nextPrime r`, `m` is covered by `st.accumulator` and stepping at `m` preserves
every beat of `st.accumulator` identically. -/
theorem composite_between_primes_inert (st : OrchestratorState)
    (hcan : IsCanonical st.accumulator)
    (hcov : CoversTwinPrimesThrough st.accumulator st.contiguousThrough)
    {m : ℕ} (_hm_gt : st.contiguousThrough < m)
    (hm_lt : m < nextPrime st.contiguousThrough) (hm : 1 < m) :
    st.accumulator.covers (factor m hm) = true ∧
      ∀ t : ℕ, (step st m hm).accumulator.beatAt t = st.accumulator.beatAt t := by
  have hcov_m : st.accumulator.covers (factor m hm) = true := by
    apply covers_factor_of_primes_le hcan hcov hm
    intro p hp hpm
    have hple : p ≤ m := Nat.le_of_dvd (by omega) hpm
    by_contra hgt
    exact nextPrime_minimal (by omega) (lt_of_le_of_lt hple hm_lt) hp
  refine ⟨hcov_m, fun t => ?_⟩
  unfold step
  dsimp only
  by_cases hdec : ∃ unit q, decomposeRightPair st.accumulator (factor m hm) = some (unit, q)
  · rcases hdec with ⟨unit, q, hsome⟩
    exact obs7_decomposeRight_preserves_object_beats st.accumulator (factor m hm) unit q hsome t
  · have hnone : decomposeRightPair st.accumulator (factor m hm) = none := by
      cases hres : decomposeRightPair st.accumulator (factor m hm) with
      | none => rfl
      | some p => exact False.elim (hdec ⟨p.1, p.2, hres⟩)
    unfold OstinatoDialytika.beatAt
    rw [foldLeft_beatAt0]
    have hdeceq : decomposeRight st.accumulator (factor m hm) = factor m hm := by
      unfold decomposeRight
      simp [hnone]
    rw [hdeceq]
    exact obs7_decompose_preserves_object_beats st.accumulator (factor m hm) hcov_m (t - 1)

/-- At the head prime `nextPrime r`, `decomposeRight` preserves `factor (nextPrime r)`
without decomposing it to a smaller period. -/
theorem nextPrime_step_no_decompose (st : OrchestratorState) :
    let p := nextPrime st.contiguousThrough
    let hp := nextPrime_prime st.contiguousThrough
    decomposeRight st.accumulator (factor p hp.one_lt) = factor p hp.one_lt :=
  decomposeRight_prime_eq st.accumulator (nextPrime st.contiguousThrough)
    (nextPrime_prime st.contiguousThrough)

theorem test_head_coupling_and_composite_inertia :
    let st3 := runThrough 3
    let st5 := runThrough 5
    nextPrime 2 = 3 ∧ nextPrime 3 = 5 ∧ nextPrime 5 = 7 ∧ nextPrime 7 = 11 ∧
      st3.accumulator.covers (factor 4 (by decide)) = true ∧
      st5.accumulator.covers (factor 6 (by decide)) = true ∧
      (∀ t ∈ List.range 12, (step st3 4 (by decide)).accumulator.beatAt t = st3.accumulator.beatAt t) ∧
      (∀ t ∈ List.range 30, (step st5 6 (by decide)).accumulator.beatAt t = st5.accumulator.beatAt t) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Retained Twin Certificates Under Later Flank Folds -/

/-- Classify centre `t` purely from `st` provenance (`certifiedCentres`) and the current
dual phase `(st.accumulator.beatAt t).restBit`. Once certified at an earlier effective stage, a
later prime flank marking `restBit := false` leaves `twinBit = true`, yielding `twinPrimeNode`. -/
def classifyStateAt (st : OrchestratorState) (t : ℕ) : BeatDialytika :=
  BeatDialytika.ofDipole (st.certifiedCentres.contains t) (st.accumulator.beatAt t).restBit

private theorem mem_drop_one_range {n t : ℕ} (ht : t ∈ (List.range n).drop 1) :
    1 ≤ t ∧ t < n := by
  cases n with
  | zero => simp at ht
  | succ k =>
    rw [List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero, List.mem_map] at ht
    rcases ht with ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    omega

theorem certifiedCentres_mono (st : OrchestratorState) (m : ℕ) (hm : 1 < m) {t : ℕ}
    (ht : t ∈ st.certifiedCentres) :
    t ∈ (step st m hm).certifiedCentres := by
  dsimp [step]
  split_ifs
  · exact List.mem_append_left _ ht
  · exact ht

theorem certifiedCentres_sound_init :
    ∀ t ∈ init.certifiedCentres, IsModelTwinCentre t := by
  intro t ht
  have hmem : t ∈ ((List.range ((2 + 1) ^ 2 - 1)).drop 1).filter (fun k =>
      ((OstinatoDialytika.factor 2 (by decide)).beatAt k).restBit) := ht
  rw [List.mem_filter] at hmem
  have hlt := mem_drop_one_range hmem.1
  have hrange : inTwinEffectiveRange 2 t := ⟨hlt.1, by omega⟩
  have hne : init.accumulator.beatAt t ≠ BeatDialytika.hit := by
    intro hhit
    have hrest := hmem.2
    change (init.accumulator.beatAt t).restBit = true at hrest
    simp [hhit, BeatDialytika.restBit] at hrest
  exact twin_certifies_model_pair init.accumulator 2 t coversTwinPrimesThrough_init hrange hne

theorem certifiedCentres_sound_step (st : OrchestratorState) (m : ℕ) (hm : 1 < m)
    (hcov : CoversTwinPrimesThrough st.accumulator st.contiguousThrough)
    (hsound : ∀ t ∈ st.certifiedCentres, IsModelTwinCentre t) :
    ∀ t ∈ (step st m hm).certifiedCentres, IsModelTwinCentre t := by
  intro t ht
  dsimp [step] at ht
  split_ifs at ht with heq
  · rw [List.mem_append] at ht
    rcases ht with h_old | h_new
    · exact hsound t h_old
    · rw [List.mem_filter, List.mem_filter] at h_new
      have hm_eq : m = st.contiguousThrough + 1 := beq_iff_eq.mp heq
      have hnc : (step st m hm).contiguousThrough = m := by
        simp [step, heq]
      have hlt := mem_drop_one_range h_new.1.1
      have hrange : inTwinEffectiveRange (step st m hm).contiguousThrough t := by
        rw [hnc]
        exact ⟨hlt.1, by omega⟩
      have hne_hit : (step st m hm).accumulator.beatAt t ≠ BeatDialytika.hit := by
        intro hhit
        have hrest := h_new.1.2
        change ((step st m hm).accumulator.beatAt t).restBit = true at hrest
        simp [hhit, BeatDialytika.restBit] at hrest
      exact twin_certifies_model_pair _ _ t (coversTwinPrimesThrough_step_any st m hm hcov)
        hrange hne_hit
  · exact hsound t ht

theorem classifyStateAt_preserves_node (st : OrchestratorState) (m : ℕ) (hm : 1 < m) {t : ℕ}
    (hcert : t ∈ st.certifiedCentres)
    (hhit : (step st m hm).accumulator.beatAt t = BeatDialytika.hit) :
    classifyStateAt (step st m hm) t = BeatDialytika.twinPrimeNode := by
  have hmem : t ∈ (step st m hm).certifiedCentres := certifiedCentres_mono st m hm hcert
  simp [classifyStateAt, hmem, hhit, BeatDialytika.restBit, BeatDialytika.ofDipole]

theorem test_centre30_certified_before_and_retained_after_29 :
    let st5 := runThrough 5
    let st29 := step st5 29 (by decide)
    classifyStateAt st5 30 = BeatDialytika.twinPrimeRest ∧
      st29.accumulator.beatAt 30 = BeatDialytika.hit ∧
      classifyStateAt st29 30 = BeatDialytika.twinPrimeNode := by
  have hclass5 : classifyStateAt (runThrough 5) 30 = BeatDialytika.twinPrimeRest := by decide
  have hcert5 : 30 ∈ (runThrough 5).certifiedCentres := by
    have hc : (runThrough 5).certifiedCentres.contains 30 = true := by decide
    exact List.contains_iff_mem.mp hc
  have hopen5 : (runThrough 5).accumulator.beatAt 30 = BeatDialytika.complexRest := by decide
  have hhit29 : (factor 29 (by decide)).beatAt 30 = BeatDialytika.hit := by decide
  have hfold : (step (runThrough 5) 29 (by decide)).accumulator.beatAt 30 = BeatDialytika.hit := by
    have hdec := decomposeRight_prime_eq (runThrough 5).accumulator 29 (by decide)
    have hstep_acc : (step (runThrough 5) 29 (by decide)).accumulator =
        (OstinatoDialytika.foldLeft (runThrough 5).accumulator (factor 29 (by decide))).1 := rfl
    rw [hstep_acc, foldLeft_beatAt, hdec, hopen5, hhit29]
    rfl
  exact ⟨hclass5, hfold, classifyStateAt_preserves_node (runThrough 5) 29 (by decide) hcert5 hfold⟩

/-! ### Already-Certified Synced State and Forward-Look Overlap -/

/-- State invariant: every open centre (`restBit = true`) inside `inTwinEffectiveRange`
is already recorded in `st.certifiedCentres` before encounter. -/
def IsSyncedState (st : OrchestratorState) : Prop :=
  ∀ t : ℕ, inTwinEffectiveRange st.contiguousThrough t →
    (st.accumulator.beatAt t).restBit = true → t ∈ st.certifiedCentres

private theorem mem_drop_one_of_range {n t : ℕ} (h1 : 1 ≤ t) (h2 : t < n) :
    t ∈ (List.range n).drop 1 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [List.range_succ_eq_map, List.drop_succ_cons, List.drop_zero, List.mem_map]
    exact ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩

theorem isSyncedState_init : IsSyncedState init := by
  intro t hrange hrest
  change 1 ≤ t ∧ t + 1 < (2 + 1) ^ 2 at hrange
  rcases hrange with ⟨h1, h2⟩
  show t ∈ ((List.range ((2 + 1) ^ 2 - 1)).drop 1).filter (fun k =>
    ((OstinatoDialytika.factor 2 (by decide)).beatAt k).restBit)
  rw [List.mem_filter]
  exact ⟨mem_drop_one_of_range h1 (by omega), hrest⟩

private theorem restBit_of_foldLeft_step (st : OrchestratorState) (m : ℕ) (hm : 1 < m) {t : ℕ}
    (hrest : ((step st m hm).accumulator.beatAt t).restBit = true) :
    (st.accumulator.beatAt t).restBit = true := by
  have hacc : (step st m hm).accumulator =
      (OstinatoDialytika.foldLeft st.accumulator (factor m hm)).1 := rfl
  rw [hacc, foldLeft_beatAt] at hrest
  cases h1 : st.accumulator.beatAt t <;> cases h2 : (decomposeRight st.accumulator (factor m hm)).beatAt t <;>
    simp [h1, h2, BeatDialytika.fold_twin, BeatDialytika.restBit] at hrest ⊢

theorem isSyncedState_step (st : OrchestratorState) (m : ℕ) (hm : 1 < m)
    (hsync : IsSyncedState st) :
    IsSyncedState (step st m hm) := by
  intro t hrange hrest
  dsimp [step] at hrange hrest ⊢
  split_ifs with heq
  · have hm_range : inTwinEffectiveRange m t := by
      simpa [step, heq] using hrange
    rcases hm_range with ⟨h1, h2⟩
    have hmem_new : t ∈ ((List.range ((m + 1) ^ 2 - 1)).drop 1).filter (fun k =>
        ((OstinatoDialytika.foldLeft st.accumulator (factor m hm)).1.beatAt k).restBit) := by
      rw [List.mem_filter]
      exact ⟨mem_drop_one_of_range h1 (by omega), hrest⟩
    by_cases hold : t ∈ st.certifiedCentres
    · exact List.mem_append_left _ hold
    · refine List.mem_append_right _ ?_
      rw [List.mem_filter]
      exact ⟨hmem_new, by simp [hold]⟩
  · have hrange_old : inTwinEffectiveRange st.contiguousThrough t := by
      simpa [step, heq] using hrange
    exact hsync t hrange_old (restBit_of_foldLeft_step st m hm hrest)

/-- Any open (`restBit = true`) beat inside a synced stage's effective range is already
certified as `twinPrimeRest` before the head encounters `t - 1`. -/
theorem synced_open_inEffectiveRange_already_certified (st : OrchestratorState) {t : ℕ}
    (hsync : IsSyncedState st)
    (hcov : CoversTwinPrimesThrough st.accumulator st.contiguousThrough)
    (hrange : inTwinEffectiveRange st.contiguousThrough t)
    (hopen : (st.accumulator.beatAt t).restBit = true) :
    t ∈ st.certifiedCentres ∧
      IsModelTwinCentre t ∧
      classifyStateAt st t = BeatDialytika.twinPrimeRest := by
  have hcert : t ∈ st.certifiedCentres := hsync t hrange hopen
  have hne : st.accumulator.beatAt t ≠ BeatDialytika.hit := by
    intro hhit
    simp [hhit, BeatDialytika.restBit] at hopen
  have hmodel := twin_certifies_model_pair st.accumulator st.contiguousThrough t hcov hrange hne
  refine ⟨hcert, hmodel, ?_⟩
  have hcon : st.certifiedCentres.contains t = true := List.contains_iff_mem.mpr hcert
  rw [classifyStateAt, hcon, hopen]
  rfl

/-- Forward-look / relevant-range overlap: every centre `t` in stage `r`'s effective range
already has both flanks' relevant factor ranges `2..⌊√(t ± 1)⌋` bounded by `r`. -/
theorem effectiveRange_covers_relevantRange {r t : ℕ} (hrange : inTwinEffectiveRange r t) :
    Nat.sqrt (t - 1) ≤ r ∧ Nat.sqrt (t + 1) ≤ r := by
  rcases hrange with ⟨_, hlt⟩
  have hsq : Nat.sqrt (t + 1) ≤ r := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt)
  exact ⟨le_trans (Nat.sqrt_le_sqrt (by omega)) hsq, hsq⟩

/-- Multiple prime transits inside the forward look: for any `r ≥ 2` and any prime `p`
in `(r, (r + 1)^2 - 1)`, stage `r` already encloses `p` inside its effective range, covers
`p`'s entire relevant range `2..⌊√(p + 1)⌋`, and preserves `factor p` under `decomposeRight`. -/
theorem overlap_primes_inTwinEffectiveRange (st : OrchestratorState)
    {p : ℕ} (hp : Nat.Prime p) (hgt : st.contiguousThrough < p)
    (hlt : p + 1 < (st.contiguousThrough + 1) ^ 2) :
    inTwinEffectiveRange st.contiguousThrough p ∧
      Nat.sqrt (p + 1) ≤ st.contiguousThrough ∧
      decomposeRight st.accumulator (factor p hp.one_lt) = factor p hp.one_lt := by
  have hrange : inTwinEffectiveRange st.contiguousThrough p := ⟨by omega, hlt⟩
  exact ⟨hrange, (effectiveRange_covers_relevantRange hrange).2,
    decomposeRight_prime_eq st.accumulator p hp⟩

/-- The existence condition for the subdivision argument. For each bound, a single centre
is open and inside the effective range at the same stage. -/
def UnboundedOpenCentresInEffectiveRange : Prop :=
  ∀ B : ℕ, ∃ r t : ℕ,
    2 ≤ r ∧ max B 2 < t ∧ inTwinEffectiveRange r t ∧
      ((runThrough r).accumulator.beatAt t).restBit = true

/-- Convert the unbounded open-centre hypothesis into twin pairs beyond every bound. -/
theorem twin_primes_unbounded_of_open_centres
    (h : UnboundedOpenCentresInEffectiveRange) :
    ∀ B : ℕ, ∃ t : ℕ, B < t - 1 ∧ Nat.Prime (t - 1) ∧ Nat.Prime (t + 1) := by
  intro B
  obtain ⟨r, t, hr, ht, hrange, hopen⟩ := h (B + 1)
  have hne : (runThrough r).accumulator.beatAt t ≠ BeatDialytika.hit := by
    intro hhit
    simp [hhit, BeatDialytika.restBit] at hopen
  exact ⟨t, by omega, twin_certifies_prime_pair _ r t
    (coversTwinPrimesThrough_runThrough r hr) hrange (by omega) hne⟩

end Orchestrator

end Core
