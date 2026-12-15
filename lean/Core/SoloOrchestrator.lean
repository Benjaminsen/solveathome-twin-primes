import Mathlib.Data.Nat.Prime.Basic
import Core.Beat
import Core.Ostinato

/-!
# Solo-Run Orchestrator, Effective-Range Certificate, and Permanence

Runs the first-run (solo) analysis with `Ostinato.factor`, enforcing:
1. Both `d` and `r / d` must already be covered in `object` for `decomposeRight`
   to decompose (tested concretely on `30 ← 14`, `5 ← 15`, and `210 ← 22`).
2. `CoversPrimesThrough o r`: every prime `p ≤ r` closes its multiples in `o`.
3. `inEffectiveRange r a`: `1 < a ∧ a < (r + 1)^2` (`1 < a ∧ Nat.sqrt a ≤ r`).
4. Certificate & Permanence: any open beat `a` in `inEffectiveRange r a` under
   `CoversPrimesThrough o r` is `Nat.Prime a`, and no later factor `m > 1` with
   `m ≠ a` can ever close or invalidate beat `a`.
-/

namespace Core

namespace SoloOrchestrator

open Ostinato

/-! ## Exact `fromCycle` and `foldLeft` Beat Semantics -/

private theorem getElem_periodic_of_drop_eq_take {α : Type _} [BEq α] [LawfulBEq α]
    (l : List α) (p : ℕ) (hp : 0 < p) (hp_le : p ≤ l.length)
    (heq : l.drop p == l.take (l.length - p)) :
    ∀ j (hj : j < l.length), l[j]'hj = l[j % p]'(lt_of_lt_of_le (Nat.mod_lt j hp) hp_le) := by
  have heq' : l.drop p = l.take (l.length - p) := by simpa using heq
  have hstep : ∀ k (hk : k + p < l.length), l[k + p]'hk = l[k]'(by omega) := by
    intro k hk
    have h1 : (l.drop p)[k]'(by simp; omega) = l[p + k]'(by omega) := List.getElem_drop
    have h2 : (l.take (l.length - p))[k]'(by simp; omega) = l[k]'(by omega) := List.getElem_take
    have hget : (l.drop p)[k]'(by simp; omega) = (l.take (l.length - p))[k]'(by simp; omega) := by
      simp [heq']
    have hcomm : l[k + p]'hk = l[p + k]'(by omega) := by
      congr 1; omega
    rw [hcomm, ← h1, hget, h2]
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hlt : j < p
    · have hmod : j % p = j := Nat.mod_eq_of_lt hlt
      simp [hmod]
    · have hge : p ≤ j := Nat.le_of_not_lt hlt
      have hjsub : j - p < j := Nat.sub_lt (by omega) hp
      have hj_eq : (j - p) + p = j := Nat.sub_add_cancel hge
      have h1 : l[j]'hj = l[j - p]'(by omega) := by
        have h' := hstep (j - p) (by omega)
        have hidx : l[j]'hj = l[j - p + p]'(by omega) := by congr 1; exact hj_eq.symm
        rw [hidx, h']
      have h2 := ih (j - p) hjsub (by omega)
      have hmod : (j - p) % p = j % p := by
        have hmod' : j % p = (j - p) % p := by
          conv_lhs => rw [← hj_eq, Nat.add_mod_right]
        exact hmod'.symm
      rw [h1, h2]
      simp [hmod]

theorem fromCycle_beatAt0 (beats : List Beat) (hne : 0 < beats.length) (rank i : ℕ) :
    (fromCycle beats hne rank).beatAt0 i = beats[i % beats.length]'(Nat.mod_lt i hne) := by
  unfold fromCycle beatAt0 period
  dsimp only
  rw [List.getElem_take]
  set opt := ((List.range (beats.length - 1)).map (· + 1)).find?
    (fun n => beats.length % n == 0 && beats.drop n == beats.take (beats.length - n))
  rcases h : opt with _ | p
  · dsimp only [opt] at h
    congr 1
    simp [h]
  · dsimp only [opt] at h
    have hm : p ∈ (List.range (beats.length - 1)).map (· + 1) :=
      List.mem_of_find?_eq_some h
    have hpred : (beats.length % p == 0 && beats.drop p == beats.take (beats.length - p)) = true :=
      (List.find?_eq_some_iff_append.mp h).1
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨hdvd_mod, heq_list⟩
    have hp_pos : 0 < p := by
      simp only [List.mem_map, List.mem_range] at hm
      rcases hm with ⟨k, _, rfl⟩
      omega
    have hp_le : p ≤ beats.length := by
      simp only [List.mem_map, List.mem_range] at hm
      rcases hm with ⟨k, hk, rfl⟩
      omega
    have hdvd : p ∣ beats.length := Nat.dvd_of_mod_eq_zero hdvd_mod
    have htake_len : (beats.take p).length = p := by simp [hp_le]
    have hget_per := getElem_periodic_of_drop_eq_take beats p hp_pos hp_le
      (by simpa using heq_list) (i % beats.length) (Nat.mod_lt i hne)
    have hmod_mod : (i % beats.length) % p = i % p := Nat.mod_mod_of_dvd i hdvd
    simp only [h, Option.getD_some, List.length_take, Nat.min_eq_left hp_le]
    rw [hget_per]
    congr 1
    exact hmod_mod.symm

theorem foldLeft_beatAt0 (object incoming : Ostinato) (i : ℕ) :
    (foldLeft object incoming).1.beatAt0 i =
      Beat.fold (object.beatAt0 i) ((decomposeRight object incoming).beatAt0 i) := by
  unfold foldLeft
  dsimp only
  set unit := decomposeRight object incoming
  set span := Nat.lcm object.period unit.period
  have hspanPos : 0 < span := Nat.lcm_pos object.nonempty unit.nonempty
  set rawBeats := (List.range span).map (fun j => Beat.fold (object.beatAt0 j) (unit.beatAt0 j))
  have hlen : rawBeats.length = span := by simp [rawBeats]
  rw [fromCycle_beatAt0]
  have hmod_lt : i % rawBeats.length < span := by rw [hlen]; exact Nat.mod_lt i hspanPos
  have hget : rawBeats[i % rawBeats.length]'(Nat.mod_lt i (by simp [rawBeats]; exact hspanPos)) =
      Beat.fold (object.beatAt0 (i % span)) (unit.beatAt0 (i % span)) := by
    simp only [rawBeats, List.getElem_map, List.getElem_range]
    congr 2 <;> simp
  rw [hget]
  have hobj : object.beatAt0 (i % span) = object.beatAt0 i := by
    unfold beatAt0
    congr 1
    exact Nat.mod_mod_of_dvd i (Nat.dvd_lcm_left _ _)
  have hunit : unit.beatAt0 (i % span) = unit.beatAt0 i := by
    unfold beatAt0
    congr 1
    exact Nat.mod_mod_of_dvd i (Nat.dvd_lcm_right _ _)
  rw [hobj, hunit]

theorem foldLeft_beatAt (object incoming : Ostinato) (t : ℕ) :
    (foldLeft object incoming).1.beatAt t =
      Beat.fold (object.beatAt t) ((decomposeRight object incoming).beatAt t) :=
  foldLeft_beatAt0 object incoming (t - 1)

/-! ## Executable Solo Orchestrator -/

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
  beatOneOpen : Bool
  beatLHit : Bool
  deriving DecidableEq, Repr

structure SoloState where
  accumulator : Ostinato
  contiguousThrough : ℕ
  reports : List StepReport
  deriving DecidableEq, Repr

/-- Seed the solo orchestrator at factor `2`. -/
def init : SoloState :=
  let two := Ostinato.factor 2 (by decide)
  { accumulator := two
    contiguousThrough := 2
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
         beatOneOpen := two.beatAt 1 == Beat.complexRest
         beatLHit := two.beatAt two.period == Beat.hit }] }

/-- Advance the solo orchestrator by one incoming `Ostinato.factor` `rank > 1`. -/
def step (state : SoloState) (rank : ℕ) (hr : 1 < rank) : SoloState :=
  let incoming := Ostinato.factor rank hr
  let decomp := Ostinato.decomposeRightPair state.accumulator incoming
  let (next, stats) := Ostinato.foldLeft state.accumulator incoming
  let (kind, eff) := match decomp with
    | some (unit, _) => (StepKind.decompose, unit.period)
    | none           => (StepKind.join, incoming.period)
  let nextContiguous :=
    if rank == state.contiguousThrough + 1 then rank else state.contiguousThrough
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
      beatOneOpen := next.beatAt 1 == Beat.complexRest
      beatLHit := next.beatAt next.period == Beat.hit }
  { accumulator := next
    contiguousThrough := nextContiguous
    reports := state.reports ++ [report] }

/-- Run the solo orchestrator sequentially over a list of candidate factors (`> 1`). -/
def runFactors (ranks : List ℕ) : SoloState :=
  ranks.foldl (fun st r => if hr : 1 < r then step st r hr else st) init

/-- Run the solo orchestrator across contiguous factors `2..through`. -/
def runThrough (through : ℕ) : SoloState :=
  runFactors ((List.range (through + 1)).drop 3)

/-! ## Effective Range, Prime Coverage, Certificate, and Permanence -/

/-- Exact solo effective range: `1 < a` and `a < (r + 1)^2` (`Nat.sqrt a ≤ r`). -/
def inEffectiveRange (r a : ℕ) : Prop :=
  1 < a ∧ a < (r + 1) ^ 2

theorem inEffectiveRange_iff_sqrt_le {r a : ℕ} :
    inEffectiveRange r a ↔ 1 < a ∧ Nat.sqrt a ≤ r := by
  unfold inEffectiveRange
  have hsq : a < (r + 1) ^ 2 ↔ Nat.sqrt a ≤ r := by
    have hlt : Nat.sqrt a < r + 1 ↔ a < (r + 1) ^ 2 := Nat.sqrt_lt'
    rw [← hlt]
    omega
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsq.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsq.mpr h2⟩⟩

theorem le_sq_add_one_inEffectiveRange {r a : ℕ} (hr : 1 ≤ r) (ha1 : 1 < a)
    (ha : a ≤ r ^ 2 + 1) : inEffectiveRange r a := by
  refine ⟨ha1, ?_⟩
  nlinarith

/-- Contiguous prime coverage invariant: every prime `p ≤ r` closes all its multiples
in `o` (so no beat `t > 0` with `o.beatAt t ≠ Beat.hit` can be divisible by `p`). -/
def CoversPrimesThrough (o : Ostinato) (r : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≤ r →
    ∀ {t : ℕ}, 0 < t → o.beatAt t ≠ Beat.hit → ¬ (p ∣ t)

theorem decomposeRight_prime_eq (object : Ostinato) (p : ℕ) (hp : Nat.Prime p) :
    decomposeRight object (factor p hp.one_lt) = factor p hp.one_lt := by
  unfold decomposeRight decomposeRightPair
  simp only [factor_period]
  set candidates := (List.range p).drop 2
  have hnone : candidates.find? (fun d => object.period % d == 0 && p % d == 0) = none := by
    rw [List.find?_eq_none]
    intro d hd hpred
    rcases List.mem_iff_getElem.mp hd with ⟨i, hi, rfl⟩
    simp only [candidates, List.getElem_drop, List.getElem_range] at hpred hi
    have hlt : 2 + i < p := by
      simp at hi
      omega
    have hge2 : 2 ≤ 2 + i := by omega
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hdvd : 2 + i ∣ p := Nat.dvd_of_mod_eq_zero hpred.2
    rcases hp.eq_one_or_self_of_dvd (2 + i) hdvd with h1 | hp' <;> omega
  simp [hnone]

theorem foldLeft_preserves_not_hit (object incoming : Ostinato) {t : ℕ}
    (h : (foldLeft object incoming).1.beatAt t ≠ Beat.hit) :
    object.beatAt t ≠ Beat.hit ∧ (decomposeRight object incoming).beatAt t ≠ Beat.hit := by
  rw [foldLeft_beatAt] at h
  cases ho : object.beatAt t <;> cases hi : (decomposeRight object incoming).beatAt t <;>
    simp_all [Beat.fold]

theorem coversPrimesThrough_init :
    CoversPrimesThrough init.accumulator 2 := by
  intro p hp hple t ht hne hdvd
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2
  apply hne
  exact (factor_beatAt_eq_hit_iff 2 (by decide) ht).mpr hdvd

theorem coversPrimesThrough_step (st : SoloState) (r : ℕ)
    (hcov : CoversPrimesThrough st.accumulator r)
    (hr : 1 < r + 1) :
    CoversPrimesThrough (step st (r + 1) hr).accumulator (r + 1) := by
  unfold step
  dsimp only
  intro q hq hqle t ht hne hdvd
  have hsplit := foldLeft_preserves_not_hit st.accumulator (factor (r + 1) hr) hne
  by_cases hqr : q ≤ r
  · exact hcov q hq hqr ht hsplit.1 hdvd
  · have hqeq : q = r + 1 := by omega
    subst hqeq
    have hdec := decomposeRight_prime_eq st.accumulator (r + 1) hq
    have hhit : (decomposeRight st.accumulator (factor (r + 1) hq.one_lt)).beatAt t = Beat.hit := by
      rw [hdec]
      exact (factor_beatAt_eq_hit_iff (r + 1) hq.one_lt ht).mpr hdvd
    exact hsplit.2 hhit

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

theorem coversPrimesThrough_runThrough (r : ℕ) (hr : 2 ≤ r) :
    CoversPrimesThrough (runThrough r).accumulator r := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k + 1 = 2 := by omega
      rw [hk1, runThrough_two]
      exact coversPrimesThrough_init
    · have hk2 : 2 ≤ k := by omega
      rw [runThrough_succ k hk2]
      exact coversPrimesThrough_step (runThrough k) k (ih hk2) (by omega)

/-- **Solo Prime Certificate:** under `CoversPrimesThrough o r`, any non-hit beat `a`
inside `inEffectiveRange r a` (`1 < a < (r + 1)^2`) is genuinely `Nat.Prime a`. -/
theorem solo_certifies_prime (o : Ostinato) (r a : ℕ)
    (hcov : CoversPrimesThrough o r)
    (hrange : inEffectiveRange r a)
    (hopen : o.beatAt a ≠ Beat.hit) :
    Nat.Prime a := by
  rcases (inEffectiveRange_iff_sqrt_le).mp hrange with ⟨ha1, hsqrt⟩
  by_contra hcomp
  have hsq : (Nat.minFac a) ^ 2 ≤ a := Nat.minFac_sq_le_self (by omega) hcomp
  have hple : Nat.minFac a ≤ Nat.sqrt a := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
  exact hcov (Nat.minFac a) (Nat.minFac_prime (by omega)) (le_trans hple hsqrt)
    (by omega) hopen (Nat.minFac_dvd a)

/-- **Permanence (Never Invalidated):** once beat `a` is certified at stage `r`,
NO factor `m > 1` with `m ≠ a` can ever divide `a` or close beat `a` under `Beat.fold`
(only `factor a` itself closes beat `a`, marking `PrimeNode a`). -/
theorem solo_certified_prime_never_invalidated {o : Ostinato} {r a m : ℕ}
    (hcov : CoversPrimesThrough o r)
    (hrange : inEffectiveRange r a)
    (hopen : o.beatAt a = Beat.complexRest)
    (hm : 1 < m) (hne : m ≠ a) :
    (factor m hm).beatAt a = Beat.complexRest ∧
      Beat.fold (o.beatAt a) ((factor m hm).beatAt a) = Beat.complexRest := by
  have hne_hit : o.beatAt a ≠ Beat.hit := by rw [hopen]; decide
  have haPrime : Nat.Prime a := solo_certifies_prime o r a hcov hrange hne_hit
  have hndvd : ¬ (m ∣ a) := by
    intro hd
    rcases haPrime.eq_one_or_self_of_dvd m hd with rfl | rfl <;> omega
  have hfac : (factor m hm).beatAt a = Beat.complexRest :=
    (factor_beatAt_eq_complexRest_iff m hm (by rcases hrange with ⟨ha1, _⟩; omega)).mpr hndvd
  exact ⟨hfac, by rw [hopen, hfac]; rfl⟩

/-! ## Concrete Verification: Both Decomposition Factors Must Appear in `object` -/

theorem obs4_decompose_requires_both_factors :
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

/-- When `210` (`[2, 3, 5, 7]`) has NOT covered `11`, `22 = 2 × 11` cannot decompose to `2`. -/
theorem decomposeRightPair_not_covered_cofactor
    (twoTen : Ostinato) (hopen11 : twoTen.beatAt 11 = Beat.complexRest) :
    decomposeRightPair twoTen (factor 22 (by decide)) = none := by
  have hcov11 : twoTen.covers (factor 11 (by decide)) = false := by
    unfold covers
    simp only [List.all_eq_false, List.mem_range]
    refine ⟨10, ?_, ?_⟩
    · have hle : (factor 11 (by decide)).period ≤
          Nat.lcm twoTen.period (factor 11 (by decide)).period :=
        Nat.le_of_dvd (Nat.lcm_pos twoTen.nonempty (factor 11 (by decide)).nonempty)
          (Nat.dvd_lcm_right twoTen.period (factor 11 (by decide)).period)
      simp only [factor_period] at hle ⊢
      omega
    · have h11_hit : (factor 11 (by decide)).beatAt0 10 = Beat.hit := by
        change (factor 11 (by decide)).beatAt 11 = Beat.hit
        exact (factor_beatAt_eq_hit_iff 11 (by decide) (by decide)).mpr (dvd_refl 11)
      have h10_open : twoTen.beatAt0 10 = Beat.complexRest := hopen11
      rw [h10_open, h11_hit]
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

theorem solo_209_211_boundary :
    ¬ inEffectiveRange 7 209 ∧
      ¬ inEffectiveRange 7 211 ∧
      inEffectiveRange 14 211 ∧
      inEffectiveRange 15 211 := by
  norm_num [inEffectiveRange]

/-! ## Future-Composite Certification Tests -/

/-- Classify beat `t` on `o` using contiguous watermark `r`:
`complexRest` / `primeRest` inside `1 < t < (r + 1)^2` yields `Beat.primeRest`,
and outside the range yields `Beat.complexRest` (matching `EffectiveRange::classify`). -/
def classifyAt (o : Ostinato) (r t : ℕ) : Beat :=
  if 1 < t && t < (r + 1) ^ 2 then
    match o.beatAt t with
    | Beat.complexRest | Beat.primeRest => Beat.primeRest
    | other => other
  else
    match o.beatAt t with
    | Beat.complexRest | Beat.primeRest => Beat.complexRest
    | other => other

/-- Decidable audit on an ostinato `o` at watermark `r`: returns `true` iff NO
future composite `1 < t < (r + 1)^2` is classified as `Beat.primeRest`. -/
def noFutureCompositeCertified (o : Ostinato) (r : ℕ) : Bool :=
  ((List.range ((r + 1) ^ 2)).drop 2).all (fun t =>
    !(classifyAt o r t == Beat.primeRest && !decide (Nat.Prime t)))

theorem classifyAt_eq_primeRest_iff (o : Ostinato) (r t : ℕ) :
    classifyAt o r t = Beat.primeRest ↔
      inEffectiveRange r t ∧
        (o.beatAt t = Beat.complexRest ∨ o.beatAt t = Beat.primeRest) := by
  unfold classifyAt inEffectiveRange
  by_cases hrange : 1 < t ∧ t < (r + 1) ^ 2
  · have hb : (1 < t && t < (r + 1) ^ 2) = true := by simp [hrange]
    rw [if_pos hb]
    cases hbeat : o.beatAt t <;> simp [hrange]
  · have hb : (1 < t && t < (r + 1) ^ 2) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      tauto
    rw [if_neg (by simp [hb])]
    cases hbeat : o.beatAt t <;> simp [hrange]

/-- Any step `step st m hm` (sequential OR non-sequential) preserves `CoversPrimesThrough`
at its updated `contiguousThrough` watermark. -/
theorem coversPrimesThrough_step_any (st : SoloState) (m : ℕ) (hm : 1 < m)
    (hcov : CoversPrimesThrough st.accumulator st.contiguousThrough) :
    CoversPrimesThrough (step st m hm).accumulator (step st m hm).contiguousThrough := by
  by_cases hseq : m = st.contiguousThrough + 1
  · subst hseq
    have hstep := coversPrimesThrough_step st st.contiguousThrough hcov hm
    simpa [step] using hstep
  · unfold step
    dsimp only
    have hne : (m == st.contiguousThrough + 1) = false := beq_false_of_ne hseq
    rw [if_neg (by simp [hne])]
    intro p hp hple t ht hopen hdvd
    have hsplit := foldLeft_preserves_not_hit st.accumulator (factor m hm) hopen
    exact hcov p hp hple ht hsplit.1 hdvd

/-- Universal test theorem: for ANY covered state `st` and ANY fold `step st m hm`,
no future composite `t` is ever certified as `Beat.primeRest`. -/
theorem any_fold_never_certifies_future_composite (st : SoloState) (m : ℕ) (hm : 1 < m)
    (hcov : CoversPrimesThrough st.accumulator st.contiguousThrough) (t : ℕ)
    (hcert : classifyAt (step st m hm).accumulator (step st m hm).contiguousThrough t = Beat.primeRest) :
    Nat.Prime t := by
  rcases (classifyAt_eq_primeRest_iff _ _ _).mp hcert with ⟨hrange, hrest⟩
  have hne : (step st m hm).accumulator.beatAt t ≠ Beat.hit := by
    rcases hrest with h | h <;> rw [h] <;> decide
  exact solo_certifies_prime _ _ t (coversPrimesThrough_step_any st m hm hcov) hrange hne

theorem any_fold_noFutureCompositeCertified (st : SoloState) (m : ℕ) (hm : 1 < m)
    (hcov : CoversPrimesThrough st.accumulator st.contiguousThrough) :
    noFutureCompositeCertified (step st m hm).accumulator (step st m hm).contiguousThrough = true := by
  unfold noFutureCompositeCertified
  rw [List.all_eq_true]
  intro t ht
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_true_eq]
  by_cases hcert :
      classifyAt (step st m hm).accumulator (step st m hm).contiguousThrough t = Beat.primeRest
  · right
    exact any_fold_never_certifies_future_composite st m hm hcov t hcert
  · left
    exact beq_false_of_ne hcert

theorem runThrough_noFutureCompositeCertified (r : ℕ) (hr : 2 ≤ r) :
    noFutureCompositeCertified (runThrough r).accumulator r = true := by
  unfold noFutureCompositeCertified
  rw [List.all_eq_true]
  intro t _
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_true_eq]
  by_cases hcert : classifyAt (runThrough r).accumulator r t = Beat.primeRest
  · right
    rcases (classifyAt_eq_primeRest_iff _ _ _).mp hcert with ⟨hrange, hrest⟩
    have hne : (runThrough r).accumulator.beatAt t ≠ Beat.hit := by
      rcases hrest with h | h <;> rw [h] <;> decide
    exact solo_certifies_prime _ r t (coversPrimesThrough_runThrough r hr) hrange hne
  · left
    exact beq_false_of_ne hcert

/-- Concrete & theorem-backed tests verifying `noFutureCompositeCertified`:
- Sequential folds `2..5` pass by `decide`, and `r = 7` (`L = 210`) passes via
  `runThrough_noFutureCompositeCertified`.
- Non-sequential folds `2 ← 4` and `30 ← 10` pass under `contiguousThrough`, whereas
  `largestFoldedRank` advances beyond contiguous prime coverage (`4` and `10`). -/
theorem test_solo_orchestrator_folds_no_future_composite :
    let st4 := step init 4 (by decide)
    let st10 := step (runThrough 5) 10 (by decide)
    noFutureCompositeCertified (runThrough 2).accumulator 2 = true ∧
      noFutureCompositeCertified (runThrough 3).accumulator 3 = true ∧
      noFutureCompositeCertified (runThrough 4).accumulator 4 = true ∧
      noFutureCompositeCertified (runThrough 5).accumulator 5 = true ∧
      noFutureCompositeCertified (runThrough 7).accumulator 7 = true ∧
      noFutureCompositeCertified st4.accumulator st4.contiguousThrough = true ∧
      noFutureCompositeCertified st4.accumulator st4.accumulator.largestFoldedRank = false ∧
      noFutureCompositeCertified st10.accumulator st10.contiguousThrough = true ∧
      (classifyAt st10.accumulator st10.accumulator.largestFoldedRank 49 = Beat.primeRest ∧
        ¬ Nat.Prime 49) := by
  refine ⟨by decide, by decide, by decide, by decide,
    runThrough_noFutureCompositeCertified 7 (by decide),
    by decide, by decide,
    any_fold_noFutureCompositeCertified (runThrough 5) 10 (by decide)
      (coversPrimesThrough_runThrough 5 (by decide)),
    by decide⟩

end SoloOrchestrator

end Core
