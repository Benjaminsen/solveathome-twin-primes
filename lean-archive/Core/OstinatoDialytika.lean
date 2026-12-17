import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Core.BeatDialytika
import Core.Ostinato

/-!
# OstinatoDialytika, Right Decomposition, and Left Fold

C-Dialytika analogue of `Core.Ostinato`:
- `OstinatoDialytika`: finite nonempty periodic cycle of `BeatDialytika`
  paired with `largestFoldedRank`
- `factor`: harmonic factor `n > 1` hitting at `x ≡ ±1 (mod n)`
  (`beat == 1 || beat == n - 1`), and `complexRest` elsewhere
- `decomposeRightPair`, `decomposeRight`, `fromCycle`, and `foldLeft`
-/

namespace Core

/-- Finite nonempty periodic cycle of `BeatDialytika`s paired with `largestFoldedRank`. -/
structure OstinatoDialytika where
  beats : List BeatDialytika
  nonempty : 0 < beats.length
  largestFoldedRank : ℕ
  deriving DecidableEq, Repr

namespace OstinatoDialytika

def period (o : OstinatoDialytika) : ℕ :=
  o.beats.length

theorem period_pos (o : OstinatoDialytika) : 0 < o.period :=
  o.nonempty

/-- 0-based cyclic lookup (`i % period`). -/
def beatAt0 (o : OstinatoDialytika) (i : ℕ) : BeatDialytika :=
  o.beats[i % o.period]' (Nat.mod_lt i o.nonempty)

/-- 1-based cyclic lookup (`t ≥ 1` maps to `(t - 1) % period`). -/
def beatAt (o : OstinatoDialytika) (t : ℕ) : BeatDialytika :=
  o.beatAt0 (t - 1)

/-- Elementary C-Dialytika harmonic factor ostinato for `n > 1`:
`hit` at beats `1` and `n - 1` (`x ≡ ±1 mod n`), `complexRest` elsewhere.
For `n = 2`, both sides share beat `1` (`[hit, complexRest]`). -/
def factor (n : ℕ) (hn : 1 < n) : OstinatoDialytika where
  beats := (List.range n).map (fun i =>
    if i == 0 || i + 2 == n then BeatDialytika.hit else BeatDialytika.complexRest)
  nonempty := by simp; omega
  largestFoldedRank := n

theorem factor_period (n : ℕ) (hn : 1 < n) : (factor n hn).period = n := by
  simp [period, factor]

theorem factor_beatAt0 (n : ℕ) (hn : 1 < n) (i : ℕ) :
    (factor n hn).beatAt0 i =
      if i % n == 0 || i % n + 2 == n then BeatDialytika.hit else BeatDialytika.complexRest := by
  unfold beatAt0 factor
  have hlen : ((List.range n).map (fun j =>
      if j == 0 || j + 2 == n then BeatDialytika.hit else BeatDialytika.complexRest)).length = n := by
    simp
  have hmod : i % ((List.range n).map (fun j =>
      if j == 0 || j + 2 == n then BeatDialytika.hit else BeatDialytika.complexRest)).length < n := by
    rw [hlen]
    exact Nat.mod_lt i (by omega)
  simp only [period, hlen, List.getElem_map, List.getElem_range]

theorem factor_beatAt_eq_hit_iff (n : ℕ) (hn : 1 < n) {t : ℕ} (ht : 0 < t) :
    (factor n hn).beatAt t = BeatDialytika.hit ↔ n ∣ (t - 1) ∨ n ∣ (t + 1) := by
  unfold beatAt
  rw [factor_beatAt0 n hn (t - 1)]
  constructor
  · intro h
    by_cases hcond : ((t - 1) % n == 0 || (t - 1) % n + 2 == n) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at hcond
      rcases hcond with h0 | h2
      · left
        exact Nat.dvd_of_mod_eq_zero h0
      · right
        have hmod : (t + 1) % n = 0 := by
          have ht1 : t + 1 = (t - 1) + 2 := by omega
          rw [ht1, ← Nat.mod_add_mod, h2, Nat.mod_self]
        exact Nat.dvd_of_mod_eq_zero hmod
    · simp [hcond] at h
  · intro hdvd
    have hcond : ((t - 1) % n == 0 || (t - 1) % n + 2 == n) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hdvd with hleft | hright
      · left
        exact Nat.mod_eq_zero_of_dvd hleft
      · right
        rcases hright with ⟨k, hk⟩
        have hkpos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this
          omega
        have htk : t + 1 = n * (k - 1) + n := by
          have hk1 : (k - 1) + 1 = k := by omega
          calc t + 1 = n * k := hk
            _ = n * ((k - 1) + 1) := by rw [hk1]
            _ = n * (k - 1) + n := by rw [Nat.mul_add, mul_one]
        have hsub : t - 1 = n * (k - 1) + (n - 2) := by omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
    simp [hcond]

theorem factor_beatAt_eq_complexRest_iff (n : ℕ) (hn : 1 < n) {t : ℕ} (ht : 0 < t) :
    (factor n hn).beatAt t = BeatDialytika.complexRest ↔
      ¬ (n ∣ (t - 1)) ∧ ¬ (n ∣ (t + 1)) := by
  rw [← not_or, ← factor_beatAt_eq_hit_iff n hn ht]
  unfold beatAt
  rw [factor_beatAt0 n hn (t - 1)]
  split_ifs <;> simp

theorem factor_beatAt_eq_ofCentre (n : ℕ) (hn : 1 < n) {t : ℕ} (ht : 0 < t) :
    (factor n hn).beatAt t = BeatDialytika.ofCentre n t := by
  by_cases hhit : (factor n hn).beatAt t = BeatDialytika.hit
  · have h1 := (factor_beatAt_eq_hit_iff n hn ht).mp hhit
    have h2 := (BeatDialytika.ofCentre_eq_hit_iff (n := n) (x := t) ht).mpr h1
    rw [hhit, h2]
  · have hrest : (factor n hn).beatAt t = BeatDialytika.complexRest := by
      unfold beatAt at hhit ⊢
      rw [factor_beatAt0 n hn (t - 1)] at hhit ⊢
      split_ifs with h
      · exact False.elim (hhit (by simp [h]))
      · rfl
    have h1 := (factor_beatAt_eq_complexRest_iff n hn ht).mp hrest
    have h2 := (BeatDialytika.ofCentre_eq_complexRest_iff (n := n) (x := t) ht).mpr h1
    rw [hrest, h2]

/-- Every hit of `factor r` is already a hit of `factor d` whenever `d ∣ r`. -/
theorem factor_dvd_hits {d r t : ℕ} (hd : 1 < d) (hr : 1 < r) (ht : 0 < t)
    (hdr : d ∣ r) (hhit : (factor r hr).beatAt t = BeatDialytika.hit) :
    (factor d hd).beatAt t = BeatDialytika.hit := by
  rw [factor_beatAt_eq_hit_iff d hd ht]
  rcases (factor_beatAt_eq_hit_iff r hr ht).mp hhit with hl | hr'
  · left; exact Nat.dvd_trans hdr hl
  · right; exact Nat.dvd_trans hdr hr'

/-- Materialize `len` beats of an `OstinatoDialytika`. -/
def repeatBeats (o : OstinatoDialytika) (len : ℕ) : List BeatDialytika :=
  (List.range len).map (fun i => o.beatAt0 i)

/-- Number of open `complexRest` centres in one cycle. -/
def gapCount (o : OstinatoDialytika) : ℕ :=
  o.beats.count BeatDialytika.complexRest

/-- Number of `hit` centres in one cycle. -/
def hitCount (o : OstinatoDialytika) : ℕ :=
  o.beats.count BeatDialytika.hit

theorem factor_gapCount_two : (factor 2 (by decide)).gapCount = 1 := by
  decide

theorem factor_hitCount_two : (factor 2 (by decide)).hitCount = 1 := by
  decide

theorem factor_hitCount_ge_three (n : ℕ) (hn : 2 < n) :
    (factor n (by omega)).hitCount = 2 := by
  unfold hitCount factor
  have hcount : ((List.range n).map (fun i =>
      if i == 0 || i + 2 == n then BeatDialytika.hit else BeatDialytika.complexRest)).count
      BeatDialytika.hit = ((List.range n).filter (fun i => i == 0 || i + 2 == n)).length := by
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro i _
    dsimp only [Function.comp_def]
    split_ifs with h <;> simp [h]
  rw [hcount]
  have hnodup : ((List.range n).filter (fun i => i == 0 || i + 2 == n)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset : ((List.range n).filter (fun i => i == 0 || i + 2 == n)).toFinset = ({0, n - 2} : Finset ℕ) := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | hx2⟩
      · left; rfl
      · right; omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
  rw [hset, Finset.card_pair (by omega)]

theorem factor_gapCount_ge_three (n : ℕ) (hn : 2 < n) :
    (factor n (by omega)).gapCount = n - 2 := by
  have hhit := factor_hitCount_ge_three n hn
  have hsum : (factor n (by omega)).hitCount + (factor n (by omega)).gapCount = n := by
    unfold hitCount gapCount factor
    have h1 : ∀ l : List ℕ,
        (l.map (fun i => if i == 0 || i + 2 == n then BeatDialytika.hit else BeatDialytika.complexRest)).count
          BeatDialytika.hit +
        (l.map (fun i => if i == 0 || i + 2 == n then BeatDialytika.hit else BeatDialytika.complexRest)).count
          BeatDialytika.complexRest = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.length_cons]
        split_ifs
        · rw [List.count_cons_self, List.count_cons_of_ne (by decide)]
          omega
        · rw [List.count_cons_of_ne (by decide), List.count_cons_self]
          omega
    simpa [List.length_range] using h1 (List.range n)
  omega

/-- Whether `left` already covers every hit of `right` over `lcm(left.period, right.period)`. -/
def covers (left right : OstinatoDialytika) : Bool :=
  let span := Nat.lcm left.period right.period
  (List.range span).all (fun i =>
    BeatDialytika.fold_twin (left.beatAt0 i) (right.beatAt0 i) == left.beatAt0 i)

/-- `ostinato-dialytika-decompose-right`: find least common factor
`2 ≤ d < incoming.period` dividing both periods such that BOTH `factor d`
and the cofactor `factor (incoming.period / d)` are already covered by `object`. -/
def decomposeRightPair (object incoming : OstinatoDialytika) : Option (OstinatoDialytika × ℕ) :=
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

def decomposeRight (object incoming : OstinatoDialytika) : OstinatoDialytika :=
  match decomposeRightPair object incoming with
  | some (unit, _) => unit
  | none => incoming

/-- Reduce a raw `span`-length cycle to its shortest repeating period `p ∣ span`. -/
def fromCycle (beats : List BeatDialytika) (nonempty : 0 < beats.length) (rank : ℕ) :
    OstinatoDialytika :=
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

/-- `ostinato-dialytika-fold-left`: decompose `incoming`, tile across `lcm`,
fold pairwise via `BeatDialytika.fold_twin`, tally gap counts, and reduce to
minimal repeating period. -/
def foldLeft (object incoming : OstinatoDialytika) : OstinatoDialytika × Ostinato.FoldStats :=
  let unit := decomposeRight object incoming
  let l := object.period
  let r := unit.period
  let span := Nat.lcm l r
  let subdivisions := span / l
  let spanPos : 0 < span := Nat.lcm_pos object.nonempty unit.nonempty
  let rawBeats := (List.range span).map (fun i =>
    BeatDialytika.fold_twin (object.beatAt0 i) (unit.beatAt0 i))
  let copiedGaps := (List.range span).countP (fun i =>
    object.beatAt0 i == BeatDialytika.complexRest)
  let gapsCreated := copiedGaps - copiedGaps / subdivisions
  let gapsFilled := (List.range span).countP (fun i =>
    object.beatAt0 i == BeatDialytika.complexRest &&
    BeatDialytika.fold_twin (object.beatAt0 i) (unit.beatAt0 i) == BeatDialytika.hit)
  let netGaps : ℤ := (gapsCreated : ℤ) - (gapsFilled : ℤ)
  let rank := max object.largestFoldedRank incoming.period
  let result := fromCycle rawBeats (by simp [rawBeats]; exact spanPos) rank
  (result, ⟨subdivisions, gapsCreated, gapsFilled, netGaps⟩)

/-! ## Exact Cycle / Fold Beat Semantics and Decomposition Preservation -/

theorem beatAt0_mod_dvd (o : OstinatoDialytika) {m : ℕ} (hm : o.period ∣ m) (i : ℕ) :
    o.beatAt0 (i % m) = o.beatAt0 i := by
  unfold beatAt0
  have hmod : (i % m) % o.period = i % o.period := Nat.mod_mod_of_dvd i hm
  congr 1

theorem obs7_beat_succ_period_eq_one (o : OstinatoDialytika) :
    o.beatAt (o.period + 1) = o.beatAt 1 := by
  unfold beatAt beatAt0
  simp [Nat.mod_self]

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
    have hcomm : l[k + p]'hk = l[p + k]'(by omega) := by congr 1; omega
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

theorem fromCycle_beatAt0 (beats : List BeatDialytika) (hne : 0 < beats.length) (rank i : ℕ) :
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
    have hget_per := getElem_periodic_of_drop_eq_take beats p hp_pos hp_le
      (by simpa using heq_list) (i % beats.length) (Nat.mod_lt i hne)
    have hmod_mod : (i % beats.length) % p = i % p := Nat.mod_mod_of_dvd i hdvd
    simp only [h, Option.getD_some, List.length_take, Nat.min_eq_left hp_le]
    rw [hget_per]
    congr 1
    exact hmod_mod.symm

theorem foldLeft_beatAt0 (object incoming : OstinatoDialytika) (i : ℕ) :
    (foldLeft object incoming).1.beatAt0 i =
      BeatDialytika.fold_twin (object.beatAt0 i) ((decomposeRight object incoming).beatAt0 i) := by
  unfold foldLeft
  dsimp only
  set unit := decomposeRight object incoming
  set span := Nat.lcm object.period unit.period
  have hspanPos : 0 < span := Nat.lcm_pos object.nonempty unit.nonempty
  set rawBeats := (List.range span).map (fun j =>
    BeatDialytika.fold_twin (object.beatAt0 j) (unit.beatAt0 j))
  have hlen : rawBeats.length = span := by simp [rawBeats]
  rw [fromCycle_beatAt0]
  have hget : rawBeats[i % rawBeats.length]'(Nat.mod_lt i (by simp [rawBeats]; exact hspanPos)) =
      BeatDialytika.fold_twin (object.beatAt0 (i % span)) (unit.beatAt0 (i % span)) := by
    simp only [rawBeats, List.getElem_map, List.getElem_range]
    congr 2 <;> simp
  rw [hget, beatAt0_mod_dvd object (Nat.dvd_lcm_left _ _) i,
    beatAt0_mod_dvd unit (Nat.dvd_lcm_right _ _) i]

theorem foldLeft_beatAt (object incoming : OstinatoDialytika) (t : ℕ) :
    (foldLeft object incoming).1.beatAt t =
      BeatDialytika.fold_twin (object.beatAt t) ((decomposeRight object incoming).beatAt t) :=
  foldLeft_beatAt0 object incoming (t - 1)

theorem obs7_decompose_preserves_object_beats (object unit : OstinatoDialytika)
    (hcov : object.covers unit = true) (i : ℕ) :
    BeatDialytika.fold_twin (object.beatAt0 i) (unit.beatAt0 i) = object.beatAt0 i := by
  let span := Nat.lcm object.period unit.period
  have hspanPos : 0 < span := Nat.lcm_pos object.nonempty unit.nonempty
  unfold covers at hcov
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hcov
  have hsat := hcov (i % span) (Nat.mod_lt i hspanPos)
  rwa [beatAt0_mod_dvd object (Nat.dvd_lcm_left _ _) i,
    beatAt0_mod_dvd unit (Nat.dvd_lcm_right _ _) i] at hsat

theorem decomposeRightPair_some_spec (object incoming unit : OstinatoDialytika) (q : ℕ)
    (hdec : decomposeRightPair object incoming = some (unit, q)) :
    object.covers unit = true ∧
      ∃ hq : 1 < q, q = incoming.period / unit.period ∧ object.covers (factor q hq) = true := by
  unfold decomposeRightPair at hdec
  dsimp only at hdec
  cases hfind : ((List.range incoming.period).drop 2).find?
      (fun d => object.period % d == 0 && incoming.period % d == 0) with
  | none => simp [hfind] at hdec
  | some d =>
    simp only [hfind] at hdec
    by_cases hd : 1 < d
    · simp only [hd, ↓reduceDIte] at hdec
      by_cases hq : 1 < incoming.period / d
      · simp only [hq, ↓reduceDIte] at hdec
        by_cases hcov : (object.covers (factor d hd) &&
            object.covers (factor (incoming.period / d) hq) &&
            ((if hr : 1 < incoming.period then incoming == factor incoming.period hr else false) ||
              object.covers incoming)) = true
        · rw [if_pos hcov] at hdec
          injection hdec with hpair
          have hunit : unit = factor d hd := (Prod.ext_iff.mp hpair).1.symm
          have hqeq : q = incoming.period / d := (Prod.ext_iff.mp hpair).2.symm
          subst hunit hqeq
          simp only [Bool.and_eq_true] at hcov
          exact ⟨hcov.1.1, hq, by rw [factor_period d hd], hcov.1.2⟩
        · rw [if_neg hcov] at hdec
          contradiction
      · simp [hq] at hdec
    · simp [hd] at hdec

theorem decomposeRight_covers_of_some (object incoming unit : OstinatoDialytika) (q : ℕ)
    (hdec : decomposeRightPair object incoming = some (unit, q)) :
    decomposeRight object incoming = unit ∧ object.covers unit = true := by
  refine ⟨?_, (decomposeRightPair_some_spec object incoming unit q hdec).1⟩
  unfold decomposeRight
  simp [hdec]

theorem obs7_decomposeRight_preserves_object_beats (object incoming unit : OstinatoDialytika)
    (q : ℕ) (hdec : decomposeRightPair object incoming = some (unit, q)) (t : ℕ) :
    (foldLeft object incoming).1.beatAt t = object.beatAt t := by
  rcases decomposeRight_covers_of_some object incoming unit q hdec with ⟨hunit, hcov⟩
  unfold beatAt
  rw [foldLeft_beatAt0, hunit]
  exact obs7_decompose_preserves_object_beats object unit hcov (t - 1)

end OstinatoDialytika

end Core
