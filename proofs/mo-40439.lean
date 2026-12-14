import OMAStatements.S_mo_40439
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open OMA.S_mo_40439

private theorem primeProduct_ne_zero {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p) (a : Q → ℕ) : primeProduct Q a ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (hQ _ p.prop).ne_zero

private theorem factorization_primeProduct {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p) (a : Q → ℕ) (q : ℕ) :
    (primeProduct Q a).factorization q = if h : q ∈ Q then a ⟨q, h⟩ else 0 := by
  classical
  unfold primeProduct
  rw [Nat.factorization_prod_apply (fun p _ ↦ pow_ne_zero _ (hQ _ p.prop).ne_zero)]
  by_cases h : q ∈ Q
  · rw [dif_pos h, Finset.sum_eq_single (⟨q, h⟩ : Q)]
    · exact Nat.factorization_pow_self (hQ _ h)
    · intro p _ hp
      have hne : p.val ≠ q := fun h' ↦ hp (Subtype.ext h')
      simp [(hQ _ p.prop).factorization_pow, hne]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro p _
    have hne : p.val ≠ q := fun h' ↦ h (h' ▸ p.prop)
    simp [(hQ _ p.prop).factorization_pow, hne]

private theorem primeProduct_mem_factoredNumbers {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p) (a : Q → ℕ) :
    primeProduct Q a ∈ Nat.factoredNumbers Q := by
  apply Nat.mem_factoredNumbers_of_primeFactors_subset (primeProduct_ne_zero hQ a)
  intro p hp
  by_contra h
  have hz := factorization_primeProduct hQ a p
  rw [dif_neg h] at hz
  exact (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)) hz

private theorem primeProduct_factorization {Q : Finset ℕ} {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers Q) :
    primeProduct Q (fun p ↦ n.factorization p.val) = n := by
  calc
    primeProduct Q (fun p ↦ n.factorization p.val) = ∏ p ∈ Q, p ^ n.factorization p :=
      Finset.prod_coe_sort Q (fun p : ℕ ↦ p ^ n.factorization p)
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      symm
      apply Finset.prod_subset (Nat.primeFactors_subset_of_mem_factoredNumbers hn)
      intro p _ hp
      rw [show n.factorization p = 0 from Finsupp.notMem_support_iff.mp hp, pow_zero]
    _ = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self hn.1

private theorem valuation_lt_bitLength {k n p : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) (hbound : n < upper k) :
    n.factorization p < k + 1 := by
  have hpow : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hle : 2 ^ n.factorization p ≤ n :=
    (Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpow)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hle.trans_lt hbound)

private theorem target_mem {k S n : ℕ} :
    n ∈ targets k S ↔
      (2 ^ k ≤ n ∧ n < upper k) ∧ n ∈ Nat.factoredNumbers (Nat.primesLE S) := by
  simp [targets]

private theorem sampleValue_smooth (k S : ℕ) (e : PrimeUpTo S → Fin (k + 2)) :
    sampleValue k S e ∈ Nat.factoredNumbers (Nat.primesLE S) :=
  primeProduct_mem_factoredNumbers (fun _ ↦ Nat.prime_of_mem_primesLE) _

private theorem sampleValue_factorization (k S : ℕ) (e : PrimeUpTo S → Fin (k + 2))
    (p : PrimeUpTo S) :
    (sampleValue k S e).factorization p.val = (e p).val := by
  unfold sampleValue
  rw [factorization_primeProduct (fun _ ↦ Nat.prime_of_mem_primesLE), dif_pos p.prop]

private theorem sampleValue_injective (k S : ℕ) :
    Function.Injective (sampleValue k S) := by
  intro e f h
  funext p
  apply Fin.ext
  rw [← sampleValue_factorization k S e p, ← sampleValue_factorization k S f p, h]

private theorem target_has_sample {k S n : ℕ} (hn : n ∈ targets k S) :
    ∃ e, sampleValue k S e = n := by
  obtain ⟨hinterval, hsmooth⟩ := target_mem.mp hn
  let e : PrimeUpTo S → Fin (k + 2) := fun p ↦
    ⟨n.factorization p.val,
      (valuation_lt_bitLength (Nat.prime_of_mem_primesLE p.prop) hsmooth.1
        hinterval.2).trans_le (Nat.le_succ _)⟩
  exact ⟨e, primeProduct_factorization hsmooth⟩

private theorem continuation_pos (α : ℝ) {p : ℕ} (hp : p.Prime) :
    0 < continuation α p :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _

private theorem continuation_lt_one {α : ℝ} (hα : 0 < α) {p : ℕ} (hp : p.Prime) :
    continuation α p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hα)

private theorem geometricWeight_nonneg {b : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (e : Fin (b + 1)) : 0 ≤ geometricWeight b r e := by
  unfold geometricWeight
  exact mul_nonneg (pow_nonneg hr _) (by split <;> linarith)

private theorem sum_geometricWeight (b : ℕ) (r : ℝ) :
    (∑ e, geometricWeight b r e) = 1 := by
  rw [Fin.sum_univ_castSucc]
  change (∑ e : Fin b, r ^ e.val * (if e.val < b then 1 - r else 1)) +
    r ^ b * (if b < b then 1 - r else 1) = 1
  simp only [Fin.is_lt, if_true, lt_irrefl, if_false, mul_one]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range, geom_sum_mul_neg]
  ring

private theorem markPathWeight_eq (q : ℝ) (failures : ℕ) (marks : List Bool) :
    markPathWeight q failures marks =
      (1 - q) ^ failures * (marks.map (fun mark ↦ if mark then q else 1 - q)).prod := by
  induction marks generalizing failures with
  | nil => simp [markPathWeight]
  | cons mark marks ih =>
    cases mark <;> simp [markPathWeight, ih, pow_succ, mul_assoc]

private theorem thinnedWeight_eq (b : ℕ) (q r : ℝ) (hq : 0 < q) (e : Fin (b + 2)) :
    thinnedWeight b q r e = geometricWeight (b + 1) r e := by
  have hqr : q * (r / q) = r := by field_simp
  refine Fin.cases ?_ (fun j ↦ ?_) e
  · simp only [thinnedWeight, Fin.cases_zero, geometricWeight, Fin.val_zero, pow_zero,
      Nat.zero_lt_succ, if_true, one_mul]
    rw [mul_sub, hqr]
    ring
  · simp only [thinnedWeight, Fin.cases_succ, geometricWeight, Fin.val_succ, Nat.add_lt_add_iff_right,
      pow_succ, hqr]
    ring

private theorem sum_proposal (k S : ℕ) (α : ℝ) : (∑ e, proposal k S α e) = 1 := by
  unfold proposal
  rw [← Fintype.prod_sum]
  simp [sum_geometricWeight]

private theorem trialWeight_bounds {k S : ℕ} {α : ℝ} (hα : 0 < α)
    (e : PrimeUpTo S → Fin (k + 2)) :
    0 ≤ trialWeight k S α e ∧ trialWeight k S α e ≤ proposal k S α e := by
  have hp : 0 ≤ proposal k S α e := Finset.prod_nonneg fun p _ ↦
    geometricWeight_nonneg (continuation_pos α (Nat.prime_of_mem_primesLE p.prop)).le
      (continuation_lt_one hα (Nat.prime_of_mem_primesLE p.prop)).le _
  unfold trialWeight
  split_ifs with h
  · have hU : (0 : ℝ) < upper k := by exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) (k + 1))
    have hbase : (0 : ℝ) ≤ (sampleValue k S e : ℝ) / upper k :=
      div_nonneg (Nat.cast_nonneg _) hU.le
    have hbase' : (sampleValue k S e : ℝ) / upper k ≤ 1 :=
      (div_le_one hU).mpr (by exact_mod_cast h.2.le)
    exact ⟨mul_nonneg hp (Real.rpow_nonneg hbase _),
      mul_le_of_le_one_right hp (Real.rpow_le_one hbase hbase' hα.le)⟩
  · exact ⟨le_rfl, hp⟩

private theorem unitWeight_pos {k S : ℕ} {α : ℝ} (hα : 0 < α) :
    0 < unitWeight k S α := by
  unfold unitWeight
  apply mul_pos
  · exact Finset.prod_pos fun p _ ↦
      sub_pos.mpr (continuation_lt_one hα (Nat.prime_of_mem_primesLE p.prop))
  · exact Real.rpow_pos_of_pos
      (by exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) (k + 1))) _

private theorem accepted_trialWeight {k S : ℕ} (α : ℝ) (e : PrimeUpTo S → Fin (k + 2))
    (h : 2 ^ k ≤ sampleValue k S e ∧ sampleValue k S e < upper k) :
    trialWeight k S α e = unitWeight k S α := by
  have hn : 0 < sampleValue k S e := Nat.pos_of_ne_zero (sampleValue_smooth k S e).1
  have hnR : (0 : ℝ) < sampleValue k S e := by exact_mod_cast hn
  have hU : (0 : ℝ) ≤ upper k := Nat.cast_nonneg _
  have hsmall (p : PrimeUpTo S) : (e p).val < k + 1 := by
    rw [← sampleValue_factorization k S e p]
    exact valuation_lt_bitLength (Nat.prime_of_mem_primesLE p.prop) hn.ne' h.2
  unfold trialWeight proposal unitWeight
  rw [if_pos h]
  simp only [geometricWeight, hsmall, if_true, Finset.prod_mul_distrib]
  have hpow : (∏ p : PrimeUpTo S, continuation α p.val ^ (e p).val) =
      (sampleValue k S e : ℝ) ^ (-α) := by
    simp only [continuation]
    calc
      _ = ∏ p : PrimeUpTo S, ((p.val : ℝ) ^ (e p).val) ^ (-α) := by
        apply Finset.prod_congr rfl
        intro p _
        have hp : (0 : ℝ) ≤ p.val := Nat.cast_nonneg _
        rw [← Real.rpow_natCast ((p.val : ℝ) ^ (-α)), ← Real.rpow_mul hp,
          ← Real.rpow_natCast (p.val : ℝ), ← Real.rpow_mul hp, mul_comm]
      _ = _ := by
        rw [Real.finsetProd_rpow _ _ (fun p _ ↦ pow_nonneg (Nat.cast_nonneg p.val) _) _]
        simp [sampleValue, primeProduct, Nat.cast_prod]
  rw [hpow, Real.div_rpow hnR.le hU, Real.rpow_neg hnR.le, Real.rpow_neg hU]
  have hpow_ne : (sampleValue k S e : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hnR α).ne'
  field_simp

open scoped Classical in
private theorem eventWeight_eq {k S : ℕ} (α : ℝ) (E : ℕ → Prop) :
    eventWeight k S α E = ((targets k S).filter E).card * unitWeight k S α := by
  classical
  let good := Finset.univ.filter fun e : PrimeUpTo S → Fin (k + 2) ↦
    sampleValue k S e ∈ (targets k S).filter E
  have hcard : good.card = ((targets k S).filter E).card := by
    apply Finset.card_nbij (sampleValue k S)
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · exact (sampleValue_injective k S).injOn
    · intro n hn
      obtain ⟨e, he⟩ := target_has_sample (Finset.mem_filter.mp hn).1
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hn⟩, he⟩
  have hpoint (e : PrimeUpTo S → Fin (k + 2)) :
      (if E (sampleValue k S e) then trialWeight k S α e else 0) =
        if sampleValue k S e ∈ (targets k S).filter E then unitWeight k S α else 0 := by
    simp only [Finset.mem_filter, target_mem]
    by_cases hE : E (sampleValue k S e)
    · simp only [hE, and_true, if_true, sampleValue_smooth, and_true]
      split_ifs with hi
      · exact accepted_trialWeight α e hi
      · simp [trialWeight, hi]
    · simp [hE]
  unfold eventWeight
  simp_rw [hpoint]
  rw [← Finset.sum_filter]
  change (∑ _ ∈ good, unitWeight k S α) = _
  simp [hcard]

private def valuations (k : ℕ) (Q : Finset ℕ) (n : ℕ) (p : Q) : Fin (k + 1) :=
  ⟨min k (n.factorization p.val), Nat.lt_succ_of_le (Nat.min_le_left ..)⟩

private theorem cofactorCount_eq {k S : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ Nat.primesLE S) (a : Q → Fin (k + 1)) :
    cofactorCount k S Q a = ((targets k S).filter (fun n ↦ valuations k Q n = a)).card := by
  classical
  let d := primeProduct Q (fun p ↦ (a p).val)
  have hprime (p : ℕ) (hp : p ∈ Q) : p.Prime := Nat.prime_of_mem_primesLE (hQ hp)
  have hd : d ∈ Nat.factoredNumbers Q := primeProduct_mem_factoredNumbers hprime _
  have hds (p : Q) : d.factorization p.val = (a p).val := by
    dsimp only [d]
    rw [factorization_primeProduct hprime, dif_pos p.prop]
  let remaining := (Finset.Ico 1 (upper k)).filter fun m ↦
    m ∈ Nat.factoredNumbers (Nat.primesLE S \ Q) ∧ 2 ^ k ≤ d * m ∧ d * m < upper k
  change remaining.card = _
  apply Finset.card_nbij (d * ·)
  · intro m hm
    obtain ⟨_, hmQ, hinterval⟩ := Finset.mem_filter.mp hm
    have hmul := Nat.mul_mem_factoredNumbers (Nat.factoredNumbers_mono hQ hd)
      (Nat.factoredNumbers_mono Finset.sdiff_subset hmQ)
    refine Finset.mem_filter.mpr ⟨target_mem.mpr ⟨hinterval, hmul⟩, ?_⟩
    funext p
    apply Fin.ext
    have hz : m.factorization p.val = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rw [Nat.support_factorization]
      intro hp
      exact (Finset.mem_sdiff.mp (Nat.primeFactors_subset_of_mem_factoredNumbers hmQ hp)).2 p.prop
    change min k ((d * m).factorization p.val) = (a p).val
    rw [Nat.factorization_mul hd.1 hmQ.1, Finsupp.add_apply, hds, hz, add_zero,
      min_eq_right (Nat.le_of_lt_succ (a p).isLt)]
  · intro m _ n _ heq
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.1) heq
  · intro n hn
    obtain ⟨hn, hv⟩ := Finset.mem_filter.mp hn
    obtain ⟨hinterval, hnsmooth⟩ := target_mem.mp hn
    have hva (p : Q) : n.factorization p.val = (a p).val := by
      have h := congrArg (fun f : Q → Fin (k + 1) ↦ (f p).val) hv
      change min k (n.factorization p.val) = (a p).val at h
      rwa [min_eq_right (Nat.le_of_lt_succ
        (valuation_lt_bitLength (hprime _ p.prop) hnsmooth.1 hinterval.2))] at h
    have hdiv : d ∣ n := by
      apply (Nat.factorization_le_iff_dvd hd.1 hnsmooth.1).mp
      intro p
      by_cases hp : p ∈ Q
      · exact le_of_eq ((hds ⟨p, hp⟩).trans (hva ⟨p, hp⟩).symm)
      · change (primeProduct Q (fun p ↦ (a p).val)).factorization p ≤ n.factorization p
        rw [factorization_primeProduct hprime, dif_neg hp]
        exact Nat.zero_le _
    obtain ⟨m, rfl⟩ := hdiv
    have hm : m ∈ Nat.factoredNumbers (Nat.primesLE S) :=
      Nat.mem_factoredNumbers_of_dvd hnsmooth (dvd_mul_left m d)
    have hmQ : m ∈ Nat.factoredNumbers (Nat.primesLE S \ Q) := by
      apply Nat.mem_factoredNumbers_of_primeFactors_subset hm.1
      intro p hp
      refine Finset.mem_sdiff.mpr ⟨Nat.primeFactors_subset_of_mem_factoredNumbers hm hp, ?_⟩
      intro hpQ
      have hv' := hva ⟨p, hpQ⟩
      rw [Nat.factorization_mul hd.1 hm.1, Finsupp.add_apply, hds ⟨p, hpQ⟩] at hv'
      change (a ⟨p, hpQ⟩).val + m.factorization p = (a ⟨p, hpQ⟩).val at hv'
      have hzero : m.factorization p = 0 :=
        Nat.add_left_cancel (hv'.trans (Nat.add_zero _).symm)
      exact (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)) hzero
    have hmle : m ≤ d * m := Nat.le_of_dvd (Nat.pos_of_ne_zero hnsmooth.1) (dvd_mul_left m d)
    exact ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hm.1, hmle.trans_lt hinterval.2⟩, hmQ, hinterval⟩,
      rfl⟩

open scoped Classical in
private theorem valuation_event_card {k S : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ Nat.primesLE S) (F : (Q → Fin (k + 1)) → Prop) :
    (((targets k S).filter (fun n ↦ F (valuations k Q n))).card : ℝ) =
      ∑ a : Q → Fin (k + 1), if F a then (cofactorCount k S Q a : ℝ) else 0 := by
  classical
  let outcomes := (Finset.univ : Finset (Q → Fin (k + 1))).filter F
  have h := Finset.sum_card_fiberwise_eq_card_filter (targets k S) outcomes (valuations k Q)
  simp only [outcomes, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rw [← h, Nat.cast_sum, Finset.sum_filter]
  simp only [cofactorCount_eq hQ]

theorem OMA.solution : type_of% @OMA.S_mo_40439.main := by
  classical
  refine ⟨fun q marks ↦ by simpa using markPathWeight_eq q 0 marks, ?_, ?_⟩
  · intro b q r hq _ _ _ e
    exact thinnedWeight_eq b q r hq e
  intro k S α hα
  have hu : 0 < unitWeight k S α := unitWeight_pos hα
  refine ⟨trialWeight_bounds hα, sum_proposal k S α, hu, eventWeight_eq α, ?_, ?_, ?_, ?_⟩
  · simp only [eventWeight, if_true]
    rw [← sum_proposal k S α]
    exact Finset.sum_le_sum fun e _ ↦ (trialWeight_bounds hα e).2
  · rw [eventWeight_eq α (fun _ ↦ True), Finset.filter_true]
    rw [mul_pos_iff_of_pos_right hu, Nat.cast_pos, Finset.card_pos]
  · intro n hn p hp hSp
    apply Finsupp.notMem_support_iff.mp
    rw [Nat.support_factorization]
    intro hmem
    have h := Nat.primeFactors_subset_of_mem_factoredNumbers (target_mem.mp hn).2 hmem
    exact (not_le_of_gt hSp) (Nat.mem_primesLE.mp h).1
  · intro _
    have hprob (E : ℕ → Prop) :
        eventWeight k S α E / eventWeight k S α (fun _ ↦ True) =
          (((targets k S).filter E).card : ℝ) / (targets k S).card := by
      rw [eventWeight_eq α E, eventWeight_eq α (fun _ ↦ True), Finset.filter_true]
      exact mul_div_mul_right _ _ hu.ne'
    refine ⟨hprob, ?_⟩
    intro Q hQ F
    rw [hprob]
    congr 1
    have hfilter :
        (targets k S).filter (fun n ↦ F (fun p ↦ n.factorization p.val)) =
          (targets k S).filter (fun n ↦ F (fun p ↦ (valuations k Q n p).val)) := by
      apply Finset.filter_congr
      intro n hn
      obtain ⟨hinterval, hsmooth⟩ := target_mem.mp hn
      suffices (fun p : Q ↦ (valuations k Q n p).val) =
          (fun p : Q ↦ n.factorization p.val) by rw [this]
      funext p
      exact min_eq_right (Nat.le_of_lt_succ (valuation_lt_bitLength
        (Nat.prime_of_mem_primesLE (hQ p.prop)) hsmooth.1 hinterval.2))
    rw [hfilter]
    exact valuation_event_card hQ (fun a ↦ F (fun p ↦ (a p).val))
