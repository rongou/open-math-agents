import OMAStatements.S_mo_230242
import Mathlib

namespace OMA.W2656

def invSeq {R : Type} [CommRing R] (w : ℕ → R) : ℕ → R
  | 0 => 1
  | k + 1 => -∑ i ∈ Finset.range (k + 1), w (i + 1) * invSeq w (k - i)

lemma invSeq_zero {R : Type} [CommRing R] (w : ℕ → R) : invSeq w 0 = 1 := by
  simp [invSeq]

lemma invSeq_conv {R : Type} [CommRing R] (w : ℕ → R) (hw0 : w 0 = 1) :
    ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * invSeq w (k - i) = 0 := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, hw0, one_mul, Nat.succ_sub_succ_eq_sub]
  rw [invSeq]
  ring

lemma step {R : Type} [CommRing R] (a b : ℕ → R) (ha0 : a 0 = 1)
    (hconv : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), a i * b (k - i) = 0) (m : ℕ) :
    b (m + 1) = -∑ i ∈ Finset.range (m + 1), a (i + 1) * b (m - i) := by
  have h1 := hconv (m + 1) (Nat.succ_pos m)
  rw [Finset.sum_range_succ'] at h1
  simp only [Nat.sub_zero, ha0, one_mul, Nat.succ_sub_succ_eq_sub] at h1
  linear_combination h1

lemma invSeq_unique {R : Type} [CommRing R] (w f g : ℕ → R) (hw0 : w 0 = 1)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hf : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * f (k - i) = 0)
    (hg : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * g (k - i) = 0) :
    f = g := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [hf0, hg0]
    | succ m =>
      rw [step w f hw0 hf m, step w g hw0 hg m]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih (m - i) (by omega)]

lemma mem_closure_of_conv {R : Type} [CommRing R] (a b : ℕ → R)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hconv : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), a i * b (k - i) = 0) :
    ∀ k : ℕ, b k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = a i} := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [hb0]
      exact Subring.one_mem _
    | succ m =>
      rw [step a b ha0 hconv m]
      apply Subring.neg_mem
      apply Subring.sum_mem
      intro i hi
      rw [Finset.mem_range] at hi
      apply Subring.mul_mem
      · exact Subring.subset_closure ⟨i + 1, by omega, by omega, rfl⟩
      · refine Subring.closure_mono ?_ (ih (m - i) (by omega))
        rintro x ⟨j, h1, h2, rfl⟩
        exact ⟨j, h1, by omega, rfl⟩

lemma conv_symm {R : Type} [CommRing R] (a b : ℕ → R) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), b i * a (k - i) =
    ∑ i ∈ Finset.range (k + 1), a i * b (k - i) := by
  rw [← Finset.sum_range_reflect (fun i => a i * b (k - i)) (k + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, mul_comm]

lemma mem_closure_fin {R : Type} [CommRing R] (a b : ℕ → R)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hconv : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), a i * b (k - i) = 0)
    (n : ℕ) (hn : ∀ i, n < i → a i = 0) (k : ℕ) :
    b k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = a i} := by
  have h := mem_closure_of_conv a b ha0 hb0 hconv k
  refine (Subring.closure_le.mpr ?_) h
  rintro x ⟨j, h1, h2, rfl⟩
  by_cases hj : j ≤ n
  · exact Subring.subset_closure ⟨j, h1, hj, rfl⟩
  · rw [hn j (by omega)]
    exact Subring.zero_mem _

lemma mk_mul_one {R : Type} [CommRing R] (a b : ℕ → R) (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hconv : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), a i * b (k - i) = 0) :
    PowerSeries.mk a * PowerSeries.mk b = 1 := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ha0, hb0]
  · rw [hconv k hk, if_neg (by omega)]

lemma mk_mul {R : Type} [CommRing R] (a b : ℕ → R) :
    PowerSeries.mk a * PowerSeries.mk b =
      PowerSeries.mk (fun k => ∑ i ∈ Finset.range (k + 1), a i * b (k - i)) := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]

end OMA.W2656

open OMA.W2656 in
theorem OMA.solution : type_of% @OMA.S_mo_230242.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ w hw0
    refine ⟨invSeq w, ⟨invSeq_zero w, invSeq_conv w hw0⟩, ?_⟩
    intro g ⟨hg0, hg⟩
    exact invSeq_unique w g (invSeq w) hw0 hg0 (invSeq_zero w) hg (invSeq_conv w hw0)
  · intro R _ w wbar hw0 hb0 hconv
    have hconv' : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), wbar i * w (k - i) = 0 := by
      intro k hk
      rw [conv_symm]
      exact hconv k hk
    refine ⟨mem_closure_of_conv w wbar hw0 hb0 hconv,
      mem_closure_of_conv wbar w hb0 hw0 hconv', ?_⟩
    intro n m hn hm
    have e1 : Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
          Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} := by
      apply le_antisymm
      · rw [Subring.closure_le]
        rintro x ⟨i, -, -, rfl⟩
        exact mem_closure_fin wbar w hb0 hw0 hconv' m hm i
      · rw [Subring.closure_le]
        rintro x ⟨i, -, -, rfl⟩
        exact mem_closure_fin w wbar hw0 hb0 hconv n hn i
    refine ⟨e1, ?_⟩
    apply le_antisymm
    · exact Subring.closure_mono Set.subset_union_left
    · rw [Subring.closure_le]
      rintro x (hx | hx)
      · exact Subring.subset_closure hx
      · rw [e1]
        exact Subring.subset_closure hx
  · intro R _ n m w wbar hw0 hb0 hn hconv
    constructor
    · intro h j hj _
      exact h j (by omega)
    · intro h j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj
        by_cases hjn : j ≤ m + n
        · exact h j (by omega) hjn
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          rw [step w wbar hw0 hconv t]
          rw [neg_eq_zero]
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hin : n < i + 1
          · rw [hn _ hin, zero_mul]
          · rw [ih (t - i) (by omega) (by omega), mul_zero]
  · intro R _ w₁ wbar₁ w₂ wbar₂ h1 hb1 h2 hb2 hc1 hc2
    refine ⟨by simp [h1, h2], by simp [hb1, hb2], ?_⟩
    intro k hk
    have e : (PowerSeries.mk w₁ * PowerSeries.mk w₂) *
        (PowerSeries.mk wbar₁ * PowerSeries.mk wbar₂) = 1 := by
      have a1 := mk_mul_one w₁ wbar₁ h1 hb1 hc1
      have a2 := mk_mul_one w₂ wbar₂ h2 hb2 hc2
      calc (PowerSeries.mk w₁ * PowerSeries.mk w₂) *
        (PowerSeries.mk wbar₁ * PowerSeries.mk wbar₂)
          = (PowerSeries.mk w₁ * PowerSeries.mk wbar₁) *
            (PowerSeries.mk w₂ * PowerSeries.mk wbar₂) := by ring
        _ = 1 := by rw [a1, a2, mul_one]
    rw [mk_mul, mk_mul, mk_mul] at e
    have e2 := congrArg (PowerSeries.coeff k) e
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg (by omega)] at e2
    exact e2
  · intro R _ x k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
    ring
