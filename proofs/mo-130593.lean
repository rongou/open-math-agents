import OMAStatements.S_mo_130593
open Finset

open OMA.S_mo_130593

private theorem batchSum (m t : ℕ) :
    (∑ A : Finset (Fin m), PowerSeries.monomial A.card (if A.card < t then 1 else 0 : ℕ)) =
    batch m t := by
  ext n
  classical
  simp only [batch, map_sum, PowerSeries.coeff_monomial]
  have same : (univ.filter fun A : Finset (Fin m) => n = A.card) =
      univ.powersetCard n := by ext A; simp [eq_comm]
  trans ∑ A : Finset (Fin m), if n = A.card then (if n < t then 1 else 0) else 0
  · apply sum_congr rfl
    intro A _
    by_cases h : n = A.card <;> simp [h]
  by_cases h : n < t
  · simp [h, same, card_powersetCard]
  · simp [h, sum_ite_eq, mem_range]

private theorem layoutCoeff (b m k t : ℕ) : layouts b m k t =
    PowerSeries.coeff k ((batch m t)^b) := by
  classical
  rw [← batchSum, sum_pow', Fintype.piFinset_univ]
  simp only [map_sum, PowerSeries.prod_monomial, PowerSeries.coeff_monomial]
  unfold layouts
  apply sum_congr rfl
  intro x _
  by_cases h : (∑ i, (x i).card) = k <;> by_cases h' : ∀ i, (x i).card < t
  · simp [h,h']
  · obtain ⟨i,hi⟩ := not_forall.mp h'
    simp only [h, if_true, h', and_false, if_false]
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  · simp [h, Ne.symm h]
  · simp [h, Ne.symm h]

private theorem fullBatch (m : ℕ) : batch m (m+1) = (1 + PowerSeries.X)^m := by
  rw [add_comm (1 : PowerSeries ℕ), add_pow]
  unfold batch
  apply sum_congr rfl
  intro j _
  simp [PowerSeries.monomial_eq_C_mul_X_pow, mul_comm]

private theorem weighted (m t z : ℕ) :
    (∑ A : Finset (Fin m), if A.card < t then z^A.card else 0) =
    ∑ j ∈ range t, m.choose j * z^j := by
  classical
  calc
    _ = ∑ A : Finset (Fin m), ∑ j ∈ range t, if j = A.card then z^j else 0 := by
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      have same : (univ.filter fun A : Finset (Fin m) => j = A.card) =
          univ.powersetCard j := by ext A; simp [eq_comm]
      rw [← sum_filter, sum_const, same]
      simp [card_powersetCard]

theorem OMA.solution : type_of% @OMA.S_mo_130593.main := by
  intro b m k t _ hk
  constructor
  · rw [layoutCoeff, layoutCoeff, fullBatch, ← pow_mul, mul_comm m b, ← fullBatch]
    unfold batch
    simp [map_sum, PowerSeries.coeff_monomial, sum_ite_eq, Nat.lt_succ_of_le hk]
  · intro z
    rw [← weighted, sum_pow', Fintype.piFinset_univ]
    unfold layouts
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    split_ifs with h
    · obtain ⟨hs,ht⟩ := h
      simp [ht, ← prod_pow_eq_pow_sum, ← hs]
    · simp
