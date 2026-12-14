import OMAStatements.S_mo_476756
import Mathlib

open Polynomial OMA.S_mo_476756
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_476756.main := by
  classical
  intro K _ n S hcard hcond hd
  obtain ⟨c, hc, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let p := fun i => polynomial (S i)
  have deg (i) : (p i).natDegree = n := by simp [p, polynomial, hcard]
  have hz : ∑ i, c i • p i = 0 := by
    ext k
    rw [Polynomial.finset_sum_coeff, Polynomial.coeff_zero]
    by_cases h : k < n+1
    · have hh := congrFun hk (⟨k,h⟩ : Fin (n+1))
      simpa [Matrix.mulVec, dotProduct, Polynomial.coeff_smul, smul_eq_mul, mul_comm, p] using hh
    · apply Finset.sum_eq_zero
      intro i _
      simp [Polynomial.coeff_smul, Polynomial.coeff_eq_zero_of_natDegree_lt (show (p i).natDegree < k by rw [deg]; omega)]
  let t := Finset.univ.filter fun i => c i ≠ 0
  have ht : t.Nonempty := by
    by_contra! he
    apply hc
    funext i
    by_contra h_c; push_neg at h_c
    simp_all [p, t, polynomial]
  let j := t.max' ht
  have hj : c j ≠ 0 := by simpa [t] using t.max'_mem ht
  have later (i) (hi : j < i) : c i = 0 := by
    by_contra hn
    have hm : i ∈ t := by simp [t, hn]
    exact (not_le_of_gt hi) (t.le_max' i hm)
  by_cases h : j = 0
  · rw [Finset.sum_eq_single j] at hz
    · exact (smul_ne_zero hj (monic_prod_X_sub_C id (S j)).ne_zero) hz
    · intro i _ hi
      have hlt : j < i := lt_of_le_of_ne (by simp [h]) (Ne.symm hi)
      simp [later i hlt]
    · simp
  · obtain ⟨a, ha, hall⟩ := hcond j h
    have he := congrArg (Polynomial.eval a) hz
    rw [Polynomial.eval_finset_sum, Polynomial.eval_zero, Finset.sum_eq_single j] at he
    · rw [Polynomial.eval_smul, smul_eq_mul] at he
      apply hj
      apply (mul_eq_zero.mp he).resolve_right
      simpa [p, polynomial, Polynomial.eval_prod, Finset.prod_ne_zero_iff, sub_ne_zero] using (show ∀ b ∈ S j, a ≠ b from fun b hb e => ha (e ▸ hb))
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hl | hl
      · have hm := hall i hl
        simp [p, polynomial, Polynomial.eval_prod, Polynomial.eval_smul, Finset.prod_eq_zero hm]
      · simp [later i hl]
    · simp
