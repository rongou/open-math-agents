import OMAStatements.S_mo_134972
import Mathlib

open Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_mo_134972.main := by
  intro V _ _ A hA _ _
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    cases i <;> cases j <;>
      simp [OMA.S_mo_134972.weights, transpose_apply, hA.apply, eq_comm]
  · ext i j
    simp only [submatrix_apply, OMA.S_mo_134972.laplacian, Option.some.injEq]
    split_ifs with h
    · subst h
      rw [Fintype.sum_option]
      simp only [OMA.S_mo_134972.weights]
      have : ∀ k, (if i = k then (0:ℝ) else -A i k) = -A i k + (if i = k then A i k else 0) := by
        intro k; split_ifs with hk <;> simp [hk]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_neg_distrib]
      ring
    · simp [OMA.S_mo_134972.weights, h]
  · intro hdet i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [adjugate_apply, det_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    split_ifs with h
    · congr 1
      rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
      rw [h, updateRow_self, Pi.single_eq_same, one_mul]
      refine Finset.prod_congr rfl (fun k hk => ?_)
      rw [updateRow_ne (by rw [← h]; exact σ.injective.ne (Finset.ne_of_mem_erase hk))]
    · have : ∏ k, updateRow A j (Pi.single i (1:ℝ)) (σ k) k = 0 := by
        apply Finset.prod_eq_zero (mem_univ (σ.symm j))
        rw [Equiv.apply_symm_apply, updateRow_self, Pi.single_apply, if_neg]
        intro hc; apply h; rw [← hc]; simp
      rw [this, smul_zero]


