import OMAStatements.S_mo_370501

open PowerSeries OMA.S_mo_370501
open scoped PowerSeries BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_370501.main := by
  intro γ
  let D : ℝ⟦X⟧ := 1 + X ^ 2 * tail γ
  let P : ℝ⟦X⟧ := reciprocalExpansion γ
  have hP : P = X * D⁻¹ := rfl
  have hD0 : D.constantCoeff = 1 := by simp [D]
  have hD1 : D.coeff 1 = 0 := by simp [D, coeff_X_pow_mul']
  have h0 : P.constantCoeff = 0 := by simp [hP]
  have h1 : P.coeff 1 = 1 := by
    rw [hP, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff, constantCoeff_inv, hD0, inv_one]
  have h2 : P.coeff 2 = 0 := by
    rw [hP, coeff_succ_X_mul 1, coeff_inv]
    have hdiag : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := rfl
    simp [hdiag, hD0, hD1]
  let : Invertible (P.coeff 1) := invertibleOfNonzero (h1.trans_ne one_ne_zero)
  let Q := P.substInv
  have hQ0 : Q.coeff 0 = 0 := by simp [Q]
  have hQ1 : Q.coeff 1 = 1 := by simp [Q, invOf_eq_inv, h1]
  have hrec (n : ℕ) : Q.coeff (n + 2) =
      -coeff (n + 2) (P.subst (∑ i : Fin (n + 2), C (Q.coeff i.val) * X ^ i.val)) := by
    simp only [Q, substInv, coeff_mk]
    rw [show n + 2 = (n + 1) + 1 by rfl]
    simp [substInvFun, invOf_eq_inv, h1]
  refine ⟨Q, subst_substInv_right P h0, subst_substInv_left P h0, hQ0, hQ1, ?_, hrec⟩
  rw [hrec 0]
  simp [Fin.sum_univ_two, hQ0, hQ1, h2]
