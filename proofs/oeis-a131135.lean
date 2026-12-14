import OMAStatements.S_oeis_a131135


open OMA.S_oeis_a131135 PowerSeries
noncomputable def Z1 (r : ℚ) : ℚ⟦X⟧ := mk fun n => r ^ n
lemma Z2 (r : ℚ) : (1 - C r * X) * Z1 r = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_one]
  cases n <;> simp [Z1, coeff_zero_X_mul, coeff_succ_X_mul, pow_succ, mul_comm]
lemma Z3 : (derivative (R := ℚ)) (logOf F) * F = derivative (R := ℚ) F := by
  have hc : constantCoeff F = 1 := by simp [F, map_sub, constantCoeff_inv]
  have hG : HasSubst (F - 1) := .of_constantCoeff_zero' (by simp [hc])
  have hM : (1 + X) * Z1 (-1) = 1 := by simpa using Z2 (-1)
  have hS := congrArg (substAlgHom hG) hM
  simp only [map_mul, map_add, map_one, coe_substAlgHom, subst_X hG] at hS
  rw [logOf_eq, derivative_subst hG, show derivative (R := ℚ) (log ℚ) = Z1 (-1) by rw [deriv_log]; simp [Z1], map_sub, derivative_one, sub_zero]
  linear_combination (derivative (R := ℚ) F) * hS
lemma Z4 :
    derivative (R := ℚ) (logOf F) = Z1 1 - C (1 / 2 : ℚ) * Z1 (1 / 2) := by
  let c : ℚ⟦X⟧ := C (1 / 2 : ℚ)
  let U : ℚ⟦X⟧ := 1 - c * X
  let V : ℚ⟦X⟧ := 1 - X
  let D := derivative (R := ℚ) (logOf F)
  have hv : constantCoeff (X - 1 : ℚ⟦X⟧) ≠ 0 := by simp [map_sub]
  have hFV : F * V = U := by
    have h : F * (X - 1) = c * X - 1 := by
      rw [F, mul_assoc, PowerSeries.inv_mul_cancel _ hv, mul_one]
    dsimp [U, V]
    linear_combination -h
  have hDF : derivative (R := ℚ) F * V - F = -c := by
    have h := congrArg (derivative (R := ℚ)) hFV
    dsimp [U, V, c] at h ⊢
    simp only [Derivation.leibniz, map_sub, derivative_X, derivative_one, derivative_C,
      smul_eq_mul] at h
    linear_combination h
  have hc : c + c = 1 := by
    norm_num [c, ← map_add]
  have hD : D * (U * V) = c := by
    dsimp [U, V] at hFV hDF ⊢
    linear_combination (1 - X) ^ 2 * Z3 + (1 - X) * hDF -
      D * (1 - X) * hFV + hFV - hc
  have h1 : V * Z1 1 = 1 := by simpa [V] using Z2 (1 : ℚ)
  have h2 : U * Z1 (1 / 2) = 1 := Z2 (1 / 2)
  have hE : (Z1 1 - c * Z1 (1 / 2)) * (U * V) = c := by
    dsimp [U, V] at h1 h2 ⊢
    linear_combination (1 - c * X) * h1 - c * (1 - X) * h2 - hc
  have hne : U * V ≠ 0 := by
    intro h
    have hcc := congrArg constantCoeff h
    simp [U, V, map_sub] at hcc
  exact mul_right_cancel₀ hne (hD.trans hE.symm)
lemma Z5 (m : ℕ) :
    coeff (m + 1) (logOf F) = (1 - 1 / 2 ^ (m + 1)) / ((m : ℚ) + 1) := by
  have h := coeff_derivative (logOf F) m
  rw [Z4, map_sub, coeff_C_mul] at h
  simp only [Z1, coeff_mk, one_pow] at h
  rw [eq_div_iff (by positivity : (m : ℚ) + 1 ≠ 0), ← h, ← pow_succ', one_div_pow]
theorem OMA.solution : type_of% @OMA.S_oeis_a131135.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [a, Z5 m, Nat.cast_add_one]
