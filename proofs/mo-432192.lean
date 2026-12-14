import OMAStatements.S_mo_432192
open OMA.S_mo_432192 PowerSeries Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_432192.main := by
  intro R _ f g u hf hu hg n
  classical
  let A : Matrix (Fin (n+1)) (Fin (n+1)) R := fun i j => coeff j.val (f ^ i.val)
  obtain ⟨q, hq⟩ := X_dvd_iff.mpr hf
  have l (i j : ℕ) (h : j < i) : coeff j (f ^ i) = 0 := by
    rw [hq, mul_pow, coeff_X_pow_mul']; simp [Nat.not_le.mpr h]
  have d (i : ℕ) : coeff i (f ^ i) = (u : R)^i := by
    rw [hq, mul_pow, coeff_X_pow_mul']; simp
    rw [hq, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff] at hu
    rw [hu]
  have e : A.det = (u : R) ^ (∑ i : Fin (n+1), i.val) := by
    rw [det_of_upperTriangular, ← prod_pow_eq_pow_sum]
    · exact prod_congr rfl (fun i _ => d i)
    · intro i j h
      exact l _ _ h
  have r (j : Fin (n+1)) : coeff j.val (X : PowerSeries R) = ∑ i : Fin (n+1), coeff i.val g * A i j := by
    rw [← hg]
    change MvPowerSeries.coeff _ (subst f g) = _
    rw [coeff_subst (HasSubst.of_constantCoeff_zero hf)]
    change (∑ᶠ i : ℕ, coeff i g * coeff j.val (f ^ i)) = ∑ i : Fin (n+1), coeff i.val g * coeff j.val (f ^ i.val)
    rw [Fin.sum_univ_eq_sum_range (fun i => coeff i g * coeff j.val (f ^ i))]
    apply finsum_eq_sum_of_support_subset
    intro i hi
    simp only [mem_coe, mem_range]
    by_contra! h
    exact hi (by simp [l i j (by omega)])
  have a : (board f n).det = coeff n g * A.det := by
    unfold board
    simp_rw [← coeff_pow]
    change (A.updateRow _ _).det = _
    rw [show (fun j : Fin (n+1) => coeff j.val (X : PowerSeries R)) = ∑ i : Fin (n+1), coeff i.val g • A i from by ext j; simpa [Finset.sum_apply] using r j]
    exact det_updateRow_sum A _ _
  rw [← det_apply, a, e, mul_left_comm, ← mul_pow]
  simp
