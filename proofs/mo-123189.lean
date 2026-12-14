import OMAStatements.S_mo_123189

open ProbabilityTheory Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123189.main) := fun h => by
  have hs2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  set a : Fin 2 → ℝ := ![1 / sqrt 2, 1 / sqrt 2] with ha_def
  have ha : ∑ i, a i ^ 2 = 1 := by
    simp only [ha_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, hs2]
    norm_num
  have H := h 2 a ha 2 (by norm_num)
  have hL : (1 : ℝ) / 2 ≤ (∑ ε : Fin 2 → Bool,
      exp (-2 * (∑ i, a i * (if ε i then 1 else -1)) ^ 2)) / 2 ^ 2 := by
    have hne : (![true, false] : Fin 2 → Bool) ≠ ![false, true] := by decide
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun ε : Fin 2 → Bool => exp (-2 * (∑ i, a i * (if ε i then 1 else -1)) ^ 2))
      (Finset.subset_univ {![true, false], ![false, true]}) (fun _ _ _ => (exp_pos _).le)
    have h1 : exp (-2 * (∑ i, a i *
        (if (![true, false] : Fin 2 → Bool) i then 1 else -1)) ^ 2) = 1 := by
      simp [Fin.sum_univ_two, ha_def]
    have h2 : exp (-2 * (∑ i, a i *
        (if (![false, true] : Fin 2 → Bool) i then 1 else -1)) ^ 2) = 1 := by
      simp [Fin.sum_univ_two, ha_def]
    simp only [Finset.sum_pair hne] at hsub
    rw [h1, h2] at hsub
    linarith
  have hR : ∫ z, exp (-2 * z ^ 2) ∂(gaussianReal 0 1) =
      (sqrt (2 * Real.pi))⁻¹ * sqrt (Real.pi / (5 / 2)) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
    have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • exp (-2 * x ^ 2) =
        (sqrt (2 * Real.pi))⁻¹ * exp (-(5 / 2) * x ^ 2) := by
      intro x
      rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← exp_add]
      congr 2
      · simp
      · push_cast; ring
    simp_rw [e]
    rw [MeasureTheory.integral_const_mul, integral_gaussian]
  rw [hR] at H
  have hpi : 0 < Real.pi := pi_pos
  have hsq : ((sqrt (2 * Real.pi))⁻¹ * sqrt (Real.pi / (5 / 2))) ^ 2 = 1 / 5 := by
    rw [mul_pow, inv_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp
  have hnn : 0 ≤ (sqrt (2 * Real.pi))⁻¹ * sqrt (Real.pi / (5 / 2)) := by positivity
  nlinarith

