import OMAStatements.S_mo_445170
open MeasureTheory OMA.S_mo_445170

theorem OMA.solution : type_of% @OMA.S_mo_445170.main := by
  refine ⟨1 + ‖(Complex.I / (2 * (Real.pi : ℂ))) ^ 3 / 8‖ * (64 * (6 * 720)), by positivity, fun μ F r c hr hri hci hc => ?_⟩
  have hd x : ‖c3Density (F x)‖ ≤ (1 + ‖(Complex.I / (2 * (Real.pi : ℂ))) ^ 3 / 8‖ * (64 * (6 * 720))) * r x ^ 3 := by
    have h0 : 0 ≤ r x := (norm_nonneg _).trans (hr x 0 0 0 0)
    rw [c3Density, norm_mul]
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ (64 : ℝ) * (6 * (720 * r x ^ 3))) (norm_nonneg _)).trans (by nlinarith [pow_nonneg h0 3, norm_nonneg ((Complex.I / (2 * (Real.pi : ℂ))) ^ 3 / 8)])
    refine (norm_sum_le_of_le _ (n := fun _ => (6 : ℝ) * (720 * r x ^ 3)) fun j _ => ?_).trans (by simp)
    split_ifs
    · refine (norm_sum_le_of_le _ (n := fun _ => (720 : ℝ) * r x ^ 3) fun p _ => (norm_sum_le_of_le _ (n := fun _ => r x ^ 3) fun s _ => ?_).trans (by simp [Fintype.card_perm]; rfl)).trans (by simp [Fintype.card_perm]; rfl)
      simp [pow_three', abs_unit_intCast]
      gcongr <;> apply hr
    · simp; positivity
  rw [← integral_const_mul, show |(c : ℝ)| = ‖(c : ℂ)‖ by simp, hc]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hci.norm (hri.const_mul _) (.of_forall hd))
