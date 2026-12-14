import OMAStatements.S_mo_308112

open OMA.S_mo_308112

private lemma kappa2_eq (ρ : ℝ) : kappa2 ρ = ρ * (1 - ρ) := by
  unfold kappa2
  have h1 : ∀ y : ℝ, (∫ _x in (y - ρ)..y, (1 : ℝ)) = ρ := by
    intro y
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma kappa3_eq (ρ : ℝ) : kappa3 ρ = (1 - ρ) ^ 2 * (4 * ρ - 1) := by
  unfold kappa3
  have hinner : ∀ z : ℝ,
      (∫ _x in (z - ρ)..ρ, (z - ρ)) + (∫ x in ρ..z, (z - x)) =
      (2 * ρ - z) * (z - ρ) + (z - ρ) ^ 2 / 2 := by
    intro z
    rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  simp_rw [hinner]
  have hpoly : ∀ z : ℝ,
      (2 * ρ - z) * (z - ρ) + (z - ρ) ^ 2 / 2 =
      (-1 / 2 : ℝ) * z ^ 2 + (2 * ρ) * z + (-3 / 2 * ρ ^ 2) := by
    intro z
    ring
  simp_rw [hpoly]
  have hi1 : IntervalIntegrable (fun z : ℝ => (-1 / 2 : ℝ) * z ^ 2) MeasureTheory.volume ρ 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun z : ℝ => (2 * ρ) * z) MeasureTheory.volume ρ 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi3 : IntervalIntegrable (fun _z : ℝ => (-3 / 2 * ρ ^ 2 : ℝ)) MeasureTheory.volume ρ 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3]
  rw [intervalIntegral.integral_add hi1 hi2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  ring

theorem OMA.solution : type_of% @OMA.S_mo_308112.main := by
  refine ⟨?_, ?_⟩
  · intro ρ _ _
    exact ⟨kappa2_eq ρ, kappa3_eq ρ⟩
  · rintro ⟨c, hc⟩
    have h1 := hc (1 / 2) (by norm_num) (by norm_num)
    have h2 := hc (3 / 4) (by norm_num) (by norm_num)
    rw [kappa2_eq, kappa3_eq] at h1 h2
    norm_num at h1 h2
    linarith
