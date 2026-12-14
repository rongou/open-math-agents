import OMAStatements.S_mo_389625
import Mathlib

open MeasureTheory OMA.S_mo_389625

theorem OMA.solution : type_of% @OMA.S_mo_389625.main := by
  intro d Ω μ₁ μ₂ _ _ hfin
  by_contra hne
  apply hfin
  rw [eq_top_iff]
  apply le_of_forall_lt
  intro r hr
  obtain ⟨R, hR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
  set m : ℝ := (μ₁ Ω).toReal - (μ₂ Ω).toReal
  have hm : m ≠ 0 := sub_ne_zero.mpr hne
  have hm_pos : 0 < |m| := abs_pos.mpr hm
  let c : ℝ := (max R 0 + 1) / |m|
  have hc_pos : 0 < c := div_pos (by positivity) hm_pos
  have hconst_ok :
      ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) => c) ∧
      ∫ x in Ω, ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) => c) x‖ ^ 2 ≤ 1 := by
    refine ⟨contDiff_const, ?_⟩
    simp
  have hval :
      |(∫ _ in Ω, c ∂μ₁) - (∫ _ in Ω, c ∂μ₂)| = c * |m| := by
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def, Measure.real_def]
    have heq : (μ₁ Ω).toReal * c - (μ₂ Ω).toReal * c = c * m := by
      dsimp [m]; ring
    rw [heq, abs_mul, abs_of_pos hc_pos]
  have hcm : R < c * |m| := by
    dsimp [c]
    rw [div_mul_cancel₀ _ hm_pos.ne']
    linarith [le_max_left R 0]
  have hle :
      ENNReal.ofReal |(∫ _ in Ω, c ∂μ₁) - (∫ _ in Ω, c ∂μ₂)| ≤ hMinusOneNorm Ω μ₁ μ₂ := by
    unfold hMinusOneNorm
    exact le_iSup_of_le (fun _ => c) (le_iSup_of_le hconst_ok le_rfl)
  have hlt : r < ENNReal.ofReal |(∫ _ in Ω, c ∂μ₁) - (∫ _ in Ω, c ∂μ₂)| := by
    rw [hval]
    exact lt_of_lt_of_le hR.2.1 (ENNReal.ofReal_le_ofReal hcm.le)
  exact lt_of_lt_of_le hlt hle
