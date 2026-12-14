import OMAStatements.S_mo_289796
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_289796

open MeasureTheory

theorem x200w6_var (M : Type) [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (f : M → ℝ) (c : ℝ) (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    Integrable (fun x => (f x - c) ^ 2) μ ∧
    ∫ x, (f x - c) ^ 2 ∂μ =
      ∫ x, (f x) ^ 2 ∂μ - 2 * c * ∫ x, f x ∂μ + c ^ 2 * (μ Set.univ).toReal := by
  have e : (fun x => (f x - c) ^ 2) = fun x => ((f x) ^ 2 - (2 * c) * f x) + c ^ 2 := by
    funext x
    ring
  have i1 : Integrable (fun x => (2 * c) * f x) μ := hf.const_mul (2 * c)
  have i2 : Integrable (fun x => (f x) ^ 2 - (2 * c) * f x) μ := hf2.sub i1
  have i3 : Integrable (fun _ : M => c ^ 2) μ := integrable_const _
  rw [e]
  refine ⟨i2.add i3, ?_⟩
  rw [integral_add i2 i3, integral_sub hf2 i1, integral_const_mul, integral_const]
  simp only [smul_eq_mul, Measure.real]
  ring

theorem x200w6_sol : type_of% @main := by
  intro M _ μ _ f e K_g hμ hK hf hf2 hint
  intro A c
  have hA : 0 < A := by
    show 0 < (μ Set.univ).toReal
    exact ENNReal.toReal_pos hμ (measure_ne_top μ _)
  obtain ⟨hint2, hvar⟩ := x200w6_var M μ f c hf hf2
  have hkey : ∫ x, (f x - c) ^ 2 ∂μ = ∫ x, (f x) ^ 2 ∂μ - (2 * Real.pi * (e : ℝ)) ^ 2 / A := by
    rw [hvar, hint]
    show _ - 2 * (2 * Real.pi * (e : ℝ) / A) * _ + (2 * Real.pi * (e : ℝ) / A) ^ 2 * A = _
    field_simp
    ring
  have hnn : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  refine ⟨by linarith, ?_, ?_⟩
  · constructor
    · intro h
      have h0 : ∫ x, (f x - c) ^ 2 ∂μ = 0 := by linarith
      rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint2] at h0
      filter_upwards [h0] with x hx
      have : (f x - c) ^ 2 = 0 := hx
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    · intro h
      have h0 : ∫ x, (f x - c) ^ 2 ∂μ = 0 := by
        rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint2]
        filter_upwards [h] with x hx
        show (f x - c) ^ 2 = 0
        rw [hx]
        ring
      linarith
  · intro hKA
    have hK' : K_g = 4 * Real.pi / A := by
      field_simp
      linarith
    have hc : |c| = 2 * Real.pi * |(e : ℝ)| / A := by
      show |2 * Real.pi * (e : ℝ) / A| = _
      rw [abs_div, abs_mul, abs_of_pos hA, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [hc, hK']
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor
    · intro h
      have h2 : |(e : ℝ)| = 2 := by
        field_simp at h
        nlinarith
      have h3 : |e| = 2 := by
        have : ((|e| : ℤ) : ℝ) = ((2 : ℤ) : ℝ) := by push_cast; exact h2
        exact_mod_cast this
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h3 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr h4
    · intro h
      rcases h with rfl | rfl
      · norm_num
        field_simp
        ring
      · norm_num
        field_simp
        ring

end OMA.S_mo_289796

theorem OMA.solution : type_of% @OMA.S_mo_289796.main := OMA.S_mo_289796.x200w6_sol
