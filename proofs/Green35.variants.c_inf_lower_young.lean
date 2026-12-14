import FormalConjectures.GreensOpenProblems.«35»

/-! The convolution has unit L¹ mass, so the integrated pointwise bound simplifies directly. -/

open MeasureTheory
open scoped Convolution

theorem OMA.solution : type_of% @Green35.variants.c_inf_lower_young := by
  refine le_sInf ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨hi, hp, -, h1⟩ := id hf
  let g := f ⋆ f
  have hg := hi.integrable_convolution (.lsmul ℝ ℝ) hi
  have h0 x : 0 ≤ g x := integral_nonneg fun _ => mul_nonneg (hp _) (hp _)
  have hm : (∫⁻ x, ‖g x‖ₑ) = 1 := by
    simp_rw [Real.enorm_eq_ofReal (h0 _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hg (.of_forall h0)]
    simp [integral_convolution (.lsmul ℝ ℝ) hi hi, h1]
  refine le_trans (b := eLpNorm g 2 ^ 2) ?_ ?_
  · gcongr; exact sInf_le ⟨f,hf,rfl⟩
  erw [← ENNReal.rpow_two, eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by simp)]
  conv_rhs =>
    rw [← mul_one (eLpNorm (f ⋆ f) ⊤ volume), ← hm, ← lintegral_const_mul'' _ hg.aemeasurable.enorm]
  exact lintegral_mono_ae ((ae_le_eLpNormEssSup (f := g)).mono fun _ h => by
    erw [ENNReal.rpow_two, sq, eLpNorm_exponent_top]
    gcongr)
