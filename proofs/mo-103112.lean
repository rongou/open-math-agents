import OMAStatements.S_mo_103112
import Mathlib
open OMA.S_mo_103112 MeasureTheory
open scoped FourierTransform
theorem OMA.solution : type_of% @OMA.S_mo_103112.main := by
  intro β hb f hc hf cc hF hm hr
  let m := fun q => -(symbol β q * 𝓕 f q)
  have cm : Continuous m := by
    dsimp [m,symbol]
    apply Continuous.neg
    apply Continuous.mul
    · apply Complex.continuous_ofReal.comp
      exact continuous_abs.rpow_const (fun x => Or.inr (by positivity))
    · exact cc
  have hr' := hr.comp_neg
  change Integrable (fun t : ℝ => 𝓕⁻ m (-t)) at hr'
  simp only [Real.fourierInv_eq_fourier_neg, neg_neg] at hr'
  have he : 𝓕 (riesz β f) = m := Continuous.fourier_fourierInv_eq cm hm hr'
  have nz : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by
    rw [ae_iff]; simp
  have ae : (fun q => 𝓕 (riesz β f) q / symbol β q) =ᵐ[volume] -(𝓕 f) := by
    filter_upwards [nz] with q hq
    rw [he]
    change -(symbol β q * 𝓕 f q) / symbol β q = -(𝓕 f q)
    have hn : symbol β q ≠ 0 := by
      unfold symbol
      exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hq) (2*β)).ne'
    field_simp
  have H : ∀ x, -potential β (riesz β f) x = f x := by
    intro x
    unfold potential
    rw [Real.fourierInv_congr_ae ae, ← hc.fourierInv_fourier_eq hf hF |> fun e => congrFun e x]
    simp only [Real.fourierInv_eq, Pi.neg_apply, smul_neg, integral_neg, neg_neg]
  refine ⟨H, fun a b => ?_⟩
  unfold intervalOp
  linear_combination H b - H a
