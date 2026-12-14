import OMAStatements.S_mo_105489

open OMA.S_mo_105489

namespace OMA.P_mo_105489

lemma key (w : OpenPartialHomeomorph ℂ ℂ) (h : ℝ)
    (hw : ∀ z ∈ w.source, DifferentiableAt ℂ w z)
    (hws : ∀ u ∈ w.target, DifferentiableAt ℂ w.symm u)
    (harg : ∀ z ∈ w.source, (deriv w z).arg ≠ Real.pi)
    (z : ℂ) (hz : z ∈ w.source) :
    deriv w.symm (w z) ^ (h : ℂ) = deriv w z ^ (-(h : ℂ)) := by
  have h1 : HasDerivAt (w.symm ∘ w) (deriv w.symm (w z) * deriv w z) z :=
    (hws (w z) (w.map_source hz)).hasDerivAt.comp z (hw z hz).hasDerivAt
  have h2 : HasDerivAt (w.symm ∘ w) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq (w.eventually_left_inverse hz)
  have h3 : deriv w.symm (w z) * deriv w z = 1 := h1.unique h2
  have hd : deriv w z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h3
    exact zero_ne_one h3
  have h4 : deriv w.symm (w z) = (deriv w z)⁻¹ := eq_inv_of_mul_eq_one_left h3
  rw [h4, Complex.inv_cpow _ _ (harg z hz), Complex.cpow_neg]

end OMA.P_mo_105489

theorem OMA.solution : type_of% @OMA.S_mo_105489.main := by
  intro w h f g hw hws harg
  constructor
  · intro H u hu
    have hz := w.map_target hu
    have hk := OMA.P_mo_105489.key w h hw hws harg _ hz
    rw [w.right_inv hu] at hk
    have := H _ hz
    rw [w.right_inv hu] at this
    rw [this, hk]
  · intro H z hz
    rw [H _ (w.map_source hz), w.left_inv hz, OMA.P_mo_105489.key w h hw hws harg z hz]
