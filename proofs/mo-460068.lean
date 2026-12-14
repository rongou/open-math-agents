import OMAStatements.S_mo_460068
import Mathlib

open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_460068.main := by
  intro K hK ψ φ hψ hψc hφ hφc
  set A := ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 with hA
  have key : ∀ y, ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2 ≤ K * A * φ y ^ 2 := by
    intro y
    have h1 : ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2 = φ y ^ 2 * ∫ x, ψ (x + y) ^ 2 / ‖x‖ ^ 2 := by
      rw [← integral_add_right_eq_self (μ := volume) (fun x => ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2) y,
        ← integral_const_mul]
      congr 1; ext x; simp only [add_sub_cancel_right]; ring
    have h2 := hK (fun x => ψ (x + y)) (hψ.comp (contDiff_id.add contDiff_const))
      (hψc.comp_homeomorph (Homeomorph.addRight y))
    simp_rw [fderiv_comp_add_right] at h2
    rw [integral_add_right_eq_self (μ := volume) (fun x => ‖fderiv ℝ ψ x‖ ^ 2) y] at h2
    rw [h1]
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (φ y))
    linarith
  have hR : K * ∫ y, ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 = ∫ y, K * A * φ y ^ 2 := by
    simp_rw [integral_mul_const, integral_const_mul]
    rw [← hA]; ring
  rw [hR]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall (fun y => integral_nonneg (fun x => by positivity))
  · have hc : HasCompactSupport (fun y => φ y ^ 2) := by
      have := hφc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
      exact this
    have hcont : Continuous (fun y => φ y ^ 2) := hφ.continuous.pow 2
    exact (hcont.integrable_of_hasCompactSupport hc).const_mul _
  · exact Filter.Eventually.of_forall key
