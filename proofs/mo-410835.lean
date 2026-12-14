import OMAStatements.S_mo_410835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410835.main := by
  intro z hz hz0 hper
  have hd : Differentiable ℝ z := hz.differentiable one_ne_zero
  have hcd : Continuous (deriv z) := hz.continuous_deriv le_rfl
  set g : ℝ → ℂ := fun t => deriv z t / z t with hg_def
  have hg : Continuous g := hcd.div hz.continuous hz0
  set G : ℝ → ℂ := fun t => ∫ s in (0:ℝ)..t, g s with hG_def
  have hG : ∀ t, HasDerivAt G (g t) t := fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  set H : ℝ → ℂ := fun t => z t * Complex.exp (-G t) with hH_def
  have hH : ∀ t, HasDerivAt H 0 t := by
    intro t
    have h1 := (hd t).hasDerivAt
    have h2 := ((hG t).neg).cexp
    have := h1.mul h2
    have key : deriv z t * Complex.exp ((-G) t) + z t * (Complex.exp ((-G) t) * -g t) = 0 := by
      rw [show g t = deriv z t / z t from rfl]
      field_simp [hz0 t]
      ring
    rw [key] at this
    exact this
  have hconst : H 1 = H 0 := is_const_of_deriv_eq_zero (fun t => (hH t).differentiableAt)
    (fun t => (hH t).deriv) 1 0
  simp only [hH_def, hG_def, intervalIntegral.integral_same, neg_zero, Complex.exp_zero,
    mul_one] at hconst
  rw [← hper] at hconst
  have he : Complex.exp (-∫ s in (0:ℝ)..1, g s) = 1 := by
    exact (mul_eq_left₀ (hz0 0)).mp hconst
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨-n, ?_⟩
  have hii : IntervalIntegrable g MeasureTheory.volume 0 1 := hg.intervalIntegrable 0 1
  have := intervalIntegral.intervalIntegral_im hii
  simp only [RCLike.im_to_complex] at this
  rw [this]
  have hI : (∫ s in (0:ℝ)..1, g s) = -(n * (2 * Real.pi * Complex.I)) := by
    rw [← hn]; ring
  rw [hI]
  simp
  ring
