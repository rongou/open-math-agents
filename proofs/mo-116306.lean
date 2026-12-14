import OMAStatements.S_mo_116306
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_116306.main := by
  intro f hf ha a b D
  have hD (t : ℝ) : D f (t + 2 * Real.pi) = -D f t := by
    simp only [D, ← deriv_comp_add_const, ha, deriv.fun_neg, mul_neg]
  have h2 (x : ℝ) : (1 + (x : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)
  have hA := fun x => ((Real.hasDerivAt_arctan x).const_mul 2)
  refine ⟨hD, fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [((hf _).hasDerivAt.scomp x ((hA x).sub_const _)).deriv]
    simp [D, a]; field_simp [h2]
  · rw [((hf _).hasDerivAt.scomp x ((hA x).const_sub _)).deriv]
    simp [D, b]; field_simp [h2]
  · have e : a x⁻¹ = b x := by simp only [a, b, Real.arctan_inv_of_pos hx]; ring
    simp [Function.comp, e]
  · have e : a x⁻¹ = b x - 2 * Real.pi := by simp only [a, b, Real.arctan_inv_of_neg hx]; ring
    have h1 := ha (b x - 2 * Real.pi)
    have h2 := hD (b x - 2 * Real.pi)
    simp only [sub_add_cancel] at h1 h2
    simp [Function.comp, e, h1, h2]
