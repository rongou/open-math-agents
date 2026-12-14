import OMAStatements.S_arxiv_2504_00688
import Mathlib
open OMA.S_arxiv_2504_00688 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688.main := by
  intro Ω V _ _ _ μ τ hτ ρ₀ ρ₁ v₀ v₁ hi1 hi2
  rw [← MeasureTheory.integral_add hi1 hi2]
  congr 1
  funext x
  unfold kinetic step
  have hn : ‖τ⁻¹ • (v₁ x - v₀ x)‖ ^ 2 = τ⁻¹ ^ 2 * (‖v₁ x‖ ^ 2 - 2 * inner ℝ (v₁ x) (v₀ x) + ‖v₀ x‖ ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real]
  rw [hn]
  simp only [inner_add_left, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm (v₀ x) (v₁ x), smul_eq_mul, RCLike.conj_to_real]
  field_simp
  ring
