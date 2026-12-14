import OMAStatements.S_arxiv_1908_06041
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  have key : ∀ A B α : ℂ, α ∈ spectrum ℂ !![A, B; B, A] ↔ α = A + B ∨ α = A - B := by
    intro A B α
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Algebra.algebraMap_eq_smul_one]
    have hd : (α • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![A, B; B, A]).det =
        (α - (A + B)) * (α - (A - B)) := by
      rw [Matrix.det_fin_two]
      simp [Matrix.one_apply]
      ring
    rw [hd, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  intro a _ha k _h α
  unfold OMA.S_arxiv_1908_06041.intervalDtN
  simp only
  rw [key]
  have e1 : k * -Complex.cot (2 * (a : ℂ) * k) + k * (Complex.sin (2 * (a : ℂ) * k))⁻¹ =
      k * ((Complex.sin (2 * (a : ℂ) * k))⁻¹ - Complex.cot (2 * (a : ℂ) * k)) := by ring
  have e2 : k * -Complex.cot (2 * (a : ℂ) * k) - k * (Complex.sin (2 * (a : ℂ) * k))⁻¹ =
      k * (-(Complex.sin (2 * (a : ℂ) * k))⁻¹ - Complex.cot (2 * (a : ℂ) * k)) := by ring
  rw [e1, e2]
