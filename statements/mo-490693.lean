import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic

/-! # Classification of T-invariant lines in the tangent space n_- of GL_n/B
Source: https://mathoverflow.net/questions/490693
Credit: @yhay81

The question asks why every T-invariant curve in the flag variety GL_n(ℂ)/B (where T is the
diagonal torus and B is the upper-triangular Borel subgroup) is a root-subgroup orbit closure,
noting that at a T-fixed point the tangent space is the strictly lower-triangular nilradical
n_- = T_{eB}(GL_n/B). As explained in the comments, the key step is that the T-weight spaces
in n_- are all 1-dimensional (corresponding to distinct negative roots α_{i,j}(d) = d_i / d_j
for j < i), so a nonzero tangent vector X ∈ n_- spans a T-invariant 1-dimensional subspace
if and only if X lies in a single negative root space ℂ · E_{i_0, j_0}.
-/
namespace OMA.S_mo_490693

theorem main :
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ),
      (∀ i j : Fin n, i ≤ j → X i j = 0) →
      X ≠ 0 →
      ((∀ d : Fin n → ℂ, (∀ i, d i ≠ 0) →
          ∃ lam : ℂ, Matrix.diagonal d * X * Matrix.diagonal (fun i => (d i)⁻¹) = lam • X) ↔
        ∃ i₀ j₀ : Fin n, j₀ < i₀ ∧ X i₀ j₀ ≠ 0 ∧
          ∀ i j : Fin n, (i ≠ i₀ ∨ j ≠ j₀) → X i j = 0) := by
  sorry

end OMA.S_mo_490693
