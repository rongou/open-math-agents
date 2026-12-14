import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix Frobenius-norm formula for hyperbolic distance on the upper half-plane `ℍ`

Source: https://mathoverflow.net/questions/392144, question body
("Among various formulas we have ... `cosh ρ(z, w) = 1 + 2 u(z, w)`, where
`u(z, w) = |z - w|^2 / (4 Im z Im w)`. Going towards the general case and thinking about points
of `ℍ^2` as matrices, say `z = !![y, x; 0, 1]` corresponding to the complex number `x + iy`,
then we can write `cosh ρ(z, w) = ‖w⁻¹ z‖_F^2 / (2 det(w⁻¹ z))`, where `‖·‖_F` is the
Frobenius norm.").

We formalize both formulas for all `z w : UpperHalfPlane` (`ℍ`), using Mathlib's hyperbolic
metric `dist z w` on `UpperHalfPlane`, the matrix representation
`matOfUpper z = !![z.im, z.re; 0, 1]`, and the squared Frobenius norm
`frobNormSq A = ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2`.

Credit: @yhay81

Not stated here: the question's open request for an explicit matrix-entry distance formula on
higher-dimensional generalized upper half-planes `ℍ^n = GL_n(ℝ) / (O(n) · ℝ^×)` for `n > 2`.
-/

namespace OMA.S_mo_392144

open UpperHalfPlane

/-- The upper-triangular matrix `!![Im z, Re z; 0, 1]` representing `z ∈ ℍ`. -/
def matOfUpper (z : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z.im, z.re; 0, 1]

/-- The squared Frobenius norm `∑ i, ∑ j, (A i j)^2` of a `2 × 2` real matrix. -/
def frobNormSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2

/-- Both hyperbolic distance formulas on `ℍ`: via `u(z, w) = ‖z - w‖^2 / (4 Im z Im w)` and
via the Frobenius norm and determinant of `(matOfUpper w)⁻¹ * matOfUpper z`. -/
theorem main :
    ∀ z w : ℍ,
      Real.cosh (dist z w) = 1 + 2 * (‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (4 * z.im * w.im)) ∧
      Real.cosh (dist z w) =
        frobNormSq ((matOfUpper w)⁻¹ * matOfUpper z) /
          (2 * ((matOfUpper w)⁻¹ * matOfUpper z).det) := by
  sorry

end OMA.S_mo_392144
