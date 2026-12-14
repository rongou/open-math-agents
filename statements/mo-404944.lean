import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Volume of a geodesic ball in `SL(n) / SO(n)`

Source: https://mathoverflow.net/questions/404944
Credit: @yhay81

For the symmetric space `M = SL(n) / SO(n)` of determinant-1 positive definite matrices with
the affine-invariant metric `g_P(U, V) = tr(P⁻¹ U P⁻¹ V)`, the question asks for the volume of
a geodesic ball `B(I_n, r)` of radius `r`.

We formalize the Cartan polar-coordinate metric factor and exact `n = 2` ball volume:
1. At `P = diag(e^{h_1}, ..., e^{h_n})`, for every root pair `i ≠ j` with skew-symmetric
   generator `K = E_{ij} - E_{ji}`, the `SO(n)`-orbit tangent vector `U = K P - P K` satisfies
   `g_P(U, U) = tr(P⁻¹ U P⁻¹ U) = 8 sinh²((h_i - h_j) / 2)`, giving the polar volume density
   `∏_{i < j} 2 √2 sinh((h_i - h_j) / 2)`.
2. For `n = 2` (`SL(2) / SO(2)`), integrating the polar density over `[0, r]` yields the exact
   geodesic ball volume
   `∫ t in (0 : ℝ)..r, 2 π √2 sinh(t / √2) = 4 π (cosh(r / √2) - 1)`.
-/

namespace OMA.S_mo_404944

open Matrix

theorem main :
    (∀ (n : ℕ) (h : Fin n → ℝ) (i j : Fin n), i ≠ j →
      let P : Matrix (Fin n) (Fin n) ℝ := diagonal (fun k => Real.exp (h k))
      let Pinv : Matrix (Fin n) (Fin n) ℝ := diagonal (fun k => Real.exp (-(h k)))
      let K : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun a b => if a = i ∧ b = j then 1 else if a = j ∧ b = i then -1 else 0
      let U : Matrix (Fin n) (Fin n) ℝ := K * P - P * K
      trace (Pinv * U * Pinv * U) = 8 * (Real.sinh ((h i - h j) / 2)) ^ 2) ∧
    (∀ r : ℝ,
      (∫ t in (0 : ℝ)..r, 2 * Real.pi * Real.sqrt 2 * Real.sinh (t / Real.sqrt 2)) =
        4 * Real.pi * (Real.cosh (r / Real.sqrt 2) - 1)) := by
  sorry

end OMA.S_mo_404944
