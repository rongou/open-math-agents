import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Relations between two Schwartz kernels in dimensions `n` and `n + 1`

Source: https://mathoverflow.net/questions/477352
Credit: @yhay81

For `P₀` on `M` and `P₀ + ∂_y²` on `M × ℝ`, the question and comments examine two
attempts to relate the Schwartz kernels of `P₀⁻¹` and `(P₀ + ∂_y²)⁻¹`:
1. The 1D resolvent kernel `K_λ(y, y') = (1 / (2 √λ)) exp(-√λ |y - y'|)` for
   `(-∂_y² + λ)⁻¹` (`λ > 0`) satisfies both the "first try" integration identity
   `∫_{y' ∈ ℝ} K_λ(y, y') dy' = 1 / λ` (independent of `y`) and the "second try"
   diagonal evaluation `K_λ(y, y) = 1 / (2 √λ)`.
2. Explaining why one cannot square the diagonal relation to recover `P₀⁻¹(x, x)`
   (comment [0]): for any symmetric matrix `T : Matrix (Fin n) (Fin n) ℝ`,
   `(T * T) i i = (T i i)² + ∑_{j ≠ i} (T i j)²`, which equals `(T i i)²` if and only
   if all off-diagonal entries in row `i` vanish; in particular, for the positive
   definite symmetric matrix `T = [[5, 2], [2, 5]]`, `(T * T) 0 0 = 29 ≠ 25 = (T 0 0)²`.
-/

open MeasureTheory

namespace OMA.S_mo_477352

/-- 1D resolvent kernel `K_λ(y, y') = (1 / (2 √λ)) exp(-√λ |y - y'|)` of `(-∂_y² + λ)⁻¹`. -/
noncomputable def resolventKernel1D (lam y y' : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt lam)) * Real.exp (-Real.sqrt lam * |y - y'|)

/-- Resolvent kernel integration and diagonal evaluation in 1D, together with the exact
off-diagonal obstruction to squaring the diagonal of a symmetric operator kernel. -/
theorem main :
    (∀ (lam y : ℝ), 0 < lam →
      resolventKernel1D lam y y = 1 / (2 * Real.sqrt lam) ∧
      (∫ y' : ℝ, resolventKernel1D lam y y') = 1 / lam) ∧
    (∀ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      T.transpose = T →
      (T * T) i i = (T i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (T i j) ^ 2 ∧
      ((T * T) i i = (T i i) ^ 2 ↔ ∀ j : Fin n, j ≠ i → T i j = 0)) ∧
    (let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 2], ![2, 5]]
     (T * T) 0 0 ≠ (T 0 0) ^ 2) := by
  sorry

end OMA.S_mo_477352
