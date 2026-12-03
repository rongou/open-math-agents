import Mathlib

/-!
# Brackets of Chebyshev polynomials of the second kind

Source: https://arxiv.org/abs/2201.00410, Corollary `basic_lemma` (Marc-Adrien Mandich,
"Thresholds and more bands of A.C. spectrum for the Molchanov–Vainberg Schrödinger operator with
a more general long range condition"): let `κ ∈ ℕ*`, `κ ≥ 2`, and `x, y ∈ [-1, 1]`. Then
`[U_{ακ-1}(x), U_{βκ-1}(y)] = 0` for all `α, β ∈ ℕ*` if and only if `U_{κ-1}(x) = 0`, or
`U_{κ-1}(y) = 0`, or `T_κ(x) = T_κ(y)`.

Conventions: `T_n`, `U_n` are the Chebyshev polynomials of the first and second kind
(Mathlib's `Polynomial.Chebyshev.T ℝ n`, `Polynomial.Chebyshev.U ℝ n`, indexed by integers)
evaluated at real numbers, and the paper's bracket is `[f(x), g(y)] = f(x) g(y) - f(y) g(x)`,
written out here.

Not stated: the paper's results on the Molchanov–Vainberg Schrödinger operator (limiting
absorption principle, bands of absolutely continuous spectrum) and the conjecture in its
abstract.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2201_00410

open Polynomial Polynomial.Chebyshev

/-- For `κ ≥ 2` and `x, y ∈ [-1, 1]`, all brackets `[U_{ακ-1}(x), U_{βκ-1}(y)]` vanish iff
`U_{κ-1}(x) = 0` or `U_{κ-1}(y) = 0` or `T_κ(x) = T_κ(y)`. -/
theorem main : ∀ κ : ℕ, 2 ≤ κ → ∀ x y : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 →
    ((∀ α β : ℕ, 1 ≤ α → 1 ≤ β →
        (U ℝ ((α : ℤ) * κ - 1)).eval x * (U ℝ ((β : ℤ) * κ - 1)).eval y -
          (U ℝ ((α : ℤ) * κ - 1)).eval y * (U ℝ ((β : ℤ) * κ - 1)).eval x = 0) ↔
      ((U ℝ ((κ : ℤ) - 1)).eval x = 0 ∨ (U ℝ ((κ : ℤ) - 1)).eval y = 0 ∨
        (T ℝ κ).eval x = (T ℝ κ).eval y)) := by
  sorry

end OMA.S_arxiv_2201_00410
