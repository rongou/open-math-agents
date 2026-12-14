import Mathlib

/-!
# Surjectivity of Neumann trace in $H^1_0$

Source: https://mathoverflow.net/questions/249457
Credit: @marcusbuffett

On the Lipschitz domain (0, 1), the two endpoint normal derivatives on
smooth functions of zero Dirichlet trace are unbounded in the H¹ norm.
The boundary consists of two points, so its H⁻¹ᐟ² norm is equivalent to
the Euclidean norm used here. Thus a bounded Neumann trace on all of
H¹₀ does not even exist on this domain.
-/

namespace OMA.S_mo_249457

open scoped Interval

/-- The square of the Sobolev norm on the unit interval. -/
noncomputable def sobolevSq (u : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, u x ^ 2 + deriv u x ^ 2

theorem main :
    ¬ ∃ C : ℝ, ∀ u : ℝ → ℝ, ContDiff ℝ ⊤ u → u 0 = 0 → u 1 = 0 →
      deriv u 0 ^ 2 + deriv u 1 ^ 2 ≤ C * sobolevSq u := by
  sorry

end OMA.S_mo_249457
