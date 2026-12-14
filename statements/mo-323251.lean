import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Taylor Expansion on a Riemannian Manifold in Normal Coordinates

Source: https://mathoverflow.net/questions/323251
Credit: @yhay81

The question asserts that in coordinates where the Christoffel symbols `Γ` vanish at
the base point `p`, the `k`-th covariant derivative `∇^k f` evaluated at `p` reduces
to the ordinary `k`-th coordinate partial derivative of `f` at `p`.

We state this claim in 1D at order `k = 3` for any differentiable Christoffel symbol
`Γ : ℝ → ℝ` with `Γ 0 = 0` and any smooth (three-times differentiable) function
`f : ℝ → ℝ`: `∇³ f(0) = f'''(0)`. As pointed out in the comments, this fails already
at order `3` because `Γ'(0)` enters `∇³ f(0)` (e.g. `Γ(x) = x`, `f(x) = x` gives
`∇³ f(0) = -1 ≠ 0 = f'''(0)`).
-/

namespace OMA.S_mo_323251

/-- First covariant derivative `∇¹ f = f'` in 1D. -/
noncomputable def covDeriv1 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x

/-- Second covariant derivative `∇² f = (∇¹ f)' - Γ · (∇¹ f)` in 1D. -/
noncomputable def covDeriv2 (Γ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (covDeriv1 f) x - Γ x * covDeriv1 f x

/-- Third covariant derivative `∇³ f = (∇² f)' - 2 Γ · (∇² f)` in 1D. -/
noncomputable def covDeriv3 (Γ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (covDeriv2 Γ f) x - 2 * Γ x * covDeriv2 Γ f x

/-- Claim from the question: whenever the Christoffel symbol vanishes at `0` (`Γ 0 = 0`),
the third covariant derivative `∇³ f(0)` equals the third ordinary derivative `f'''(0)`. -/
theorem main :
    ∀ (Γ f : ℝ → ℝ),
      Differentiable ℝ Γ →
      Γ 0 = 0 →
      Differentiable ℝ f →
      Differentiable ℝ (deriv f) →
      Differentiable ℝ (deriv (deriv f)) →
      covDeriv3 Γ f 0 = deriv (deriv (deriv f)) 0 := by
  sorry

end OMA.S_mo_323251
