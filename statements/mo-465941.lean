import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Energy Identity for a Symmetric Continuous Bilinear Form Along a Differentiable Curve

Source: https://mathoverflow.net/questions/465941 (answer).
To rewrite `∫_Γ u_t N(u)` in terms of `d/dt ∫_Γ |N^{1/2} u|²` for the Dirichlet-to-Neumann
operator `N`, the answer uses the energy identity for a symmetric continuous bilinear form `b`:
`b(u_t, u) = (1 / 2) * (d/dt) b(u, u)`.

Conventions: `E` is a real normed space (`[NormedAddCommGroup E] [NormedSpace ℝ E]`), `b` is a
continuous symmetric bilinear form `b : E →L[ℝ] E →L[ℝ] ℝ` (`∀ x y, b x y = b y x`), and
`u : ℝ → E` has derivative `u'` at `t : ℝ` (`HasDerivAt u u' t`). We state both that
`s ↦ b (u s) (u s)` has derivative `2 * b u' (u t)` at `t` and that
`b u' (u t) = (1 / 2) * deriv (fun s => b (u s) (u s)) t`.

Credit: @yhay81

Not stated here: Kato's representation theorem and Sobolev-space domain regularity of the
Dirichlet-to-Neumann operator `N`.
-/

namespace OMA.S_mo_465941

/-- For a continuous symmetric bilinear form `b : E →L[ℝ] E →L[ℝ] ℝ` on a real normed space `E`
and a curve `u : ℝ → E` with derivative `u'` at `t`, the energy identity
`b u' (u t) = (1 / 2) * deriv (fun s => b (u s) (u s)) t` holds. -/
theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (b : E →L[ℝ] E →L[ℝ] ℝ) (u : ℝ → E) (u' : E) (t : ℝ),
      (∀ x y : E, b x y = b y x) →
      HasDerivAt u u' t →
        HasDerivAt (fun s => b (u s) (u s)) (2 * b u' (u t)) t ∧
        b u' (u t) = (1 / 2 : ℝ) * deriv (fun s => b (u s) (u s)) t := by
  sorry

end OMA.S_mo_465941
