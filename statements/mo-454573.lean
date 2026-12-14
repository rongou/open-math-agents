import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gibbs density `exp(-V)` is a stationary solution of the 1D Fokker-Planck equation

Source: https://mathoverflow.net/questions/454573 (question body).
The question studies the Fokker-Planck evolution `∂_t u_t = L u_t := ∇·(u_t ∇V) + Δ u_t` and
recalls that the Gibbs density `u_∞ = exp(-V)` is its stationary distribution (`L u_∞ = 0`).
We formalize this stationarity identity in 1D for any twice-differentiable potential `V : ℝ → ℝ`
(`Differentiable ℝ V`, `Differentiable ℝ (deriv V)`): setting `gibbs V x := Real.exp (-V x)`,
for every `x : ℝ`,
(1) the probability flux vanishes identically: `gibbs V x * deriv V x + deriv (gibbs V) x = 0`;
(2) the Fokker-Planck operator vanishes identically:
`deriv (fun t => gibbs V t * deriv V t) x + deriv (deriv (gibbs V)) x = 0`.
Credit: @yhay81

Not stated here: higher-dimensional log-Sobolev inequalities, Talagrand/Pinsker convergence
estimates, or Lipschitzity of `log(u_t / u_0)` along the parabolic flow.
-/

namespace OMA.S_mo_454573

noncomputable def gibbs (V : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-V x)

theorem main :
    ∀ (V : ℝ → ℝ),
      Differentiable ℝ V →
      Differentiable ℝ (deriv V) →
      (∀ x : ℝ, gibbs V x * deriv V x + deriv (gibbs V) x = 0) ∧
      (∀ x : ℝ, deriv (fun t => gibbs V t * deriv V t) x + deriv (deriv (gibbs V)) x = 0) := by
  sorry

end OMA.S_mo_454573
