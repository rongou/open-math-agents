import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Liouville integration-by-parts identity for Schrödinger vs conductivity Cauchy data

Source: https://mathoverflow.net/questions/353839

The asker wants to show that `(f, g)` are Cauchy data for the Schrödinger equation with potential
`q = Δ(γ^{1/2}) / γ^{1/2}` iff `g = γ^{-1/2} Λ_γ(γ^{-1/2} f) + (1/2) γ^{-1} (∂_ν γ) f`, where
`g(φ) = ∫_Ω ∇u · ∇φ + ∫_Ω (Δ(γ^{1/2}) / γ^{1/2}) u φ`, and specifically asks how to rewrite the
boundary term `(1/2) γ^{-1} (∂_ν γ) f` as an integral to obtain the Laplacian term via Green's
formula.

This statement formalizes the exact 1D Liouville / Green integration-by-parts identity resolving
that step: setting `v = γ^{1/2} > 0` (so `γ = v²`), `w = u / v`, and `ψ = φ / v`, the boundary
term `(1/2) γ^{-1} γ' u φ = v' w φ` differentiates to `(v' w φ)' = v'' w φ + v' w' φ + v' w φ'`,
which combines with `γ w' ψ' = v w' φ' - v' w' φ` to yield `u' φ' + (v'' / v) u φ`. Integrating
over `[a, b]` gives the exact identity relating the Schrödinger bilinear form to the conductivity
bilinear form plus the boundary term `[(1/2) γ^{-1} γ' u φ]_a^b`.

Credit: @yhay81

Not stated: the multidimensional Sobolev space `H^{1/2}(∂Ω)` weak formulation and the converse
characterization of Cauchy data via unique continuation / elliptic regularity.
-/

namespace OMA.S_mo_353839

theorem main :
    ∀ (a b : ℝ) (u u' v v' v'' φ φ' : ℝ → ℝ),
      a ≤ b →
      (∀ x ∈ Set.Icc a b, 0 < v x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt v' (v'' x) x) →
      (∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x) →
      ContinuousOn u' (Set.Icc a b) →
      ContinuousOn v' (Set.Icc a b) →
      ContinuousOn v'' (Set.Icc a b) →
      ContinuousOn φ' (Set.Icc a b) →
      let γ : ℝ → ℝ := fun x => (v x) ^ 2
      let w : ℝ → ℝ := fun x => u x / v x
      let ψ : ℝ → ℝ := fun x => φ x / v x
      (∫ x in a..b, (u' x * φ' x + (v'' x / v x) * u x * φ x)) =
        (∫ x in a..b, γ x * deriv w x * deriv ψ x) +
          ((1 / 2 : ℝ) * (γ b)⁻¹ * deriv γ b * u b * φ b -
           (1 / 2 : ℝ) * (γ a)⁻¹ * deriv γ a * u a * φ a) := by
  sorry

end OMA.S_mo_353839
