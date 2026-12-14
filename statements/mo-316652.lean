import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Data.Complex.Basic

/-!
# Spectral symmetry of an operator anticommuting with an involution

Source: https://mathoverflow.net/questions/316652 (comment on the question).
Conventions: Over `ℂ`, an operator `D` anticommuting with an involution `γ` (`D ∘ₗ γ = -(γ ∘ₗ D)`
and `γ ∘ₗ γ = id` on a `ℂ`-vector space `V`, or `D * γ = -(γ * D)` and `γ * γ = 1` in a unital
`ℂ`-algebra `A`) models the even-dimensional Dirac operator and Clifford volume element. This
formalizes the comment's observation that anticommutation with an involution makes both the point
spectrum and the algebra spectrum (`spectrum ℂ D`) symmetric about `0`.
Credit: @yhay81

Not stated here: compact spin manifolds with boundary, the Atiyah–Patodi–Singer (APS) boundary
condition, and whether the Clifford volume form preserves the APS domain.
-/

namespace OMA.S_mo_316652

/-- If `D` anticommutes with an involution `γ`, then:
(1) on a `ℂ`-vector space `V`, `γ` maps any `λ`-eigenvector of `D` to a nonzero `(-λ)`-eigenvector;
(2) in a unital `ℂ`-algebra `A`, `spectrum ℂ D` is symmetric about `0`. -/
theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (D γ : V →ₗ[ℂ] V),
      D.comp γ = -(γ.comp D) →
      γ.comp γ = LinearMap.id →
      ∀ (μ : ℂ) (v : V), v ≠ 0 → D v = μ • v → γ v ≠ 0 ∧ D (γ v) = (-μ) • γ v) ∧
    (∀ (A : Type) [Ring A] [Algebra ℂ A] (D γ : A),
      D * γ = -(γ * D) →
      γ * γ = 1 →
      ∀ μ : ℂ, μ ∈ spectrum ℂ D ↔ -μ ∈ spectrum ℂ D) := by
  sorry

end OMA.S_mo_316652
