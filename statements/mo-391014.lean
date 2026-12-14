import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Basic properties of the polynomially convex hull in `ℂ`

Source: https://mathoverflow.net/questions/391014 (question body).
In discussing when holomorphic convexity implies polynomial convexity, the question defines
the polynomially convex hull `K̂ = {z | ∀ f, |f(z)| ≤ ‖f‖_K}` of a compact set `K`.

Conventions: For `K : Set ℂ`, we define
`polyHull K := {z : ℂ | ∀ p : Polynomial ℂ, ‖p.eval z‖ ≤ sSup ((fun w => ‖p.eval w‖) '' K)}`.
We prove that on compact sets `K : Set ℂ`, `polyHull` is a closure operator
(`K ⊆ polyHull K`, monotonicity `K₁ ⊆ K₂ → polyHull K₁ ⊆ polyHull K₂`, and idempotence
`polyHull (polyHull K) = polyHull K`), and that every closed disk `Metric.closedBall c r`
is polynomially convex (`polyHull (Metric.closedBall c r) = Metric.closedBall c r`).

Credit: @yhay81

Not stated: several complex variables (`ℂ^n`), `𝒪(X)`-convexity of complex curves with
smooth boundary, and the question's main inquiry on Forstnerič's Theorem 4.14.6.
-/

namespace OMA.S_mo_391014

/-- The polynomially convex hull of a subset `K ⊆ ℂ`. -/
noncomputable def polyHull (K : Set ℂ) : Set ℂ :=
  {z : ℂ | ∀ p : Polynomial ℂ, ‖p.eval z‖ ≤ sSup ((fun w => ‖p.eval w‖) '' K)}

theorem main :
    (∀ K : Set ℂ, IsCompact K → K ⊆ polyHull K) ∧
    (∀ K₁ K₂ : Set ℂ, IsCompact K₂ → K₁ ⊆ K₂ → polyHull K₁ ⊆ polyHull K₂) ∧
    (∀ K : Set ℂ, IsCompact K → polyHull (polyHull K) = polyHull K) ∧
    (∀ (c : ℂ) (r : ℝ), polyHull (Metric.closedBall c r) = Metric.closedBall c r) := by
  sorry

end OMA.S_mo_391014
