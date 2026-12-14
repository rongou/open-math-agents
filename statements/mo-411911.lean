import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Boundary maximum claim for the scalar linearized equation

MathOverflow 411911, final scalar maximum-principle question.
https://mathoverflow.net/questions/411911

The claim asks whether a positive Dirichlet eigenfunction with positive
eigenvalue forces every solution of the homogeneous equation with positive
potential to attain its maximum absolute value on the boundary.
-/

namespace OMA.S_mo_411911

open Set
open scoped ContDiff Laplacian

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E]
      (Ω : Set E) (C φ ψ : E → ℝ) (μ : ℝ),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, 0 < C x) →
      ContDiffOn ℝ ∞ φ Ω → ContinuousOn φ (closure Ω) →
      (∀ x ∈ Ω, 0 < φ x) → (∀ x ∈ frontier Ω, φ x = 0) → 0 < μ →
      (∀ x ∈ Ω, -(Δ φ) x - C x * φ x = μ * φ x) →
      ContDiffOn ℝ ∞ ψ Ω → ContinuousOn ψ (closure Ω) →
      (∀ x ∈ Ω, -(Δ ψ) x - C x * ψ x = 0) →
      sSup ((fun x => |ψ x|) '' Ω) = sSup ((fun x => |ψ x|) '' frontier Ω) := by
  sorry

end OMA.S_mo_411911
