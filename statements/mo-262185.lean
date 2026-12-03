import Mathlib

/-!
Source: https://mathoverflow.net/questions/262185
Credit: @futurum-dev

For a surjective homomorphism ψ of real Lie groups B → C with C connected,
does countability of π₀(B) = B/B⁰ suffice to give ψ(B⁰) = C?
The answer is yes. The source group is not assumed second countable.
-/

namespace OMA.S_mo_262185

open scoped Manifold ContDiff

theorem main :
    ∀ (d e : ℕ) (B C : Type*) [Group B] [TopologicalSpace B] [T2Space B]
      [IsTopologicalGroup B] [ChartedSpace (EuclideanSpace ℝ (Fin d)) B]
      [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ B]
      [Group C] [TopologicalSpace C] [T2Space C] [IsTopologicalGroup C]
      [ChartedSpace (EuclideanSpace ℝ (Fin e)) C]
      [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin e)) ∞ C] [ConnectedSpace C]
      [Countable (B ⧸ Subgroup.connectedComponentOfOne B)] (ψ : B →* C),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin e)) ∞ ψ →
      Function.Surjective ψ → ψ '' connectedComponent (1 : B) = Set.univ := by
  sorry

end OMA.S_mo_262185
