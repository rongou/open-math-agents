import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Maps.Proper.Basic

/-!
# MathOverflow 333984: Construction of G-invariant map between manifolds

Given closed smooth manifolds `M`, `N`, a compact Lie group `G` acting smoothly, freely, and
properly on both `M` and `N`, and a smooth map `s₁ : U₁ → V₁` between nonempty open subsets
`U₁ ⊆ M` and `V₁ ⊆ N`, it is in general not possible to find `G`-invariant open subsets `U ⊇ U₁`,
`V ⊇ V₁` and a continuous `G`-equivariant map `s : U → V`.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_333984

theorem main :
    ∃ (G M N : Type) (dG dM dN : ℕ)
      (_ : TopologicalSpace G) (_ : TopologicalSpace M) (_ : TopologicalSpace N)
      (_ : T2Space G) (_ : T2Space M) (_ : T2Space N)
      (_ : SecondCountableTopology G) (_ : SecondCountableTopology M)
      (_ : SecondCountableTopology N)
      (_ : CompactSpace G) (_ : CompactSpace M) (_ : CompactSpace N)
      (_ : Group G)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin dG)) G)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin dM)) M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin dN)) N)
      (_ : LieGroup (𝓡 dG) ∞ G)
      (_ : IsManifold (𝓡 dM) ∞ M)
      (_ : IsManifold (𝓡 dN) ∞ N)
      (_ : MulAction G M) (_ : MulAction G N),
      0 < dM ∧ 0 < dN ∧
      ContMDiff ((𝓡 dG).prod (𝓡 dM)) (𝓡 dM) ∞ (fun p : G × M => p.1 • p.2) ∧
      ContMDiff ((𝓡 dG).prod (𝓡 dN)) (𝓡 dN) ∞ (fun p : G × N => p.1 • p.2) ∧
      (∀ g : G, ∀ p : M, g • p = p → g = 1) ∧
      (∀ g : G, ∀ q : N, g • q = q → g = 1) ∧
      IsProperMap (fun p : G × M => (p.1 • p.2, p.2)) ∧
      IsProperMap (fun p : G × N => (p.1 • p.2, p.2)) ∧
      ∃ (U₁ : Set M) (V₁ : Set N) (s₁ : M → N),
        IsOpen U₁ ∧ U₁.Nonempty ∧ IsOpen V₁ ∧ V₁.Nonempty ∧
        (∀ p ∈ U₁, s₁ p ∈ V₁) ∧
        ContMDiffOn (𝓡 dM) (𝓡 dN) ∞ s₁ U₁ ∧
        ∀ (U : Set M) (V : Set N) (s : M → N),
          IsOpen U → IsOpen V →
          U₁ ⊆ U → V₁ ⊆ V →
          (∀ g : G, ∀ p ∈ U, g • p ∈ U) →
          (∀ g : G, ∀ q ∈ V, g • q ∈ V) →
          (∀ p ∈ U, s p ∈ V) →
          ContinuousOn s U →
          (∀ g : G, ∀ p ∈ U, s (g • p) = g • s p) →
          False := by
  sorry

end OMA.S_mo_333984
