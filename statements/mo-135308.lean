import Mathlib

/-!
# Codimension of nontrivial orbit-type strata

https://mathoverflow.net/questions/135308

The question claims that for a smooth, effective, orientation-preserving action of a
compact Lie group on an oriented manifold, every nontrivial orbit type has codimension
at least two in the manifold. The codimension at a point is the ambient dimension
minus the dimension of the tangent space to its orbit-type stratum.
-/

open Filter Set
open scoped ContDiff Manifold Topology

namespace OMA.S_mo_135308

def orbitType {G M : Type} [Group G] [MulAction G M] (H : Subgroup G) : Set M :=
  {x | ∃ g : G, ∀ k : G, k ∈ H ↔ (g * k * g⁻¹) • x = x}

/-- The tangent space is spanned by velocities of smooth curves in the stratum. -/
noncomputable def tangentTo {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] (s : Set M) (x : M) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {v | ∃ c : ℝ → M,
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ c 0 ∧ c 0 = x ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ s) ∧
    v = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) c 0 1}

/-- The charts cover the manifold and belong to its smooth maximal atlas.
Positive Jacobians for the identity give the oriented atlas condition, and positive
Jacobians for every group element say that the action preserves that orientation. -/
def preservesOrientation {n : ℕ} {G M : Type} [Group G] [MulAction G M]
    [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M] : Prop :=
  ∃ e : M → OpenPartialHomeomorph M (Fin n → ℝ),
    (∀ x, x ∈ (e x).source ∧
      e x ∈ (contDiffGroupoid ∞ 𝓘(ℝ, Fin n → ℝ)).maximalAtlas M) ∧
    ∀ (g : G) (x y z : M), z ∈ (e x).source → g • z ∈ (e y).source →
      0 < LinearMap.det (fderiv ℝ (fun u => e y (g • (e x).symm u)) (e x z)).toLinearMap

theorem main : ∀ (m n : ℕ) (G M : Type)
    [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [ChartedSpace (Fin m → ℝ) G] [LieGroup 𝓘(ℝ, Fin m → ℝ) ∞ G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    [MulAction G M] [FaithfulSMul G M]
    (smoothAction : ContMDiff (𝓘(ℝ, Fin m → ℝ).prod 𝓘(ℝ, Fin n → ℝ))
      𝓘(ℝ, Fin n → ℝ) ∞ (fun p : G × M => p.1 • p.2))
    (orientedAction : preservesOrientation (n := n) (G := G) (M := M))
    (H : Subgroup G) (closedH : IsClosed (H : Set G)) (nontrivialH : H ≠ ⊥)
    (x : M) (hx : x ∈ orbitType H),
    2 ≤ n - Module.finrank ℝ (tangentTo (n := n) (orbitType H) x) := by
  sorry

end OMA.S_mo_135308
