import Mathlib

namespace OMA.S_mo_37765

/-- For a continuous `ρ`-equivariant closed embedding `f : X₁ → X₂` between spaces with
continuous group actions by `G₁` and `G₂`, if `G₂` is compact and `f` reflects `G₂`-orbits
to `G₁`-orbits, then the induced map `X₁ / G₁ → X₂ / G₂` on orbit spaces is a closed embedding. -/
theorem main :
    ∀ {X₁ X₂ G₁ G₂ : Type}
      [TopologicalSpace X₁] [TopologicalSpace X₂]
      [Group G₁] [Group G₂]
      [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂]
      [MulAction G₁ X₁] [MulAction G₂ X₂] [ContinuousSMul G₂ X₂]
      (ρ : G₁ →* G₂) (f : X₁ → X₂),
      Topology.IsClosedEmbedding f →
      (∀ (g : G₁) (x : X₁), f (g • x) = ρ g • f x) →
      (∀ x y : X₁, (∃ g₂ : G₂, g₂ • f x = f y) → ∃ g₁ : G₁, g₁ • x = y) →
      ∃ fbar : Quotient (MulAction.orbitRel G₁ X₁) → Quotient (MulAction.orbitRel G₂ X₂),
        (∀ x : X₁, fbar (Quotient.mk (MulAction.orbitRel G₁ X₁) x) =
          Quotient.mk (MulAction.orbitRel G₂ X₂) (f x)) ∧
        Topology.IsClosedEmbedding fbar := by
  sorry

end OMA.S_mo_37765
