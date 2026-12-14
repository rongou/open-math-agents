import Mathlib

/-! # Quotients of a fixed manifold by a fixed Lie group
Source: https://mathoverflow.net/questions/381130

Topological properties in the proper-action case: in fact it suffices that the
space acted on is connected, locally compact and Hausdorff. This applies to
proper smooth actions on connected manifolds, without requiring freeness.
-/
namespace OMA.S_mo_381130

theorem main : ∀ (G M : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [LocallyCompactSpace M] [MulAction G M]
    [ContinuousSMul G M] [ProperSMul G M],
    ConnectedSpace (MulAction.orbitRel.Quotient G M) ∧
    LocallyCompactSpace (MulAction.orbitRel.Quotient G M) ∧
    T2Space (MulAction.orbitRel.Quotient G M) ∧
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G M)) := by sorry

end OMA.S_mo_381130
