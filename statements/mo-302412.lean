import Mathlib

/-! # Fixed point set with non-empty interior
https://mathoverflow.net/questions/302412
-/
namespace OMA.S_mo_302412

theorem main : ∀ (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Infinite G] [CompactSpace G] [TopologicalSpace.SeparableSpace G] (H K : Subgroup G),
    IsClosed (H : Set G) → FaithfulSMul G (G ⧸ H) → IsClosed (K : Set G) → K ≠ ⊥ →
    ((interior {x : G ⧸ H | ∀ k ∈ K, k • x = x}).Nonempty ↔
      ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ g ∈ U, ∀ k ∈ K, g⁻¹ * k * g ∈ H) := by sorry

end OMA.S_mo_302412
