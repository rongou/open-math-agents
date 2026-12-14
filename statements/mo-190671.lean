import Mathlib
/-! # Remainders in compactifications of completely metrizable spaces
https://mathoverflow.net/questions/190671
-/
namespace OMA.S_mo_190671
open Set
/-- Points with no compact neighbourhood in the space itself. -/
def bad (X : Type*) [TopologicalSpace X] : Set X := {x | ¬ ∃ s : Set X, IsCompact s ∧ x ∈ interior s}
theorem main : ∀ (X K : Type*) [MetricSpace X] [CompleteSpace X] [TopologicalSpace K] [CompactSpace K] [T2Space K] (e : X → K), Topology.IsEmbedding e → DenseRange e → (LocallyCompactSpace ((range e)ᶜ : Set K) ↔ IsCompact (bad X)) := by sorry
end OMA.S_mo_190671
