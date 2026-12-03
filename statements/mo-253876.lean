import Mathlib

namespace OMA.S_mo_253876

open Set

/-- The unit sphere in Euclidean three-space. Its negation operation is the antipodal map. -/
abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- MathOverflow 253876 asks whether the two components of the complement of a Jordan
curve on the sphere contain opposite points. The curve is the range of an embedding
of the circle. Points of the complement index its components, with the union equality
expressing that these are all the components. A proof using Schoenflies and the disk
fixed-point theorem appears at https://mathoverflow.net/a/253877. -/
theorem main : ∀ (c : Circle → Sphere), Topology.IsEmbedding c →
    ∀ p ∈ (range c)ᶜ, ∀ q ∈ (range c)ᶜ,
      let A := connectedComponentIn (range c)ᶜ p
      let B := connectedComponentIn (range c)ᶜ q
      A ≠ B → A ∪ B = (range c)ᶜ → ∃ a ∈ A, -a ∈ B := by
  sorry

end OMA.S_mo_253876
