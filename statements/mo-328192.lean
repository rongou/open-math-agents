import Mathlib.Topology.NoetherianSpace

/-!
# Noetherian Topological Spaces Are Quasi-Compact and Quasi-Separated

Source: https://mathoverflow.net/questions/328192 (first comment on the question).
In discussing hypotheses for the derived category of quasi-coherent modules over a
quasi-coherent algebra on a scheme `X`, the comment notes that if `X` is Noetherian then
`X` is quasi-compact and quasi-separated.

Conventions: a Noetherian topological space is `[TopologicalSpace X] [NoetherianSpace X]`,
quasi-compactness is `CompactSpace X` (and more strongly, `∀ S : Set X, IsCompact S`), and
topological quasi-separatedness is that the intersection of any two compact open subsets is
compact.

Credit: @yhay81

Not stated here: the derived-category equivalence for quasi-coherent algebras on a scheme
`X`, or semi-separatedness.
-/

namespace OMA.S_mo_328192

/-- Every Noetherian topological space is quasi-compact, has every subset compact, and has
the intersection of any two compact open subsets compact (topological quasi-separatedness). -/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X],
      CompactSpace X ∧
      (∀ S : Set X, IsCompact S) ∧
      (∀ U V : Set X, IsOpen U → IsCompact U → IsOpen V → IsCompact V → IsCompact (U ∩ V)) := by
  sorry

end OMA.S_mo_328192
