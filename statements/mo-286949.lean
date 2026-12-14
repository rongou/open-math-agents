import Mathlib.Topology.Sets.Opens

/-!
# Open sets of a topological space form a frame and continuous maps induce frame homomorphisms

Source: https://mathoverflow.net/questions/286949 (question body).
Credit: @yhay81

The question recalls that a frame is a complete lattice satisfying the infinite distributivity
identity `x ⊓ ⨆ i, y i = ⨆ i, (x ⊓ y i)`, that a frame homomorphism preserves finite meets,
arbitrary joins, `⊥`, and `⊤`, and that the open sets of any topological space form a frame.

We formalize this using `TopologicalSpace.Opens X` (which carries its `CompleteLattice`
structure): (1) finite meets distribute over arbitrary joins in `Opens X`, and (2) every
continuous map `f : X → Y` induces a frame homomorphism `φ : Opens Y → Opens X` preserving
`⊥`, `⊤`, binary meets, and arbitrary joins.

Not stated here: forcing extensions or when two frames can be forced to be homeomorphic.
-/

namespace OMA.S_mo_286949

open TopologicalSpace

/-- The open sets `Opens X` of any topological space `X` satisfy the frame distributivity law,
and every continuous map `f : X → Y` induces a frame homomorphism `Opens Y → Opens X`. -/
theorem main :
    (∀ (X : Type) [TopologicalSpace X] (U : Opens X) (ι : Type) (V : ι → Opens X),
      U ⊓ (⨆ i, V i) = ⨆ i, (U ⊓ V i)) ∧
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f →
        ∃ φ : Opens Y → Opens X,
          φ ⊥ = ⊥ ∧ φ ⊤ = ⊤ ∧
          (∀ U V, φ (U ⊓ V) = φ U ⊓ φ V) ∧
          (∀ (ι : Type) (V : ι → Opens Y), φ (⨆ i, V i) = ⨆ i, φ (V i))) := by
  sorry

end OMA.S_mo_286949
