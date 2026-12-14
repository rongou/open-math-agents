import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# One-point compactification of the complement of a closed subset of a compact Hausdorff space

Source: https://mathoverflow.net/questions/272371 (top comment on the question by Igor)

A comment on the question states that if `C` is a closed subset of a compact Hausdorff
space `X`, then the one-point compactification of `X \ C` is homeomorphic to the quotient
space `X / C` obtained by collapsing `C` to a single point (assuming `C` is nonempty).

Conventions: `OnePoint {x : X // x ∉ C}` is Mathlib's Alexandroff one-point
compactification of `X \ C`, `collapseSetoid C` is the equivalence relation identifying
all points of `C`, and `≃ₜ` is `Homeomorph`.

Credit: @yhay81

Not stated: smooth manifolds, exotic 7-spheres, bi-Hölder or Lipschitz homeomorphisms,
and the Alexander trick.
-/

namespace OMA.S_mo_272371

/-- The equivalence relation on `X` collapsing a subset `C` to a single point. -/
def collapseSetoid {X : Type} (C : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ C ∧ y ∈ C)
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro x y (rfl | ⟨hx, hy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx⟩
    trans := by
      rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy', hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩
  }

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (C : Set X),
      IsClosed C → C.Nonempty →
      Nonempty (OnePoint {x : X // x ∉ C} ≃ₜ Quotient (collapseSetoid C)) := by
  sorry

end OMA.S_mo_272371
