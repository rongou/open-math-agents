import Mathlib

/-!
# MathOverflow 423012: is the naive version of Chevalley's theorem still true?

Source: https://mathoverflow.net/questions/423012

Chevalley's theorem says that the image of a constructible set under a morphism of finite
presentation is constructible. The question asks whether the following weaker variant holds:

> Let `f : X → Y` be a morphism of finite type and `C ⊆ X` a finite union of locally closed
> sets. Then `f(C)` is also a finite union of locally closed sets.

Translation choices:
* A morphism of finite type is a morphism that is locally of finite type and quasi-compact,
  as in EGA and the Stacks project (`LocallyOfFiniteType f` and `QuasiCompact f` in Mathlib).
* A finite union of locally closed sets is a set equal to `⋃₀ 𝒮` for some finite family `𝒮`
  of subsets, each locally closed in the sense of Mathlib's `IsLocallyClosed`
  (the intersection of an open set and a closed set).
* `f '' C` is the image of `C` under the underlying continuous map of `f`.
-/

namespace OMA.S_mo_423012

open AlgebraicGeometry

universe u

/-- `s` is a finite union of locally closed subsets of `T`. -/
def IsFiniteUnionOfLocallyClosed {T : Type*} [TopologicalSpace T] (s : Set T) : Prop :=
  ∃ 𝒮 : Set (Set T), 𝒮.Finite ∧ (∀ t ∈ 𝒮, IsLocallyClosed t) ∧ s = ⋃₀ 𝒮

/-- The naive Chevalley claim: images of finite unions of locally closed sets under morphisms
of finite type are finite unions of locally closed sets. -/
theorem main :
    ∀ (X Y : Scheme.{u}) (f : X ⟶ Y), LocallyOfFiniteType f → QuasiCompact f →
      ∀ C : Set X, IsFiniteUnionOfLocallyClosed C → IsFiniteUnionOfLocallyClosed (f '' C) := by
  sorry

end OMA.S_mo_423012
