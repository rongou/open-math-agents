import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens

/-!
# Relating properties of geometric morphisms to the inverse image of the generic model

Source: https://mathoverflow.net/questions/419542

The question asks whether properties of the `𝕋`-model `p* U` alone can characterize when
a geometric morphism `p : X → [𝕋]` exhibits `X` as a presheaf topos over `Set[𝕋]`.
For the initial (empty) geometric theory `𝕋`, the classifying topos is `Set`, and every
Grothendieck topos `X` carries the unique terminal `𝕋`-model `1`, so no property of `p* U`
alone can distinguish presheaf topoi from non-presheaf topoi. To confirm that not every
Grothendieck topos over `Set` is a presheaf topos, we formalize the claim that the
subobject lattice `Sub(1) ≅ Opens ℝ` of `Sh(ℝ)` is order-isomorphic to the subobject
lattice `Sub(1)` (downward-closed sets of objects) of some small presheaf topos
`Cᵒᵖ ⥤ Type`, and disprove it.

Credit: @yhay81
-/

namespace OMA.S_mo_419542

open CategoryTheory

/-- The lattice of subobjects of the terminal object in the presheaf topos `Cᵒᵖ ⥤ Type`:
sets of objects of `C` closed under precomposition (equivalently, subfunctors of the
terminal presheaf). -/
structure PresheafSubterminal (C : Type) [Category.{0} C] where
  carrier : Set C
  downward_closed : ∀ {X Y : C}, (X ⟶ Y) → Y ∈ carrier → X ∈ carrier

instance (C : Type) [Category.{0} C] : PartialOrder (PresheafSubterminal C) where
  le S T := S.carrier ⊆ T.carrier
  le_refl S := Set.Subset.rfl
  le_trans _ _ _ h1 h2 := Set.Subset.trans h1 h2
  le_antisymm S T h1 h2 := by
    cases S; cases T; congr; exact Set.Subset.antisymm h1 h2

/-- Does there exist a small category `C` whose presheaf topos `Cᵒᵖ ⥤ Type` has
subobject lattice `Sub(1)` order-isomorphic to `Opens ℝ` (the `Sub(1)` lattice of `Sh(ℝ)`)? -/
theorem main :
    ∃ (C : Type) (_ : Category.{0} C),
      Nonempty (TopologicalSpace.Opens ℝ ≃o PresheafSubterminal C) := by
  sorry

end OMA.S_mo_419542
