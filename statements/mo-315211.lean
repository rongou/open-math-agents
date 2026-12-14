import Mathlib.CategoryTheory.Category.Basic

/-!
# Universal property of morphism composition as an initial cowedge (coend)

Source: https://mathoverflow.net/questions/315211 (question preamble).
Credit: @yhay81

The question preamble states that for a locally small category `K` and objects `a, c`,
the composition maps `c_{abc} : K(a, b) × K(b, c) → K(a, c)` have the universal property
of an initial cowedge (coend `∫^{b ∈ K} K(a, b) × K(b, c) ≅ K(a, c)`).

Here we state this universal property for any small category `C` (`CategoryTheory.SmallCategory C`),
objects `a c : C`, and target type `X : Type`: for any dinatural family (cowedge)
`β : ∀ b : C, (a ⟶ b) × (b ⟶ c) → X` satisfying `β b' (f ≫ h, g) = β b (f, h ≫ g)`
for all `f : a ⟶ b`, `h : b ⟶ b'`, `g : b' ⟶ c`, there exists a unique function
`u : (a ⟶ c) → X` such that `u (f ≫ g) = β b (f, g)` for all `b`, `f`, `g`.

Not stated here: the remainder of the question concerning representable Yoneda structures
and internalizing this universal property in a 2-category.
-/

namespace OMA.S_mo_315211

open CategoryTheory

theorem main : ∀ (C : Type) [SmallCategory C] (a c : C) (X : Type)
    (β : ∀ b : C, (a ⟶ b) × (b ⟶ c) → X),
    (∀ (b b' : C) (f : a ⟶ b) (h : b ⟶ b') (g : b' ⟶ c),
      β b' (f ≫ h, g) = β b (f, h ≫ g)) →
    ∃! u : (a ⟶ c) → X, ∀ (b : C) (f : a ⟶ b) (g : b ⟶ c),
      u (f ≫ g) = β b (f, g) := by
  sorry

end OMA.S_mo_315211
