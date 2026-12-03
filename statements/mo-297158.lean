import Mathlib

/-!
# MathOverflow 297158: affine schemes via limits of rings

Source: https://mathoverflow.net/questions/297158

Let `I` be a small category, `i ↦ R_i` a functor from `I` to commutative rings and `X` a
scheme. The morphisms `Spec R_i → Spec (lim R_i)` induce a natural map
`Hom(Spec (lim R_i), X) → lim_i Hom(Spec R_i, X)`. The claim is that `X` is affine if and only
if this map is bijective for every small diagram of commutative rings.

Translation choices:
* `R : I ⥤ CommRingCat.{u}` with `I : Type u` a small category, and `X : Scheme.{u}`.
* The limit of the sets `Hom(Spec R_i, X)` (transition maps are precomposition with
  `Spec.map (R.map φ)`) is the set of compatible families
  `g i : Spec (R i) ⟶ X` with `Spec.map (R.map φ) ≫ g i = g j` for all `φ : i ⟶ j`.
* Bijectivity of the natural map `h ↦ (Spec.map (limit.π R i) ≫ h)_i` onto this set is
  stated as: every compatible family has exactly one preimage `h`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_297158

universe u

/-- A scheme `X` is affine if and only if, for every small diagram of commutative rings `R`,
the natural map `Hom(Spec (lim R), X) → lim_i Hom(Spec (R i), X)` is bijective. -/
theorem main : ∀ X : Scheme.{u},
    IsAffine X ↔
      ∀ (I : Type u) [SmallCategory I] (R : I ⥤ CommRingCat.{u})
        (g : ∀ i, Spec (R.obj i) ⟶ X),
        (∀ (i j : I) (φ : i ⟶ j), Spec.map (R.map φ) ≫ g i = g j) →
          ∃! h : Spec (limit R) ⟶ X, ∀ i, Spec.map (limit.π R i) ≫ h = g i := by
  sorry

end OMA.S_mo_297158
