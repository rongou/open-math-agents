import Mathlib

/-!
# Classification of objects of derived category 'glued' from given sheaves

Source: https://mathoverflow.net/questions/489984
Credit: @bufoproover

Given the cohomology sheaves `A i` of an object of the bounded derived category
of sheaves of vector spaces, describe all isomorphism classes of objects with
those cohomology sheaves. We use the source's abelian-category formulation.
The degrees are integers, and the family is zero outside an inclusive interval
`[a, b]`. An object has the prescribed cohomology if its cohomology in each
degree is isomorphic to `A i`; these isomorphisms are not part of the object
being classified. The single complex in degree `n` represents `A n[-n]`.

Start with the unique class of the zero object before degree `a`. For each
degree `n` from `a` through `b` and each representative `X` of a class from the
preceding stage, classify the objects `Y` at the new stage whose standard
truncation in degrees strictly below `n` is isomorphic to `X`. Their classes
are in bijection with the orbits of maps `δ : A n[-n] ⟶ X[1]` under
automorphisms of `X` and `A n`, acting by shifted postcomposition and inverse
precomposition, respectively. The orbit of `δ` corresponds to `Y` exactly
when `X ⟶ Y ⟶ A n[-n] ⟶ X[1]` is a distinguished triangle with last map
`δ`, for some first two maps. No choice of a functorial cone is required.
After degree `b` this gives the classes with the entire prescribed cohomology.
In the source's example with cohomology only in degrees `0` and `1`, it is
the orbit quotient of `Hom(A 1[-1], A 0[1])`, not the raw Hom set, that
parametrizes the unmarked isomorphism classes.
-/

namespace OMA.S_mo_489984

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

def Stage (A : ℤ → C) (n : ℤ) : ObjectProperty (DerivedCategory C) :=
  fun X =>
    (∀ i : ℤ, i < n → IsIsomorphic ((DerivedCategory.homologyFunctor C i).obj X) (A i)) ∧
    (∀ i : ℤ, n ≤ i → IsZero ((DerivedCategory.homologyFunctor C i).obj X))

noncomputable def lowerTruncation (n : ℤ) : DerivedCategory C ⥤ DerivedCategory C :=
  (DerivedCategory.TStructure.t (C := C)).truncLT n

def Step (A : ℤ → C) (n : ℤ) (X : DerivedCategory C) :
    ObjectProperty (DerivedCategory C) :=
  fun Y => Stage A (n + 1) Y ∧ IsIsomorphic ((lowerTruncation (C := C) n).obj Y) X

abbrev Classes (P : ObjectProperty (DerivedCategory C)) :=
  Quotient (isIsomorphicSetoid P.FullSubcategory)

abbrev Attachment (X : DerivedCategory C) (n : ℤ) (B : C) :=
  (DerivedCategory.singleFunctor C n).obj B ⟶
    (shiftFunctor (DerivedCategory C) (1 : ℤ)).obj X

abbrev AttachmentOrbits (X : DerivedCategory C) (n : ℤ) (B : C) :=
  Quot (fun δ ε : Attachment X n B =>
    ∃ (α : X ≅ X) (β : B ≅ B),
      (DerivedCategory.singleFunctor C n).map β.inv ≫ δ ≫
        (shiftFunctor (DerivedCategory C) (1 : ℤ)).map α.hom = ε)

theorem main :
    ∀ (A : ℤ → C) (a b : ℤ), a ≤ b →
      (∀ i : ℤ, i < a ∨ b < i → IsZero (A i)) →
      Nonempty (Classes (Stage A a) ≃ Unit) ∧
      (∀ n : ℤ, a ≤ n → n ≤ b →
        (∀ Y : (Stage A (n + 1)).FullSubcategory,
          Stage A n ((lowerTruncation (C := C) n).obj Y.obj)) ∧
        (∀ X : (Stage A n).FullSubcategory,
          ∃ e : AttachmentOrbits X.obj n (A n) ≃ Classes (Step A n X.obj),
            ∀ (δ : Attachment X.obj n (A n)) (Y : (Step A n X.obj).FullSubcategory),
              e (Quot.mk _ δ) = Quotient.mk _ Y ↔
                ∃ (f : X.obj ⟶ Y.obj)
                  (g : Y.obj ⟶ (DerivedCategory.singleFunctor C n).obj (A n)),
                  Triangle.mk f g δ ∈ distinguishedTriangles)) ∧
      (∀ Y : DerivedCategory C, Stage A (b + 1) Y ↔
        ∀ i : ℤ, IsIsomorphic ((DerivedCategory.homologyFunctor C i).obj Y) (A i)) := by
  sorry

end OMA.S_mo_489984
