import Mathlib

/-! # a small question about abelian variety
Source: MathOverflow question 84468
Let A be an abelian variety over a field k and let L be a number field with ring of integers R.
The embedding of R into the endomorphism ring of A is expressed by an R-module structure on the
functor of points, with distinct scalars acting distinctly on the identity point of A.
For every fractional ideal P of R in L, tensoring this functor with P is represented by an abelian
variety over k, naturally as a functor of additive groups on all k-schemes.
Abelian varieties are taken to be proper geometrically integral commutative group schemes. -/

namespace OMA.S_mo_84468

open AlgebraicGeometry CategoryTheory

universe u

theorem main :
    ∀ (k L : Type u) [Field k] [Field L] [NumberField L],
      let S := Spec (CommRingCat.of k)
      let R := NumberField.RingOfIntegers L
      let U := forget₂ (ModuleCat.{u} R) AddCommGrpCat ⋙
        forget₂ AddCommGrpCat AddGrpCat
      ∀ (A : AddGrp (Over S)),
        IsProper A.X.hom → GeometricallyIntegral A.X.hom → IsCommAddMonObj A.X →
        ∀ (F : (Over S)ᵒᵖ ⥤ ModuleCat.{u} R)
          (e : F ⋙ U ≅ yonedaAddGrpObj A.X),
          let t : F.obj (Opposite.op A.X) :=
            AddGrpCat.Hom.hom (e.inv.app (Opposite.op A.X)) (𝟙 A.X)
          Function.Injective (fun r : R => r • t) →
          ∀ (P : FractionalIdeal (nonZeroDivisors R) L),
            ∃ B : AddGrp (Over S),
              IsProper B.X.hom ∧ GeometricallyIntegral B.X.hom ∧ IsCommAddMonObj B.X ∧
              Nonempty
                (F ⋙ MonoidalCategory.tensorRight (ModuleCat.of R ↥(P : Submodule R L)) ⋙ U
                  ≅ yonedaAddGrpObj B.X) := by
  sorry

end OMA.S_mo_84468