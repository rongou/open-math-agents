import Mathlib
/-! # Reduction of torsion points on Neron Model
Source: MathOverflow question 271883
Let K be a finite extension of the p-adic numbers, R its ring of integers given by integral closure, and k its residue field.
The Néron model is presented as a smooth separated group scheme of finite type over R with the Néron mapping property and an abelian variety as its generic fiber.
A point belongs to the identity component if its specialization lies in the connected component of the identity in the special fiber.
For every natural number n not divisible by p, reduction is injective on the n-torsion R-points of the identity component, with values in its special fiber's k-points. -/
namespace OMA.S_mo_271883

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra (Padic p) K]
      [FiniteDimensional (Padic p) K],
    letI : Algebra (PadicInt p) K :=
      ((algebraMap (Padic p) K).comp (algebraMap (PadicInt p) (Padic p))).toAlgebra
    let integers := integralClosure (PadicInt p) K
    let R : Type u := ↥integers
    ∀ [IsLocalRing R],
    let S : Scheme.{u} := Spec (CommRingCat.of R)
    let generic : Spec (CommRingCat.of K) ⟶ S :=
      Spec.map (CommRingCat.ofHom integers.val.toRingHom)
    letI : CartesianMonoidalCategory (Over S) := Over.cartesianMonoidalCategory S
    letI : BraidedCategory (Over S) := Over.braidedCategory S
    ∀ (X : Over S) [GrpObj X] [IsCommMonObj X],
    let A := (Over.pullback generic).obj X
    Smooth X.hom → IsSeparated X.hom → QuasiCompact X.hom →
    IsProper A.hom → GeometricallyConnected A.hom →
    (∀ Y : Over S, Smooth Y.hom →
      Function.Bijective (fun f : Y ⟶ X => (Over.pullback generic).map f)) →
    ∀ n : ℕ, ¬ (p ∣ n) →
    let k := IsLocalRing.ResidueField R
    let T : Scheme.{u} := Spec (CommRingCat.of k)
    let special : T ⟶ S := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    letI : Group (Over.mk (𝟙 S) ⟶ X) := CategoryTheory.Hom.group
    let specialFiber : Over T := Over.mk (pullback.snd X.hom special)
    let reduce : (Over.mk (𝟙 S) ⟶ X) → (Over.mk (𝟙 T) ⟶ specialFiber) :=
      fun x =>
        let h : (special ≫ x.left) ≫ X.hom = (𝟙 T) ≫ special := by
          have hx : x.left ≫ X.hom = 𝟙 S := Over.w x
          simp only [Category.assoc, hx, Category.comp_id, Category.id_comp]
        Over.homMk (pullback.lift (f := X.hom) (g := special) (special ≫ x.left) (𝟙 T) h)
          (pullback.lift_snd (special ≫ x.left) (𝟙 T) h)
    let point : ↥T := IsLocalRing.closedPoint k
    let identityComponent : Set ↥(specialFiber.left) :=
      connectedComponent ((reduce 1).left point)
    Function.Injective
      (fun x : {x : Over.mk (𝟙 S) ⟶ X //
          x ^ n = 1 ∧ (reduce x).left point ∈ identityComponent} =>
        (⟨reduce x.1, x.2.2⟩ :
          {y : Over.mk (𝟙 T) ⟶ specialFiber // y.left point ∈ identityComponent})) := by
  sorry

end OMA.S_mo_271883