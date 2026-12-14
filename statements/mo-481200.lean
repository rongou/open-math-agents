import Mathlib

/-!
# Is the deformation of a C∞-manifold over Artin local algebra trivial?

Source: https://mathoverflow.net/questions/481200
Credit: @bufoproover

Let X be a compact smooth real manifold without boundary, with the usual
Hausdorff and second-countability conventions, modeled on ℝⁿ for arbitrary
n ≥ 0. Let (A, m) be a commutative Artinian local ℂ-algebra with an
identification of A/m with ℂ as a ℂ-algebra.

Since Spec A has one point, a deformation on the underlying space X is a sheaf
F of ordinary commutative unital A-algebras, flat over A at every stalk, together
with an isomorphism of sheaves of ℂ-algebras from F/mF to the sheaf O of
complex-valued smooth functions on X. No topology or extra smooth operations
are required on the algebras of F.

Is every such deformation trivial? The conjectured answer is yes: there exists
an isomorphism of sheaves of A-algebras from F to O ⊗₍ℂ₎ A. Triviality does
not require its reduction to agree with the given special-fiber isomorphism.

A sheaf of R-algebras is represented by a commutative-ring sheaf under the
constant sheaf of rings R. Base change is a pushout of commutative-ring sheaves,
computed by sheafifying the presheaf pushout. Base change along A → A/m ≃ ℂ
gives the quotient sheaf F/mF with its special-fiber ℂ-algebra structure.
-/

namespace OMA.S_mo_481200

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContDiff Manifold

abbrev RingSheaf (X : TopCat.{0}) :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{0}

noncomputable def constantRings (X : TopCat.{0}) :
    CommRingCat.{0} ⥤ RingSheaf X :=
  constantSheaf (Opens.grothendieckTopology X) CommRingCat

noncomputable def constantHomEquiv (X : TopCat.{0})
    (R : CommRingCat.{0}) (F : RingSheaf X) :
    ((constantRings X).obj R ⟶ F) ≃ (R ⟶ F.obj.obj (op ⊤)) :=
  (constantSheafAdj (Opens.grothendieckTopology X) CommRingCat
    (Preorder.isTerminalTop (Opens X))).homEquiv R F

noncomputable def changeBase {X : TopCat.{0}} {R S : CommRingCat.{0}}
    (f : R ⟶ S) (F : Under ((constantRings X).obj R)) :
    Under ((constantRings X).obj S) := by
  let J := Opens.grothendieckTopology X
  let forgetSheaf := sheafToPresheaf J CommRingCat.{0}
  let sheafify := presheafToSheaf J CommRingCat.{0}
  let i := pushout.inr (forgetSheaf.map F.hom)
    (forgetSheaf.map ((constantRings X).map f))
  exact Under.mk
    (CategoryTheory.inv
      ((sheafificationAdjunction J CommRingCat.{0}).counit.app ((constantRings X).obj S))
      ≫ sheafify.map i)

def stalkwiseFlat {X : TopCat.{0}} {A : Type} [CommRing A]
    (F : Under ((constantRings X).obj (CommRingCat.of A))) : Prop :=
  ∀ x : X,
    let T := TopCat.Presheaf.stalk (X := X) F.right.obj x
    let g : CommRingCat.of A ⟶ T :=
      (constantHomEquiv X (CommRingCat.of A) F.right F.hom) ≫
        TopCat.Presheaf.germ (X := X) F.right.obj ⊤ x (by simp)
    letI : Algebra A T := g.hom.toAlgebra
    Module.Flat A T

noncomputable def smoothComplexAlgebra {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type)
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (𝓘(ℝ, E)) ∞ X] :
    Under ((constantRings (TopCat.of X)).obj (CommRingCat.of ℂ)) := by
  letI : ContMDiffRing (𝓘(ℝ, ℂ)) ∞ ℂ :=
    { contMDiff_add := by
        have h : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 + p.2) :=
          contDiff_fst.add contDiff_snd
        first
        | exact h.contMDiff
        | rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact h.contMDiff
      contMDiff_mul := by
        have h : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
          contDiff_fst.mul contDiff_snd
        first
        | exact h.contMDiff
        | rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact h.contMDiff }
  let O : RingSheaf (TopCat.of X) :=
    smoothSheafCommRing (𝓘(ℝ, E)) (𝓘(ℝ, ℂ)) X ℂ
  let c : ℂ →+* O.obj.obj (op ⊤) :=
    { toFun := fun z => ⟨fun _ => z, contMDiff_const⟩
      map_one' := by apply Subtype.ext; rfl
      map_mul' := by intro a b; apply Subtype.ext; rfl
      map_zero' := by apply Subtype.ext; rfl
      map_add' := by intro a b; apply Subtype.ext; rfl }
  exact Under.mk
    ((constantHomEquiv (TopCat.of X) (CommRingCat.of ℂ) O).symm
      (CommRingCat.ofHom c))

theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [CompactSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
      [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ X]
      (A : Type) [CommRing A] [Algebra ℂ A] [IsArtinianRing A] [IsLocalRing A]
      (e : IsLocalRing.ResidueField A ≃ₐ[ℂ] ℂ)
      (F : Under ((constantRings (TopCat.of X)).obj (CommRingCat.of A))),
      let O := smoothComplexAlgebra (E := EuclideanSpace ℝ (Fin n)) X
      stalkwiseFlat F →
      (changeBase
        (CommRingCat.ofHom (e.toAlgHom.toRingHom.comp (IsLocalRing.residue A))) F
        ≅ O) →
      Nonempty (F ≅ changeBase (CommRingCat.ofHom (algebraMap ℂ A)) O) := by
  sorry

end OMA.S_mo_481200
