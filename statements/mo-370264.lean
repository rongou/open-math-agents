import Mathlib

namespace OMA.S_mo_370264

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

noncomputable abbrev projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

noncomputable def projectiveSpaceToBase (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (CommRingCat.of k) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    MvPolynomial.gradedAlgebra
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  let c : k →+* 𝒜 0 := (GradedRing.projZeroRingHom' 𝒜).comp MvPolynomial.C
  exact Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom c)

def projectiveOver {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (y : Y ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ pullback y (projectiveSpaceToBase k n)),
    IsClosedImmersion j ∧ j ≫ pullback.fst y (projectiveSpaceToBase k n) = f

noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

noncomputable def higherDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : InjectiveResolution (structureModule X)) (i : ℕ) : Y.Modules :=
  ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)
    |>.obj I.cocomplex).homology i

def torsionFree {Y : Scheme.{u}} (M : Y.Modules) : Prop :=
  ∀ (U : Y.Opens) (a : Γ(Y, U)) (s : Γ(M, U)), a ≠ 0 → a • s = 0 → s = 0

/--
MathOverflow https://mathoverflow.net/questions/370264, asked by xin fu.

Q1 asks whether every higher direct image of the structure sheaf, including degree
zero, is torsion free for a surjective projective morphism of smooth projective
varieties whose target has dimension greater than one.

In the opening sentence, varieties are taken to be integral schemes, smooth and
projective over a common field, and the morphism is over that field. The
sentence leaves the field unspecified. Projectivity is expressed by a closed
immersion into finite-dimensional projective space over the target, constructed
by base change from the field. Q1 uses Krull dimension and quantifies over all
natural-number cohomological degrees. The direct images are computed by applying
pushforward to an injective resolution of the structure sheaf as a module and
taking homology in each cohomological degree. Any one injective resolution
computes all the degrees. Their torsion freeness is expressed by injectivity of
multiplication by nonzero functions on sections over every open, the
sectionwise criterion over an integral target.

Lean checks verified that the dimension bound excludes 1 and includes 2, that
two injective resolutions give isomorphic direct images in each degree, and
that the ordinary pushforward satisfies the torsion criterion for surjective
quasi-compact morphisms of integral schemes.

Not stated here: the request for a natural counterexample and the background
assertion about curves, since the statement is the universal assertion in Q1.
-/
theorem main :
    ∀ (k : Type u) [Field k] (X Y : Scheme.{u})
      (x : X ⟶ Spec (CommRingCat.of k)) (y : Y ⟶ Spec (CommRingCat.of k))
      (f : X ⟶ Y),
      f ≫ y = x →
      IsIntegral X → IsIntegral Y →
      Smooth x → Smooth y →
      projectiveOver x (𝟙 _) → projectiveOver y (𝟙 _) →
      Surjective f → projectiveOver f y →
      1 < topologicalKrullDim Y →
      ∃ I : InjectiveResolution (structureModule X),
        ∀ i : ℕ, torsionFree (higherDirectImage f I i) := by
  sorry

end OMA.S_mo_370264
