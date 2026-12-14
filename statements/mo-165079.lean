import Mathlib

namespace OMA.S_mo_165079

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

section

variable (R : Type u) [CommRing R] (n : ℕ)

noncomputable local instance : GradedAlgebra
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  MvPolynomial.gradedAlgebra

/-- Projective n-space over the spectrum of R, with its structure map. -/
noncomputable def projectiveSpace :
    Over (Spec (CommRingCat.of R)) :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  Over.mk (Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom (algebraMap R (grading 0))))

end

noncomputable def relativeProjectiveSpace {K : Type u} [CommRing K]
    {B : Scheme.{u}} (p : B ⟶ Spec (CommRingCat.of K)) (n : ℕ) : Over B :=
  Over.mk (pullback.snd (projectiveSpace K n).hom p)

def ProjectiveOver {K : Type u} [CommRing K] {X B : Scheme.{u}}
    (p : B ⟶ Spec (CommRingCat.of K)) (π : X ⟶ B) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ (relativeProjectiveSpace p n).left),
    IsClosedImmersion j ∧ j ≫ (relativeProjectiveSpace p n).hom = π

def QuasiProjectiveOver {K : Type u} [CommRing K] {B : Scheme.{u}}
    (p : B ⟶ Spec (CommRingCat.of K)) : Prop :=
  ∃ (n : ℕ) (j : B ⟶ (projectiveSpace K n).left),
    IsImmersion j ∧ j ≫ (projectiveSpace K n).hom = p

def FlatOver {X B : Scheme.{u}} (π : X ⟶ B) (F : X.Modules) : Prop :=
  ∀ x : X,
    letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    letI := Module.compHom (F.presheaf.stalk x) (π.stalkMap x).hom
    Module.Flat (B.presheaf.stalk (π x)) (F.presheaf.stalk x)

noncomputable def comparison {X B : Scheme.{u}} (π : X ⟶ B)
    (F : X.Modules) (b : B) :
    (Scheme.Modules.pullback (B.fromSpecResidueField b)).obj
      ((Scheme.Modules.pushforward π).obj F) ⟶
    (Scheme.Modules.pushforward (π.fiberToSpecResidueField b)).obj
      ((Scheme.Modules.pullback (π.fiberι b)).obj F) :=
  let i := B.fromSpecResidueField b
  let f := π.fiberι b
  let q := π.fiberToSpecResidueField b
  let G := (Scheme.Modules.pullback f).obj F
  ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv
    ((Scheme.Modules.pushforward π).obj F) ((Scheme.Modules.pushforward q).obj G)).symm
    (((Scheme.Modules.pushforward π).map
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F)) ≫
      (Scheme.Modules.pushforwardComp f π).hom.app G ≫
      (Scheme.Modules.pushforwardCongr (π.fiber_fac b)).hom.app G ≫
      (Scheme.Modules.pushforwardComp q i).inv.app G)

/--
MathOverflow 165079, Cohomology and proper base change, asked by user45397.
https://mathoverflow.net/questions/165079

Let π be flat, projective and surjective over ℂ, with smooth quasi-projective
base curve B. Let F be coherent and flat over B, with π_* F locally free.
At each closed point b of B, does the canonical map from the fiber of π_* F
at b to the global sections of F pulled back to the scheme-theoretic fiber
have an inverse?

The phrase over ℂ is expressed by the structure maps pX and pB and the
commuting triangle. Projective means a closed immersion into finite relative
projective space over B. Smooth quasi-projective curve means smooth over ℂ,
admitting a locally closed immersion into projective space over ℂ, and
nonempty with all irreducible components of Krull dimension one. On the
locally Noetherian source, coherent is expressed by local finite presentation.
Flat over B uses the stalks as modules over the corresponding base stalks.

The displayed isomorphism is interpreted as the canonical map, following the
answer's identification with the restriction map r. Both sides are represented
as module sheaves on Spec k(b). Pulling back along the residue-field point
gives the tensor product of the pushforward stalk with k(b). Pushing the
restricted sheaf from the scheme-theoretic fiber to Spec k(b) gives its
global sections. The condition that b is closed makes the fiber map a
closed immersion as in the question.

Numerical control. In the projective family x₀y₀ = t x₁y₁ in
ℙ¹ × ℙ¹ over the affine t-line, the special fiber has two components
meeting in a single node, as in the corrected example in the answer's
comments (https://mathoverflow.net/questions/165079#comment420800_165089).
For the line bundles 𝒪(d, -d) with d = 0, 1, 2, exact rational
row reduction of the node matching condition gave special-fiber section
dimensions 1, 1, 2, compared with smooth-fiber dimension 1 in each case.
For d = 2 this is the degree pattern of the answer's 𝒪(2E).

Not stated here: the separate question with F replaced by the structure
sheaf. This statement selects the first part, for an arbitrary coherent F.
-/
theorem main : ∀ (X B : Scheme) (pX : X ⟶ Spec (CommRingCat.of ℂ))
    (pB : B ⟶ Spec (CommRingCat.of ℂ)) (π : X ⟶ B)
    (hover : π ≫ pB = pX)
    [Smooth pB] (hquasi : QuasiProjectiveOver pB) (hne : Nonempty B)
    (hcurve : ∀ Z ∈ irreducibleComponents B, topologicalKrullDim Z = 1)
    [Flat π] (hproj : ProjectiveOver pB π) [Surjective π]
    (F : X.Modules) (hcoh : SheafOfModules.IsFinitePresentation F)
    (hflat : FlatOver π F)
    (hfree : SheafOfModules.IsLocallyFree ((Scheme.Modules.pushforward π).obj F))
    (b : B) (hb : IsClosed ({b} : Set B)),
    IsIso (comparison π F b) := by
  sorry

end OMA.S_mo_165079
