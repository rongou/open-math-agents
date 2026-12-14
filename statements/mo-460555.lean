import Mathlib

/-!
# Pullback of canonical bundle along a group quotient

Source: https://mathoverflow.net/questions/460555
Asker: Qixian Zhao
Credit: @evnsnclr

For a smooth complex variety with a free action of an affine complex algebraic
group, if its quotient is smooth projective, is the pullback of the canonical
bundle of the quotient isomorphic to the canonical bundle of the variety?

In the opening sentence, variety has its integral, separated, finite-type
meaning. The algebraic group is a finite-type affine group scheme over
`Spec ℂ`. The quotient `Y := X/H` of the free action is the represented
fppf sheaf quotient. Accordingly `p` is flat, locally of finite presentation
and surjective, and `(h, x) ↦ (h • x, x)` identifies
`H ×_{Spec ℂ} X` with `X ×_Y X`. Marc Hoyois uses this torsor
interpretation in his comment.
https://mathoverflow.net/questions/460555#comment1194396_460555

The sentence assuming that `Y` is smooth projective uses projective over
`ℂ`, expressed by a closed immersion into a finite-dimensional projective
space over `ℂ`. The quotient is irreducible because `p` is surjective and
`X` is integral, so the top exterior power on each scheme uses its Krull
dimension. The question's equality of canonical bundles means existence of an
isomorphism of `𝒪_X`-modules. The canonical bundles are constructed by
sheafifying the top exterior powers of the presheaves of Kähler differentials.

At 16 pairs of rational overlap coordinates for each torsor, the numerical
controls compared the transition of the pullback of the canonical bundle of
`ℙ¹` with the transition of the total-space canonical bundle. Both were
`-1/t²` for the product additive torsor with fiber form `du` and for the
multiplicative torsor `𝔸² ∖ {0} → ℙ¹` with fiber form `du/u`.
-/

namespace OMA.S_mo_460555

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped MonoidalCategory

noncomputable abbrev complexPoint : Scheme := Spec (CommRingCat.of ℂ)

noncomputable def scalarsToSections {X : Scheme} (f : X ⟶ complexPoint) :
    (Functor.const X.Opensᵒᵖ).obj (CommRingCat.of ℂ) ⟶ X.presheaf where
  app U := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U.unop (by simp)
  naturality U V i := by
    erw [Functor.const_obj_map, Category.id_comp, Category.assoc, Scheme.Hom.appLE_map]

noncomputable def exteriorRestriction {R S : Type} [CommRing R] [CommRing S]
    (r : R →+* S) (M : ModuleCat R) (N : ModuleCat S)
    (f : M ⟶ (ModuleCat.restrictScalars r).obj N) (n : ℕ) :
    M.exteriorPower n ⟶ (ModuleCat.restrictScalars r).obj (N.exteriorPower n) := by
  let wedge := exteriorPower.ιMulti S n (M := N)
  let P := (ModuleCat.restrictScalars r).obj (N.exteriorPower n)
  let alt : M.AlternatingMap P n :=
    show M [⋀^Fin n]→ₗ[R] P from
    { toFun := fun v => wedge (fun i => f (v i))
      map_update_add' := by
        intro _ v i a b
        have update (x : M) :
            (fun j => f (Function.update v i x j)) = Function.update (fun j => f (v j)) i (f x) :=
          Function.comp_update (fun x : M => f x) v i x
        dsimp
        rw [update (a + b), update a, update b, map_add]
        exact wedge.map_update_add (fun j => show N from f (v j)) i (f a) (f b)
      map_update_smul' := by
        intro _ v i c a
        have update (x : M) :
            (fun j => f (Function.update v i x j)) = Function.update (fun j => f (v j)) i (f x) :=
          Function.comp_update (fun x : M => f x) v i x
        have smul : f (c • a) = r c • (show N from f a) := f.hom.map_smul c a
        change wedge (fun j => f (Function.update v i (c • a) j)) =
          r c • wedge (fun j => f (Function.update v i a j))
        rw [update (c • a), update a, smul]
        exact wedge.map_update_smul (fun j => show N from f (v j)) i (r c) (f a)
      map_eq_zero_of_eq' := by
        intro v i j hv hij
        exact wedge.map_eq_zero_of_eq _ (congrArg f hv) hij }
  exact ModuleCat.exteriorPower.desc alt

noncomputable def exteriorPresheaf {X : Scheme} (M : X.PresheafOfModules) (n : ℕ) :
    X.PresheafOfModules :=
  letI (U : X.Opensᵒᵖ) : CommRing (X.ringCatSheaf.obj.obj U) :=
    inferInstanceAs (CommRing (X.presheaf.obj U))
  { obj U := (M.obj U).exteriorPower n
    map i := exteriorRestriction _ _ _ (M.map i) n
    map_id U := by
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      ext v
      let wedge := ModuleCat.exteriorPower.mk (M := M.obj U) (n := n)
      change exteriorRestriction _ _ _ (M.map (𝟙 U)) n (wedge v) = wedge v
      simp only [exteriorRestriction, wedge]
      erw [ModuleCat.exteriorPower.desc_mk]
      change wedge (fun k => M.map (𝟙 U) (v k)) = wedge v
      congr 1
      funext k
      rw [M.map_id]
      rfl
    map_comp {U V W} i j := by
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      ext v
      let wedge (T : X.Opensᵒᵖ) := ModuleCat.exteriorPower.mk (M := M.obj T) (n := n)
      change exteriorRestriction _ _ _ (M.map (i ≫ j)) n (wedge U v) =
        exteriorRestriction _ _ _ (M.map j) n (exteriorRestriction _ _ _ (M.map i) n (wedge U v))
      simp only [exteriorRestriction, wedge]
      erw [ModuleCat.exteriorPower.desc_mk, ModuleCat.exteriorPower.desc_mk,
        ModuleCat.exteriorPower.desc_mk]
      change wedge W (fun k => M.map (i ≫ j) (v k)) =
        wedge W (fun k => M.map j (M.map i (v k)))
      simp only [M.map_comp_apply] }

noncomputable def canonicalBundle {X : Scheme} (f : X ⟶ complexPoint) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (exteriorPresheaf
      (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' (scalarsToSections f))
      ((topologicalKrullDim X).unbotD 0).toNat)

noncomputable abbrev projectiveGrading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

noncomputable def projectiveSpace (n : ℕ) : Scheme :=
  letI : GradedAlgebra (projectiveGrading n) := MvPolynomial.gradedAlgebra
  Proj (projectiveGrading n)

noncomputable def projectiveStructure (n : ℕ) : projectiveSpace n ⟶ complexPoint := by
  let A := MvPolynomial (Fin (n + 1)) ℂ
  let G := projectiveGrading n
  letI : GradedAlgebra G := MvPolynomial.gradedAlgebra
  let constants : ℂ →+* G 0 := (GradedRing.projZeroRingHom' G).comp MvPolynomial.C
  let sections := CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom G
    (Submonoid.powers (1 : A))).comp constants) ≫
      ProjectiveSpectrum.Proj.awayToSection G (1 : A) ≫
      (projectiveSpace n).presheaf.map (eqToHom (ProjectiveSpectrum.basicOpen_one G).symm).op
  exact (projectiveSpace n).toSpecΓ ≫ Spec.map sections

def IsProjective (Y : Over complexPoint) : Prop :=
  ∃ (n : ℕ) (i : Y.left ⟶ projectiveSpace n),
    IsClosedImmersion i ∧ i ≫ projectiveStructure n = Y.hom

noncomputable abbrev complexSliceProducts := Over.cartesianMonoidalCategory complexPoint

noncomputable def IsTorsor (H X Y : Over complexPoint)
    [letI := complexSliceProducts; GrpObj H]
    [letI := complexSliceProducts; ModObj H X] (p : X ⟶ Y) : Prop :=
  letI := complexSliceProducts
  let action := ModObj.smul (M := H) (X := X)
  let projection := CartesianMonoidalCategory.snd H X
  Flat p.left ∧ LocallyOfFinitePresentation p.left ∧ Surjective p.left ∧
    ∃ invariant : action.left ≫ p.left = projection.left ≫ p.left,
      IsIso (pullback.lift action.left projection.left invariant)

theorem main :
    letI := complexSliceProducts
    ∀ (H X Y : Over complexPoint) [GrpObj H] [ModObj H X] (p : X ⟶ Y),
      IsAffine H.left → LocallyOfFiniteType H.hom →
      IsIntegral X.left → IsSeparated X.hom → QuasiCompact X.hom → Smooth X.hom →
      Smooth Y.hom → IsProjective Y → IsTorsor H X Y p →
      Nonempty ((Scheme.Modules.pullback p.left).obj (canonicalBundle Y.hom) ≅
        canonicalBundle X.hom) := by
  sorry

end OMA.S_mo_460555
