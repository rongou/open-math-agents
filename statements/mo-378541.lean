import Mathlib

namespace OMA.S_mo_378541

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

universe u v

variable {X : Scheme.{u}}

abbrev RingSheaf (X : Scheme.{u}) := Sheaf (Opens.grothendieckTopology (X : TopCat.{u})) RingCat.{u}

noncomputable def thickening (I : X.IdealSheafData) (n : ℕ) :=
  (I ^ (n + 1)).subscheme

noncomputable def thickeningInclusion (I : X.IdealSheafData) (n : ℕ) : thickening I n ⟶ X :=
  (I ^ (n + 1)).subschemeι

noncomputable def thickeningTransition (I : X.IdealSheafData) (n : ℕ) :
    thickening I n ⟶ thickening I (n + 1) :=
  Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.le_def.mpr fun _ =>
    Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

noncomputable def pushforwardRings {Y : Scheme.{u}} (f : Y ⟶ X) :
    RingSheaf Y ⥤ RingSheaf X :=
  (Opens.map f.base).sheafPushforwardContinuous _ _ _

noncomputable def stageRing (I : X.IdealSheafData) (n : ℕ) : RingSheaf X :=
  (pushforwardRings (thickeningInclusion I n)).obj (thickening I n).ringCatSheaf

noncomputable def quotientMap (I : X.IdealSheafData) (n : ℕ) :
    X.ringCatSheaf ⟶ stageRing I n :=
  (thickeningInclusion I n).toRingCatSheafHom

noncomputable def pushforwardRingMap {Y W : Scheme.{u}} (i : Y ⟶ X) (j : W ⟶ Y)
    (k : W ⟶ X) (h : j ≫ i = k) :
    { f : (pushforwardRings i).obj Y.ringCatSheaf ⟶ (pushforwardRings k).obj W.ringCatSheaf //
      i.toRingCatSheafHom ≫ f = k.toRingCatSheafHom } := by
  subst k
  exact ⟨(pushforwardRings i).map j.toRingCatSheafHom, rfl⟩

noncomputable def stageStepData (I : X.IdealSheafData) (n : ℕ) :=
  pushforwardRingMap (thickeningInclusion I (n + 1)) (thickeningTransition I n) (thickeningInclusion I n)
    (Scheme.IdealSheafData.inclusion_subschemeι _)

noncomputable def stageStep (I : X.IdealSheafData) (n : ℕ) :
    stageRing I (n + 1) ⟶ stageRing I n :=
  (stageStepData I n).val

noncomputable def ringTower (I : X.IdealSheafData) : ℕᵒᵖ ⥤ RingSheaf X :=
  Functor.ofOpSequence (stageStep I)

noncomputable def completedRing (I : X.IdealSheafData) : RingSheaf X :=
  limit (ringTower I)

noncomputable def completionProjection (I : X.IdealSheafData) (n : ℕ) :
    completedRing I ⟶ stageRing I n :=
  limit.π (ringTower I) (op n)

noncomputable def restrictScalars {A B : RingSheaf X} (f : A ⟶ B) :
    SheafOfModules.{u} B ⥤ SheafOfModules.{u} A :=
  SheafOfModules.pushforward (F := 𝟭 X.Opens) (S := A) (R := B) f

noncomputable def extendScalars {A B : RingSheaf X} (f : A ⟶ B) :
    SheafOfModules.{u} A ⥤ SheafOfModules.{u} B :=
  SheafOfModules.forget A ⋙
    PresheafOfModules.pullback.{u} (F := 𝟭 X.Opens) (S := A.obj) (R := B.obj) f.hom ⋙
    PresheafOfModules.sheafification (R₀ := B.obj) (𝟙 B.obj)

noncomputable def scalarAdjunction {A B : RingSheaf X} (f : A ⟶ B) :
    extendScalars f ⊣ restrictScalars f :=
  SheafOfModules.PullbackConstruction.adjunction.{u}
    (F := 𝟭 X.Opens) (S := A) (R := B) f

noncomputable def restrictScalarsComp {A B C : RingSheaf X} (f : A ⟶ B) (g : B ⟶ C)
    (N : SheafOfModules.{u} C) :
    (restrictScalars f).obj ((restrictScalars g).obj N) ≅
      (restrictScalars (f ≫ g)).obj N :=
  Iso.refl _

noncomputable def reduction (I : X.IdealSheafData) (M : SheafOfModules.{u} X.ringCatSheaf) (n : ℕ) :
    SheafOfModules.{u} (stageRing I n) :=
  (extendScalars (quotientMap I n)).obj M

noncomputable def reductionStep (I : X.IdealSheafData) (M : SheafOfModules.{u} X.ringCatSheaf) (n : ℕ) :
    SheafOfModules.Hom (reduction I M (n + 1))
      ((restrictScalars (stageStep I n)).obj (reduction I M n)) :=
  ((scalarAdjunction (quotientMap I (n + 1))).homEquiv _ _).symm
    ((scalarAdjunction (quotientMap I n)).unit.app M ≫
      eqToHom (congrArg (fun f => (restrictScalars f).obj (reduction I M n))
        (stageStepData I n).property.symm) ≫
      (restrictScalarsComp (quotientMap I (n + 1)) (stageStep I n) (reduction I M n)).inv)

noncomputable def completedModule (I : X.IdealSheafData) (M : SheafOfModules.{u} X.ringCatSheaf) :
    SheafOfModules.{u} (completedRing I) :=
  limit (Functor.ofOpSequence (C := SheafOfModules.{u} (completedRing I))
    (X := fun n => (restrictScalars (completionProjection I n)).obj (reduction I M n))
    fun n => (restrictScalars (completionProjection I (n + 1))).map (reductionStep I M n) ≫
      (restrictScalarsComp (completionProjection I (n + 1)) (stageStep I n) (reduction I M n)).hom ≫
      eqToHom (congrArg (fun f => (restrictScalars f).obj (reduction I M n)) (by
        have h := limit.w (ringTower I) (homOfLE (Nat.le_add_right n 1)).op
        simpa only [completionProjection, completedRing, ringTower,
          Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_obj, unop_op] using! h)))

def Coherent {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A : Sheaf J RingCat.{u}} [∀ U, HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ U V, HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{u}]
    [∀ U V, ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (M : SheafOfModules.{u} A) : Prop :=
  M.IsFiniteType ∧ ∀ (U : C) (n : ℕ)
    (f : SheafOfModules.free (R := A.over U) (ULift.{u} (Fin n)) ⟶ M.over U), (kernel f).IsFiniteType

def IsVectorBundle {A : RingSheaf X} (E : SheafOfModules.{u} A) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ),
    Nonempty (E.over U ≅ SheafOfModules.free (R := A.over U) (ULift.{u} (Fin n)))

/--
MathOverflow question 378541 by user127776
https://mathoverflow.net/questions/378541

If a vector bundle on the formal completion of a scheme X along a closed
subscheme Z is the completion of a coherent sheaf on every affine open of X,
is it the completion of a coherent sheaf on X?

The opening sentence specifies a scheme, a closed subscheme and a vector bundle.
The ideal sheaf I defines Z, and the n-th thickening is cut out by I^(n+1).
The formal structure sheaf is the inverse limit of the pushed-forward structure
sheaves of these thickenings. A sheaf on the closed support is represented by
its direct image on X. A vector bundle is a finite locally free module over
the completed structure sheaf, with the rank allowed to vary locally. Coherence
means finite type with finite-type kernels of all local maps from finite free
modules (Stacks Project, https://stacks.math.columbia.edu/tag/01BV).

The sentence saying there is a coherent sheaf on each affine is expressed using
every affine open U. An ambient module in that hypothesis represents the local
sheaf by restriction to U. Every local sheaf can be represented this way by its
direct image under the open immersion, and coherence is required on U.
The two occurrences of extends mean isomorphism after I-adic completion.
Completion of a module is the inverse limit of its reductions by the ideal powers.
Restriction to an open commutes with these reductions and with their inverse limit.

Not stated here: the two-affine pushforward and kernel construction is a
proposed approach to the main extension question.

Checks. For affine X the local hypothesis applies to X itself. For the
punctured affine-space example, take the complement of the t-axis in affine
three-space over the rationals, with Z cut out by t. On the overlap of D(x)
and D(y), the line bundle has transition exp(t/(xy)). Its reduction at t=0 is
trivial, and on every affine open a trivializing section lifts through the
nilpotent thickenings by affine vanishing for quasi-coherent modules.
I checked with rational arithmetic that the truncated exponential and its
inverse multiply to 1 modulo t^7. On Laurent exponents from -4 through 4,
I compared the monomials allowed on D(x) and D(y) at first order. The
coefficient of x^(-1)y^(-1) is zero in each chart ring and is 1 in the
coefficient of t in the transition. At t=0 the chart units of a putative
trivialization would agree. Normalizing them by their common constant unit
would make the coefficient of t a difference of chart sections.
Reduction of the completion of a finite module recovers the original
reductions on these Noetherian affines (https://stacks.math.columbia.edu/tag/031C).
A coherent extension would be invertible on a neighborhood of Z, where
every line bundle is trivial (https://stacks.math.columbia.edu/tag/0BDA).
-/
theorem main :
    ∀ (X : Scheme.{u}) (I : X.IdealSheafData)
      (E : SheafOfModules.{u} (completedRing I)),
      IsVectorBundle E →
      (∀ (U : X.Opens), IsAffineOpen U →
        ∃ M : SheafOfModules.{u} X.ringCatSheaf, Coherent (M.over U) ∧
          Nonempty ((completedModule I M).over U ≅ E.over U)) →
      ∃ M : SheafOfModules.{u} X.ringCatSheaf,
        Coherent M ∧ Nonempty (completedModule I M ≅ E) := by
  sorry

end OMA.S_mo_378541
