import Mathlib

/-!
# The de Rham complex as a functorial soft resolution

MathOverflow question by ಠ_ಠ. https://mathoverflow.net/questions/275858

For every integer-indexed cochain complex of sheaves of real vector spaces on a smooth
manifold, the augmentation into its tensor product with the de Rham complex is a
quasi-isomorphism, and every term of the tensor product is a soft sheaf.
The augmentation is a natural transformation from the identity to right tensoring
with the de Rham complex.

The phrase smooth manifold in the opening question uses the usual finite-dimensional,
Hausdorff, second-countable convention without boundary. The phrase category of
cochain complexes in the title and the question about the unrestricted category
give integer cohomological grading with no boundedness condition on the input.
The displayed map in the reasoning paragraph comes from the inclusion of constants
in degree zero. Right tensoring follows the opening question, with the factors
swapped in the displayed map. The preceding paragraph motivates the degreewise
condition using c-softness. Here soft means that every section of the inverse
image on a closed subset extends to a global section.

The model for the de Rham sheaves uses smooth alternating covariant forms in the
chosen charts, with the pullback rule on overlaps and the exterior derivative in
each chart. The charts are Euclidean in the sense that they are modeled on a
finite-dimensional real normed space. Each coordinate function is extended by zero
outside its chart domain on the given open set for the presheaf presentation.
Forms have zero terms in negative degrees. The sheaf tensor over the constant
real sheaf is computed by sheafifying the sectionwise real tensor. The scalar
field is represented by its canonically isomorphic universe lift. The cochain
tensor of the question is the direct-sum totalization, with sign (-1)^p on the
exterior derivative when the coefficient complex is in degree p.

Not stated here: The reference request, the bounded and bounded-below fallback
questions, the assessment of the proposed reasoning, and the derived-functor
motivation. The statement is the unrestricted first question.

Controls. Exact matrix arithmetic compared a sample coefficient complex in degrees
-2 through 0 to its tensor totals for a point and for the polynomial line model
with cubic functions and quadratic one-forms. In both cases the total differential
squared to zero, the augmentation commuted with the differentials, and the source
and total cohomology dimensions in degrees -2 through 1 were 1, 0, 0, 0.
-/

namespace OMA.S_mo_275858

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite Set TopologicalSpace ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

universe u

abbrev Scalars := ULift.{u} ℝ
abbrev RealModules := ModuleCat.{u} Scalars.{u}

def liftScalars {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (f : V →ₗ[ℝ] W) : V →ₗ[Scalars.{u}] W where
  toFun := f
  map_add' := f.map_add
  map_smul' r v := f.map_smul r.down v

abbrev Presheaves (M : Type u) [TopologicalSpace M] := (Opens M)ᵒᵖ ⥤ RealModules.{u}
abbrev Sheaves (M : Type u) [TopologicalSpace M] :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology M) RealModules.{u}

section PresheafTensor

variable {M : Type u} [TopologicalSpace M]

local instance presheafTensorPreadditive : MonoidalPreadditive (Presheaves M) where
  whiskerLeft_zero := by
    intro X Y Z
    exact NatTrans.ext (funext fun U => MonoidalPreadditive.whiskerLeft_zero
      (X := X.obj U) (Y := Y.obj U) (Z := Z.obj U))
  zero_whiskerRight := by
    intro X Y Z
    exact NatTrans.ext (funext fun U => MonoidalPreadditive.zero_whiskerRight
      (X := X.obj U) (Y := Y.obj U) (Z := Z.obj U))
  whiskerLeft_add := by
    intro X Y Z f g
    exact NatTrans.ext (funext fun U => MonoidalPreadditive.whiskerLeft_add
      (X := X.obj U) (f.app U) (g.app U))
  add_whiskerRight := by
    intro X Y Z f g
    exact NatTrans.ext (funext fun U => MonoidalPreadditive.add_whiskerRight
      (X := X.obj U) (f.app U) (g.app U))

local instance preservesColimits_tensorLeft (F : Presheaves M) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft F) :=
  preservesColimits_of_evaluation _ fun U =>
    inferInstanceAs (PreservesColimitsOfSize.{0, 0}
      ((evaluation (Opens M)ᵒᵖ RealModules.{u}).obj U ⋙ tensorLeft (F.obj U)))

local instance preservesColimits_tensorRight (F : Presheaves M) :
    PreservesColimitsOfSize.{0, 0} (tensorRight F) :=
  preservesColimits_of_evaluation _ fun U =>
    inferInstanceAs (PreservesColimitsOfSize.{0, 0}
      ((evaluation (Opens M)ᵒᵖ RealModules.{u}).obj U ⋙ tensorRight (F.obj U)))

section Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

abbrev ChartDomain (p : M) (U : Opens M) : Set E :=
  (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' (U : Set M)

abbrev ChartChange (p q : M) : OpenPartialHomeomorph E E :=
  (chartAt E p).symm.trans (chartAt E q)

abbrev AlternatingForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E [⋀^Fin k]→L[ℝ] ℝ

structure IsSmoothForm (U : Opens M) (k : ℕ) (a : M → E → AlternatingForm E k) : Prop where
  zero_outside (p : M) (x : E) : x ∉ ChartDomain p U → a p x = 0
  smooth (p : M) : ContDiffOn ℝ ∞ (a p) (ChartDomain p U)
  compatible (p q : M) (x : E) (hx : x ∈ ChartDomain p U)
      (hchange : x ∈ (ChartChange p q).source) :
    a p x = (a q (ChartChange p q x)).compContinuousLinearMap (fderiv ℝ (ChartChange p q) x)

noncomputable def forms (U : Opens M) (k : ℕ) : Submodule ℝ (M → E → AlternatingForm E k) where
  carrier := {a | IsSmoothForm U k a}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ => contDiffOn_const, fun _ _ _ _ _ => by ext v; rfl⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun p x hx => ?_, fun p => (ha.smooth p).add (hb.smooth p), ?_⟩
    · change a p x + b p x = 0
      rw [ha.zero_outside p x hx, hb.zero_outside p x hx, add_zero]
    · intro p q x hx hchange
      change a p x + b p x = (a q _ + b q _).compContinuousLinearMap _
      rw [ha.compatible p q x hx hchange, hb.compatible p q x hx hchange]
      ext v
      rfl
  smul_mem' := by
    intro c a ha
    refine ⟨fun p x hx => ?_, fun p => (ha.smooth p).const_smul c, ?_⟩
    · change c • a p x = 0
      rw [ha.zero_outside p x hx, smul_zero]
    · intro p q x hx hchange
      change c • a p x = (c • a q _).compContinuousLinearMap _
      rw [ha.compatible p q x hx hchange]
      ext v
      rfl

def isOpen_chartDomain (p : M) (U : Opens M) : IsOpen (ChartDomain (E := E) p U) :=
  (chartAt E p).isOpen_inter_preimage_symm U.isOpen

def chartDomain_mono {U V : Opens M} (h : U ≤ V) (p : M) :
    ChartDomain (E := E) p U ⊆ ChartDomain p V :=
  fun _ hx => ⟨hx.1, h hx.2⟩

def chartChange_mem {U : Opens M} {p q : M} {x : E} (hx : x ∈ ChartDomain p U)
    (hchange : x ∈ (ChartChange p q).source) : ChartChange p q x ∈ ChartDomain q U := by
  have hq : (chartAt E p).symm x ∈ (chartAt E q).source := hchange.2
  exact ⟨(chartAt E q).mapsTo hq, by
    change (chartAt E q).symm ((chartAt E q) ((chartAt E p).symm x)) ∈ U
    rw [(chartAt E q).left_inv hq]
    exact hx.2⟩

noncomputable def restrictForm {U V : Opens M} (h : U ≤ V) (k : ℕ) :
    forms (E := E) V k →ₗ[ℝ] forms (E := E) U k := by
  classical
  refine {
    toFun := fun a => ⟨fun p => (ChartDomain p U).indicator (a.val p), ?_⟩
    map_add' := ?_
    map_smul' := ?_ }
  · change IsSmoothForm U k _
    refine ⟨fun p x hx => indicator_of_notMem hx _, fun p => ?_, ?_⟩
    · exact ((a.property.smooth p).mono (chartDomain_mono h p)).congr
        (fun _ hx => indicator_of_mem hx _)
    · intro p q x hx hchange
      rw [indicator_of_mem hx, indicator_of_mem (chartChange_mem hx hchange)]
      exact a.property.compatible p q x (chartDomain_mono h p hx) hchange
  · intro a b
    apply Subtype.ext
    funext p x
    by_cases hx : x ∈ ChartDomain (E := E) p U <;> simp [hx]
  · intro c a
    apply Subtype.ext
    funext p x
    by_cases hx : x ∈ ChartDomain (E := E) p U <;> simp [hx]

noncomputable def formsPresheaf (k : ℕ) : Presheaves M where
  obj U := ModuleCat.of Scalars.{u} (forms (E := E) U.unop k)
  map f := ModuleCat.ofHom (liftScalars (restrictForm (leOfHom f.unop) k))
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p x
    change (ChartDomain p U.unop).indicator (a.val p) x = a.val p x
    by_cases hx : x ∈ ChartDomain (E := E) p U.unop
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, a.property.zero_outside p x hx]
  map_comp {U V W} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p x
    change (ChartDomain p W.unop).indicator (a.val p) x =
      (ChartDomain p W.unop).indicator ((ChartDomain p V.unop).indicator (a.val p)) x
    by_cases hx : x ∈ ChartDomain (E := E) p W.unop
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        indicator_of_mem (chartDomain_mono (leOfHom g.unop) p hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]

variable [IsManifold 𝓘(ℝ, E) ∞ M]

def smooth_chartChange (p q : M) :
    ContDiffOn ℝ ∞ (ChartChange (E := E) p q) (ChartChange (E := E) p q).source := by
  have h : ChartChange (E := E) p q ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) :=
    HasGroupoid.compatible (chart_mem_atlas E p) (chart_mem_atlas E q)
  have h' := (mem_groupoid_of_pregroupoid.mp h).1
  simpa [contDiffPregroupoid, mfld_simps] using h'

noncomputable def exteriorDerivative (U : Opens M) (k : ℕ) :
    forms (E := E) U k →ₗ[ℝ] forms (E := E) U (k + 1) := by
  classical
  refine {
    toFun := fun a => ⟨fun p => (ChartDomain p U).indicator (extDeriv (a.val p)), ?_⟩
    map_add' := ?_
    map_smul' := ?_ }
  · change IsSmoothForm U (k + 1) _
    refine ⟨fun p x hx => indicator_of_notMem hx _, fun p => ?_, ?_⟩
    · have hd : ContDiffOn ℝ ∞ (fderiv ℝ (a.val p)) (ChartDomain p U) :=
        (a.property.smooth p).fderiv_of_isOpen (isOpen_chartDomain p U) (by simp)
      exact ((alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp_contDiffOn hd).congr
        (fun _ hx => indicator_of_mem hx _)
    · intro p q x hx hchange
      let e := ChartChange (E := E) p q
      have hq := chartChange_mem hx hchange
      rw [indicator_of_mem hx, indicator_of_mem hq]
      have he : ContDiffAt ℝ ∞ e x :=
        (smooth_chartChange p q).contDiffAt (e.open_source.mem_nhds hchange)
      have ha : DifferentiableAt ℝ (a.val q) (e x) :=
        ((a.property.smooth q).contDiffAt ((isOpen_chartDomain q U).mem_nhds hq)).differentiableAt
          (by simp)
      have hEq : a.val p =ᶠ[𝓝 x] fun y =>
          (a.val q (e y)).compContinuousLinearMap (fderiv ℝ e y) := by
        filter_upwards [(isOpen_chartDomain p U).mem_nhds hx, e.open_source.mem_nhds hchange]
          with y hy hy'
        exact a.property.compatible p q y hy hy'
      rw [hEq.extDeriv_eq]
      exact extDeriv_pullback ha he (by simpa using (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
  · intro a b
    apply Subtype.ext
    funext p x
    change (ChartDomain p U).indicator (extDeriv (a.val p + b.val p)) x =
      (ChartDomain p U).indicator (extDeriv (a.val p)) x +
        (ChartDomain p U).indicator (extDeriv (b.val p)) x
    by_cases hx : x ∈ ChartDomain (E := E) p U
    · simp only [indicator_of_mem hx]
      exact extDeriv_add
        ((a.property.smooth p).contDiffAt
          ((isOpen_chartDomain p U).mem_nhds hx) |>.differentiableAt (by simp))
        ((b.property.smooth p).contDiffAt
          ((isOpen_chartDomain p U).mem_nhds hx) |>.differentiableAt (by simp))
    · simp [hx]
  · intro c a
    apply Subtype.ext
    funext p x
    change (ChartDomain p U).indicator (extDeriv (c • a.val p)) x =
      c • (ChartDomain p U).indicator (extDeriv (a.val p)) x
    by_cases hx : x ∈ ChartDomain (E := E) p U <;> simp [hx, extDeriv_smul]

noncomputable def differential (k : ℕ) :
    formsPresheaf (E := E) (M := M) k ⟶ formsPresheaf (E := E) (M := M) (k + 1) where
  app U := ModuleCat.ofHom (liftScalars (exteriorDerivative U.unop k))
  naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p x
    let D := ChartDomain (E := E) p V.unop
    let D' := ChartDomain (E := E) p U.unop
    change D.indicator (extDeriv (D.indicator (a.val p))) x =
      D.indicator (D'.indicator (extDeriv (a.val p))) x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        indicator_of_mem (chartDomain_mono (leOfHom f.unop) p hx)]
      apply Filter.EventuallyEq.extDeriv_eq
      filter_upwards [(isOpen_chartDomain p V.unop).mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]

noncomputable def deRhamNat : CochainComplex (Presheaves M) ℕ :=
  CochainComplex.of (formsPresheaf (E := E) (M := M)) (differential (E := E) (M := M)) (by
    intro k
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p x
    let D := ChartDomain (E := E) p U.unop
    change D.indicator (extDeriv (D.indicator (extDeriv (a.val p)))) x = 0
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      have hEq : D.indicator (extDeriv (a.val p)) =ᶠ[𝓝 x] extDeriv (a.val p) := by
        filter_upwards [(isOpen_chartDomain p U.unop).mem_nhds hx] with y hy
        exact indicator_of_mem hy _
      rw [hEq.extDeriv_eq]
      exact extDeriv_extDeriv_apply
        ((a.property.smooth p).contDiffAt ((isOpen_chartDomain p U.unop).mem_nhds hx)) (by simpa using (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
    · exact indicator_of_notMem hx _)

noncomputable def deRham : CochainComplex (Presheaves M) ℤ :=
  (deRhamNat (E := E) (M := M)).extend ComplexShape.embeddingUpNat

noncomputable def constantForm (U : Opens M) :
    ℝ →ₗ[ℝ] forms (E := E) U 0 := by
  classical
  let value := constOfIsEmptyLIE ℝ E ℝ (Fin 0)
  refine {
    toFun := fun c => ⟨fun p => (ChartDomain p U).indicator (fun _ => value c), ?_⟩
    map_add' := ?_
    map_smul' := ?_ }
  · change IsSmoothForm U 0 _
    refine ⟨fun p x hx => indicator_of_notMem hx _, fun p => ?_, ?_⟩
    · exact contDiffOn_const.congr (fun _ hx => indicator_of_mem hx _)
    · intro p q x hx hchange
      rw [indicator_of_mem hx, indicator_of_mem (chartChange_mem hx hchange)]
      ext v
      rfl
  · intro a b
    apply Subtype.ext
    funext p x
    change (ChartDomain p U).indicator (fun _ => value (a + b)) x =
      (ChartDomain p U).indicator (fun _ => value a) x +
        (ChartDomain p U).indicator (fun _ => value b) x
    by_cases hx : x ∈ ChartDomain (E := E) p U <;> simp [hx]
  · intro c a
    apply Subtype.ext
    funext p x
    change (ChartDomain p U).indicator (fun _ => value (c • a)) x =
      c • (ChartDomain p U).indicator (fun _ => value a) x
    by_cases hx : x ∈ ChartDomain (E := E) p U
    · simp only [indicator_of_mem hx]
      exact value.map_smul c a
    · simp [hx]

noncomputable def constantToForms :
    𝟙_ (Presheaves M) ⟶ formsPresheaf (E := E) (M := M) 0 where
  app U := ModuleCat.ofHom
    { toFun := fun c : Scalars.{u} => constantForm U.unop c.down
      map_add' := fun a b => (constantForm U.unop).map_add a.down b.down
      map_smul' := fun r c => (constantForm U.unop).map_smul r.down c.down }
  naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    funext p x
    let v := constOfIsEmptyLIE ℝ E ℝ (Fin 0) c.down
    let D := ChartDomain (E := E) p V.unop
    let D' := ChartDomain (E := E) p U.unop
    change D.indicator (fun _ => v) x = D.indicator (D'.indicator (fun _ => v)) x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        indicator_of_mem (chartDomain_mono (leOfHom f.unop) p hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]

def constantToForms_closed :
    constantToForms (E := E) (M := M) ≫ differential (E := E) 0 = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  funext p x
  let v := constOfIsEmptyLIE ℝ E ℝ (Fin 0) c.down
  let D := ChartDomain (E := E) p U.unop
  change D.indicator (extDeriv (D.indicator (fun _ => v))) x = 0
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    have hEq : D.indicator (fun _ => v) =ᶠ[𝓝 x] fun _ => v := by
      filter_upwards [(isOpen_chartDomain p U.unop).mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    rw [hEq.extDeriv_eq]
    simp [extDeriv]
    exact (alternatizeUncurryFinCLM (n := 0) ℝ E ℝ).map_zero
  · exact indicator_of_notMem hx _

noncomputable def augmentation :
    𝟙_ (CochainComplex (Presheaves M) ℤ) ⟶ deRham (E := E) (M := M) := by
  let K := deRhamNat (E := E) (M := M)
  let e := ComplexShape.embeddingUpNat
  have h0 : e.f 0 = (0 : ℤ) := rfl
  have h1 : e.f 1 = (1 : ℤ) := rfl
  let c : 𝟙_ (Presheaves M) ⟶ K.X 0 := constantToForms (E := E) (M := M)
  refine HomologicalComplex.mkHomFromSingle (K := K.extend e)
    (c ≫ (K.extendXIso e h0).inv) ?_
  intro j hj
  have j_eq : j = 1 := by simpa using hj.symm
  clear hj
  subst j
  rw [K.extend_d_eq e h0 h1, Category.assoc, Iso.inv_hom_id_assoc]
  have hclosed : c ≫ K.d 0 1 = 0 :=
    constantToForms_closed (E := E) (M := M)
  rw [← Category.assoc, hclosed, zero_comp]

end Forms

section Resolution

variable (M : Type u) [TopologicalSpace M]

abbrev SheafComplexes := CochainComplex (Sheaves M) ℤ
abbrev PresheafComplexes := CochainComplex (Presheaves M) ℤ

noncomputable def forgetComplex : SheafComplexes M ⥤ PresheafComplexes M :=
  (sheafToPresheaf (Opens.grothendieckTopology M) RealModules.{u}).mapHomologicalComplex (ComplexShape.up ℤ)

noncomputable def sheafifyComplex : PresheafComplexes M ⥤ SheafComplexes M :=
  (presheafToSheaf (Opens.grothendieckTopology M) RealModules.{u}).mapHomologicalComplex
    (ComplexShape.up ℤ)

noncomputable def sheafifyForget : forgetComplex M ⋙ sheafifyComplex M ≅ 𝟭 (SheafComplexes M) :=
  Functor.mapHomologicalComplexCompIso (Iso.refl _) _ ≪≫
    NatIso.mapHomologicalComplex (asIso (sheafificationAdjunction (Opens.grothendieckTopology M)
      RealModules.{u}).counit) _ ≪≫
    Functor.mapHomologicalComplexIdIso _ _

def IsSoft (F : Sheaves M) : Prop :=
  ∀ (Z : Set M), IsClosed Z →
    let i : TopCat.of Z ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    Function.Surjective
      (((TopCat.Sheaf.pullbackPushforwardAdjunction RealModules.{u} i).unit.app F).hom.app
        (op ⊤))

variable {M}
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
variable [IsManifold 𝓘(ℝ, E) ∞ M]

noncomputable def resolution : SheafComplexes M ⥤ SheafComplexes M :=
  forgetComplex M ⋙ tensorRight (deRham (E := E) (M := M)) ⋙ sheafifyComplex M

noncomputable def resolutionUnit : 𝟭 (SheafComplexes M) ⟶ resolution (M := M) E :=
  (sheafifyForget M).inv ≫
    Functor.whiskerLeft (forgetComplex M)
      (Functor.whiskerRight
        ((rightUnitorNatIso (PresheafComplexes M)).inv ≫
          (tensoringRight (PresheafComplexes M)).map (augmentation (E := E) (M := M)))
        (sheafifyComplex M))

end Resolution

end PresheafTensor

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (A : SheafComplexes M),
      QuasiIso ((resolutionUnit (M := M) E).app A) ∧
        ∀ n : ℤ, IsSoft M (((resolution (M := M) E).obj A).X n) := by
  sorry

end OMA.S_mo_275858
