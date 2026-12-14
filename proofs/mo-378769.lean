import OMAStatements.S_mo_378769

/-
Crux (transition_rigid). For every commutative ring S, finite index type n
with decidable equality, matrices A B : Matrix n n S, and polynomial
matrices H K : Matrix (n ⊕ n) (n ⊕ n) (Polynomial S), suppose K is
invertible and the coefficients of s and s² in H are zero. Set
U = (0,I;0,0), L_A = (0,0;A,0), and T_A = (I+s U)(I+s² L_A).
If H(s) T_A(s) = T_B(s) K(s⁻¹) as matrices over LaurentPolynomial S,
then there is an invertible Q : Matrix n n S with Q A = B Q.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Matrix

open TopologicalSpace Opposite

section GluingLemmas

universe v

open Scheme.Modules

namespace TwoOpenPatch

variable {W U V Y : Scheme.{v}}

def edge (i : W ⟶ U) (j : U ⟶ Y) [IsOpenImmersion i] (M : U.Modules) :
    (pushforward j).obj M ⟶ (pushforward (i ≫ j)).obj (M.restrict i) :=
  (pushforward j).map ((restrictAdjunction i).unit.app M) ≫
    (pushforwardComp i j).hom.app (M.restrict i)

lemma edge_iso_app (i : W ⟶ U) (j : U ⟶ Y) [IsOpenImmersion i] (M : U.Modules)
    (T : Y.Opens) (hT : j ⁻¹ᵁ T ≤ i.opensRange) : IsIso ((edge i j M).app T) := by
  have h : i ''ᵁ (i ⁻¹ᵁ (j ⁻¹ᵁ T)) = j ⁻¹ᵁ T := by
    rw [i.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hT]
  have he : homOfLE (i.image_preimage_le (j ⁻¹ᵁ T)) = eqToHom h := Subsingleton.elim _ _
  haveI : IsIso ((eqToHom h).op) := by
    rw [eqToHom_op]
    infer_instance
  rw [edge, Hom.comp_app, pushforward_map_app, restrictAdjunction_unit_app_app, he]
  haveI h₁ : IsIso (M.presheaf.map (eqToHom h).op) := Functor.map_isIso _ _
  haveI h₂ : IsIso (((pushforwardComp i j).hom.app (M.restrict i)).app T) :=
    Hom.isIso_iff_isIso_app.mp (inferInstanceAs
      (IsIso ((pushforwardComp i j).app (M.restrict i)).hom)) T
  exact IsIso.comp_isIso' h₁ h₂

variable (i : W ⟶ U) (l : W ⟶ V) (j : U ⟶ Y) (k : V ⟶ Y)
  [IsOpenImmersion i] [IsOpenImmersion l] [IsOpenImmersion j] [IsOpenImmersion k]
  {M : U.Modules} {N : V.Modules}

def edgeRight (e : i ≫ j = l ≫ k) (N : V.Modules) :
    (pushforward k).obj N ⟶ (pushforward (i ≫ j)).obj (N.restrict l) :=
  edge l k N ≫ (pushforwardCongr e.symm).hom.app (N.restrict l)

def twistedEdge (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i) :
    (pushforward k).obj N ⟶ (pushforward (i ≫ j)).obj (M.restrict i) :=
  edgeRight i l j k e N ≫ (pushforward (i ≫ j)).map α.hom

abbrev patch (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i) : Y.Modules :=
  Limits.pullback (edge i j M) (twistedEdge i l j k e α)

def patchFst (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i) :
    patch i l j k e α ⟶ (pushforward j).obj M := Limits.pullback.fst _ _

def patchSnd (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i) :
    patch i l j k e α ⟶ (pushforward k).obj N := Limits.pullback.snd _ _

lemma twistedEdge_iso_app (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i)
    (T : Y.Opens) (hT : k ⁻¹ᵁ T ≤ l.opensRange) :
    IsIso ((twistedEdge i l j k e α).app T) := by
  dsimp only [twistedEdge, edgeRight, Hom.comp_app]
  haveI := edge_iso_app l k N T hT
  infer_instance

lemma opensRange_split (h : IsPullback i l j k) :
    i.opensRange = j ⁻¹ᵁ k.opensRange ∧ l.opensRange = k ⁻¹ᵁ j.opensRange := by
  constructor
  · have h' : (h.isoPullback.hom ≫ Limits.pullback.fst j k).opensRange =
        j ⁻¹ᵁ k.opensRange := by
      rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst]
    simpa only [← SetLike.coe_set_eq, Scheme.Hom.coe_opensRange, h.isoPullback_hom_fst] using h'
  · have h' : (h.isoPullback.hom ≫ Limits.pullback.snd j k).opensRange =
        k ⁻¹ᵁ j.opensRange := by
      rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackSnd]
    simpa only [← SetLike.coe_set_eq, Scheme.Hom.coe_opensRange, h.isoPullback_hom_snd] using h' 

lemma patchFst_app_iso (h : IsPullback i l j k) (α : N.restrict l ≅ M.restrict i)
    (T : Y.Opens) (hT : T ≤ j.opensRange) : IsIso ((patchFst i l j k h.w α).app T) := by
  have he := twistedEdge_iso_app i l j k h.w α T
    ((opensRange_split i l j k h).2 ▸ Scheme.Hom.preimage_mono _ hT)
  let ev : Y.Modules ⥤ Ab.{v} := toPresheaf Y ⋙ (CategoryTheory.evaluation _ Ab).obj (Opposite.op T)
  haveI : PreservesLimitsOfShape WalkingCospan ev := by
    haveI : HasLimitsOfShape WalkingCospan Ab.{v} := AddCommGrpCat.hasLimitsOfShape
    haveI : PreservesLimitsOfShape WalkingCospan
        ((CategoryTheory.evaluation Y.Opensᵒᵖ Ab.{v}).obj (Opposite.op T)) :=
      CategoryTheory.Limits.evaluation_preservesLimitsOfShape (Opposite.op T)
    exact comp_preservesLimitsOfShape (toPresheaf Y) _
  exact ((IsPullback.of_hasPullback (edge i j M) (twistedEdge i l j k h.w α)).map ev).isIso_fst_of_isIso he

lemma patchSnd_app_iso (h : IsPullback i l j k) (α : N.restrict l ≅ M.restrict i)
    (T : Y.Opens) (hT : T ≤ k.opensRange) : IsIso ((patchSnd i l j k h.w α).app T) := by
  have he := edge_iso_app i j M T
    ((opensRange_split i l j k h).1 ▸ Scheme.Hom.preimage_mono _ hT)
  let ev : Y.Modules ⥤ Ab.{v} := toPresheaf Y ⋙ (CategoryTheory.evaluation _ Ab).obj (Opposite.op T)
  haveI : PreservesLimitsOfShape WalkingCospan ev := by
    haveI : HasLimitsOfShape WalkingCospan Ab.{v} := AddCommGrpCat.hasLimitsOfShape
    haveI : PreservesLimitsOfShape WalkingCospan
        ((CategoryTheory.evaluation Y.Opensᵒᵖ Ab.{v}).obj (Opposite.op T)) :=
      CategoryTheory.Limits.evaluation_preservesLimitsOfShape (Opposite.op T)
    exact comp_preservesLimitsOfShape (toPresheaf Y) _
  exact ((IsPullback.of_hasPullback (edge i j M) (twistedEdge i l j k h.w α)).map ev).isIso_snd_of_isIso he

def patchLocalC (h : IsPullback i l j k) (α : N.restrict l ≅ M.restrict i) :
    (patch i l j k h.w α).restrict j ≅ M := by
  let φ := (restrictFunctor j).map (patchFst i l j k h.w α)
  haveI : IsIso φ := by
    apply Hom.isIso_iff_isIso_app.mpr
    intro T
    change IsIso ((patchFst i l j k h.w α).app (j ''ᵁ T))
    apply patchFst_app_iso i l j k h α
    rw [← j.image_top_eq_opensRange]
    exact j.image_mono le_top
  exact asIso φ ≪≫ asIso ((restrictAdjunction j).counit.app M)

def patchLocalI (h : IsPullback i l j k) (α : N.restrict l ≅ M.restrict i) :
    (patch i l j k h.w α).restrict k ≅ N := by
  let φ := (restrictFunctor k).map (patchSnd i l j k h.w α)
  haveI : IsIso φ := by
    apply Hom.isIso_iff_isIso_app.mpr
    intro T
    change IsIso ((patchSnd i l j k h.w α).app (k ''ᵁ T))
    apply patchSnd_app_iso i l j k h α
    rw [← k.image_top_eq_opensRange]
    exact k.image_mono le_top
  exact asIso φ ≪≫ asIso ((restrictAdjunction k).counit.app N)


variable {M' : U.Modules} {N' : V.Modules}

lemma edge_natural (f : M ⟶ M') :
    (pushforward j).map f ≫ edge i j M' =
      edge i j M ≫ (pushforward (i ≫ j)).map ((restrictFunctor i).map f) := by
  simp only [edge, Category.assoc]
  rw [← Category.assoc ((pushforward j).map f), ← Functor.map_comp]
  rw [← (pushforwardComp i j).hom.naturality]
  simp only [Functor.comp_map, ← Category.assoc, ← Functor.map_comp]
  rw [Adjunction.unit_naturality]

lemma edgeRight_natural (e : i ≫ j = l ≫ k) (g : N ⟶ N') :
    (pushforward k).map g ≫ edgeRight i l j k e N' =
      edgeRight i l j k e N ≫ (pushforward (i ≫ j)).map ((restrictFunctor l).map g) := by
  rw [edgeRight, edgeRight, ← Category.assoc, edge_natural, Category.assoc,
    (pushforwardCongr e.symm).hom.naturality]
  rfl

lemma edgeRight_natural_assoc {P : Y.Modules} (e : i ≫ j = l ≫ k) (g : N ⟶ N')
    (f : (pushforward (i ≫ j)).obj (N'.restrict l) ⟶ P) :
    (pushforward k).map g ≫ edgeRight i l j k e N' ≫ f =
      edgeRight i l j k e N ≫ (pushforward (i ≫ j)).map ((restrictFunctor l).map g) ≫ f := by
  rw [← Category.assoc, edgeRight_natural, Category.assoc]

lemma patch_condition (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i) :
    patchFst i l j k e α ≫ edge i j M =
      patchSnd i l j k e α ≫ edgeRight i l j k e N ≫ (pushforward (i ≫ j)).map α.hom := by
  rw [← Category.assoc (patchSnd i l j k e α)]
  exact Limits.pullback.condition (f := edge i j M) (g := twistedEdge i l j k e α)

lemma patch_condition_assoc {P : Y.Modules} (e : i ≫ j = l ≫ k)
    (α : N.restrict l ≅ M.restrict i)
    (f : (pushforward (i ≫ j)).obj (M.restrict i) ⟶ P) :
    patchFst i l j k e α ≫ edge i j M ≫ f =
      patchSnd i l j k e α ≫ edgeRight i l j k e N ≫
        (pushforward (i ≫ j)).map α.hom ≫ f := by
  rw [← Category.assoc, patch_condition]
  simp only [Category.assoc]

lemma patch_hom_ext {P : Y.Modules} (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i)
    {a b : P ⟶ patch i l j k e α}
    (h₁ : a ≫ patchFst i l j k e α = b ≫ patchFst i l j k e α)
    (h₂ : a ≫ patchSnd i l j k e α = b ≫ patchSnd i l j k e α) :
    a = b :=
  Limits.pullback.hom_ext h₁ h₂

variable {i l j k}

def patchMap (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i)
    (β : N'.restrict l ≅ M'.restrict i) (f : M ⟶ M') (g : N ⟶ N')
    (w : α.hom ≫ (restrictFunctor i).map f = (restrictFunctor l).map g ≫ β.hom) :
    patch i l j k e α ⟶ patch i l j k e β :=
  Limits.pullback.lift
    (patchFst i l j k e α ≫ (pushforward j).map f)
    (patchSnd i l j k e α ≫ (pushforward k).map g) (by
      change (_ ≫ _) ≫ edge i j M' =
        (_ ≫ _) ≫ (edgeRight i l j k e N' ≫ (pushforward (i ≫ j)).map β.hom)
      simp only [Category.assoc, edge_natural, edgeRight_natural_assoc]
      rw [← Category.assoc (patchFst i l j k e α), patch_condition]
      simp only [Category.assoc, ← Functor.map_comp, w])

@[simp]
lemma patchMap_fst (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i)
    (β : N'.restrict l ≅ M'.restrict i) (f : M ⟶ M') (g : N ⟶ N')
    (w : α.hom ≫ (restrictFunctor i).map f = (restrictFunctor l).map g ≫ β.hom) :
    patchMap e α β f g w ≫ patchFst i l j k e β =
      patchFst i l j k e α ≫ (pushforward j).map f := by
  exact Limits.pullback.lift_fst _ _ _

@[simp]
lemma patchMap_snd (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i)
    (β : N'.restrict l ≅ M'.restrict i) (f : M ⟶ M') (g : N ⟶ N')
    (w : α.hom ≫ (restrictFunctor i).map f = (restrictFunctor l).map g ≫ β.hom) :
    patchMap e α β f g w ≫ patchSnd i l j k e β =
      patchSnd i l j k e α ≫ (pushforward k).map g := by
  exact Limits.pullback.lift_snd _ _ _

lemma patchMap_fst_assoc {P : Y.Modules} (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i)
    (β : N'.restrict l ≅ M'.restrict i) (f : M ⟶ M') (g : N ⟶ N')
    (w : α.hom ≫ (restrictFunctor i).map f = (restrictFunctor l).map g ≫ β.hom)
    (a : (pushforward j).obj M' ⟶ P) :
    patchMap e α β f g w ≫ patchFst i l j k e β ≫ a =
      patchFst i l j k e α ≫ (pushforward j).map f ≫ a := by
  rw [← Category.assoc, patchMap_fst, Category.assoc]

lemma patchMap_snd_assoc {P : Y.Modules} (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i)
    (β : N'.restrict l ≅ M'.restrict i) (f : M ⟶ M') (g : N ⟶ N')
    (w : α.hom ≫ (restrictFunctor i).map f = (restrictFunctor l).map g ≫ β.hom)
    (a : (pushforward k).obj N' ⟶ P) :
    patchMap e α β f g w ≫ patchSnd i l j k e β ≫ a =
      patchSnd i l j k e α ≫ (pushforward k).map g ≫ a := by
  rw [← Category.assoc, patchMap_snd, Category.assoc]

def patchIso (e : i ≫ j = l ≫ k) (α : N.restrict l ≅ M.restrict i)
    (β : N'.restrict l ≅ M'.restrict i) (f : M ≅ M') (g : N ≅ N')
    (w : α.hom ≫ (restrictFunctor i).map f.hom = (restrictFunctor l).map g.hom ≫ β.hom) :
    patch i l j k e α ≅ patch i l j k e β := by
  have w' : β.hom ≫ (restrictFunctor i).map f.inv = (restrictFunctor l).map g.inv ≫ α.hom := by
    rw [← cancel_epi ((restrictFunctor l).map g.hom), ← Category.assoc, ← w]
    simp [Category.assoc, ← Functor.map_comp]
  refine ⟨patchMap e α β f.hom g.hom w, patchMap e β α f.inv g.inv w', ?_, ?_⟩
  · apply patch_hom_ext i l j k e α <;> simp only [Category.assoc, patchMap_fst_assoc, patchMap_snd_assoc,
      patchMap_fst, patchMap_snd, ← Functor.map_comp, Iso.hom_inv_id, Iso.inv_hom_id,
      Category.id_comp] <;> rw [CategoryTheory.Functor.map_id, Category.comp_id]
  · apply patch_hom_ext i l j k e β <;> simp only [Category.assoc, patchMap_fst_assoc, patchMap_snd_assoc,
      patchMap_fst, patchMap_snd, ← Functor.map_comp, Iso.hom_inv_id, Iso.inv_hom_id,
      Category.id_comp] <;> rw [CategoryTheory.Functor.map_id, Category.comp_id]

lemma localC_equiv (h : IsPullback i l j k) (α : N.restrict l ≅ M.restrict i) :
    (restrictAdjunction j).homEquiv _ _ (patchLocalC i l j k h α).hom =
      patchFst i l j k h.w α := by
  apply (restrictAdjunction j).homEquiv _ _ |>.symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  rfl

lemma localI_equiv (h : IsPullback i l j k) (α : N.restrict l ≅ M.restrict i) :
    (restrictAdjunction k).homEquiv _ _ (patchLocalI i l j k h α).hom =
      patchSnd i l j k h.w α := by
  apply (restrictAdjunction k).homEquiv _ _ |>.symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  rfl

lemma patchSnd_overlap_cancel {L : W.Modules} (h : IsPullback i l j k)
    (α : N.restrict l ≅ M.restrict i) {a b : N.restrict l ⟶ L}
    (w : patchSnd i l j k h.w α ≫ edgeRight i l j k h.w N ≫ (pushforward (i ≫ j)).map a =
      patchSnd i l j k h.w α ≫ edgeRight i l j k h.w N ≫ (pushforward (i ≫ j)).map b) :
    a = b := by
  apply Scheme.Modules.hom_ext
  intro U
  let T := (i ≫ j) ''ᵁ U
  have hT : T ≤ (i ≫ j).opensRange := by
    rw [← (i ≫ j).image_top_eq_opensRange]
    exact (i ≫ j).image_mono le_top
  have hrange : (i ≫ j).opensRange = k ''ᵁ l.opensRange := by
    calc
      (i ≫ j).opensRange = (l ≫ k).opensRange := by
        rw [← SetLike.coe_set_eq, Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange, h.w]
      _ = k ''ᵁ l.opensRange := by
        rw [← (l ≫ k).image_top_eq_opensRange, Scheme.Hom.comp_image, l.image_top_eq_opensRange]
  have ht : T ≤ k.opensRange := by
    rw [← k.image_top_eq_opensRange]
    exact (hrange ▸ hT).trans (k.image_mono le_top)
  have hpre : k ⁻¹ᵁ T ≤ l.opensRange := by
    have ht' : k ⁻¹ᵁ T ≤ k ⁻¹ᵁ (k ''ᵁ l.opensRange) :=
      k.preimage_mono (hrange ▸ hT)
    simpa only [k.preimage_image_eq] using ht'
  haveI : IsIso ((patchSnd i l j k h.w α).app T) := patchSnd_app_iso i l j k h α T ht
  haveI : IsIso ((edge l k N).app T) := edge_iso_app l k N T hpre
  have hw := congrArg (fun f ↦ Hom.app f T) w
  simp only [edgeRight, Category.assoc, Hom.comp_app, pushforward_map_app] at hw
  have hh := (cancel_epi _).mp ((cancel_epi _).mp ((cancel_epi _).mp hw))
  have hU : (i ≫ j) ⁻¹ᵁ T = U := (i ≫ j).preimage_image_eq U
  exact hU ▸ hh

lemma patchMap_necessary (h : IsPullback i l j k) (α : N.restrict l ≅ M.restrict i)
    (β : N'.restrict l ≅ M'.restrict i) (φ : patch i l j k h.w α ⟶ patch i l j k h.w β)
    (f : M ⟶ M') (g : N ⟶ N')
    (hf : φ ≫ patchFst i l j k h.w β = patchFst i l j k h.w α ≫ (pushforward j).map f)
    (hg : φ ≫ patchSnd i l j k h.w β = patchSnd i l j k h.w α ≫ (pushforward k).map g) :
    α.hom ≫ (restrictFunctor i).map f = (restrictFunctor l).map g ≫ β.hom := by
  apply patchSnd_overlap_cancel h α
  simp only [Functor.map_comp]
  rw [← patch_condition_assoc i l j k h.w α]
  rw [← edge_natural, ← Category.assoc (patchFst i l j k h.w α), ← hf]
  rw [Category.assoc φ, patch_condition, ← Category.assoc φ, hg, Category.assoc,
    edgeRight_natural_assoc]

lemma patchIso_necessary (h : IsPullback i l j k) (α : N.restrict l ≅ M.restrict i)
    (β : N'.restrict l ≅ M'.restrict i) (φ : patch i l j k h.w α ≅ patch i l j k h.w β) :
    ∃ (f : M ≅ M') (g : N ≅ N'),
      α.hom ≫ (restrictFunctor i).map f.hom = (restrictFunctor l).map g.hom ≫ β.hom := by
  let f := (patchLocalC i l j k h α).symm ≪≫ (restrictFunctor j).mapIso φ ≪≫
    patchLocalC i l j k h β
  let g := (patchLocalI i l j k h α).symm ≪≫ (restrictFunctor k).mapIso φ ≪≫
    patchLocalI i l j k h β
  refine ⟨f, g, patchMap_necessary h α β φ.hom f.hom g.hom ?_ ?_⟩
  · rw [← localC_equiv h β, ← localC_equiv h α, ← Adjunction.homEquiv_naturality_left,
      ← Adjunction.homEquiv_naturality_right]
    congr 1
    simp [f]
  · rw [← localI_equiv h β, ← localI_equiv h α, ← Adjunction.homEquiv_naturality_left,
      ← Adjunction.homEquiv_naturality_right]
    congr 1
    simp [g]

end TwoOpenPatch

namespace TrivWork

variable (X : Scheme.{v}) (n : Type)

abbrev trivPre : X.PresheafOfModules where
  obj U := ModuleCat.of (X.ringCatSheaf.obj.obj U) (n → X.ringCatSheaf.obj.obj U)
  map {U V} f := ModuleCat.ofHom
    (X := ModuleCat.of (X.ringCatSheaf.obj.obj U) (n → X.ringCatSheaf.obj.obj U))
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
      (ModuleCat.of (X.ringCatSheaf.obj.obj V) (n → X.ringCatSheaf.obj.obj V))) {
    toFun x i := X.presheaf.map f (x i)
    map_add' := by intro x y; funext i; exact map_add (X.presheaf.map f).hom _ _
    map_smul' := by intro r x; funext i; exact map_mul (X.presheaf.map f).hom _ _ }
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    change X.presheaf.map (𝟙 U) (x i) = x i
    exact congrArg (fun g : Γ(X, U.unop) ⟶ Γ(X, U.unop) ↦ g (x i))
      (X.presheaf.map_id U)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    change X.presheaf.map (f ≫ g) (x i) = X.presheaf.map g (X.presheaf.map f (x i))
    rw [Functor.map_comp]
    rfl

abbrev triv : X.Modules where
  val := trivPre X n
  isSheaf := by
    let O := (SheafOfModules.unit X.ringCatSheaf : X.Modules)
    have hO : (Scheme.Modules.presheaf O).IsSheaf := Scheme.Modules.isSheaf O
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro ι U s hs
    have h : ∀ i : n, ∃! t : Γ(X, iSup U),
        (Scheme.Modules.presheaf O).IsGluing U (fun j ↦ s j i) t := by
      intro i
      apply hO.isSheafUniqueGluing U
      intro j k
      exact congrFun (hs j k) i
    choose t ht hu using h
    refine ⟨t, fun j ↦ funext fun i ↦ ht i j, ?_⟩
    intro a ha
    exact funext fun i ↦ hu i (a i) fun j ↦ congrFun (ha j) i

variable {m n l : Type}

abbrev res (U : X.Opens) : Γ(X, ⊤) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

lemma res_comp {U V : X.Opens} (f : op U ⟶ op V) :
    (X.presheaf.map f).hom.comp (res X U) = res X V := by
  rw [← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl

def matHom [Fintype n] (D : Matrix m n Γ(X, ⊤)) : triv X n ⟶ triv X m where
  val := {
    app U := by
      change ModuleCat.of Γ(X, U.unop) (n → Γ(X, U.unop)) ⟶
        ModuleCat.of Γ(X, U.unop) (m → Γ(X, U.unop))
      exact ModuleCat.ofHom {
        toFun x := (D.map (res X U.unop)) *ᵥ x
        map_add' := fun x y ↦ Matrix.mulVec_add _ _ _
        map_smul' := fun r x ↦ Matrix.mulVec_smul _ _ _ }
    naturality := by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro (x : n → Γ(X, U.unop))
      funext i
      change ((D.map (res X V.unop)) *ᵥ fun j ↦ (X.presheaf.map f).hom (x j)) i =
        (X.presheaf.map f).hom (((D.map (res X U.unop)) *ᵥ x) i)
      rw [RingHom.map_mulVec]
      simp only [Matrix.map_map, ← RingHom.coe_comp]
      change _ = (D.map ((X.presheaf.map f).hom.comp (res X U.unop)) *ᵥ _) i
      rw [res_comp X f]
      rfl }

lemma matHom_app [Fintype n] (D : Matrix m n Γ(X, ⊤)) (U : X.Opens) (x : n → Γ(X, U)) :
    (matHom X D).app U x = (D.map (res X U)) *ᵥ x := rfl

lemma matHom_top [Fintype n] (D : Matrix m n Γ(X, ⊤)) (x : n → Γ(X, ⊤)) :
    (matHom X D).app ⊤ x = D *ᵥ x := by
  rw [matHom_app]
  have e : homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤) = 𝟙 _ := Subsingleton.elim _ _
  have hr : res X ⊤ = RingHom.id _ := by
    change (X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op).hom = _
    rw [e, op_id]
    exact congrArg CommRingCat.Hom.hom (X.presheaf.map_id (op ⊤))
  rw [hr]
  rfl

lemma matHom_injective [Fintype n] :
    Function.Injective (matHom X : Matrix m n Γ(X, ⊤) → _) := by
  intro D E h
  apply Matrix.mulVec_injective
  funext x
  simpa only [matHom_top] using congrArg
    (fun f : triv X n ⟶ triv X m ↦ (show m → Γ(X, ⊤) from f.app ⊤ x)) h

lemma matHom_surjective [Fintype n] :
    Function.Surjective (matHom X : Matrix m n Γ(X, ⊤) → _) := by
  classical
  intro f
  refine ⟨Matrix.of (fun i j ↦ f.app ⊤ (Pi.single j 1) i), ?_⟩
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro (x : n → Γ(X, U))
  funext i
  have hsum : (∑ j : n, x j • Pi.single j (1 : Γ(X, U))) = x := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, eq_comm]
  have hsingle (j : n) : (fun k ↦ res X U ((show n → Γ(X, ⊤) from Pi.single j 1) k)) =
      Pi.single j 1 := by
    funext k
    by_cases h : k = j <;> simp [Pi.single_apply, h]
  have hnat (j : n) := PresheafOfModules.naturality_apply f.val
    (homOfLE (le_top : U ≤ ⊤)).op (show n → Γ(X, ⊤) from Pi.single j 1)
  change ∀ j : n, f.app U (fun k ↦ res X U ((show n → Γ(X, ⊤) from Pi.single j 1) k)) =
      (fun k ↦ res X U (f.app ⊤ (Pi.single j 1) k)) at hnat
  simp only [hsingle] at hnat
  let g : (n → Γ(X, U)) →ₗ[Γ(X, U)] (m → Γ(X, U)) := (f.val.app (op U)).hom
  change (∑ j : n, res X U (f.app ⊤ (Pi.single j 1) i) * x j) = g x i
  calc
    _ = ∑ j : n, g (x j • Pi.single j 1) i := by
      apply Finset.sum_congr rfl
      intro j hj
      let v : n → Γ(X, U) := Pi.single j 1
      have hji : g v i = res X U (f.app ⊤ (Pi.single j 1) i) :=
        congrFun (hnat j) i
      have he : g (x j • v) i = x j * g v i :=
        congrFun (g.map_smul (x j) v) i
      exact (mul_comm _ _).trans ((congrArg (fun y : Γ(X, U) ↦ x j * y) hji.symm).trans he.symm)
    _ = _ := by rw [← Finset.sum_apply, ← map_sum g, hsum]


@[simp] lemma matHom_id [Fintype n] [DecidableEq n] :
    matHom X (1 : Matrix n n Γ(X, ⊤)) = 𝟙 _ := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro (x : n → Γ(X, U))
  funext i
  simp [matHom_app, Matrix.map_one, id]
  rfl

@[simp] lemma matHom_comp [Fintype n] [Fintype m]
    (D : Matrix m n Γ(X, ⊤)) (E : Matrix l m Γ(X, ⊤)) :
    matHom X D ≫ matHom X E = matHom X (E * D) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro (x : n → Γ(X, U))
  funext i
  change (E.map (res X U) *ᵥ (D.map (res X U) *ᵥ x)) i =
    ((E * D).map (res X U) *ᵥ x) i
  rw [Matrix.mulVec_mulVec, Matrix.map_mul]

@[simp] lemma matHom_add [Fintype n] (D E : Matrix m n Γ(X, ⊤)) :
    matHom X (D + E) = matHom X D + matHom X E := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro (x : n → Γ(X, U))
  funext i
  simp [matHom_app, Matrix.map_add, Matrix.add_mulVec]
  rfl

@[simp] lemma matHom_zero [Fintype n] :
    matHom X (0 : Matrix m n Γ(X, ⊤)) = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro (x : n → Γ(X, U))
  funext i
  simp [matHom_app, Matrix.map_zero]
  rfl

def matIso [Fintype n] [DecidableEq n] (D : (Matrix n n Γ(X, ⊤))ˣ) :
    triv X n ≅ triv X n where
  hom := matHom X D.val
  inv := matHom X D.inv
  hom_inv_id := by rw [matHom_comp, Units.inv_val, matHom_id]
  inv_hom_id := by rw [matHom_comp, Units.val_inv, matHom_id]

def appRing {Y : Scheme.{v}} (f : X ⟶ Y) : Γ(Y, ⊤) →+* Γ(X, ⊤) := f.appTop.hom

def restrictTriv {Y : Scheme.{v}} (f : X ⟶ Y) [IsOpenImmersion f] (n : Type) :
    (triv Y n).restrict f ≅ triv X n := by
  refine (Scheme.Modules.fullyFaithfulToPresheafOfModules).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ ?_) ?_)
  · let E : (n → Γ(Y, f ''ᵁ U.unop)) ≃+ (n → Γ(X, U.unop)) :=
      AddEquiv.piCongrRight fun _ ↦ (f.appIso U.unop).commRingCatIsoToRingEquiv.toAddEquiv
    refine ModuleCat.isoMk E.toAddCommGrpIso ?_
    intro (r : Γ(X, U.unop))
    apply ConcreteCategory.hom_ext
    intro (x : n → Γ(Y, f ''ᵁ U.unop))
    funext i
    change r * (f.appIso U.unop).hom (x i) =
      (f.appIso U.unop).hom ((f.appIso U.unop).inv r * x i)
    simp
  · intro U V g
    apply ConcreteCategory.hom_ext
    intro (x : n → Γ(Y, f ''ᵁ U.unop))
    funext i
    change (f.appIso V.unop).hom (Y.presheaf.map (f.opensFunctor.map g.unop).op (x i)) =
      X.presheaf.map g ((f.appIso U.unop).hom (x i))
    exact congrArg (fun (F : Γ(Y, f ''ᵁ U.unop) ⟶ Γ(X, V.unop)) ↦ F (x i)) (f.appIso_hom_naturality g)

lemma restrictTriv_matHom {Y : Scheme.{v}} (f : X ⟶ Y) [IsOpenImmersion f]
    [Fintype n] (D : Matrix m n Γ(Y, ⊤)) :
    (restrictFunctor f).map (matHom Y D) ≫ (restrictTriv X f m).hom =
      (restrictTriv X f n).hom ≫ matHom X (D.map (appRing X f)) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro (x : n → Γ(Y, f ''ᵁ U))
  funext i
  simp only [Hom.comp_app]
  change (f.appIso U).hom (((D.map (res Y (f ''ᵁ U))) *ᵥ x) i) =
    ((D.map (appRing X f)).map (res X U) *ᵥ fun k ↦ (f.appIso U).hom (x k)) i
  rw [RingHom.map_mulVec]
  simp only [Matrix.map_map, ← RingHom.coe_comp]
  congr 3
  apply congrArg CommRingCat.Hom.hom
  change Y.presheaf.map (homOfLE (le_top : f ''ᵁ U ≤ ⊤)).op ≫ (f.appIso U).hom =
    f.appTop ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  rfl


abbrev unitSheaf (X : Scheme.{v}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def trivIn [DecidableEq n] (j : n) : unitSheaf X ⟶ triv X n where
  val := {
    app U := by
      change ModuleCat.of Γ(X, U.unop) Γ(X, U.unop) ⟶
        ModuleCat.of Γ(X, U.unop) (n → Γ(X, U.unop))
      exact ModuleCat.ofHom (LinearMap.single (R := Γ(X, U.unop)) (φ := fun _ : n ↦ Γ(X, U.unop)) j)
    naturality := by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro (x : Γ(X, U.unop))
      funext i
      change (Pi.single j (X.presheaf.map f x) : n → Γ(X, V.unop)) i =
        X.presheaf.map f ((Pi.single j x : n → Γ(X, U.unop)) i)
      by_cases h : i = j <;> simp [Pi.single_apply, h] }

def trivOut (j : n) : triv X n ⟶ unitSheaf X where
  val := {
    app U := by
      change ModuleCat.of Γ(X, U.unop) (n → Γ(X, U.unop)) ⟶
        ModuleCat.of Γ(X, U.unop) Γ(X, U.unop)
      exact ModuleCat.ofHom {
        toFun x := x j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    naturality := by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro x
      rfl }

lemma trivOut_app (j : n) (U : X.Opens) (x : n → Γ(X, U)) :
    (trivOut X j).app U x = x j := rfl

lemma trivIn_app [DecidableEq n] (j : n) (U : X.Opens) (x : Γ(X, U)) :
    (trivIn X j).app U x = (Pi.single j x : n → Γ(X, U)) := rfl

def trivBicone [DecidableEq n] : Bicone (fun _ : ULift.{v} n ↦ unitSheaf X) where
  pt := triv X n
  π j := trivOut X j.down
  ι j := trivIn X j.down
  ι_π := by
    intro i j
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro (x : Γ(X, U))
    by_cases h : i = j
    · subst j
      simp only [dif_pos rfl, eqToHom_refl, dite_true]
      change (Pi.single i.down x : n → Γ(X, U)) i.down = x
      exact Pi.single_eq_same _ _
    · rw [dif_neg h]
      change (Pi.single i.down x : n → Γ(X, U)) j.down = 0
      exact Pi.single_eq_of_ne (fun e ↦ h (ULift.ext _ _ e.symm)) _

def trivFree [Fintype n] [DecidableEq n] :
    triv X n ≅ SheafOfModules.free (R := X.ringCatSheaf) (ULift.{v} n) := by
  have hb : (trivBicone X (n := n)).IsBilimit := by
    apply isBilimitOfTotal
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro (x : n → Γ(X, U))
    funext i
    let ev : (triv X n ⟶ triv X n) →+ Γ(X, U) :=
      ⟨⟨fun f ↦ f.app U x i, rfl⟩, fun _ _ ↦ rfl⟩
    change ev (∑ j : ULift.{v} n, trivOut X j.down ≫ trivIn X j.down) = x i
    rw [map_sum]
    have hev (j : ULift.{v} n) : ev (trivOut X j.down ≫ trivIn X j.down) =
        (Pi.single j.down (x j.down) : n → Γ(X, U)) i := rfl
    simp only [hev]
    rw [Finset.sum_eq_single (ULift.up i)]
    · exact Pi.single_eq_same _ _
    · intro j _ hj
      exact Pi.single_eq_of_ne (fun e ↦ hj (ULift.ext _ _ e.symm)) _
    · simp
  exact IsColimit.coconePointUniqueUpToIso hb.isColimit (SheafOfModules.isColimitFreeCofan (ULift.{v} n))

lemma bundleOfCharts {Y U V : Scheme.{v}} (j : U ⟶ Y) (k : V ⟶ Y)
    [IsOpenImmersion j] [IsOpenImmersion k]
    (cover : ∀ y : Y, y ∈ j.opensRange ∨ y ∈ k.opensRange)
    (P : Y.Modules) (n : Type) [Fintype n] [DecidableEq n]
    (ej : P.restrict j ≅ triv U n) (ek : P.restrict k ≅ triv V n) :
    OMA.S_mo_378769.IsVectorBundle P := by
  intro y
  have aux {Z : Scheme.{v}} (f : Z ⟶ Y) [IsOpenImmersion f]
      (ef : P.restrict f ≅ triv Z n) (hy : y ∈ f.opensRange) :
      ∃ (T : Y.Opens) (_ : y ∈ T) (d : ℕ),
        Nonempty (P.restrict T.ι ≅ SheafOfModules.free (R := T.toScheme.ringCatSheaf)
          (ULift.{v} (Fin d))) := by
    let T := f.opensRange
    let e := IsOpenImmersion.isoOfRangeEq T.ι f (by
      change Set.range T.ι = Set.range f
      rw [← Scheme.Hom.coe_opensRange f]
      exact Subtype.range_coe_subtype)
    have he : T.ι = e.hom ≫ f := (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _).symm
    let q : ULift.{v} n ≃ ULift.{v} (Fin (Fintype.card n)) :=
      Equiv.ulift.trans ((Fintype.equivFin n).trans Equiv.ulift.symm)
    refine ⟨T, hy, Fintype.card n, ⟨?_⟩⟩
    exact (restrictFunctorCongr he).app P ≪≫ (restrictFunctorComp e.hom f).app P ≪≫
      (restrictFunctor e.hom).mapIso ef ≪≫ restrictTriv T.toScheme e.hom n ≪≫
      trivFree T.toScheme (n := n) ≪≫ (SheafOfModules.freeFunctor (R := T.toScheme.ringCatSheaf)).mapIso q.toIso
  exact (cover y).elim (aux j ej) (aux k ek)

end TrivWork

end GluingLemmas

namespace OMA.Counterexample378769

universe w

abbrev Base := ULift.{w} (ZMod 3)
abbrev R := Polynomial Base.{w}

private def f : R.{w} := X * (X - 1)
private def a : R.{w} := 1 + X
private def A : Matrix (Fin 2) (Fin 2) R.{w} := !![0, 0; a, f]
private def B : Matrix (Fin 2) (Fin 2) R.{w} := !![0, 0; 1, f]
private def stableA : Matrix (Fin 3) (Fin 3) R.{w} := !![0, 0, 0; a, f, 0; 0, 0, f]
private def stableB : Matrix (Fin 3) (Fin 3) R.{w} := !![0, 0, 0; 1, f, 0; 0, 0, f]
private def stableP : Matrix (Fin 3) (Fin 3) R.{w} := !![1, 0, 0; 1, a, 1; a, f, a]

private lemma stable_det : stableP.{w}.det = 1 := by
  simp [stableP, Matrix.det_fin_three, a, f]
  have h : (3 : R.{w}) = 0 := by
    exact CharP.cast_eq_zero R.{w} 3
  linear_combination X * h

private lemma stable_intertwines : stableP.{w} * stableA = stableB * stableP := by
  have h : a.{w} * a = 1 + f := by
    dsimp [a, f]
    have h₃ : (3 : R.{w}) = 0 := CharP.cast_eq_zero R.{w} 3
    linear_combination X * h₃
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stableP, stableA, stableB, Matrix.mul_apply, Fin.sum_univ_three, h] <;> first | ring_nf | rfl

private lemma f_ne_zero : f.{w} ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  exact sub_ne_zero.mpr (X_ne_C 1 |>.trans_eq C_1.symm)

private lemma not_intertwines (Q : Matrix (Fin 2) (Fin 2) R.{w})
    (hQ : IsUnit Q) (h : Q * A = B * Q) : False := by
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R.{w} => M 0 1) h
  have hy : Q 0 1 = 0 := by
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
    exact h01.resolve_right f_ne_zero
  have hd := hQ.map Matrix.detMonoidHom
  change IsUnit Q.det at hd
  rw [Matrix.det_fin_two, hy, zero_mul, sub_zero, IsUnit.mul_iff] at hd
  obtain ⟨x, hx, hxe⟩ := Polynomial.isUnit_iff.mp hd.1
  obtain ⟨w, hw, hwe⟩ := Polynomial.isUnit_iff.mp hd.2
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R.{w} => M 1 0) h
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h10
  have h0 := congrArg (Polynomial.eval (0 : Base.{w})) h10
  have h1 := congrArg (Polynomial.eval (1 : Base.{w})) h10
  simp [a, f, ← hxe, ← hwe] at h0 h1
  have hw0 : w ≠ 0 := isUnit_iff_ne_zero.mp hw
  have hf : w * (1 + 1) = w := h1.trans h0.symm
  have : (1 + 1 : Base.{w}) = 1 := mul_left_cancel₀ hw0 (hf.trans (mul_one w).symm)
  exact (by decide : (1 + 1 : Base.{w}) ≠ 1) this

variable {S : Type*} [CommRing S]
variable {n : Type*} [Fintype n] [DecidableEq n]

def matrixMap {T : Type*} [CommRing T] (g : S →+* T) :
    Matrix n n S →+* Matrix n n T where
  toFun M := M.map g
  map_zero' := Matrix.map_zero g (map_zero g)
  map_one' := Matrix.map_one g (map_zero g) (map_one g)
  map_add' := fun M N => Matrix.map_add g (map_add g) M N
  map_mul' := fun _ _ => Matrix.map_mul

lemma matrixMap_apply {T : Type*} [CommRing T] (g : S →+* T)
    (M : Matrix n n S) (i j : n) : matrixMap g M i j = g (M i j) := rfl

def upper : Matrix (n ⊕ n) (n ⊕ n) S := fromBlocks 0 1 0 0
def lower (A : Matrix n n S) : Matrix (n ⊕ n) (n ⊕ n) S := fromBlocks 0 0 A 0

lemma upper_sq : upper * upper = (0 : Matrix (n ⊕ n) (n ⊕ n) S) := by
  simp [upper, fromBlocks_multiply]

lemma lower_sq (A : Matrix n n S) : lower A * lower A = 0 := by
  simp [lower, fromBlocks_multiply]

def polyUnit (D : Matrix n n S) (hD : D * D = 0) (r : Polynomial S) :
    (Matrix n n (Polynomial S))ˣ where
  val := 1 + r • matrixMap Polynomial.C D
  inv := 1 - r • matrixMap Polynomial.C D
  val_inv := by
    have h : (r • matrixMap C D) * (r • matrixMap C D) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← map_mul, hD, map_zero, smul_zero, smul_zero]
    rw [mul_sub, add_mul, one_mul, mul_one, add_mul, one_mul, h, add_zero, add_sub_cancel_right]
  inv_val := by
    have h : (r • matrixMap C D) * (r • matrixMap C D) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← map_mul, hD, map_zero, smul_zero, smul_zero]
    rw [sub_mul, mul_add, one_mul, one_mul, mul_add, mul_one, h, add_zero, add_sub_cancel_right]

def transition (A : Matrix n n S) :
    (Matrix (n ⊕ n) (n ⊕ n) (Polynomial S))ˣ :=
  polyUnit upper upper_sq X * polyUnit (lower A) (lower_sq A) (X ^ 2)

lemma transition_val (A : Matrix n n S) :
    (transition A).val = 1 + (X : Polynomial S) • matrixMap C upper + (X : Polynomial S) ^ 2 • matrixMap C (lower A) +
      (X : Polynomial S) ^ 3 • matrixMap C (upper * lower A) := by
  change (1 + (X : Polynomial S) • matrixMap C upper) * (1 + (X : Polynomial S) ^ 2 • matrixMap C (lower A)) = _
  rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, ← pow_succ']
  abel

def matCoeff (M : Matrix n n (Polynomial S)) (d : ℕ) : Matrix n n S :=
  M.map fun x => x.coeff d

lemma coeff_C_mul (M : Matrix n n S) (N : Matrix n n (Polynomial S)) (d : ℕ) :
    matCoeff (matrixMap C M * N) d = M * matCoeff N d := by
  ext i j
  simp [matCoeff, matrixMap_apply, Matrix.mul_apply, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]

lemma coeff_mul_matrixC (M : Matrix n n (Polynomial S)) (N : Matrix n n S) (d : ℕ) :
    matCoeff (M * matrixMap C N) d = matCoeff M d * N := by
  ext i j
  simp [matCoeff, matrixMap_apply, Matrix.mul_apply, Polynomial.finset_sum_coeff, Polynomial.coeff_mul_C]

lemma coeff_smul_X_pow (M : Matrix n n (Polynomial S)) (e d : ℕ) :
    matCoeff ((X : Polynomial S) ^ e • M) d = if e ≤ d then matCoeff M (d - e) else 0 := by
  ext i j
  simp only [matCoeff, map_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

lemma coeff_transition_zero (A : Matrix n n S) : matCoeff (transition A).val 0 = 1 := by
  rw [transition_val]
  ext i j
  simp [matCoeff, matrixMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_X_pow_mul',
    Matrix.one_apply] <;> split_ifs <;> simp [Polynomial.coeff_one]

lemma coeff_transition_one (A : Matrix n n S) : matCoeff (transition A).val 1 = upper := by
  rw [transition_val]
  ext i j
  simp [matCoeff, matrixMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_X_mul, one_apply] <;> split_ifs <;> simp [Polynomial.coeff_one]

lemma coeff_transition_two (A : Matrix n n S) : matCoeff (transition A).val 2 = lower A := by
  rw [transition_val]
  ext i j
  simp [matCoeff, matrixMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_mul, one_apply] <;> split_ifs <;> simp [Polynomial.coeff_one]

lemma coeff_toLaurent_nat (p : Polynomial S) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply (Nat.cast_injective (R := ℤ)) _ _

lemma coeff_toLaurent_neg (p : Polynomial S) (n : ℕ) :
    p.toLaurent.coeff (-(n + 1 : ℤ)) = 0 := by
  apply Finsupp.notMem_support_iff.mp
  rw [LaurentPolynomial.support_coeff_toLaurent]
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Nat.castEmbedding_apply, not_exists]
  rintro m ⟨hm, he⟩
  omega

def negative : Polynomial S →+* LaurentPolynomial S :=
  LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent

lemma constant_of_two_images {p q : Polynomial S}
    (h : Polynomial.toLaurent p = negative q) : q = C (q.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hc := congrArg (fun z : LaurentPolynomial S => z.coeff (-(n + 1 : ℤ))) h
    change p.toLaurent.coeff (-(n + 1 : ℤ)) =
      (LaurentPolynomial.invert q.toLaurent).coeff (-(n + 1 : ℤ)) at hc
    rw [coeff_toLaurent_neg, LaurentPolynomial.invert_apply, neg_neg] at hc
    rw [← Nat.cast_succ, coeff_toLaurent_nat] at hc
    simpa using hc.symm

lemma matrixMap_injective {T : Type*} [CommRing T] (g : S →+* T)
    (hg : Function.Injective g) : Function.Injective (matrixMap (n := n) g) := by
  intro M N h
  ext i j
  exact hg (congrArg (fun P => P i j) h)

lemma neg_constant (x : S) : negative (C x) = toLaurent (C x) := by
  change LaurentPolynomial.invert (toLaurent (C x)) = toLaurent (C x)
  simp

lemma coeff_add_matrix (M N : Matrix n n (Polynomial S)) (d : ℕ) :
    matCoeff (M + N) d = matCoeff M d + matCoeff N d := by
  ext i j
  simp [matCoeff, Matrix.add_apply]

lemma coeff_zero_C (D : Matrix n n S) : matCoeff (matrixMap C D) 0 = D := by
  ext i j
  simp [matCoeff, matrixMap_apply]

lemma coeff_left (A : Matrix n n S) (H : Matrix (n ⊕ n) (n ⊕ n) (Polynomial S))
    (d : ℕ) :
    matCoeff (H * (transition A).val) d =
      matCoeff H d +
      (if 1 ≤ d then matCoeff H (d - 1) * upper else 0) +
      (if 2 ≤ d then matCoeff H (d - 2) * lower A else 0) +
      (if 3 ≤ d then matCoeff H (d - 3) * (upper * lower A) else 0) := by
  rw [transition_val]
  nth_rw 1 [← pow_one (X : Polynomial S)]
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, coeff_add_matrix,
    coeff_smul_X_pow, coeff_mul_matrixC]

lemma commute_extract (A B : Matrix n n S) (P : Matrix (n ⊕ n) (n ⊕ n) S)
    (hu : upper * P = P * upper) (hl : lower B * P = P * lower A)
    (hp : IsUnit P) : ∃ Q : Matrix n n S, IsUnit Q ∧ Q * A = B * Q := by
  rw [← fromBlocks_toBlocks P] at hu hl hp
  simp only [upper, lower, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, fromBlocks_inj] at hu hl
  refine ⟨P.toBlocks₁₁, ?_, ?_⟩
  · rw [hu.1, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff] at hp
    exact Matrix.isUnit_iff_isUnit_det _ |>.mpr hp.1
  · simpa only [hu.2.1] using hl.2.2.1.symm

lemma transition_rigid (A B : Matrix n n S)
    (H K : Matrix (n ⊕ n) (n ⊕ n) (Polynomial S))
    (h₁ : matCoeff H 1 = 0) (h₂ : matCoeff H 2 = 0) (hK : IsUnit K)
    (h : matrixMap toLaurent H * matrixMap toLaurent (transition A).val =
      matrixMap toLaurent (transition B).val * matrixMap negative K) :
    ∃ Q : Matrix n n S, IsUnit Q ∧ Q * A = B * Q := by
  let P := matCoeff K 0
  have he : matrixMap toLaurent (((transition B)⁻¹).val * H * (transition A).val) =
      matrixMap negative K := by
    rw [map_mul, map_mul, mul_assoc, h, ← mul_assoc, ← map_mul]
    simp
  have hconst : K = matrixMap C P := by
    apply Matrix.ext
    intro i j
    exact constant_of_two_images (congrArg (fun D => D i j) he)
  have hh : H * (transition A).val = (transition B).val * matrixMap C P := by
    apply matrixMap_injective toLaurent Polynomial.toLaurent_injective
    rw [map_mul, map_mul, h]
    congr 1
    rw [hconst]
    apply Matrix.ext
    intro i j
    exact neg_constant _
  have hu : IsUnit P := by
    have hunit := hK.map (matrixMap (evalRingHom 0))
    convert hunit using 1
    ext i j
    simp [P, matCoeff, matrixMap_apply, Polynomial.coeff_zero_eq_eval_zero]
  have h0 : matCoeff H 0 = P := by
    have hz := congrArg (fun M => matCoeff M 0) hh
    rw [coeff_left, coeff_mul_matrixC] at hz
    rw [coeff_transition_zero] at hz
    simpa using hz
  apply commute_extract A B P _ _ hu
  · have h₁' := congrArg (fun M => matCoeff M 1) hh
    rw [coeff_left, coeff_mul_matrixC, coeff_transition_one, h₁, h0] at h₁'
    simpa using h₁'.symm
  · have h₂' := congrArg (fun M => matCoeff M 2) hh
    rw [coeff_left, coeff_mul_matrixC, coeff_transition_two, h₁, h₂, h0] at h₂'
    simpa using h₂'.symm

def repeated : Matrix n n S →+* Matrix (n ⊕ n) (n ⊕ n) S where
  toFun D := fromBlocks D 0 0 D
  map_zero' := by simp
  map_one' := by simp [Matrix.fromBlocks_one]
  map_add' := by
    intro A B
    simp [Matrix.fromBlocks_add]
  map_mul' := by
    intro A B
    simp [Matrix.fromBlocks_multiply]

lemma transition_intertwines (A B D : Matrix n n S) (h : D * A = B * D) :
    matrixMap C (repeated D) * (transition A).val =
      (transition B).val * matrixMap C (repeated D) := by
  have hu : repeated D * upper = upper * repeated D := by
    simp [repeated, upper, Matrix.fromBlocks_multiply]
  have hl : repeated D * lower A = lower B * repeated D := by
    simp [repeated, lower, Matrix.fromBlocks_multiply, h]
  have hul : repeated D * (upper * lower A) = (upper * lower B) * repeated D := by
    rw [← mul_assoc, hu, mul_assoc, hl, ← mul_assoc]
  simp only [transition_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← map_mul, hu, hl, hul]

lemma stable_transition_intertwines :
    ∃ P : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R.{w}, IsUnit P ∧
      matrixMap C P * (transition stableA).val =
        (transition stableB).val * matrixMap C P := by
  refine ⟨repeated stableP, IsUnit.map repeated ?_, transition_intertwines _ _ _ stable_intertwines⟩
  exact Matrix.isUnit_iff_isUnit_det _ |>.mpr (by rw [stable_det]; exact isUnit_one)

lemma not_transition_intertwines
    (H K : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Polynomial R.{w}))
    (h₁ : matCoeff H 1 = 0) (h₂ : matCoeff H 2 = 0) (hK : IsUnit K) :
    matrixMap toLaurent H * matrixMap toLaurent (transition A).val ≠
      matrixMap toLaurent (transition B).val * matrixMap negative K := by
  intro h
  obtain ⟨Q, hQ, hEQ⟩ := transition_rigid A B H K h₁ h₂ hK h
  exact not_intertwines Q hQ hEQ

namespace Cuspidal

universe v

variable (S : Type v) [CommRing S]

def gaps : Subalgebra S (Polynomial S) where
  carrier := {p | p.coeff 1 = 0 ∧ p.coeff 2 = 0}
  zero_mem' := by simp
  one_mem' := by simp [Polynomial.coeff_one]
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    exact ⟨by simp [hp1, hq1], by simp [hp2, hq2]⟩
  mul_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    constructor <;> rw [Polynomial.coeff_mul] <;>
      simp [Finset.Nat.antidiagonal_succ, Finset.sum_map, hp1, hp2, hq1, hq2]
  algebraMap_mem' := by
    intro x
    change (C x).coeff 1 = 0 ∧ (C x).coeff 2 = 0
    simp

def cusp : Subalgebra S (Polynomial S) :=
  Algebra.adjoin S {(X : Polynomial S) ^ 3, X ^ 4, X ^ 5}

lemma cusp_le_gaps : cusp S ≤ gaps S := by
  apply Algebra.adjoin_le
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨?_, ?_, ?_⟩ <;> change (X ^ _ : Polynomial S).coeff 1 = 0 ∧ (X ^ _ : Polynomial S).coeff 2 = 0 <;> simp [Polynomial.coeff_X_pow]

instance : Algebra.FiniteType S (cusp S) := Algebra.FiniteType.adjoin_of_finite <| by
  exact (Set.finite_singleton _).insert _ |>.insert _

lemma pow_mem_cusp (d : ℕ) (hd : 3 ≤ d) : (X : Polynomial S) ^ d ∈ cusp S := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < 6
    · interval_cases d <;> apply Algebra.subset_adjoin <;> simp
    · have h₁ : d - 3 < d := by omega
      have h₂ : 3 ≤ d - 3 := by omega
      have hc : (X : Polynomial S) ^ 3 ∈ cusp S := Algebra.subset_adjoin (by simp)
      have := (cusp S).mul_mem (ih _ h₁ h₂) hc
      rwa [← pow_add, Nat.sub_add_cancel hd] at this

lemma monomial_mem_cusp (d : ℕ) (r : S) (hd : d ≠ 1 ∧ d ≠ 2) :
    monomial d r ∈ cusp S := by
  rw [← C_mul_X_pow_eq_monomial]
  change algebraMap S (Polynomial S) r * X ^ d ∈ cusp S
  apply (cusp S).mul_mem (Subalgebra.algebraMap_mem _ _)
  by_cases hz : d = 0
  · simp [hz]
  · exact pow_mem_cusp S d (by omega)

lemma gaps_le_cusp : gaps S ≤ cusp S := by
  rintro p ⟨h₁, h₂⟩
  rw [← p.sum_monomial_eq]
  exact Subalgebra.sum_mem _ fun d hd => by
    simp only [Polynomial.mem_support_iff] at hd
    exact monomial_mem_cusp S d (p.coeff d) ⟨by rintro rfl; exact hd h₁,
      by rintro rfl; exact hd h₂⟩

def sCubed : cusp S := ⟨X ^ 3, pow_mem_cusp S 3 le_rfl⟩

def cuspToLaurent : cusp S →+* LaurentPolynomial S :=
  Polynomial.toLaurent.comp (cusp S).val.toRingHom

def invertToLaurent : Polynomial S →+* LaurentPolynomial S :=
  LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent

lemma cuspToLaurent_injective : Function.Injective (cuspToLaurent S) :=
  Polynomial.toLaurent_injective.comp Subtype.val_injective

lemma cuspToLaurent_sCubed : cuspToLaurent S (sCubed S) = LaurentPolynomial.T 3 := by
  exact Polynomial.toLaurent_X_pow 3

instance : Algebra (cusp S) (LaurentPolynomial S) := (cuspToLaurent S).toAlgebra

lemma cuspLocalization : IsLocalization.Away (sCubed S) (LaurentPolynomial S) where
  map_units := by
    rintro ⟨_, ⟨n, rfl⟩⟩
    change IsUnit (cuspToLaurent S (sCubed S ^ n))
    rw [map_pow, cuspToLaurent_sCubed]
    exact (LaurentPolynomial.isUnit_T 3).pow n
  surj q := by
    obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow q
    let d := 3 * (n + 1) - n
    have hd : 3 ≤ d := by dsimp [d]; omega
    have hpd : p * X ^ d ∈ cusp S := gaps_le_cusp S <| by
      change (p * X ^ d).coeff 1 = 0 ∧ (p * X ^ d).coeff 2 = 0
      rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow']
      simp [show ¬ d ≤ 1 by omega, show ¬ d ≤ 2 by omega]
    refine ⟨(⟨_, hpd⟩, ⟨_, ⟨n + 1, rfl⟩⟩), ?_⟩
    change q * cuspToLaurent S (sCubed S ^ (n + 1)) = toLaurent (p * X ^ d)
    rw [map_pow, cuspToLaurent_sCubed, LaurentPolynomial.T_pow, map_mul,
      Polynomial.toLaurent_X_pow, hp, LaurentPolynomial.mul_T_assoc]
    congr 2
    push_cast
    dsimp [d]
    omega
  exists_of_eq := by
    intro x y h
    have hxy : x = y := cuspToLaurent_injective S h
    exact ⟨1, by rw [hxy]⟩

abbrev cuspChart : Scheme := Spec (CommRingCat.of (cusp S))
abbrev infinityChart : Scheme := Spec (CommRingCat.of (Polynomial S))
abbrev overlapChart : Scheme := Spec (CommRingCat.of (LaurentPolynomial S))
abbrev toCusp : overlapChart S ⟶ cuspChart S := Spec.map (CommRingCat.ofHom (cuspToLaurent S))
abbrev toInfinity : overlapChart S ⟶ infinityChart S := Spec.map (CommRingCat.ofHom (invertToLaurent S))

lemma openImmersion_localization {A B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] (x : A) [IsLocalization.Away x B] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  let e := IsLocalization.algEquiv (Submonoid.powers x) (Localization.Away x) B
  have h : Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away x))) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => (e.commutes a).symm
  rw [h]
  infer_instance

instance : IsOpenImmersion (toCusp S) := by
  haveI := cuspLocalization S
  exact openImmersion_localization (sCubed S)

instance : IsOpenImmersion (toInfinity S) := by
  let e : CommRingCat.of (LaurentPolynomial S) ≅ CommRingCat.of (LaurentPolynomial S) :=
    LaurentPolynomial.invert.toRingEquiv.toCommRingCatIso
  have h : toInfinity S = Spec.map e.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (Polynomial S) (LaurentPolynomial S))) := by
    rw [← Spec.map_comp]
    rfl
  rw [h]
  haveI := openImmersion_localization (B := LaurentPolynomial S) (X : Polynomial S)
  infer_instance

abbrev curveDiagram : WalkingSpan ⥤ Scheme := span (toCusp S) (toInfinity S)

instance {i j : WalkingSpan} (g : i ⟶ j) : IsOpenImmersion ((curveDiagram S).map g) := by
  change WidePushoutShape.Hom i j at g
  cases g with
  | id i =>
    change IsOpenImmersion ((curveDiagram S).map (𝟙 i))
    rw [CategoryTheory.Functor.map_id (curveDiagram S) i]
    infer_instance
  | init q => cases q
              · exact inferInstanceAs (IsOpenImmersion (toCusp S))
              · exact inferInstanceAs (IsOpenImmersion (toInfinity S))

abbrev curve : Scheme := colimit (curveDiagram S)
abbrev cover : (curve S).OpenCover := Scheme.IsLocallyDirected.openCover (curveDiagram S)

abbrev chartC : cuspChart S ⟶ curve S := colimit.ι (curveDiagram S) WalkingSpan.left
abbrev chartI : infinityChart S ⟶ curve S := colimit.ι (curveDiagram S) WalkingSpan.right

lemma chart_compat : toCusp S ≫ chartC S = toInfinity S ≫ chartI S := by
  exact (colimit.w (curveDiagram S) WalkingSpan.Hom.fst).trans
    (colimit.w (curveDiagram S) WalkingSpan.Hom.snd).symm

instance : IsOpenImmersion (chartC S) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (curveDiagram S) WalkingSpan.left))
instance : IsOpenImmersion (chartI S) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (curveDiagram S) WalkingSpan.right))

lemma covered (x : curve S) : x ∈ (chartC S).opensRange ∨ x ∈ (chartI S).opensRange := by
  obtain ⟨i, y, rfl⟩ := (cover S).exists_eq x
  obtain (⟨⟩ | ⟨⟨⟩⟩) := i
  · exact Or.inl ⟨toCusp S y, congrArg (fun g : overlapChart S ⟶ curve S => g y)
      (colimit.w (curveDiagram S) WalkingSpan.Hom.fst)⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

def structureMap : curve S ⟶ Spec (CommRingCat.of S) :=
  pushout.desc (Spec.map (CommRingCat.ofHom (algebraMap S (cusp S))))
    (Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S)))) (by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change toLaurent (C x) = LaurentPolynomial.invert (toLaurent (C x))
      simp)

abbrev chartObj : Bool → Scheme
  | false => cuspChart S
  | true => infinityChart S

def chartMap : (i : Bool) → chartObj S i ⟶ curve S
  | false => chartC S
  | true => chartI S

abbrev twoCover : (curve S).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (chartObj S) (chartMap S)
    (fun x => by
      rcases covered S x with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨false, y, hy⟩
      · exact ⟨true, y, hy⟩)
    (fun i => by
      cases i
      · exact inferInstanceAs (IsOpenImmersion (chartC S))
      · exact inferInstanceAs (IsOpenImmersion (chartI S)))

instance [IsNoetherianRing S] : IsNoetherian (curve S) := by
  letI : Finite (twoCover S).I₀ := inferInstanceAs (Finite Bool)
  letI (i : (twoCover S).I₀) : IsAffine ((twoCover S).X i) := by
    change IsAffine (chartObj S i)
    cases i <;> (infer_instance)
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := twoCover S)).mpr
  intro i
  change IsNoetherianRing Γ(chartObj S i, ⊤)
  cases i
  · letI : IsNoetherianRing (cusp S) := Algebra.FiniteType.isNoetherianRing S (cusp S)
    exact isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso (CommRingCat.of (cusp S))).symm.commRingCatIsoToRingEquiv
  · exact isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso (CommRingCat.of (Polynomial S))).symm.commRingCatIsoToRingEquiv

lemma spectrum_zero_specializes {T : Type v} [CommRing T] [IsDomain T]
    (z : PrimeSpectrum T) (hz : z.asIdeal = ⊥) (x : PrimeSpectrum T) : z ⤳ x := by
  rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton, hz]
  simp

instance [IsDomain S] : IsIntegral (curve S) := by
  letI : IsDomain (cusp S) := inferInstanceAs (IsDomain (cusp S))
  haveI : IsReduced (curve S) :=
    (IsReduced.iff_of_openCover _ (twoCover S)).2 (fun i => by
      change IsReduced (chartObj S i)
      cases i <;> infer_instance)
  let z : PrimeSpectrum (LaurentPolynomial S) := ⟨⊥, Ideal.isPrime_bot⟩
  have hC : (toCusp S z).asIdeal = ⊥ :=
    Ideal.comap_bot_of_injective _ (cuspToLaurent_injective S)
  have hI : (toInfinity S z).asIdeal = ⊥ :=
    Ideal.comap_bot_of_injective _ (LaurentPolynomial.invert.injective.comp
      Polynomial.toLaurent_injective)
  have h : IsGenericPoint (chartC S (toCusp S z)) Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro x
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    rcases covered S x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact (spectrum_zero_specializes _ hC y).map (chartC S).continuous
    · have he := congrArg (fun g : overlapChart S ⟶ curve S => g z) (chart_compat S)
      change chartC S (toCusp S z) = chartI S (toInfinity S z) at he
      rw [he]
      exact (spectrum_zero_specializes _ hI y).map (chartI S).continuous
  letI : IrreducibleSpace (curve S) := (irreducibleSpace_def _).2 h.isIrreducible
  exact isIntegral_of_irreducibleSpace_of_isReduced _

lemma chartC_structureMap : chartC S ≫ structureMap S =
    Spec.map (CommRingCat.ofHom (algebraMap S (cusp S))) :=
  pushout.inl_desc _ _ _

lemma chartI_structureMap : chartI S ≫ structureMap S =
    Spec.map (CommRingCat.ofHom (algebraMap S (Polynomial S))) :=
  pushout.inr_desc _ _ _

instance : LocallyOfFiniteType (structureMap S) := by
  letI (i : (twoCover S).I₀) : IsAffine ((twoCover S).X i) := by
    change IsAffine (chartObj S i)
    cases i <;> infer_instance
  apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType.{v})
    (Q := RingHom.FiniteType) (f := structureMap S) (twoCover S)
  suffices hh : ∀ i, LocallyOfFiniteType (chartMap S i ≫ structureMap S) by
    intro i
    exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType.{v}) _ (hh i)
  intro i
  change LocallyOfFiniteType (chartMap S i ≫ structureMap S)
  cases i
  · change LocallyOfFiniteType (chartC S ≫ structureMap S)
    rw [chartC_structureMap]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{v})
      (Q := RingHom.FiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  · change LocallyOfFiniteType (chartI S ≫ structureMap S)
    rw [chartI_structureMap]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{v})
      (Q := RingHom.FiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

section Proper

open Opposite

lemma affine_factor {D T : Type v} [CommRing D] [CommRing T] {X : Scheme.{v}}
    (j : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion j]
    (g : Spec (CommRingCat.of D) ⟶ X) (h : Set.range g ⊆ Set.range j) :
    ∃ φ : T →+* D, Spec.map (CommRingCat.ofHom φ) ≫ j = g := by
  let l := IsOpenImmersion.lift j g h
  let φ := (Scheme.Spec.preimage l).unop
  refine ⟨φ.hom, ?_⟩
  change Scheme.Spec.map (Scheme.Spec.preimage l) ≫ j = g
  rw [CategoryTheory.Functor.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

lemma affine_factor_local {D T : Type v} [CommRing D] [IsLocalRing D] [CommRing T]
    {X : Scheme.{v}} (j : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion j]
    (g : Spec (CommRingCat.of D) ⟶ X) (h : g (IsLocalRing.closedPoint D) ∈ j.opensRange) :
    ∃ φ : T →+* D, Spec.map (CommRingCat.ofHom φ) ≫ j = g := by
  apply affine_factor j g
  rintro _ ⟨x, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open j.opensRange.2 h

lemma spec_cancel_fraction {D K T : Type v} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] [CommRing T]
    {g h : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)}
    (e : Spec.map (CommRingCat.ofHom (algebraMap D K)) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap D K)) ≫ h) : g = h := by
  let φ := Spec.preimage g
  let ψ := Spec.preimage h
  have hg : Spec.map φ = g := Spec.map_preimage g
  have hh : Spec.map ψ = h := Spec.map_preimage h
  rw [← hg, ← hh, ← Spec.map_comp, ← Spec.map_comp] at e
  have ee := Spec.map_injective e
  rw [← hg, ← hh]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  exact IsFractionRing.injective D K (RingHom.congr_fun (congrArg CommRingCat.Hom.hom ee) t)

def cuspEval {D : Type v} [CommRing D] (b : S →+* D) (r : D) : cusp S →+* D :=
  (Polynomial.eval₂RingHom b r).comp (cusp S).val.toRingHom

set_option maxHeartbeats 600000 in
lemma cusp_ext {D : Type v} [CommRing D] {φ ψ : cusp S →+* D}
    (hC : ∀ x, φ (algebraMap S (cusp S) x) = ψ (algebraMap S (cusp S) x))
    (hp : ∀ n (hn : 3 ≤ n), n ≤ 5 →
      φ ⟨X ^ n, pow_mem_cusp S n hn⟩ = ψ ⟨X ^ n, pow_mem_cusp S n hn⟩) : φ = ψ := by
  apply RingHom.ext
  rintro ⟨p, hp'⟩
  apply Algebra.adjoin_induction (s := ({X ^ 3, X ^ 4, X ^ 5} : Set (Polynomial S)))
    (p := fun q hq => φ ⟨q, hq⟩ = ψ ⟨q, hq⟩) _ hC _ _ hp'
  · intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact hp 3 (by decide) (by decide)
    · exact hp 4 (by decide) (by decide)
    · exact hp 5 (by decide) (by decide)
  · intro x y hx hy ex ey
    change φ (⟨x,hx⟩ + ⟨y,hy⟩) = ψ (⟨x,hx⟩ + ⟨y,hy⟩)
    rw [map_add, map_add, ex, ey]
  · intro x y hx hy ex ey
    change φ (⟨x,hx⟩ * ⟨y,hy⟩) = ψ (⟨x,hx⟩ * ⟨y,hy⟩)
    rw [map_mul, map_mul, ex, ey]

lemma cusp_at_zero {K : Type v} [Field K] (φ : cusp S →+* K)
    (h : φ (sCubed S) = 0) :
    φ = cuspEval S (φ.comp (algebraMap S (cusp S))) 0 := by
  apply cusp_ext S
  · intro x
    simp [cuspEval]
  · intro n hn hn'
    have hpow : (⟨X ^ n, pow_mem_cusp S n hn⟩ : cusp S) ^ 3 = sCubed S ^ n := by
      apply Subtype.ext
      change (X ^ n : Polynomial S) ^ 3 = (X ^ 3) ^ n
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hz := congrArg φ hpow
    rw [map_pow, map_pow, h, zero_pow (show n ≠ 0 by omega)] at hz
    rw [pow_eq_zero_iff (by decide : 3 ≠ 0)] at hz
    simpa [cuspEval, Polynomial.eval₂_X_pow, zero_pow (show n ≠ 0 by omega)] using hz

lemma invertToLaurent_C (x : S) : invertToLaurent S (C x) = LaurentPolynomial.C x := by
  simp [invertToLaurent]

lemma invertToLaurent_X : invertToLaurent S X = LaurentPolynomial.T (-1) := by
  simp [invertToLaurent]

lemma cuspToLaurent_C (x : S) :
    cuspToLaurent S (algebraMap S (cusp S) x) = LaurentPolynomial.C x := by
  exact Polynomial.toLaurent_C x

def infinityLift {D : Type v} [CommRing D] {φ : Polynomial S →+* D}
    (hφ : IsUnit (φ X)) : LaurentPolynomial S →+* D :=
  (IsLocalization.Away.lift (X : Polynomial S) hφ).comp LaurentPolynomial.invert.toRingHom

lemma infinityLift_comp {D : Type v} [CommRing D] {φ : Polynomial S →+* D}
    (hφ : IsUnit (φ X)) : (infinityLift S hφ).comp (invertToLaurent S) = φ := by
  apply RingHom.ext
  intro p
  change (IsLocalization.Away.lift (X : Polynomial S) hφ)
    (LaurentPolynomial.invert (LaurentPolynomial.invert (toLaurent p))) = φ p
  rw [LaurentPolynomial.involutive_invert]
  exact IsLocalization.Away.lift_eq X hφ p

lemma overlap_ext {D : Type v} [CommRing D] {φ ψ : LaurentPolynomial S →+* D}
    (h : φ.comp (cuspToLaurent S) = ψ.comp (cuspToLaurent S)) : φ = ψ := by
  letI := cuspLocalization S
  exact IsLocalization.ringHom_ext (Submonoid.powers (sCubed S)) h

lemma overlap_at_infinity {D : Type v} [CommRing D] (φ : LaurentPolynomial S →+* D) :
    φ.comp (invertToLaurent S) =
      Polynomial.eval₂RingHom (φ.comp LaurentPolynomial.C) (φ (LaurentPolynomial.T (-1))) := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [invertToLaurent_C]
  · simp [invertToLaurent_X]

lemma overlap_at_cusp {D : Type v} [CommRing D] (φ : LaurentPolynomial S →+* D) :
    φ.comp (cuspToLaurent S) =
      cuspEval S (φ.comp LaurentPolynomial.C) (φ (LaurentPolynomial.T 1)) := by
  suffices hh : φ.comp Polynomial.toLaurent =
      Polynomial.eval₂RingHom (φ.comp LaurentPolynomial.C) (φ (LaurentPolynomial.T 1)) by
    exact congrArg (fun g : Polynomial S →+* D => g.comp (cusp S).val.toRingHom) hh
  apply Polynomial.ringHom_ext
  · intro x
    simp
  · simp

lemma generic_in_either_chart (sq : ValuativeCommSq (structureMap S)) :
    (∃ φ : cusp S →+* sq.K, Spec.map (CommRingCat.ofHom φ) ≫ chartC S = sq.i₁) ∨
    (∃ φ : Polynomial S →+* sq.K, Spec.map (CommRingCat.ofHom φ) ≫ chartI S = sq.i₁) := by
  rcases covered S (sq.i₁ (IsLocalRing.closedPoint sq.K)) with h | h
  · exact Or.inl (affine_factor_local _ _ h)
  · exact Or.inr (affine_factor_local _ _ h)

end Proper

section Existence

open Opposite

def valuationBaseMap (sq : ValuativeCommSq (structureMap S)) : S →+* sq.R :=
  (Scheme.Spec.preimage sq.i₂).unop.hom

lemma valuationBaseMap_spec (sq : ValuativeCommSq (structureMap S)) :
    Spec.map (CommRingCat.ofHom (valuationBaseMap S sq)) = sq.i₂ := by
  change Scheme.Spec.map (Scheme.Spec.preimage sq.i₂) = _
  exact CategoryTheory.Functor.map_preimage _ _

lemma criterion_of_extension (sq : ValuativeCommSq (structureMap S))
    (g : Spec (CommRingCat.of sq.R) ⟶ curve S)
    (hg : Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ g = sq.i₁) :
    sq.commSq.HasLift := by
  refine ⟨⟨⟨g, hg, ?_⟩⟩⟩
  apply spec_cancel_fraction (K := sq.K)
  rw [← Category.assoc, hg, sq.commSq.w]

lemma eval_map (sq : ValuativeCommSq (structureMap S)) (r : sq.R) :
    (algebraMap sq.R sq.K).comp (Polynomial.eval₂RingHom (valuationBaseMap S sq) r) =
      Polynomial.eval₂RingHom ((algebraMap sq.R sq.K).comp (valuationBaseMap S sq))
        (algebraMap sq.R sq.K r) := by
  apply Polynomial.ringHom_ext <;> simp

lemma in_cusp_valuation (sq : ValuativeCommSq (structureMap S)) {φ : cusp S →+* sq.K}
    (h : Spec.map (CommRingCat.ofHom φ) ≫ chartC S = sq.i₁) :
    φ.comp (algebraMap S (cusp S)) = (algebraMap sq.R sq.K).comp (valuationBaseMap S sq) := by
  have hh := sq.commSq.w
  rw [← h, Category.assoc, chartC_structureMap, ← valuationBaseMap_spec S sq,
    ← Spec.map_comp, ← Spec.map_comp] at hh
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)

lemma in_infinity_valuation (sq : ValuativeCommSq (structureMap S))
    {φ : Polynomial S →+* sq.K}
    (h : Spec.map (CommRingCat.ofHom φ) ≫ chartI S = sq.i₁) :
    φ.comp Polynomial.C = (algebraMap sq.R sq.K).comp (valuationBaseMap S sq) := by
  have hh := sq.commSq.w
  rw [← h, Category.assoc, chartI_structureMap, ← valuationBaseMap_spec S sq,
    ← Spec.map_comp, ← Spec.map_comp] at hh
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)

lemma cusp_extension (sq : ValuativeCommSq (structureMap S)) {φ : cusp S →+* sq.K}
    (h : Spec.map (CommRingCat.ofHom φ) ≫ chartC S = sq.i₁)
    (r : sq.R) (hr : φ = cuspEval S
      ((algebraMap sq.R sq.K).comp (valuationBaseMap S sq)) (algebraMap sq.R sq.K r)) :
    sq.commSq.HasLift := by
  apply criterion_of_extension S sq (Spec.map (CommRingCat.ofHom
    (cuspEval S (valuationBaseMap S sq) r)) ≫ chartC S)
  rw [← Category.assoc, ← Spec.map_comp, ← h]
  congr 2
  apply CommRingCat.hom_ext
  change (algebraMap sq.R sq.K).comp (cuspEval S (valuationBaseMap S sq) r) = φ
  rw [hr]
  exact congrArg (fun q : Polynomial S →+* sq.K => q.comp (cusp S).val.toRingHom)
    (eval_map S sq r)

lemma infinity_extension (sq : ValuativeCommSq (structureMap S)) {φ : Polynomial S →+* sq.K}
    (h : Spec.map (CommRingCat.ofHom φ) ≫ chartI S = sq.i₁)
    (r : sq.R) (hr : φ = Polynomial.eval₂RingHom
      ((algebraMap sq.R sq.K).comp (valuationBaseMap S sq)) (algebraMap sq.R sq.K r)) :
    sq.commSq.HasLift := by
  apply criterion_of_extension S sq (Spec.map (CommRingCat.ofHom
    (Polynomial.eval₂RingHom (valuationBaseMap S sq) r)) ≫ chartI S)
  rw [← Category.assoc, ← Spec.map_comp, ← h]
  congr 2
  apply CommRingCat.hom_ext
  change (algebraMap sq.R sq.K).comp (Polynomial.eval₂RingHom (valuationBaseMap S sq) r) = φ
  rw [hr]
  exact eval_map S sq r

lemma overlap_extension (sq : ValuativeCommSq (structureMap S))
    (φ : LaurentPolynomial S →+* sq.K)
    (h : Spec.map (CommRingCat.ofHom φ) ≫ toCusp S ≫ chartC S = sq.i₁) :
    sq.commSq.HasLift := by
  have hc : Spec.map (CommRingCat.ofHom (φ.comp (cuspToLaurent S))) ≫ chartC S = sq.i₁ := by
    simpa only [toCusp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using h
  have hi : Spec.map (CommRingCat.ofHom (φ.comp (invertToLaurent S))) ≫ chartI S = sq.i₁ := by
    rw [chart_compat S] at h
    simpa only [toInfinity, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using h
  have hb := in_cusp_valuation S sq hc
  have hb' : φ.comp LaurentPolynomial.C = (algebraMap sq.R sq.K).comp (valuationBaseMap S sq) := by
    apply RingHom.ext
    intro x
    exact (congrArg φ (cuspToLaurent_C S x)).symm.trans (RingHom.congr_fun hb x)
  let z := φ (LaurentPolynomial.T 1)
  have hmul : z * φ (LaurentPolynomial.T (-1)) = 1 := by
    dsimp [z]
    rw [← map_mul, ← LaurentPolynomial.T_add]
    simp
  have hz : z ≠ 0 := by
    intro e
    simp [e] at hmul
  have hinv : φ (LaurentPolynomial.T (-1)) = z⁻¹ := by
    apply (mul_left_cancel₀ hz)
    simpa [hz] using hmul
  rcases (ValuationRing.valuation sq.R sq.K).valuationSubring.mem_or_inv_mem z with hpos | hneg
  · obtain ⟨r, hr⟩ := (ValuationRing.mem_integer_iff sq.R sq.K z).mp hpos
    exact cusp_extension S sq hc r (by rw [overlap_at_cusp, hb', hr])
  · obtain ⟨r, hr⟩ := (ValuationRing.mem_integer_iff sq.R sq.K z⁻¹).mp hneg
    exact infinity_extension S sq hi r (by rw [overlap_at_infinity, hb', hr, hinv])

lemma criterion_exists : ValuativeCriterion.Existence (structureMap S) := by
  intro sq
  rcases generic_in_either_chart S sq with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · by_cases hz : φ (sCubed S) = 0
    · apply cusp_extension S sq hφ 0
      rw [map_zero, ← in_cusp_valuation S sq hφ]
      exact cusp_at_zero S φ hz
    · letI := cuspLocalization S
      let ψ : LaurentPolynomial S →+* sq.K :=
        IsLocalization.Away.lift (sCubed S) (isUnit_iff_ne_zero.mpr hz)
      have hp : ψ.comp (cuspToLaurent S) = φ :=
        IsLocalization.Away.lift_comp _ _
      apply overlap_extension S sq ψ
      rw [← Category.assoc]
      change (Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (cuspToLaurent S))) ≫ chartC S = sq.i₁
      rw [← Spec.map_comp]
      erw [show CommRingCat.ofHom (cuspToLaurent S) ≫ CommRingCat.ofHom ψ =
        CommRingCat.ofHom φ from CommRingCat.hom_ext hp]
      exact hφ
  · by_cases hz : φ X = 0
    · apply infinity_extension S sq hφ 0
      rw [map_zero, ← in_infinity_valuation S sq hφ]
      apply Polynomial.ringHom_ext
      · intro x
        simp
      · simpa using hz
    · let ψ := infinityLift S (isUnit_iff_ne_zero.mpr hz)
      apply overlap_extension S sq ψ
      rw [chart_compat S, ← Category.assoc]
      change (Spec.map (CommRingCat.ofHom ψ) ≫
        Spec.map (CommRingCat.ofHom (invertToLaurent S))) ≫ chartI S = sq.i₁
      rw [← Spec.map_comp]
      erw [show CommRingCat.ofHom (invertToLaurent S) ≫ CommRingCat.ofHom ψ =
        CommRingCat.ofHom φ from CommRingCat.hom_ext (infinityLift_comp S _)]
      exact hφ

end Existence

section Uniqueness

lemma cross_chart_point (c : cuspChart S) (i : infinityChart S)
    (h : chartC S c = chartI S i) :
    ∃ x : overlapChart S, toCusp S x = c ∧ toInfinity S x = i := by
  obtain ⟨j, f, g, x, hf, hg⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (curveDiagram S)
      (i := WalkingSpan.left) (j := WalkingSpan.right)).mp h
  change WidePushoutShape.Hom j WalkingSpan.left at f
  change WidePushoutShape.Hom j WalkingSpan.right at g
  cases f with
  | id _ => cases g
  | init _ =>
    cases g
    exact ⟨x, hf, hg⟩

lemma overlap_pullback : IsPullback (toCusp S) (toInfinity S) (chartC S) (chartI S) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (chart_compat S).symm
  ext y
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨x, -, hi⟩ := cross_chart_point S c y hc
    exact ⟨x, hi⟩
  · rintro ⟨x, rfl⟩
    exact ⟨toCusp S x, congrArg (fun g : overlapChart S ⟶ curve S => g x) (chart_compat S)⟩

lemma compare_chart_lifts (sq : ValuativeCommSq (structureMap S))
    (l₁ l₂ : sq.commSq.LiftStruct) {T : Type v} [CommRing T]
    (j : Spec (CommRingCat.of T) ⟶ curve S) [IsOpenImmersion j]
    (g₁ g₂ : Spec (CommRingCat.of sq.R) ⟶ Spec (CommRingCat.of T))
    (h₁ : g₁ ≫ j = l₁.l) (h₂ : g₂ ≫ j = l₂.l) : l₁ = l₂ := by
  have e : g₁ = g₂ := by
    apply spec_cancel_fraction (K := sq.K)
    rw [← cancel_mono j, Category.assoc, Category.assoc, h₁, h₂, l₁.fac_left, l₂.fac_left]
  exact CommSq.LiftStruct.ext (h₁.symm.trans (by rw [e, h₂]))

lemma compare_cross_lifts (sq : ValuativeCommSq (structureMap S))
    (lC lI : sq.commSq.LiftStruct) (φ : cusp S →+* sq.R) (ψ : Polynomial S →+* sq.R)
    (hC : Spec.map (CommRingCat.ofHom φ) ≫ chartC S = lC.l)
    (hI : Spec.map (CommRingCat.ofHom ψ) ≫ chartI S = lI.l) : lC = lI := by
  let η := Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K))
  let gC := Spec.map (CommRingCat.ofHom φ)
  let gI := Spec.map (CommRingCat.ofHom ψ)
  have h : (η ≫ gC) ≫ chartC S = (η ≫ gI) ≫ chartI S := by
    rw [Category.assoc, Category.assoc, hC, hI, lC.fac_left, lI.fac_left]
  let g := (overlap_pullback S).lift (η ≫ gC) (η ≫ gI) h
  let θ := (Spec.preimage g).hom
  have hg : Spec.map (CommRingCat.ofHom θ) = g := Spec.map_preimage g
  have hc : θ.comp (cuspToLaurent S) = (algebraMap sq.R sq.K).comp φ := by
    have hh := (overlap_pullback S).lift_fst (η ≫ gC) (η ≫ gI) h
    change g ≫ toCusp S = η ≫ gC at hh
    simp only [← hg, toCusp, η, gC, ← Spec.map_comp] at hh
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
  have hi : θ.comp (invertToLaurent S) = (algebraMap sq.R sq.K).comp ψ := by
    have hh := (overlap_pullback S).lift_snd (η ≫ gC) (η ≫ gI) h
    change g ≫ toInfinity S = η ≫ gI at hh
    simp only [← hg, toInfinity, η, gI, ← Spec.map_comp] at hh
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
  have hr : φ (sCubed S) * ψ X ^ 3 = 1 := by
    apply IsFractionRing.injective sq.R sq.K
    change (algebraMap sq.R sq.K) (φ (sCubed S) * ψ X ^ 3) = (algebraMap sq.R sq.K) 1
    have hc' := RingHom.congr_fun hc (sCubed S)
    have hi' := RingHom.congr_fun hi (X : Polynomial S)
    change θ (cuspToLaurent S (sCubed S)) = (algebraMap sq.R sq.K) (φ (sCubed S)) at hc'
    change θ (invertToLaurent S X) = (algebraMap sq.R sq.K) (ψ X) at hi'
    rw [map_mul, map_pow, ← hc', ← hi', ← map_pow, ← map_mul, cuspToLaurent_sCubed,
      invertToLaurent_X, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    norm_num
  have hu : IsUnit (φ (sCubed S)) := isUnit_of_mul_isUnit_left (by rw [hr]; exact isUnit_one)
  letI := cuspLocalization S
  let φ' : LaurentPolynomial S →+* sq.R := IsLocalization.Away.lift (sCubed S) hu
  let g' := Spec.map (CommRingCat.ofHom φ')
  have hh : g' ≫ toCusp S = gC := by
    rw [toCusp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsLocalization.Away.lift_comp (sCubed S) hu))
  apply compare_chart_lifts S sq lC lI (chartI S) (g' ≫ toInfinity S) gI _ hI
  rw [Category.assoc, ← chart_compat S, ← Category.assoc, hh, hC]

lemma criterion_unique : ValuativeCriterion.Uniqueness (structureMap S) := by
  intro sq
  constructor
  intro l₁ l₂
  rcases covered S (l₁.l (IsLocalRing.closedPoint sq.R)) with h₁ | h₁ <;>
    rcases covered S (l₂.l (IsLocalRing.closedPoint sq.R)) with h₂ | h₂
  · obtain ⟨φ₁, e₁⟩ := affine_factor_local (chartC S) _ h₁
    obtain ⟨φ₂, e₂⟩ := affine_factor_local (chartC S) _ h₂
    exact compare_chart_lifts S sq l₁ l₂ (chartC S) _ _ e₁ e₂
  · obtain ⟨φ₁, e₁⟩ := affine_factor_local (chartC S) _ h₁
    obtain ⟨φ₂, e₂⟩ := affine_factor_local (chartI S) _ h₂
    exact compare_cross_lifts S sq l₁ l₂ φ₁ φ₂ e₁ e₂
  · obtain ⟨φ₁, e₁⟩ := affine_factor_local (chartI S) _ h₁
    obtain ⟨φ₂, e₂⟩ := affine_factor_local (chartC S) _ h₂
    exact (compare_cross_lifts S sq l₂ l₁ φ₂ φ₁ e₂ e₁).symm
  · obtain ⟨φ₁, e₁⟩ := affine_factor_local (chartI S) _ h₁
    obtain ⟨φ₂, e₂⟩ := affine_factor_local (chartI S) _ h₂
    exact compare_chart_lifts S sq l₁ l₂ (chartI S) _ _ e₁ e₂

instance [IsNoetherianRing S] : IsProper (structureMap S) :=
  IsProper.of_valuativeCriterion (structureMap S) (ValuativeCriterion.iff.mpr ⟨criterion_exists S, criterion_unique S⟩)

end Uniqueness


section Line

open MvPolynomial

abbrev OneVar := ULift.{v} (Fin 1)

instance : Unique (OneVar.{v}) where
  default := ⟨0⟩
  uniq x := ULift.ext _ _ (Subsingleton.elim _ _)

abbrev line (Y : Scheme.{v}) := AffineSpace OneVar.{v} Y

def lineSpecIso (D : Type v) [CommRing D] :
    line (Spec (CommRingCat.of D)) ≅ Spec (CommRingCat.of (Polynomial D)) :=
  AffineSpace.SpecIso OneVar.{v} (CommRingCat.of D) ≪≫
    Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv D OneVar.{v}).symm.toRingEquiv.toCommRingCatIso.op

instance line_base_change_open {X Y : Scheme.{v}} (g : X ⟶ Y) [IsOpenImmersion g] :
    IsOpenImmersion (AffineSpace.map OneVar.{v} g) :=
  MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := OneVar.{v}) g).flip inferInstance

lemma uniqueEquiv_comp_map {D E : Type v} [CommRing D] [CommRing E] (g : D →+* E) :
    ((MvPolynomial.uniqueAlgEquiv E OneVar.{v}).toRingHom).comp (MvPolynomial.map g) =
      (Polynomial.mapRingHom g).comp (MvPolynomial.uniqueAlgEquiv D OneVar.{v}).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C]
    change MvPolynomial.eval₂ Polynomial.C (fun (_ : OneVar.{v}) => Polynomial.X)
      (MvPolynomial.C (g a)) = Polynomial.map g
        (MvPolynomial.eval₂ Polynomial.C (fun (_ : OneVar.{v}) => Polynomial.X) (MvPolynomial.C a))
    simp
  · intro i
    simp only [RingHom.comp_apply, MvPolynomial.map_X]
    change MvPolynomial.eval₂ Polynomial.C (fun (_ : OneVar.{v}) => Polynomial.X)
      (MvPolynomial.X i) = Polynomial.map g
        (MvPolynomial.eval₂ Polynomial.C (fun (_ : OneVar.{v}) => Polynomial.X) (MvPolynomial.X i))
    simp

lemma lineSpecIso_natural {D E : Type v} [CommRing D] [CommRing E] (g : D →+* E) :
    (lineSpecIso E).inv ≫ AffineSpace.map OneVar.{v} (Spec.map (CommRingCat.ofHom g)) =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom g)) ≫ (lineSpecIso D).inv := by
  simp only [lineSpecIso, Iso.trans_inv, Category.assoc, AffineSpace.map_SpecMap,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Category.assoc, cancel_mono]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv E OneVar.{v}).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map g)) =
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom g)) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv D OneVar.{v}).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact uniqueEquiv_comp_map g

abbrev lineC : Spec (CommRingCat.of (Polynomial (cusp S))) ⟶ line (curve S) :=
  (lineSpecIso (cusp S)).inv ≫ AffineSpace.map OneVar.{v} (chartC S)

abbrev lineI : Spec (CommRingCat.of (Polynomial (Polynomial S))) ⟶ line (curve S) :=
  (lineSpecIso (Polynomial S)).inv ≫ AffineSpace.map OneVar.{v} (chartI S)

instance : IsOpenImmersion (lineC S) := by
  haveI := line_base_change_open (chartC S)
  dsimp [lineC]
  infer_instance

instance : IsOpenImmersion (lineI S) := by
  haveI := line_base_change_open (chartI S)
  dsimp [lineI]
  infer_instance

abbrev lineToC :
    Spec (CommRingCat.of (Polynomial (LaurentPolynomial S))) ⟶
      Spec (CommRingCat.of (Polynomial (cusp S))) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (cuspToLaurent S)))

abbrev lineToI :
    Spec (CommRingCat.of (Polynomial (LaurentPolynomial S))) ⟶
      Spec (CommRingCat.of (Polynomial (Polynomial S))) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (invertToLaurent S)))

lemma line_compat : lineToC S ≫ lineC S = lineToI S ≫ lineI S := by
  rw [← Category.assoc, ← Category.assoc]
  simp only [lineToC, lineToI, ← lineSpecIso_natural, Category.assoc]
  change (lineSpecIso _).inv ≫ AffineSpace.map OneVar.{v} (toCusp S) ≫
    AffineSpace.map OneVar.{v} (chartC S) =
    (lineSpecIso _).inv ≫ AffineSpace.map OneVar.{v} (toInfinity S) ≫
      AffineSpace.map OneVar.{v} (chartI S)
  rw [← AffineSpace.map_comp, ← AffineSpace.map_comp, chart_compat S]

lemma line_map_range {D E : Scheme.{v}} (g : D ⟶ E) [IsOpenImmersion g] :
    (AffineSpace.map OneVar.{v} g).opensRange = (line E ↘ E) ⁻¹ᵁ g.opensRange := by
  let h := AffineSpace.isPullback_map (n := OneVar.{v}) g
  have he : (h.isoPullback.hom ≫ Limits.pullback.fst (line E ↘ E) g).opensRange =
      (line E ↘ E) ⁻¹ᵁ g.opensRange := by
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst]
  apply TopologicalSpace.Opens.ext
  simpa only [Scheme.Hom.coe_opensRange, h.isoPullback_hom_fst] using
    congrArg (fun U : (line E).Opens => (U : Set (line E))) he

lemma line_covered (x : line (curve S)) :
    x ∈ (lineC S).opensRange ∨ x ∈ (lineI S).opensRange := by
  haveI := line_base_change_open (chartC S)
  haveI := line_base_change_open (chartI S)
  dsimp only [lineC, lineI]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso,
    line_map_range, line_map_range]
  exact covered S ((line (curve S) ↘ curve S) x)

lemma line_map_overlap :
    IsPullback (AffineSpace.map OneVar.{v} (toCusp S))
      (AffineSpace.map OneVar.{v} (toInfinity S))
      (AffineSpace.map OneVar.{v} (chartC S))
      (AffineSpace.map OneVar.{v} (chartI S)) := by
  have h := (AffineSpace.isPullback_map (n := OneVar.{v}) (toInfinity S)).flip.paste_horiz
    (overlap_pullback S)
  rw [← AffineSpace.map_over (n := OneVar.{v}) (toCusp S),
    ← AffineSpace.map_over (n := OneVar.{v}) (chartI S)] at h
  apply h.of_right _ (AffineSpace.isPullback_map (n := OneVar.{v}) (chartC S)).flip
  rw [← AffineSpace.map_comp, ← AffineSpace.map_comp, chart_compat S]

lemma line_overlap : IsPullback (lineToC S) (lineToI S) (lineC S) (lineI S) := by
  refine (line_map_overlap S).of_iso'
    (lineSpecIso (LaurentPolynomial S)).symm
    (lineSpecIso (cusp S)).symm (lineSpecIso (Polynomial S)).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · exact lineSpecIso_natural (cuspToLaurent S)
  · exact lineSpecIso_natural (invertToLaurent S)
  · simp [lineC]
  · simp [lineI]

instance : IsOpenImmersion (lineToC S) :=
  MorphismProperty.of_isPullback (line_overlap S).flip inferInstance

instance : IsOpenImmersion (lineToI S) :=
  MorphismProperty.of_isPullback (line_overlap S) inferInstance

end Line


section Plane

def planeChartMap {D : Type v} [CommRing D] (a : D →+* Polynomial S) :
    Polynomial D →+* Polynomial (Polynomial S) :=
  Polynomial.eval₂RingHom ((Polynomial.mapRingHom Polynomial.C).comp a) (C X)

def cuspPlane : Polynomial (cusp S) →+* Polynomial (Polynomial S) :=
  planeChartMap S (cusp S).val.toRingHom

def infinityPlane : Polynomial (Polynomial S) →+* Polynomial (Polynomial S) :=
  planeChartMap S (RingHom.id _)

lemma cuspPlane_coeff (p : Polynomial (cusp S)) (d : ℕ) (hd : d = 1 ∨ d = 2) :
    (cuspPlane S p).coeff d = 0 := by
  change (p.eval₂ ((Polynomial.mapRingHom Polynomial.C).comp (cusp S).val.toRingHom)
    (C X)).coeff d = 0
  rw [Polynomial.eval₂_eq_sum, Polynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro n hn
  dsimp only
  rw [← map_pow, Polynomial.coeff_mul_C, RingHom.comp_apply]
  change (((p.coeff n).val).map (C : S →+* Polynomial S)).coeff d * _ = _
  rw [Polynomial.coeff_map]
  have h := cusp_le_gaps S (p.coeff n).property
  rcases hd with rfl | rfl
  · rw [h.1, map_zero, zero_mul]
  · rw [h.2, map_zero, zero_mul]

def laurentCoeffMap : LaurentPolynomial S →+* LaurentPolynomial (Polynomial S) :=
  AddMonoidAlgebra.mapRingHom ℤ (Polynomial.C : S →+* Polynomial S)

lemma laurentCoeffMap_C (x : S) :
    laurentCoeffMap S (LaurentPolynomial.C x) = LaurentPolynomial.C (C x) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

lemma laurentCoeffMap_T (n : ℤ) :
    laurentCoeffMap S (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapRingHom ℤ (Polynomial.C : S →+* Polynomial S)
    (AddMonoidAlgebra.single n 1) = AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

def overlapPlane : Polynomial (LaurentPolynomial S) →+* LaurentPolynomial (Polynomial S) :=
  Polynomial.eval₂RingHom (laurentCoeffMap S) (LaurentPolynomial.C X)

def planeTransitionMap : Polynomial (Polynomial S) →+* Polynomial (LaurentPolynomial S) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom LaurentPolynomial.C)
    (C (LaurentPolynomial.T 1))

lemma planeTransitionMap_compat :
    (overlapPlane S).comp (planeTransitionMap S) = Polynomial.toLaurent := by
  apply Polynomial.ringHom_ext
  · have h : (overlapPlane S).comp
        (Polynomial.mapRingHom (LaurentPolynomial.C : S →+* LaurentPolynomial S)) =
        (LaurentPolynomial.C : Polynomial S →+* LaurentPolynomial (Polynomial S)) := by
      apply Polynomial.ringHom_ext
      · intro x
        simp [overlapPlane, laurentCoeffMap_C]
      · simp [overlapPlane]
    intro p
    simpa [planeTransitionMap] using RingHom.congr_fun h p
  · simp [planeTransitionMap, overlapPlane, laurentCoeffMap_T]

lemma cuspPlane_compat :
    (overlapPlane S).comp (Polynomial.mapRingHom (cuspToLaurent S)) =
      Polynomial.toLaurent.comp (cuspPlane S) := by
  apply Polynomial.ringHom_ext
  · have h : (laurentCoeffMap S).comp Polynomial.toLaurent =
        Polynomial.toLaurent.comp (Polynomial.mapRingHom (Polynomial.C : S →+* Polynomial S)) := by
      apply Polynomial.ringHom_ext
      · intro x
        simp [laurentCoeffMap_C]
      · simp [laurentCoeffMap_T]
    intro p
    simpa [overlapPlane, cuspPlane, planeChartMap, cuspToLaurent] using RingHom.congr_fun h p.val
  · simp [overlapPlane, cuspPlane, planeChartMap]

lemma infinityPlane_compat :
    (overlapPlane S).comp (Polynomial.mapRingHom (invertToLaurent S)) =
      (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent).comp (infinityPlane S) := by
  apply Polynomial.ringHom_ext
  · have h : (laurentCoeffMap S).comp (invertToLaurent S) =
        (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent).comp
        (Polynomial.mapRingHom (Polynomial.C : S →+* Polynomial S)) := by
      apply Polynomial.ringHom_ext
      · intro x
        simp [invertToLaurent, laurentCoeffMap_C]
      · simp [invertToLaurent, laurentCoeffMap_T]
    intro p
    simpa [overlapPlane, infinityPlane, planeChartMap] using RingHom.congr_fun h p
  · simp [overlapPlane, infinityPlane, planeChartMap]

end Plane

end Cuspidal

open Scheme.Modules TrivWork TwoOpenPatch

section AffineMatrices

variable {D E : Type w} [CommRing D] [CommRing E] {m n l : Type}

abbrev specScheme (D : Type w) [CommRing D] := Spec (CommRingCat.of D)

def specCoeff (D : Type w) [CommRing D] : D →+* Γ(specScheme D, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom

def specMat [Fintype n] (D₀ : Matrix m n D) :
    triv (specScheme D) n ⟶ triv (specScheme D) m :=
  matHom _ (D₀.map (specCoeff D))

lemma specMat_injective [Fintype n] :
    Function.Injective (specMat : Matrix m n D → _) := by
  intro H K h
  have hh := matHom_injective _ h
  ext i j
  have hi := congrArg (fun P : Matrix m n Γ(specScheme D, ⊤) ↦ P i j) hh
  exact (Scheme.ΓSpecIso (CommRingCat.of D)).symm.commRingCatIsoToRingEquiv.injective hi

lemma specMat_surjective [Fintype n] :
    Function.Surjective (specMat : Matrix m n D → _) := by
  intro p
  obtain ⟨D₀, rfl⟩ := matHom_surjective _ p
  refine ⟨D₀.map (Scheme.ΓSpecIso (CommRingCat.of D)).hom, ?_⟩
  apply congrArg (matHom _)
  ext i j
  exact (Scheme.ΓSpecIso (CommRingCat.of D)).commRingCatIsoToRingEquiv.symm_apply_apply _

@[simp] lemma specMat_id [Fintype n] [DecidableEq n] :
    specMat (1 : Matrix n n D) = 𝟙 _ := by
  simp [specMat, Matrix.map_one]

@[simp] lemma specMat_comp [Fintype n] [Fintype m] (H : Matrix m n D) (K : Matrix l m D) :
    specMat H ≫ specMat K = specMat (K * H) := by
  change matHom _ (H.map (specCoeff D)) ≫ matHom _ (K.map (specCoeff D)) =
    matHom _ ((K * H).map (specCoeff D))
  rw [matHom_comp, Matrix.map_mul]

@[simp] lemma specMat_add [Fintype n] (H K : Matrix m n D) :
    specMat (H + K) = specMat H + specMat K := by
  simp [specMat, Matrix.map_add]

@[simp] lemma specMat_zero [Fintype n] :
    specMat (0 : Matrix m n D) = 0 := by
  simp [specMat, Matrix.map_zero]

def specMatIso [Fintype n] [DecidableEq n] (H : (Matrix n n D)ˣ) :
    triv (specScheme D) n ≅ triv (specScheme D) n :=
  matIso _ (Units.map (matrixMap (specCoeff D)).toMonoidHom H)

lemma specMatIso_hom [Fintype n] [DecidableEq n] (H : (Matrix n n D)ˣ) :
    (specMatIso H).hom = specMat H.val := rfl

lemma specMat_unit [Fintype n] [DecidableEq n] (e : triv (specScheme D) n ≅ triv (specScheme D) n) :
    ∃ H : Matrix n n D, IsUnit H ∧ specMat H = e.hom := by
  obtain ⟨H, hH⟩ := specMat_surjective e.hom
  obtain ⟨K, hK⟩ := specMat_surjective e.inv
  have h₁ : H * K = 1 := specMat_injective (by
    rw [← specMat_comp, hH, hK, Iso.inv_hom_id, specMat_id])
  have h₂ : K * H = 1 := specMat_injective (by
    rw [← specMat_comp, hH, hK, Iso.hom_inv_id, specMat_id])
  exact ⟨H, ⟨⟨H, K, h₁, h₂⟩, rfl⟩, hH⟩

lemma specCoeff_natural (g : D →+* E) :
    (appRing _ (Spec.map (CommRingCat.ofHom g))).comp (specCoeff D) =
      (specCoeff E).comp g := by
  exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g)).symm

lemma restrictTriv_specMat (g : D →+* E) [IsOpenImmersion (Spec.map (CommRingCat.ofHom g))]
    [Fintype n] (H : Matrix m n D) :
    (restrictFunctor (Spec.map (CommRingCat.ofHom g))).map (specMat H) ≫
        (restrictTriv _ (Spec.map (CommRingCat.ofHom g)) m).hom =
      (restrictTriv _ (Spec.map (CommRingCat.ofHom g)) n).hom ≫ specMat (H.map g) := by
  rw [specMat, restrictTriv_matHom]
  simp only [specMat, Matrix.map_map, ← RingHom.coe_comp, specCoeff_natural]

end AffineMatrices

lemma conjugate_condition {C : Type*} [Category C] {A A' B B' P P' : C}
    (a : A ≅ P) (b : B ≅ P) (a' : A' ≅ P') (b' : B' ≅ P')
    (t : P ≅ P) (t' : P' ≅ P')
    (f : A ⟶ A') (g : B ⟶ B') (F G : P ⟶ P')
    (hf : f ≫ a'.hom = a.hom ≫ F) (hg : g ≫ b'.hom = b.hom ≫ G) :
    (b ≪≫ t ≪≫ a.symm).hom ≫ f = g ≫ (b' ≪≫ t' ≪≫ a'.symm).hom ↔
      t.hom ≫ F = G ≫ t'.hom := by
  rw [← cancel_mono a'.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hf, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc g, hg]
  simp only [Category.assoc, cancel_epi]

section AffineTransition

variable {C I W : Type w} [CommRing C] [CommRing I] [CommRing W]
variable (c : C →+* W) (i : I →+* W)
variable [hc : IsOpenImmersion (Spec.map (CommRingCat.ofHom c))]
  [hi : IsOpenImmersion (Spec.map (CommRingCat.ofHom i))]
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def affineTransitionIso (D : (Matrix n n W)ˣ) :
    (triv (specScheme I) n).restrict (Spec.map (CommRingCat.ofHom i)) ≅
      (triv (specScheme C) n).restrict (Spec.map (CommRingCat.ofHom c)) :=
  restrictTriv _ _ _ ≪≫ specMatIso D ≪≫ (restrictTriv _ _ _).symm

lemma affineTransitionCompat (D : (Matrix n n W)ˣ) (E : (Matrix m m W)ˣ)
    (H : Matrix m n C) (K : Matrix m n I) :
    (affineTransitionIso c i D).hom ≫
        (restrictFunctor (Spec.map (CommRingCat.ofHom c))).map (specMat H) =
      (restrictFunctor (Spec.map (CommRingCat.ofHom i))).map (specMat K) ≫
        (affineTransitionIso c i E).hom ↔
      H.map c * D.val = E.val * K.map i := by
  unfold affineTransitionIso
  rw [conjugate_condition _ _ _ _ _ _ _ _ _ _
    (restrictTriv_specMat c H) (restrictTriv_specMat i K)]
  simp only [specMatIso_hom, specMat_comp, specMat_injective.eq_iff]

end AffineTransition

section Counterexample

open Cuspidal

abbrev YC := line (curve Base.{w})
abbrev ChartCRing := Polynomial (cusp Base.{w})
abbrev ChartIRing := Polynomial (Polynomial Base.{w})
abbrev OverlapRing := Polynomial (LaurentPolynomial Base.{w})

abbrev cOverlap : ChartCRing.{w} →+* OverlapRing.{w} := Polynomial.mapRingHom (cuspToLaurent Base.{w})
abbrev iOverlap : ChartIRing.{w} →+* OverlapRing.{w} := Polynomial.mapRingHom (invertToLaurent Base.{w})
abbrev trMap := planeTransitionMap Base.{w}

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

abbrev TW (D : Matrix n n R.{w}) : (Matrix (n ⊕ n) (n ⊕ n) OverlapRing.{w})ˣ :=
  Units.map (matrixMap trMap.{w}).toMonoidHom (transition D)

private abbrev cRing : CommRing ChartCRing.{w} := inferInstance
private abbrev iRing : CommRing ChartIRing.{w} := inferInstance
private abbrev wRing : CommRing OverlapRing.{w} := inferInstance

private lemma cOpen : IsOpenImmersion (lineToC Base.{w}) := inferInstance

private lemma iOpen : IsOpenImmersion (lineToI Base.{w}) := inferInstance

def transitionIso (D : Matrix n n R.{w}) :=
  @affineTransitionIso.{w} ChartCRing.{w} ChartIRing.{w} OverlapRing.{w}
    cRing.{w} iRing.{w} wRing.{w} cOverlap.{w} iOverlap.{w}
    cOpen.{w} iOpen.{w} (n ⊕ n) _ _ (TW D)

abbrev bundle (D : Matrix n n R.{w}) : YC.{w}.Modules :=
  patch (lineToC Base.{w}) (lineToI Base.{w}) (lineC Base.{w}) (lineI Base.{w}) (line_overlap Base.{w}).w (transitionIso D)

lemma isBundle (D : Matrix n n R.{w}) : OMA.S_mo_378769.IsVectorBundle (bundle D) :=
  bundleOfCharts (lineC Base.{w}) (lineI Base.{w}) (line_covered Base.{w}) (bundle D) _
    (patchLocalC _ _ _ _ (line_overlap Base.{w}) (transitionIso D))
    (patchLocalI _ _ _ _ (line_overlap Base.{w}) (transitionIso D))

lemma transitionCompat (D : Matrix n n R.{w}) (E : Matrix m m R.{w})
    (H : Matrix (m ⊕ m) (n ⊕ n) ChartCRing.{w})
    (K : Matrix (m ⊕ m) (n ⊕ n) ChartIRing.{w}) :
    (transitionIso D).hom ≫ (restrictFunctor (lineToC Base.{w})).map (specMat H) =
        (restrictFunctor (lineToI Base.{w})).map (specMat K) ≫ (transitionIso E).hom ↔
      H.map cOverlap.{w} * (TW D).val = (TW E).val * K.map iOverlap.{w} :=
  @affineTransitionCompat.{w} ChartCRing.{w} ChartIRing.{w} OverlapRing.{w}
    cRing.{w} iRing.{w} wRing.{w} cOverlap.{w} iOverlap.{w}
    cOpen.{w} iOpen.{w} (m ⊕ m) (n ⊕ n) _ _ _ _ (TW D) (TW E) H K

lemma bundle_not_iso : ¬ Nonempty (bundle A.{w} ≅ bundle B) := by
  rintro ⟨e⟩
  obtain ⟨ec, ei, h⟩ := patchIso_necessary (line_overlap Base.{w}) (transitionIso A) (transitionIso B) e
  obtain ⟨H, _, hH⟩ := specMat_unit ec
  obtain ⟨K, hK, hKI⟩ := specMat_unit ei
  have hM := (transitionCompat A B H K).mp (by rw [hH, hKI]; exact h)
  have hLaurent := congrArg (matrixMap (overlapPlane Base.{w})) hM
  rw [map_mul, map_mul] at hLaurent
  change ((H.map cOverlap.{w}).map (overlapPlane Base.{w})) *
      (((transition A).val.map trMap.{w}).map (overlapPlane Base.{w})) =
    (((transition B).val.map trMap.{w}).map (overlapPlane Base.{w})) *
      ((K.map iOverlap.{w}).map (overlapPlane Base.{w})) at hLaurent
  simp only [Matrix.map_map, ← RingHom.coe_comp, planeTransitionMap_compat,
    cuspPlane_compat, infinityPlane_compat] at hLaurent
  refine not_transition_intertwines (matrixMap (cuspPlane Base.{w}) H)
    (matrixMap (infinityPlane Base.{w}) K) ?_ ?_ (hK.map (matrixMap (infinityPlane Base.{w}))) hLaurent
  · apply Matrix.ext
    intro i j
    exact cuspPlane_coeff Base.{w} (H i j) 1 (Or.inl rfl)
  · apply Matrix.ext
    intro i j
    exact cuspPlane_coeff Base.{w} (H i j) 2 (Or.inr rfl)

end Counterexample

section StabilizeBundles

open Cuspidal

variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
  [DecidableEq l] [DecidableEq m] [DecidableEq n]

def twice (H : Matrix m n R.{w}) : Matrix (m ⊕ m) (n ⊕ n) R.{w} := fromBlocks H 0 0 H

lemma twice_mul (H : Matrix m n R.{w}) (K : Matrix l m R.{w}) :
    twice (K * H) = twice K * twice H := by
  simp [twice, Matrix.fromBlocks_multiply]

lemma twice_add (H K : Matrix m n R.{w}) : twice (H + K) = twice H + twice K := by
  simp [twice, Matrix.fromBlocks_add]

lemma twice_zero : twice (0 : Matrix m n R.{w}) = 0 := by simp [twice]

lemma twice_one : twice (1 : Matrix n n R.{w}) = 1 := by simp [twice, Matrix.fromBlocks_one]

lemma twice_transition (D : Matrix n n R.{w}) (E : Matrix m m R.{w}) (H : Matrix m n R.{w})
    (h : H * D = E * H) :
    (twice H).map Polynomial.C * (transition D).val =
      (transition E).val * (twice H).map Polynomial.C := by
  let Uₙ : Matrix (n ⊕ n) (n ⊕ n) R.{w} := upper
  let Uₘ : Matrix (m ⊕ m) (m ⊕ m) R.{w} := upper
  have hu : twice H * Uₙ = Uₘ * twice H := by
    simp [twice, Uₙ, Uₘ, upper, Matrix.fromBlocks_multiply]
  have hl : twice H * lower D = lower E * twice H := by
    simp [twice, lower, Matrix.fromBlocks_multiply, h]
  have hul : twice H * (Uₙ * lower D) = (Uₘ * lower E) * twice H := by
    rw [← Matrix.mul_assoc, hu, Matrix.mul_assoc, hl, ← Matrix.mul_assoc]
  have hm (J : Matrix (n ⊕ n) (n ⊕ n) R.{w}) :
      matrixMap Polynomial.C J = J.map Polynomial.C := rfl
  have hm' (J : Matrix (m ⊕ m) (m ⊕ m) R.{w}) :
      matrixMap Polynomial.C J = J.map Polynomial.C := rfl
  dsimp only [Uₙ, Uₘ] at hu hul
  simp only [transition_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, hm, hm', ← Matrix.map_mul, hu, hl, hul]

abbrev cConst : R.{w} →+* ChartCRing.{w} := Polynomial.mapRingHom (algebraMap Base.{w} (cusp Base.{w}))
abbrev iConst : R.{w} →+* ChartIRing.{w} := Polynomial.mapRingHom Polynomial.C
abbrev wConst : R.{w} →+* OverlapRing.{w} := Polynomial.mapRingHom LaurentPolynomial.C

lemma cConst_overlap : cOverlap.{w}.comp cConst.{w} = wConst.{w} := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [cuspToLaurent_C]
  · simp

lemma iConst_overlap : iOverlap.{w}.comp iConst.{w} = wConst.{w} := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [invertToLaurent_C]
  · simp

lemma trMap_const : trMap.{w}.comp Polynomial.C = wConst.{w} := by
  apply RingHom.ext
  intro p
  change planeTransitionMap _ (Polynomial.C p) = _
  simp [planeTransitionMap]

lemma liftIntertwiner (D : Matrix n n R.{w}) (E : Matrix m m R.{w})
    (Q : Matrix (m ⊕ m) (n ⊕ n) R.{w})
    (h : Q.map Polynomial.C * (transition D).val = (transition E).val * Q.map Polynomial.C) :
    (Q.map cConst.{w}).map cOverlap.{w} * (TW D).val = (TW E).val * (Q.map iConst.{w}).map iOverlap.{w} := by
  rw [Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, ← RingHom.coe_comp,
    cConst_overlap, iConst_overlap]
  have hh := congrArg (fun M : Matrix (m ⊕ m) (n ⊕ n) (Polynomial R.{w}) ↦ M.map trMap.{w}) h
  change _ * (transition D).val.map trMap.{w} = (transition E).val.map trMap.{w} * _
  simpa only [Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, trMap_const] using hh

def bundleMap (D : Matrix n n R.{w}) (E : Matrix m m R.{w}) (H : Matrix m n R.{w})
    (h : H * D = E * H) : bundle D ⟶ bundle E :=
  patchMap (line_overlap Base.{w}).w (transitionIso D) (transitionIso E)
    (specMat ((twice H).map cConst.{w})) (specMat ((twice H).map iConst.{w}))
    ((transitionCompat D E _ _).mpr (liftIntertwiner D E (twice H) (twice_transition D E H h)))

lemma bundleMap_comp (D : Matrix n n R.{w}) (E : Matrix m m R.{w}) (F : Matrix l l R.{w})
    (H : Matrix m n R.{w}) (K : Matrix l m R.{w}) (h : H * D = E * H) (k : K * E = F * K)
    (w : (K * H) * D = F * (K * H)) :
    bundleMap D E H h ≫ bundleMap E F K k = bundleMap D F (K * H) w := by
  apply patch_hom_ext _ _ _ _ (line_overlap Base.{w}).w (transitionIso F) <;>
    simp only [bundleMap, Category.assoc, patchMap_fst_assoc, patchMap_snd_assoc,
      patchMap_fst, patchMap_snd, ← Functor.map_comp, specMat_comp, twice_mul, Matrix.map_mul]

lemma bundleMap_id (D : Matrix n n R.{w}) (w : 1 * D = D * 1) :
    bundleMap D D 1 w = 𝟙 _ := by
  apply patch_hom_ext _ _ _ _ (line_overlap Base.{w}).w (transitionIso D) <;>
    simp only [bundleMap, patchMap_fst, patchMap_snd, twice_one,
      Matrix.map_one cConst.{w} (map_zero cConst.{w}) (map_one cConst.{w}),
      Matrix.map_one iConst.{w} (map_zero iConst.{w}) (map_one iConst.{w}),
      specMat_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

lemma bundleMap_zero (D : Matrix n n R.{w}) (E : Matrix m m R.{w}) (w : 0 * D = E * 0) :
    bundleMap D E 0 w = 0 := by
  apply patch_hom_ext _ _ _ _ (line_overlap Base.{w}).w (transitionIso E) <;>
    simp only [bundleMap, patchMap_fst, patchMap_snd, twice_zero,
      Matrix.map_zero cConst.{w} (map_zero cConst.{w}), Matrix.map_zero iConst.{w} (map_zero iConst.{w}),
      specMat_zero, Functor.map_zero, Limits.comp_zero, Limits.zero_comp]

lemma bundleMap_add (D : Matrix n n R.{w}) (E : Matrix m m R.{w}) (H K : Matrix m n R.{w})
    (h : H * D = E * H) (k : K * D = E * K) (w : (H + K) * D = E * (H + K)) :
    bundleMap D E (H + K) w = bundleMap D E H h + bundleMap D E K k := by
  apply patch_hom_ext _ _ _ _ (line_overlap Base.{w}).w (transitionIso E) <;>
    simp only [bundleMap, Preadditive.add_comp, patchMap_fst, patchMap_snd,
      twice_add, Matrix.map_add _ (map_add _), specMat_add, Functor.map_add, Preadditive.comp_add]

def edgeA : Matrix (Fin 1) (Fin 1) R.{w} := fun _ _ ↦ f

def include₂ : Matrix (Fin 3) (Fin 2) R.{w} := fun i j ↦ if i.val = j.val then 1 else 0
def include₁ : Matrix (Fin 3) (Fin 1) R.{w} := fun i j ↦ if i.val = j.val + 2 then 1 else 0

lemma include₂_left : include₂ᵀ * include₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [include₂, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

lemma include₁_left : include₁ᵀ * include₁ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [include₁, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

lemma include_cross : include₁ᵀ * include₂ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [include₁, include₂, Matrix.mul_apply, Fin.sum_univ_three]

lemma include_cross' : include₂ᵀ * include₁ = 0 := by
  have h := congrArg Matrix.transpose include_cross
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h

lemma include_total : include₂ * include₂ᵀ + include₁ * include₁ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [include₁, include₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

def three (D : Matrix (Fin 2) (Fin 2) R.{w}) : Matrix (Fin 3) (Fin 3) R.{w} :=
  include₂ * D * include₂ᵀ + include₁ * edgeA * include₁ᵀ

lemma three_A : three A = stableA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [three, include₁, include₂, edgeA, A, stableA, Matrix.mul_apply, Fin.sum_univ_two]

lemma three_B : three B = stableB := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [three, include₁, include₂, edgeA, B, stableB, Matrix.mul_apply, Fin.sum_univ_two]

lemma incl₂_compatible (D : Matrix (Fin 2) (Fin 2) R.{w}) : include₂ * D = three D * include₂ := by
  simp [three, Matrix.add_mul, Matrix.mul_assoc, include₂_left, include_cross]

lemma incl₁_compatible (D : Matrix (Fin 2) (Fin 2) R.{w}) : include₁ * edgeA = three D * include₁ := by
  simp [three, Matrix.add_mul, Matrix.mul_assoc, include₁_left, include_cross']

lemma proj₂_compatible (D : Matrix (Fin 2) (Fin 2) R.{w}) : include₂ᵀ * three D = D * include₂ᵀ := by
  simp [three, Matrix.mul_add, ← Matrix.mul_assoc, include₂_left, include_cross']

lemma proj₁_compatible (D : Matrix (Fin 2) (Fin 2) R.{w}) : include₁ᵀ * three D = edgeA * include₁ᵀ := by
  simp [three, Matrix.mul_add, ← Matrix.mul_assoc, include₁_left, include_cross]

lemma comp_intertwines (D : Matrix n n R.{w}) (E : Matrix m m R.{w}) (F : Matrix l l R.{w})
    (H : Matrix m n R.{w}) (K : Matrix l m R.{w}) (h : H * D = E * H) (k : K * E = F * K) :
    (K * H) * D = F * (K * H) := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, k, Matrix.mul_assoc]

lemma bundleMap_congr (D : Matrix n n R.{w}) (E : Matrix m m R.{w})
    {H K : Matrix m n R.{w}} (q : H = K) (h : H * D = E * H)
    (k : K * D = E * K) : bundleMap D E H h = bundleMap D E K k := by
  subst K
  rfl

def stableBicone (D : Matrix (Fin 2) (Fin 2) R.{w}) : BinaryBicone (bundle D) (bundle edgeA) where
  pt := bundle (three D)
  fst := bundleMap _ _ _ (proj₂_compatible D)
  snd := bundleMap _ _ _ (proj₁_compatible D)
  inl := bundleMap _ _ _ (incl₂_compatible D)
  inr := bundleMap _ _ _ (incl₁_compatible D)
  inl_fst := by
    rw [bundleMap_comp _ _ _ _ _ _ _ (comp_intertwines _ _ _ _ _ (incl₂_compatible D) (proj₂_compatible D)),
      bundleMap_congr _ _ include₂_left _ (by simp), bundleMap_id]
  inl_snd := by
    rw [bundleMap_comp _ _ _ _ _ _ _ (comp_intertwines _ _ _ _ _ (incl₂_compatible D) (proj₁_compatible D)),
      bundleMap_congr _ _ include_cross _ (by simp), bundleMap_zero]
  inr_fst := by
    rw [bundleMap_comp _ _ _ _ _ _ _ (comp_intertwines _ _ _ _ _ (incl₁_compatible D) (proj₂_compatible D)),
      bundleMap_congr _ _ include_cross' _ (by simp), bundleMap_zero]
  inr_snd := by
    rw [bundleMap_comp _ _ _ _ _ _ _ (comp_intertwines _ _ _ _ _ (incl₁_compatible D) (proj₁_compatible D)),
      bundleMap_congr _ _ include₁_left _ (by simp), bundleMap_id]

def bundleSum (D : Matrix (Fin 2) (Fin 2) R.{w}) :
    bundle (three D) ≅ bundle D ⊞ bundle edgeA := by
  have ht : (stableBicone D).fst ≫ (stableBicone D).inl +
      (stableBicone D).snd ≫ (stableBicone D).inr = 𝟙 _ := by
    change bundleMap _ _ _ (proj₂_compatible D) ≫ bundleMap _ _ _ (incl₂_compatible D) +
      bundleMap _ _ _ (proj₁_compatible D) ≫ bundleMap _ _ _ (incl₁_compatible D) =
        𝟙 (bundle (three D))
    have h₂ := comp_intertwines _ _ _ _ _ (proj₂_compatible D) (incl₂_compatible D)
    have h₁ := comp_intertwines _ _ _ _ _ (proj₁_compatible D) (incl₁_compatible D)
    rw [bundleMap_comp _ _ _ _ _ _ _ h₂, bundleMap_comp _ _ _ _ _ _ _ h₁,
      ← bundleMap_add _ _ _ _ h₂ h₁ (by rw [include_total]; simp),
      bundleMap_congr _ _ include_total _ (by simp), bundleMap_id]
  exact biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal _ ht)

def stabilized : bundle stableA.{w} ≅ bundle stableB := by
  let P : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R.{w} := Classical.choose stable_transition_intertwines
  have hP : IsUnit P := (Classical.choose_spec stable_transition_intertwines).1
  have h : P.map Polynomial.C * (transition stableA).val =
      (transition stableB).val * P.map Polynomial.C :=
    (Classical.choose_spec stable_transition_intertwines).2
  let Q : (Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R.{w})ˣ := hP.unit
  let ec := specMatIso (Units.map (matrixMap (T := ChartCRing.{w}) cConst.{w}).toMonoidHom Q)
  let ei := specMatIso (Units.map (matrixMap (T := ChartIRing.{w}) iConst.{w}).toMonoidHom Q)
  apply patchIso (line_overlap Base.{w}).w (transitionIso stableA) (transitionIso stableB) ec ei
  dsimp only [ec, ei]
  rw [specMatIso_hom, specMatIso_hom]
  apply (transitionCompat stableA stableB _ _).mpr
  change (Q.val.map cConst.{w}).map cOverlap.{w} * _ = _ * (Q.val.map iConst.{w}).map iOverlap.{w}
  have hQ : Q.val = P := hP.unit_spec
  rw [hQ]
  exact liftIntertwiner stableA stableB _ h

def stableSumIso : (bundle A ⊞ bundle edgeA) ≅ (bundle B ⊞ bundle edgeA) :=
  (bundleSum A).symm ≪≫ (eqToIso (congrArg bundle three_A)) ≪≫ stabilized ≪≫
    (eqToIso (congrArg bundle three_B)).symm ≪≫ bundleSum B

end StabilizeBundles

end OMA.Counterexample378769

open OMA.Counterexample378769 OMA.Counterexample378769.Cuspidal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378769.main) := by
  intro h
  exact bundle_not_iso (h Base (curve Base) (structureMap Base)
    (bundle A) (bundle edgeA) (bundle B) (isBundle A) (isBundle edgeA) (isBundle B)
    ⟨stableSumIso⟩)
