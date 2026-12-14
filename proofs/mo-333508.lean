import OMAStatements.S_mo_333508

/-
Crux (lifting against simplex boundaries):
For every universe u, all X Y : TopCat.{u}, every f : X ⟶ Y, every n : ℕ,
and every d : ℕ with d ≤ n + 1, assume that for every y : Y the
space HomotopyFibre f y is path connected and that for every i : ℕ
with 0 < i and i ≤ n and every z : HomotopyFibre f y the type
HomotopyGroup.Pi i (HomotopyFibre f y) z is subsingleton. Put
E = {p : X × C(I, Y) // p.2 0 = f p.1} and let p : TopCat.of E ⟶ Y
be evaluation of the path at 1. Then for every simplicial map
a : (SSet.boundary d : SSet.{u}) ⟶ TopCat.toSSet.obj (TopCat.of E)
and b : SSet.stdSimplex.obj ⦋d⦌ ⟶ TopCat.toSSet.obj Y satisfying
a ≫ TopCat.toSSet.map p = (SSet.boundary d).ι ≫ b, there exists
c : SSet.stdSimplex.obj ⦋d⦌ ⟶ TopCat.toSSet.obj (TopCat.of E) with
(SSet.boundary d).ι ≫ c = a and c ≫ TopCat.toSSet.map p = b.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open OMA.S_mo_333508
open scoped unitInterval Simplicial

universe u

private abbrev PathTotal {X Y : TopCat.{u}} (f : X ⟶ Y) :=
  {p : X × C(I, Y) // p.2 0 = f p.1}

private def pathEnd {X Y : TopCat.{u}} (f : X ⟶ Y) :
    TopCat.of (PathTotal f) ⟶ Y :=
  TopCat.ofHom ⟨fun z => z.1.2 1, (continuous_eval_const 1).comp
    (continuous_snd.comp continuous_subtype_val)⟩

private def pathStart {X Y : TopCat.{u}} (f : X ⟶ Y) : TopCat.of (PathTotal f) ⟶ X :=
  TopCat.ofHom ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

private def pathSection {X Y : TopCat.{u}} (f : X ⟶ Y) : X ⟶ TopCat.of (PathTotal f) :=
  TopCat.ofHom ⟨fun x => ⟨(x, ContinuousMap.const I (f x)), rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_of_continuous_uncurry
      (fun x : X => ContinuousMap.const I (f x)) (by
        change Continuous (fun p : X × I => f p.1)
        exact f.hom.continuous.comp continuous_fst))).subtype_mk _⟩

private theorem pathSection_end {X Y : TopCat.{u}} (f : X ⟶ Y) :
    pathSection f ≫ pathEnd f = f := by
  ext x
  rfl

private theorem pathSection_start {X Y : TopCat.{u}} (f : X ⟶ Y) :
    pathSection f ≫ pathStart f = 𝟙 X := by
  ext x
  rfl

private def pathScale (t : I) : C(I, I) :=
  ⟨(t * ·), by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val⟩

private def pathRetract {X Y : TopCat.{u}} (f : X ⟶ Y) :
    TopCat.Homotopy (pathStart f ≫ pathSection f) (𝟙 (TopCat.of (PathTotal f))) where
  toFun p := ⟨(p.2.1.1, p.2.1.2.comp (pathScale p.1)), by
    change p.2.1.2 (pathScale p.1 0) = f p.2.1.1
    rw [show pathScale p.1 0 = 0 from mul_zero p.1]
    exact p.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hs : Continuous (fun p : (I × PathTotal f) × I => p.1.1 * p.2) := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    exact continuous_eval.comp
      (((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).comp
        continuous_fst).prodMk hs)
  map_zero_left z := by
    apply Subtype.ext
    change (z.1.1, z.1.2.comp (pathScale 0)) =
      (z.1.1, ContinuousMap.const I (f z.1.1))
    refine Prod.ext (by rfl) ?_
    ext s
    change z.1.2 (pathScale 0 s) = f z.1.1
    rw [show pathScale 0 s = 0 from zero_mul s]
    exact z.2
  map_one_left z := by
    apply Subtype.ext
    change (z.1.1, z.1.2.comp (pathScale 1)) = z.1
    refine Prod.ext (by rfl) ?_
    ext s
    change z.1.2 (pathScale 1 s) = z.1.2 s
    rw [show pathScale 1 s = s from one_mul s]

private theorem pathSection_iso {X Y : TopCat.{u}} (f : X ⟶ Y) (k : ℕ) :
    IsIso ((singularCohomology k).map (pathSection f).op) := by
  let F := singularCohomology k
  refine ⟨⟨F.map (pathStart f).op, ?_, ?_⟩⟩
  · rw [← F.map_comp, ← op_comp]
    have H := (pathRetract f).singularChainComplexFunctorObjMap
      (AddCommGrpCat.of (ULift.{u} ℤ))
    have h := (((preadditiveYoneda (C := AddCommGrpCat.{u})).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))).mapHomotopy H.op).homologyMap_eq k
    exact h.trans (F.map_id _)
  · rw [← F.map_comp, ← op_comp, pathSection_start, op_id, F.map_id]

private theorem pathEnd_boundaryLift_zero {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (hf : ∀ y : Y, IsNConnected n (HomotopyFibre f y)) :
    HasLiftingProperty (SSet.boundary.{u} 0).ι (TopCat.toSSet.map (pathEnd f)) := by
  refine ⟨fun {a} {b} sq => ?_⟩
  let B := Y.toSSetObjEquiv _ (SSet.yonedaEquiv b)
  let y := B (stdSimplex.vertex 0)
  letI : PathConnectedSpace (HomotopyFibre f y) := (hf y).1
  obtain ⟨z⟩ := (inferInstance : Nonempty (HomotopyFibre f y))
  let x : PathTotal f := ⟨z.1, z.2.1⟩
  let c : SSet.stdSimplex.obj ⦋0⦌ ⟶ (TopCat.toSSet.obj (TopCat.of (PathTotal f))) :=
    SSet.yonedaEquiv.symm ((TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ x))
  refine CommSq.HasLift.mk' ⟨c, SSet.boundary.hom_ext₀, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  apply (Y.toSSetObjEquiv _).injective
  ext t
  have ht : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
  subst t
  change pathEnd f ((TopCat.of (PathTotal f)).toSSetObjEquiv _ (SSet.yonedaEquiv c)
    (stdSimplex.vertex 0)) = y
  dsimp only [c]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact z.2.2

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open AlgebraicTopology Opposite
open scoped Simplicial

namespace SSet

private def sourceToSkeleton {A B : SSet.{u}} (i : A ⟶ B) (d : ℕ) :
    A ⟶ (skeletonOfMono i d : SSet) :=
  Subcomplex.toRange i ≫ Subcomplex.homOfLE le_sup_left

private theorem sourceToSkeleton_ι {A B : SSet.{u}} (i : A ⟶ B) (d : ℕ) :
    sourceToSkeleton i d ≫ (skeletonOfMono i d).ι = i := Subcomplex.toRange_ι i

set_option maxHeartbeats 800000 in
private theorem skeletalLift {A B E Y : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ Y)
    (a : A ⟶ E) (b : B ⟶ Y) (w : a ≫ p = i ≫ b) (D : ℕ)
    (h : ∀ d < D, HasLiftingProperty (boundary d).ι p) :
    ∃ v : (skeletonOfMono i D : SSet) ⟶ E,
      v ≫ p = (skeletonOfMono i D).ι ≫ b ∧
      sourceToSkeleton i D ≫ v = a := by
  classical
  induction D with
  | zero =>
    let e : (skeletonOfMono i 0 : SSet) ≅ A :=
      Subcomplex.eqToIso (skeletonOfMono_zero i) ≪≫ (asIso (Subcomplex.toRange i)).symm
    refine ⟨e.hom ≫ a, ?_, ?_⟩
    · have he : e.hom ≫ i = (skeletonOfMono i 0).ι := by
        dsimp [e]
        rw [Category.assoc]
        calc
          _ = (Subcomplex.eqToIso (skeletonOfMono_zero i)).hom ≫
            inv (Subcomplex.toRange i) ≫ Subcomplex.toRange i ≫ (Subcomplex.range i).ι :=
            congrArg (fun g => (Subcomplex.eqToIso (skeletonOfMono_zero i)).hom ≫
              inv (Subcomplex.toRange i) ≫ g) (Subcomplex.toRange_ι i).symm
          _ = _ := by rw [IsIso.inv_hom_id_assoc]; rfl
      rw [Category.assoc, w, ← Category.assoc, he]
    · have he : sourceToSkeleton i 0 = e.inv := rfl
      rw [he, Iso.inv_hom_id_assoc]
  | succ d ih =>
    obtain ⟨v, hp, ha⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    let s := skeletonOfMono i
    open relativeCellComplexOfMono in
    let sq (c : Cell i d) :
        CommSq (c.ιSigmaBoundary ≫ t i d ≫ v) (boundary d).ι p (c.map ≫ b) :=
      ⟨by simp only [Category.assoc]; rw [hp, c.ι_t_ι_eq_ι_l_b_ι_assoc, c.ι_b_ι_assoc]⟩
    haveI := h d (Nat.lt_succ_self d)
    open relativeCellComplexOfMono in
    let g : sigmaStdSimplex i d ⟶ E := Sigma.desc fun c => (sq c).lift
    open relativeCellComplexOfMono in
    have hw : t i d ≫ v = l i d ≫ g := by
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaBoundary ≫ t i d ≫ v = c.ιSigmaBoundary ≫ l i d ≫ g
      rw [← Category.assoc, ← Category.assoc, c.ι_l, Category.assoc]
      simpa [g] using (sq c).fac_left.symm
    open relativeCellComplexOfMono in
    let v' : (s (d + 1) : SSet) ⟶ E := (isPushout i d).desc v g hw
    open relativeCellComplexOfMono in
    have hv : r i d ≫ v' = v := (isPushout i d).inl_desc _ _ _
    refine ⟨v', ?_, ?_⟩
    · open relativeCellComplexOfMono in
      apply (isPushout i d).hom_ext
      · rw [← Category.assoc, hv, hp]
        rfl
      · rw [← Category.assoc, show relativeCellComplexOfMono.b i d ≫ v' = g from
          (relativeCellComplexOfMono.isPushout i d).inr_desc _ _ _]
        apply Sigma.hom_ext
        intro c
        change c.ιSigmaStdSimplex ≫ g ≫ p =
          c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b i d ≫ (s (d + 1)).ι ≫ b
        rw [c.ι_b_ι_assoc]
        simpa [g] using (sq c).fac_right
    · have hc : sourceToSkeleton i (d + 1) =
          sourceToSkeleton i d ≫ relativeCellComplexOfMono.r i d := rfl
      rw [hc, Category.assoc, hv, ha]

private theorem finiteLift {A B E Y : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ Y)
    (D : ℕ) [B.HasDimensionLT D] (h : ∀ d < D, HasLiftingProperty (boundary d).ι p) :
    HasLiftingProperty i p := by
  refine ⟨fun {a} {b} sq => ?_⟩
  obtain ⟨v, hp, ha⟩ := skeletalLift i p a b sq.w D h
  have he : skeletonOfMono i D = ⊤ := (Subcomplex.eq_top_iff_of_hasDimensionLT _ D).2
    (fun d hd => by rw [skeletonOfMono_obj_eq_top i hd]; exact le_top)
  let e : (skeletonOfMono i D : SSet) ≅ B := Subcomplex.eqToIso he ≪≫ Subcomplex.topIso B
  have hei : e.hom = (skeletonOfMono i D).ι := rfl
  refine CommSq.HasLift.mk' ⟨e.inv ≫ v, ?_, ?_⟩
  · have heq : i ≫ e.inv = sourceToSkeleton i D := by
      rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, hei,
        sourceToSkeleton_ι]
    rw [← Category.assoc, heq, ha]
  · rw [Category.assoc, hp, ← hei, Iso.inv_hom_id_assoc]

private theorem skeleton_dim (B : SSet.{u}) (D : ℕ) :
    (B.skeleton D : SSet).HasDimensionLT D := by
  change HasDimensionLT (⨆ (i : Fin D) (x : B.nonDegenerate i), Subcomplex.ofSimplex x.1 :
    B.Subcomplex).toSSet D
  simp only [hasDimensionLT_iSup_iff]
  intro i x
  rw [← Equiv.apply_symm_apply yonedaEquiv x.1, ← Subcomplex.range_eq_ofSimplex]
  letI : HasDimensionLT (Δ[i.val] : SSet.{u}) D :=
    hasDimensionLT_of_le _ (i.val + 1) D (by omega)
  infer_instance

private abbrev ints : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

private noncomputable abbrev cochains :
    SSet.{u}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  ((chainComplexFunctor AddCommGrpCat.{u}).obj ints).op ⋙
    HomologicalComplex.opFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) ⋙
    ((preadditiveYoneda (C := AddCommGrpCat.{u})).obj ints).mapHomologicalComplex
      (ComplexShape.up ℕ)

private noncomputable abbrev coho (k : ℕ) : SSet.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  cochains ⋙ HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) k

set_option maxHeartbeats 1400000 in
private theorem coho_homotopy {A B : SSet.{u}} {f g : A ⟶ B}
    (h : SSet.Homotopy f g) (k : ℕ) : (coho k).map f.op = (coho k).map g.op :=
  (((preadditiveYoneda (C := AddCommGrpCat.{u})).obj ints).mapHomotopy
    (h.chainComplexMap ints).op).homologyMap_eq k

set_option maxHeartbeats 1400000 in
private theorem cochains_skIso (B : SSet.{u}) (D j : ℕ) (hj : j < D) :
    IsIso ((cochains.map (B.skeleton D).ι.op).f j) := by
    suffices IsIso (((chainComplexFunctor AddCommGrpCat.{u}).obj ints).map (B.skeleton D).ι |>.f j) by
      change IsIso (((preadditiveYoneda (C := AddCommGrpCat.{u})).obj ints).map
        ((((chainComplexFunctor AddCommGrpCat.{u}).obj ints).map (B.skeleton D).ι).f j).op)
      infer_instance
    haveI : IsIso ((B.skeleton D).ι.app (op ⦋j⦌)) := by
      rw [isIso_iff_bijective]
      exact ⟨Subtype.val_injective, fun x => ⟨⟨x, B.mem_skeleton x hj⟩, rfl⟩⟩
    change IsIso (((sigmaConst : AddCommGrpCat.{u} ⥤ Type u ⥤ AddCommGrpCat.{u}).obj ints).map
      ((B.skeleton D).ι.app (op ⦋j⦌)))
    infer_instance
set_option maxHeartbeats 1400000 in
private theorem coho_skIso (B : SSet.{u}) (k D : ℕ) (hD : k + 1 < D) :
    IsIso ((coho k).map (B.skeleton D).ι.op) := by
  let g := cochains.map (B.skeleton D).ι.op
  let q := (HomologicalComplex.shortComplexFunctor _ _ k).map g
  letI : IsIso q.τ₁ := cochains_skIso B D _ (by
    change (ComplexShape.up ℕ).prev k < D
    cases k <;> simp <;> omega)
  letI : IsIso q.τ₂ := cochains_skIso B D k (by omega)
  letI : IsIso q.τ₃ := cochains_skIso B D _ (by
    change (ComplexShape.up ℕ).next k < D
    simpa using hD)
  change IsIso (ShortComplex.homologyMap q)
  infer_instance

set_option maxHeartbeats 1400000 in
private theorem coho_skMono (B : SSet.{u}) (k D : ℕ) (hD : k < D) :
    Mono ((coho k).map (B.skeleton D).ι.op) := by
  let g := (cochains.map (B.skeleton D).ι.op)
  let q := (HomologicalComplex.shortComplexFunctor _ _ k).map g
  letI : IsIso q.τ₂ := cochains_skIso B D k hD
  letI : IsIso q.τ₁ := cochains_skIso B D _ (by
    change (ComplexShape.up ℕ).prev k < D
    cases k <;> simp <;> omega)
  change Mono (ShortComplex.homologyMap q)
  infer_instance

private theorem skeleton_image_le {E Y : SSet.{u}} (p : E ⟶ Y) (D D' : ℕ)
    (hD : D ≤ D') : (E.skeleton D).image p ≤ Y.skeleton D' := by
  change (⨆ (i : Fin D) (x : E.nonDegenerate i), Subcomplex.ofSimplex x.1).image p ≤ _
  simp only [Subcomplex.image_iSup, Subcomplex.image_ofSimplex, iSup_le_iff]
  intro i x
  exact Y.ofSimplex_le_skeleton _ (i.isLt.trans_le hD)

private theorem endpoint_surj (A : SSet.{u}) (m : SimplexCategoryᵒᵖ)
    (x : (A ⨿ A).obj m) :
    (∃ z : A.obj m, (coprod.inl : A ⟶ A ⨿ A).app m z = x) ∨
      (∃ z : A.obj m, (coprod.inr : A ⟶ A ⨿ A).app m z = x) := by
  have hc := mapIsColimitOfPreservesOfIsColimit ((CategoryTheory.evaluation _ _).obj m)
    _ _ (coprodIsCoprod A A)
  obtain ⟨j, z, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
  rcases j with ⟨_ | _⟩
  · exact Or.inl ⟨z, rfl⟩
  · exact Or.inr ⟨z, rfl⟩

private theorem endpoint_mono (A : SSet.{u}) :
    Mono (coprod.desc (ι₀ (X := A)) ι₁) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨m⟩
  obtain ⟨d, rfl⟩ := SimplexCategory.rec (motive := fun m => ∃ d, m = ⦋d⦌) (fun d => ⟨d, rfl⟩) m
  rw [mono_iff_injective]
  intro x y hxy
  have hl (z : A _⦋d⦌) :
      (coprod.desc (ι₀ (X := A)) ι₁).app (op ⦋d⦌) ((coprod.inl : A ⟶ A ⨿ A).app _ z) =
        ι₀.app _ z := by
    change ((coprod.inl ≫ coprod.desc (ι₀ (X := A)) ι₁).app _ : _ ⟶ _ ) z = _
    rw [coprod.inl_desc]
  have hr (z : A _⦋d⦌) :
      (coprod.desc (ι₀ (X := A)) ι₁).app (op ⦋d⦌) ((coprod.inr : A ⟶ A ⨿ A).app _ z) =
        ι₁.app _ z := by
    change ((coprod.inr ≫ coprod.desc (ι₀ (X := A)) ι₁).app _ : _ ⟶ _) z = _
    rw [coprod.inr_desc]
  rcases endpoint_surj A _ x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases endpoint_surj A _ y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [hl, hr] at hxy
  · exact congrArg (fun z => (coprod.inl : A ⟶ A ⨿ A).app _ z) (congrArg Prod.fst hxy)
  · have he := congrArg (fun z => z.2 (0 : Fin (d + 1))) hxy
    simp at he
  · have he := congrArg (fun z => z.2 (0 : Fin (d + 1))) hxy
    simp at he
  · exact congrArg (fun z => (coprod.inr : A ⟶ A ⨿ A).app _ z) (congrArg Prod.fst hxy)

set_option maxHeartbeats 1600000 in
private theorem coho_iso_of_boundaryLifts {E Y : SSet.{u}} (p : E ⟶ Y) (k : ℕ)
    (hp : ∀ d < k + 2, HasLiftingProperty (boundary d).ι p) :
    IsIso ((coho k).map p.op) := by
  let S := Y.skeleton (k + 2)
  let T := E.skeleton (k + 1)
  letI : (S : SSet).HasDimensionLT (k + 2) := skeleton_dim _ _
  letI : (T : SSet).HasDimensionLT (k + 1) := skeleton_dim _ _
  letI := finiteLift (⊥ : S.toSSet.Subcomplex).ι p (k + 2) hp
  let sq : CommSq (Subcomplex.isInitialBot.to E) (⊥ : S.toSSet.Subcomplex).ι p S.ι :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ p = S.ι := sq.fac_right
  let q : T.toSSet ⟶ S.toSSet := Subcomplex.lift (T.ι ≫ p)
    (by rw [← Subcomplex.image_eq_range]; exact skeleton_image_le p _ _ (by omega))
  have hq : q ≫ S.ι = T.ι ≫ p := Subcomplex.lift_ι _ _
  letI := endpoint_mono T.toSSet
  letI : (T.toSSet ⊗ Δ[1]).HasDimensionLT (k + 2) :=
    hasDimensionLT_prod _ _ (k + 1) 2 (k + 2)
  letI := finiteLift (coprod.desc (ι₀ (X := T.toSSet)) ι₁) p (k + 2) hp
  let sq' : CommSq (coprod.desc T.ι (q ≫ s)) (coprod.desc ι₀ ι₁) p
      (fst _ _ ≫ T.ι ≫ p) := ⟨by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, ι₀_fst_assoc]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, ι₁_fst_assoc,
        Category.assoc, hs, hq]⟩
  have H : SSet.Homotopy T.ι (q ≫ s) := by
    refine ⟨sq'.lift, ?_, ?_, ?_⟩
    · calc
        ι₀ ≫ sq'.lift = coprod.inl ≫ coprod.desc ι₀ ι₁ ≫ sq'.lift :=
          (coprod.inl_desc_assoc _ _ _).symm
        _ = T.ι := by rw [sq'.fac_left, coprod.inl_desc]
    · calc
        ι₁ ≫ sq'.lift = coprod.inr ≫ coprod.desc ι₀ ι₁ ≫ sq'.lift :=
          (coprod.inr_desc_assoc _ _ _).symm
        _ = q ≫ s := by rw [sq'.fac_left, coprod.inr_desc]
    · ext m x
      exact x.1.2.elim
  let F := coho k
  letI : IsIso (F.map S.ι.op) := coho_skIso Y k (k + 2) (by omega)
  letI : Mono (F.map T.ι.op) := coho_skMono E k (k + 1) (by omega)
  have h1 : F.map p.op ≫ F.map s.op = F.map S.ι.op := by
    rw [← F.map_comp, ← op_comp, hs]
  have h2 : F.map S.ι.op ≫ F.map q.op = F.map p.op ≫ F.map T.ι.op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, hq]
  have h3 : F.map T.ι.op = F.map s.op ≫ F.map q.op := by
    rw [← F.map_comp, ← op_comp]
    exact coho_homotopy H k
  refine ⟨⟨F.map s.op ≫ inv (F.map S.ι.op), ?_, ?_⟩⟩
  · rw [← Category.assoc, h1, IsIso.hom_inv_id]
  · apply (cancel_mono (F.map T.ι.op)).1
    rw [Category.id_comp, Category.assoc, Category.assoc, ← h2, IsIso.inv_hom_id_assoc, ← h3]

end SSet

end

section

open Set Function Topology
open scoped unitInterval
private noncomputable def collapseOpen {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (s : Set T) (hs : IsOpen s) : C(T, OnePoint s) := by
  classical
  let q : T → OnePoint s := fun t => if ht : t ∈ s then OnePoint.some (⟨t, ht⟩ : s) else OnePoint.infty
  refine ⟨q, continuous_def.mpr ?_⟩
  intro U hU
  by_cases hinfty : OnePoint.infty ∈ U
  · have hEq : q ⁻¹' U = (Subtype.val '' (((↑) : s → OnePoint s) ⁻¹' U)ᶜ)ᶜ := by
      ext t
      by_cases ht : t ∈ s <;> simp [q, ht, hinfty]
    rw [hEq]
    exact (((OnePoint.isOpen_def.mp hU).1 hinfty).image continuous_subtype_val).isClosed.isOpen_compl
  · have hEq : q ⁻¹' U = Subtype.val '' (((↑) : s → OnePoint s) ⁻¹' U) := by
      ext t
      by_cases ht : t ∈ s <;> simp [q, ht, hinfty]
    exact hEq ▸ hs.isOpenEmbedding_subtypeVal.isOpenMap _ (OnePoint.isOpen_def.mp hU).2

private theorem collapseOpen_apply {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] {s : Set T} (hs : IsOpen s) (t : T) :
    collapseOpen s hs t = (by
      classical
      exact if ht : t ∈ s then OnePoint.some (⟨t, ht⟩ : s) else OnePoint.infty) := by
  classical
  rfl

private def cubeInside (m : ℕ) : Set (Fin m → I) := (Cube.boundary (Fin m))ᶜ

private theorem cubeInside_iff {m : ℕ} (x : Fin m → I) :
    x ∈ cubeInside m ↔ ∀ i, (0 : ℝ) < x i ∧ (x i : ℝ) < 1 := by
  simp only [cubeInside, mem_compl_iff, Cube.boundary, mem_setOf_eq, not_exists, not_or]
  exact forall_congr' fun i => by
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨lt_of_le_of_ne (x i).2.1 (fun h => h0 (Subtype.ext h.symm)),
        lt_of_le_of_ne (x i).2.2 (fun h => h1 (Subtype.ext h))⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun e => h0.ne' (congrArg Subtype.val e), fun e => h1.ne (congrArg Subtype.val e)⟩

private theorem cubeInside_open (m : ℕ) : IsOpen (cubeInside m) := by
  have he : cubeInside m = ⋂ i : Fin m, (fun x : Fin m → I => (x i : ℝ)) ⁻¹' Ioo 0 1 := by
    ext x
    simp [cubeInside_iff]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_apply i))

private noncomputable def insideEquiv (m : ℕ) : cubeInside m ≃ₜ (Fin m → ℝ) := by
  let e : cubeInside m ≃ₜ (Fin m → Ioo (0 : ℝ) 1) :=
    { toFun := fun x i => ⟨x.1 i, (cubeInside_iff x.1).1 x.2 i⟩
      invFun := fun x => ⟨fun i => ⟨x i, ⟨(x i).2.1.le, (x i).2.2.le⟩⟩,
        (cubeInside_iff _).2 (fun i => (x i).2)⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => rfl
      continuous_toFun := continuous_pi fun i => by
        apply Continuous.subtype_mk
        exact (continuous_subtype_val : Continuous ((↑) : I → ℝ)).comp
          ((continuous_apply i).comp (continuous_subtype_val : Continuous ((↑) : cubeInside m → Fin m → I)))
      continuous_invFun := (continuous_pi fun i => (continuous_subtype_val.comp
        (continuous_apply i)).subtype_mk _).subtype_mk _ }
  let a : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 :=
    { toFun := fun x => ⟨(x + 1) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
      invFun := fun x => ⟨2 * x - 1, by constructor <;> linarith [x.2.1, x.2.2]⟩
      left_inv := fun x => Subtype.ext (by dsimp; ring)
      right_inv := fun x => Subtype.ext (by dsimp; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.trans (Homeomorph.piCongrRight fun _ => a.symm.trans (orderIsoIooNegOneOne ℝ).symm.toHomeomorph)

private noncomputable def sphereHomeo (m : ℕ) :
    OnePoint (cubeInside m) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  (insideEquiv m).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (ι := Fin (m + 1)) (V := Fin m → ℝ) (by simp))

private noncomputable def sphereQuot (m : ℕ) :
    C(Fin m → I, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  ⟨(sphereHomeo m) ∘ collapseOpen _ (cubeInside_open m),
    (sphereHomeo m).continuous.comp (collapseOpen _ (cubeInside_open m)).continuous⟩

private theorem sphereQuot_surjective (m : ℕ) (hm : 0 < m) :
    Surjective (sphereQuot m) := by
  have h : Surjective (collapseOpen (cubeInside m) (cubeInside_open m)) := by
    intro x
    cases x with
    | infty =>
      refine ⟨0, ?_⟩
      rw [collapseOpen_apply, dif_neg]
      show ¬ ¬ (0 : Fin m → I) ∈ Cube.boundary (Fin m)
      exact not_not_intro ⟨⟨0, hm⟩, Or.inl rfl⟩
    | coe x =>
      refine ⟨x.val, ?_⟩
      rw [collapseOpen_apply, dif_pos x.2]
  exact (sphereHomeo m).surjective.comp h

private theorem sphereQuot_eq_iff {m : ℕ} (x y : Fin m → I) :
    sphereQuot m x = sphereQuot m y ↔
      x = y ∨ x ∈ Cube.boundary (Fin m) ∧ y ∈ Cube.boundary (Fin m) := by
  classical
  change sphereHomeo m (collapseOpen _ (cubeInside_open m) x) =
    sphereHomeo m (collapseOpen _ (cubeInside_open m) y) ↔ _
  rw [(sphereHomeo m).injective.eq_iff, collapseOpen_apply, collapseOpen_apply]
  by_cases hx : x ∈ Cube.boundary (Fin m) <;> by_cases hy : y ∈ Cube.boundary (Fin m)
  · simp [cubeInside, hx, hy]
  · simp [cubeInside, hx, hy, show x ≠ y from fun h => hy (h ▸ hx)]
  · simp [cubeInside, hx, hy, show x ≠ y from fun h => hx (h.symm ▸ hy)]
  · simp [cubeInside, hx, hy, OnePoint.coe_eq_coe, Subtype.ext_iff]

private theorem sphere_nullhomotopic {Z : Type u} [TopologicalSpace Z]
    (m : ℕ) (hm : 0 < m) (hZ : ∀ z : Z, Subsingleton (HomotopyGroup.Pi m Z z))
    (a : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, Z)) :
    ∃ z : Z, a.Homotopic (ContinuousMap.const _ z) := by
  let q := sphereQuot m
  let z := a (q 0)
  let b : ↥(GenLoop (Fin m) Z z) := ⟨a.comp q, fun x hx => congrArg a
    ((sphereQuot_eq_iff x 0).2 (Or.inr ⟨hx, ⟨⟨0, hm⟩, Or.inl rfl⟩⟩))⟩
  haveI : Subsingleton (HomotopyGroup.Pi m Z z) := hZ z
  have e := @Subsingleton.elim (HomotopyGroup.Pi m Z z) (hZ z)
      ⟦b⟧ ⟦GenLoop.const (x := z)⟧
  have h : GenLoop.Homotopic b (GenLoop.const (x := z)) := Quotient.exact e
  obtain ⟨H⟩ := h
  let Q : C(I × (Fin m → I), I × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨Prod.map id q, continuous_id.prodMap q.continuous⟩
  have hQ : IsQuotientMap Q := .of_surjective_continuous
    (Function.Surjective.prodMap Function.surjective_id (sphereQuot_surjective m hm))
    (continuous_id.prodMap q.continuous)
  have hH : FactorsThrough H.toContinuousMap Q := by
    intro x y hxy
    have ht := congrArg (fun t : I × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 => t.1) hxy
    have hq : q x.2 = q y.2 := congrArg Prod.snd hxy
    rcases (sphereQuot_eq_iff _ _).1 hq with hh | ⟨hx, hy⟩
    · exact congrArg H.toContinuousMap (Prod.ext (show x.1 = y.1 from ht) hh)
    · exact (H.eq_fst _ hx).trans ((GenLoop.boundary b _ hx).trans
        ((GenLoop.boundary b _ hy).symm.trans (H.eq_fst _ hy).symm))
  refine ⟨z, ⟨{ toContinuousMap := hQ.lift H.toContinuousMap hH,
                 map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro s
    obtain ⟨x, rfl⟩ := sphereQuot_surjective m hm s
    have e := DFunLike.congr_fun (hQ.lift_comp H.toContinuousMap hH) (0, x)
    exact e.trans (H.map_zero_left x)
  · intro s
    obtain ⟨x, rfl⟩ := sphereQuot_surjective m hm s
    have e := DFunLike.congr_fun (hQ.lift_comp H.toContinuousMap hH) (1, x)
    exact e.trans (H.map_one_left x)

end

section

open Set Function Topology
open scoped unitInterval

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
variable {Z : Type u} [TopologicalSpace Z]

private def clockFirst (l t : I) : I :=
  ⟨l * (t : ℝ), unitInterval.mul_mem l.property t.property⟩

private def clockSecond (l t : I) : I :=
  ⟨l + (1 - (l : ℝ)) * (t : ℝ), by
    constructor
    · exact add_nonneg l.2.1 (mul_nonneg (sub_nonneg.mpr l.2.2) t.2.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr l.2.2) (sub_nonneg.mpr t.2.2)]⟩

private noncomputable def clocks (l : C(T, I)) :
    C((T × I) ⊕ (T × I), T × I) :=
  ⟨Sum.elim (fun z => (z.1, clockFirst (l z.1) z.2))
    (fun z => (z.1, clockSecond (l z.1) z.2)), continuous_sum_dom.mpr
      ⟨continuous_fst.prodMk (by unfold clockFirst; fun_prop),
        continuous_fst.prodMk (by unfold clockSecond; fun_prop)⟩⟩

private theorem clocks_surj (l : C(T, I)) : Surjective (clocks l) := by
  rintro ⟨x, t⟩
  by_cases h : (t : ℝ) ≤ l x
  · by_cases h0 : (l x : ℝ) = 0
    · refine ⟨Sum.inl (x, 0), Prod.ext rfl (Subtype.ext ?_)⟩
      change (l x : ℝ) * 0 = t
      linarith [t.2.1]
    · have hp : 0 < (l x : ℝ) := lt_of_le_of_ne (l x).2.1 (Ne.symm h0)
      refine ⟨Sum.inl (x, ⟨(t : ℝ) / l x, div_nonneg t.2.1 hp.le,
        (div_le_one hp).2 h⟩), Prod.ext rfl (Subtype.ext ?_)⟩
      change (l x : ℝ) * ((t : ℝ) / l x) = t
      field_simp
  · have hp : 0 < 1 - (l x : ℝ) := by linarith [t.2.2]
    refine ⟨Sum.inr (x, ⟨((t : ℝ) - l x) / (1 - (l x : ℝ)),
      div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith [t.2.2])⟩),
      Prod.ext rfl (Subtype.ext ?_)⟩
    change (l x : ℝ) + (1 - (l x : ℝ)) * (((t : ℝ) - l x) / (1 - (l x : ℝ))) = t
    field_simp
    <;> ring

private noncomputable def splitJoin (l : C(T, I)) (a b : C(T × I, Z))
    (hab : ∀ x, a (x, 1) = b (x, 0))
    (ha : ∀ x, l x = 0 → ∀ t : I, a (x, t) = a (x, 1))
    (hb : ∀ x, l x = 1 → ∀ t : I, b (x, t) = b (x, 0)) :
    {j : C(T × I, Z) // (∀ x t, j (x, clockFirst (l x) t) = a (x,t)) ∧
      (∀ x t, j (x, clockSecond (l x) t) = b (x,t))} := by
  have hq : IsQuotientMap (clocks l) := .of_surjective_continuous (clocks_surj l) (clocks l).continuous
  let F : C((T × I) ⊕ (T × I), Z) :=
    ⟨Sum.elim a b, continuous_sum_dom.mpr ⟨a.continuous, b.continuous⟩⟩
  have hf : FactorsThrough F (clocks l) := by
    have hCross (x : T) (s t : I)
        (h : clockFirst (l x) s = clockSecond (l x) t) : a (x,s) = b (x,t) := by
      have hreal : (l x : ℝ) * s = (l x : ℝ) + (1 - l x) * t := congrArg Subtype.val h
      have r₁ : (l x : ℝ) * s ≤ l x := mul_le_of_le_one_right (l x).2.1 s.2.2
      have r₂ : (l x : ℝ) ≤ (l x : ℝ) + (1 - l x) * t :=
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (l x).2.2) t.2.1)
      have e₁ : (l x : ℝ) * s = l x := le_antisymm r₁ (hreal ▸ r₂)
      have e₂ : (1 - (l x : ℝ)) * t = 0 := by linarith
      have hs : a (x, s) = a (x, 1) := by
        rcases mul_eq_zero.mp (show (l x : ℝ) * ((s : ℝ) - 1) = 0 by linarith) with he | he
        · exact ha x (Subtype.ext he) s
        · rw [show s = 1 from Subtype.ext (sub_eq_zero.mp he)]
      have ht : b (x, t) = b (x, 0) := by
        rcases mul_eq_zero.mp e₂ with he | he
        · exact hb x (Subtype.ext (sub_eq_zero.mp he).symm) t
        · rw [show t = 0 from Subtype.ext he]
      exact hs.trans ((hab x).trans ht.symm)
    rintro (⟨x,s⟩ | ⟨x,s⟩) (⟨y,t⟩ | ⟨y,t⟩) h
    all_goals
      have hxy : x = y := congrArg (fun v : T × I => v.1) h
      subst y
    · change a (x,s) = a (x,t)
      have hreal : (l x : ℝ) * s = (l x : ℝ) * t :=
        congrArg (fun v : T × I => (v.2 : ℝ)) h
      rcases mul_eq_zero.mp (show (l x : ℝ) * ((s : ℝ) - t) = 0 by linarith) with he | he
      · exact (ha x (Subtype.ext he) s).trans (ha x (Subtype.ext he) t).symm
      · rw [show s = t from Subtype.ext (sub_eq_zero.mp he)]
    · exact hCross x s t (congrArg (fun v : T × I => v.2) h)
    · exact (hCross x t s (congrArg (fun v : T × I => v.2) h.symm)).symm
    · change b (x,s) = b (x,t)
      have hreal : (l x : ℝ) + (1 - l x) * s = (l x : ℝ) + (1 - l x) * t :=
        congrArg (fun v : T × I => (v.2 : ℝ)) h
      rcases mul_eq_zero.mp (show (1 - (l x : ℝ)) * ((s : ℝ) - t) = 0 by linarith) with he | he
      · exact (hb x (Subtype.ext (sub_eq_zero.mp he).symm) s).trans
          (hb x (Subtype.ext (sub_eq_zero.mp he).symm) t).symm
      · rw [show s = t from Subtype.ext (sub_eq_zero.mp he)]
  refine ⟨hq.lift F hf, ⟨?_, ?_⟩⟩
  · intro x t
    exact DFunLike.congr_fun (hq.lift_comp F hf) (Sum.inl (x,t))
  · intro x t
    exact DFunLike.congr_fun (hq.lift_comp F hf) (Sum.inr (x,t))

end


open Set Function WithLp Opposite Topology
open scoped BigOperators

private abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev Simplex (d : ℕ) := ↥(stdSimplex ℝ (Fin (d + 1)))

private abbrev SimplexBoundary (d : ℕ) :=
  {x : Simplex d // ∃ i : Fin (d + 1), x i = 0}

private noncomputable def sumCoord (d : ℕ) : Eucl d →L[ℝ] ℝ :=
  ∑ i, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i

private theorem sumCoord_apply {d : ℕ} (x : Eucl d) :
    sumCoord d x = ∑ i, x i := by
  simp [sumCoord, PiLp.proj, PiLp.projₗ]

private def simplexRegion (d : ℕ) : Set (Eucl d) :=
  (⋂ i : Fin d, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) ⁻¹' Ici 0) ∩ (sumCoord d) ⁻¹' Iic 1

private theorem mem_simplexRegion {d : ℕ} (x : Eucl d) :
    x ∈ simplexRegion d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  simp [simplexRegion, sumCoord_apply, PiLp.proj, PiLp.projₗ]

private noncomputable def simplexRegionEquiv (d : ℕ) : Simplex d ≃ simplexRegion d where
  toFun x := ⟨toLp 2 fun i : Fin d => x i.succ, (mem_simplexRegion _).2
    ⟨fun i => stdSimplex.zero_le x i.succ, by
      have h := stdSimplex.sum_eq_one x
      rw [Fin.sum_univ_succ] at h
      change ∑ i : Fin d, x i.succ ≤ 1
      linarith [stdSimplex.zero_le x 0]⟩⟩
  invFun x := ⟨Fin.cons (1 - ∑ i, x.1 i) x.1, by
    have h := (mem_simplexRegion x.1).1 x.2
    refine ⟨Fin.cases (sub_nonneg.mpr h.2) h.1, ?_⟩
    rw [Fin.sum_univ_succ]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i => rfl) i
    change 1 - ∑ i : Fin d, x i.succ = x 0
    have h := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_succ] at h
    linarith
  right_inv x := by
    apply Subtype.ext
    ext i
    rfl

private noncomputable def simplexRegionHomeo (d : ℕ) : Simplex d ≃ₜ simplexRegion d :=
  Continuous.homeoOfEquivCompactToT2 (f := simplexRegionEquiv d) (by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)

private theorem simplexRegion_closed (d : ℕ) : IsClosed (simplexRegion d) := by
  unfold simplexRegion
  exact (isClosed_iInter fun i => isClosed_Ici.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).continuous).inter
    (isClosed_Iic.preimage (sumCoord d).continuous)

private theorem simplexRegion_convex (d : ℕ) : Convex ℝ (simplexRegion d) := by
  unfold simplexRegion
  exact (convex_iInter fun i => (convex_Ici _).linear_preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).toLinearMap).inter
      ((convex_Iic _).linear_preimage (sumCoord d).toLinearMap)

private theorem simplexRegion_bounded (d : ℕ) : Bornology.IsBounded (simplexRegion d) := by
  let F : Simplex d → Eucl d := fun x => (simplexRegionHomeo d x).1
  have hF : Continuous F := continuous_subtype_val.comp (simplexRegionHomeo d).continuous
  have hr : Set.range F = simplexRegion d := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact Subtype.coe_prop _
    · intro hx
      obtain ⟨y, hy⟩ := (simplexRegionHomeo d).surjective ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  rw [← hr]
  exact (isCompact_range hF).isBounded

private theorem simplexRegion_interior {d : ℕ} (hd : 0 < d) (x : Eucl d) :
    x ∈ interior (simplexRegion d) ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by
  rw [simplexRegion, interior_inter, interior_iInter_of_finite]
  have hp (i : Fin d) : Surjective (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) := fun r =>
    ⟨toLp 2 (fun _ : Fin d => r), rfl⟩
  have hs : Surjective (sumCoord d) := by
    intro r
    let i : Fin d := ⟨0, hd⟩
    refine ⟨toLp 2 (Pi.single i r), ?_⟩
    rw [sumCoord_apply]
    change ∑ j : Fin d, Pi.single i r j = r
    simp
  simp only [ContinuousLinearMap.interior_preimage _ (hp _),
    ContinuousLinearMap.interior_preimage _ hs, interior_Ici, interior_Iic,
    mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi, mem_Iio, sumCoord_apply]
  rfl

private theorem simplexRegion_interior_nonempty {d : ℕ} (hd : 0 < d) :
    (interior (simplexRegion d)).Nonempty := by
  refine ⟨toLp 2 (fun _ : Fin d => (d + 1 : ℝ)⁻¹), (simplexRegion_interior hd _).2 ?_⟩
  constructor
  · intro i
    change 0 < (d + 1 : ℝ)⁻¹
    positivity
  · change (∑ _ : Fin d, (d + 1 : ℝ)⁻¹) < 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).2 (by linarith)

private theorem simplexRegion_frontier {d : ℕ} (hd : 0 < d) (x : Simplex d) :
    (simplexRegionHomeo d x).1 ∈ frontier (simplexRegion d) ↔ ∃ i, x i = 0 := by
  rw [frontier, (simplexRegion_closed d).closure_eq, mem_diff, simplexRegion_interior hd]
  have hmem := (simplexRegionHomeo d x).2
  change _ ∧ ¬ ((∀ i : Fin d, 0 < x i.succ) ∧ ∑ i : Fin d, x i.succ < 1) ↔ _
  have hsum := stdSimplex.sum_eq_one x
  rw [Fin.sum_univ_succ] at hsum
  have hzero : (∑ i : Fin d, x i.succ < 1) ↔ 0 < x 0 := by constructor <;> intro h <;> linarith
  rw [hzero, and_iff_right hmem]
  have hp : ((∀ i : Fin d, 0 < x i.succ) ∧ 0 < x 0) ↔ ∀ i, 0 < x i :=
    ⟨fun h => Fin.cases h.2 h.1, fun h => ⟨fun i => h i.succ, h 0⟩⟩
  rw [hp, not_forall]
  exact exists_congr fun i => ⟨fun h => le_antisymm (le_of_not_gt h) (stdSimplex.zero_le x i),
    fun h => by simp [h]⟩

private theorem simplex_ball {d : ℕ} (hd : 0 < d) :
    ∃ h : Simplex d ≃ₜ Metric.closedBall (0 : Eucl d) 1,
      ∀ x : Simplex d, (∃ i, x i = 0) ↔ (h x).1 ∈ Metric.sphere (0 : Eucl d) 1 := by
  obtain ⟨g, _, hcl, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (simplexRegion_convex d) (simplexRegion_interior_nonempty hd) (simplexRegion_bounded d)
  rw [(simplexRegion_closed d).closure_eq] at hcl
  refine ⟨(simplexRegionHomeo d).trans ((g.image _).trans (Homeomorph.setCongr hcl)), ?_⟩
  intro x
  rw [← simplexRegion_frontier hd, ← hf]
  change _ ↔ g (simplexRegionHomeo d x).1 ∈ g '' frontier (simplexRegion d)
  constructor
  · intro hx
    exact ⟨_, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact g.injective he ▸ hy

private abbrev Sphere (d : ℕ) := ↥(Metric.sphere (0 : Eucl d) 1)
private abbrev Ball (d : ℕ) := ↥(Metric.closedBall (0 : Eucl d) 1)

private theorem mem_ball_zero {d : ℕ} {x : Eucl d} :
    x ∈ Metric.closedBall 0 1 ↔ ‖x‖ ≤ 1 := by rw [mem_closedBall_iff_norm, sub_zero]

private theorem mem_sphere_zero {d : ℕ} {x : Eucl d} :
    x ∈ Metric.sphere 0 1 ↔ ‖x‖ = 1 := by rw [mem_sphere_iff_norm, sub_zero]

private noncomputable def ballRadial (d : ℕ) : C(Sphere d × I, Ball d) :=
  ⟨fun x => ⟨(x.2 : ℝ) • x.1.val, by
    have hn := mem_sphere_zero.1 x.1.2
    rw [mem_ball_zero, norm_smul, Real.norm_of_nonneg x.2.2.1, hn, mul_one]
    exact x.2.2.2⟩, by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)⟩

private theorem ballRadial_zero {d : ℕ} (x : Sphere d) :
    ballRadial d (x, 0) = ⟨0, mem_ball_zero.mpr (by simp)⟩ := by
  apply Subtype.ext
  exact zero_smul ℝ x.val

private theorem ballRadial_one {d : ℕ} (x : Sphere d) :
    (ballRadial d (x, 1)).1 = x.val :=
  one_smul ℝ x.val

private theorem norm_ballRadial {d : ℕ} (a : Sphere d × I) :
    ‖(ballRadial d a).1‖ = a.2 := by
  change ‖(a.2 : ℝ) • a.1.val‖ = a.2
  rw [norm_smul, Real.norm_of_nonneg a.2.2.1, mem_sphere_zero.1 a.1.2, mul_one]

private theorem ballRadial_surj {d : ℕ} (hd : 0 < d) : Surjective (ballRadial d) := by
  intro x
  by_cases hx : x.val = 0
  · haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (E := Eucl d) (x := 0)).2
      (show (0 : ℝ) ≤ 1 by norm_num)
    refine ⟨(⟨y, hy⟩, 0), ?_⟩
    rw [ballRadial_zero]
    exact Subtype.ext hx.symm
  · let r : I := ⟨‖x.val‖, norm_nonneg _, mem_ball_zero.1 x.2⟩
    let y : Sphere d := ⟨‖x.val‖⁻¹ • x.val, by
      rw [mem_sphere_zero, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
    refine ⟨(y, r), Subtype.ext ?_⟩
    change ‖x.val‖ • ‖x.val‖⁻¹ • x.val = x.val
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

private theorem ballRadial_fibre {d : ℕ} {a b : Sphere d × I} (h : ballRadial d a = ballRadial d b) :
    a = b ∨ a.2 = 0 ∧ b.2 = 0 := by
  have hr : a.2 = b.2 := by
    apply Subtype.ext
    simpa only [norm_ballRadial] using congrArg (fun x : Ball d => ‖x.val‖) h
  by_cases h0 : a.2 = 0
  · exact Or.inr ⟨h0, hr.symm.trans h0⟩
  · left
    refine Prod.ext (Subtype.ext ?_) hr
    have e : (a.2 : ℝ) • a.1.val = (a.2 : ℝ) • b.1.val := by
      have e' := congrArg Subtype.val h
      change (a.2 : ℝ) • a.1.val = (b.2 : ℝ) • b.1.val at e'
      rwa [← hr] at e'
    exact (smul_right_injective (Eucl d) (fun h => h0 (Subtype.ext h))) e

private theorem sphere_one_eq (x : Sphere 1) : x.val 0 = 1 ∨ x.val 0 = -1 := by
  have h := mem_sphere_zero.1 x.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
    abs_abs] at h
  exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h

private theorem sphere_zero_nullhomotopic {Z : Type*} [TopologicalSpace Z]
    [PathConnectedSpace Z] (a : C(Sphere 1, Z)) :
    ∃ z : Z, a.Homotopic (ContinuousMap.const _ z) := by
  let p : Sphere 1 := ⟨toLp 2 (fun _ => 1), by
    simp [mem_sphere_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one]⟩
  let m : Sphere 1 := ⟨toLp 2 (fun _ => -1), by
    simp [mem_sphere_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one]⟩
  have hb (x : Sphere 1) : x = p ∨ x = m := by
    have he (y : Sphere 1) (h : x.val 0 = y.val 0) : x = y := by
      apply Subtype.ext
      apply PiLp.ext
      intro i
      fin_cases i
      exact h
    exact (sphere_one_eq x).imp (he p) (he m)
  let r := (PathConnectedSpace.joined (a m) (a p)).some
  have hdisc : DiscreteTopology (Sphere 1) := by
    letI : Finite (Sphere 1) := Finite.of_surjective
      (fun b : Bool => if b then p else m) (fun x => by
        rcases hb x with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩)
    infer_instance
  classical
  refine ⟨a p, ⟨⟨⟨fun u => if u.2 = p then a p else r u.1, ?_⟩, ?_, ?_⟩⟩⟩
  · rw [continuous_prod_of_discrete_right]
    intro x
    by_cases h : x = p
    · simp [h, continuous_const]
    · simpa [h] using r.continuous
  · intro x
    rcases hb x with rfl | rfl
    · simp
    · by_cases h : m = p <;> simp [h]
  · intro x
    by_cases h : x = p <;> simp [h]

private noncomputable def geomFace {d : ℕ} (i : Fin (d + 2)) :
    C(Simplex d, Simplex (d + 1)) :=
  ⟨stdSimplex.map i.succAbove, by continuity⟩

private theorem geomFace_apply {d : ℕ} (i : Fin (d + 2)) (x : Simplex d)
    (j : Fin (d + 1)) : geomFace i x (i.succAbove j) = x j := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val (i.succAbove j) = x j
  rw [FunOnFinite.linearMap_apply_apply]
  have h : (Finset.univ.filter fun k => i.succAbove k = i.succAbove j) = {j} := by
    ext k
    simp [Fin.succAbove_right_injective.eq_iff]
  rw [h, Finset.sum_singleton]
  rfl

private theorem geomFace_zero {d : ℕ} (i : Fin (d + 2)) (x : Simplex d) :
    geomFace i x i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  simp

private theorem geomFace_inj {d : ℕ} (i : Fin (d + 2)) : Function.Injective (geomFace i) := by
  intro x y h
  apply Subtype.ext
  funext j
  change x j = y j
  simpa only [geomFace_apply] using congrArg (fun t : Simplex (d + 1) => t (i.succAbove j)) h

private theorem geomFace_surj {d : ℕ} (i : Fin (d + 2)) (y : Simplex (d + 1))
    (hy : y i = 0) : ∃ x, geomFace i x = y := by
  let x : Simplex d := ⟨fun j => y (i.succAbove j), by
    refine ⟨fun j => stdSimplex.zero_le y _, ?_⟩
    have h := stdSimplex.sum_eq_one y
    rw [Fin.sum_univ_succAbove _ i, hy, zero_add] at h
    exact h⟩
  refine ⟨x, Subtype.ext (funext ?_)⟩
  intro k
  by_cases hk : k = i
  · subst k
    exact (geomFace_zero _ _).trans hy.symm
  · obtain ⟨j, rfl⟩ : k ∈ Set.range i.succAbove := by simpa [Fin.range_succAbove]
    exact geomFace_apply _ _ _

private noncomputable def singMap {Z : TopCat.{u}} {d : ℕ}
    (a : SSet.stdSimplex.obj ⦋d⦌ ⟶ TopCat.toSSet.obj Z) : C(Simplex d, Z) :=
  Z.toSSetObjEquiv _ (SSet.yonedaEquiv a)

private theorem singMap_face {Z : TopCat.{u}} {d : ℕ}
    (a : SSet.stdSimplex.obj ⦋d + 1⦌ ⟶ TopCat.toSSet.obj Z)
    (i : Fin (d + 2)) (x : Simplex d) :
    singMap (SSet.stdSimplex.δ i ≫ a) x = singMap a (geomFace i x) := by
  unfold singMap
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
  exact TopCat.toSSetObjEquiv_δ_apply (SSet.yonedaEquiv a) i x

private theorem geomFace_pair {d : ℕ} (i j : Fin (d + 3)) (h : i < j) (x : Simplex d) :
    geomFace i (geomFace (j.pred (Fin.ne_zero_of_lt h)) x) =
      geomFace j (geomFace (i.castPred (Fin.ne_last_of_lt h)) x) := by
  change stdSimplex.map i.succAbove (stdSimplex.map _ x) =
    stdSimplex.map j.succAbove (stdSimplex.map _ x)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  have hfun :
      i.succAbove ∘ (j.pred (Fin.ne_zero_of_lt h)).succAbove =
        j.succAbove ∘ (i.castPred (Fin.ne_last_of_lt h)).succAbove := by
    funext t
    have hp : i.succAbove (j.pred (Fin.ne_zero_of_lt h)) = j := by
      rw [Fin.succAbove_of_le_castSucc]
      · exact Fin.succ_pred _ _
      · rw [Fin.le_castSucc_iff, Fin.succ_pred]
        exact h
    simpa only [Function.comp_apply, hp, Fin.predAbove_pred_of_lt _ _ h] using
      (Fin.succAbove_succAbove_succAbove_predAbove i (j.pred (Fin.ne_zero_of_lt h)) t).symm
  rw [hfun]

private theorem singBoundary_pair {Z : TopCat.{u}} {d : ℕ}
    (a : (SSet.boundary (d + 2) : SSet.{u}) ⟶ TopCat.toSSet.obj Z)
    (i j : Fin (d + 3)) (h : i < j) (x y : Simplex (d + 1))
    (hxy : geomFace i x = geomFace j y) :
    singMap (SSet.boundary.ι i ≫ a) x = singMap (SSet.boundary.ι j ≫ a) y := by
  let p := j.pred (Fin.ne_zero_of_lt h)
  let q := i.castPred (Fin.ne_last_of_lt h)
  have hp : i.succAbove p = j := by
    dsimp [p]
    rw [Fin.succAbove_of_le_castSucc]
    · exact Fin.succ_pred _ _
    · change i.val ≤ (j.pred (Fin.ne_zero_of_lt h)).val
      simp only [Fin.val_pred]
      omega
  have hxp : x p = 0 := by
    rw [← geomFace_apply i x p, hp, hxy, geomFace_zero]
  obtain ⟨z, hz⟩ := geomFace_surj p x hxp
  have hy : geomFace q z = y := geomFace_inj j (by
    change geomFace j (geomFace (i.castPred (Fin.ne_last_of_lt h)) z) = _
    rw [← geomFace_pair i j h]
    change geomFace i (geomFace p z) = _
    rw [hz, hxy])
  have he : SSet.stdSimplex.δ p ≫ SSet.boundary.ι i =
      SSet.stdSimplex.δ q ≫ SSet.boundary.ι j := by
    rw [← cancel_mono (SSet.boundary (d + 2)).ι, Category.assoc, Category.assoc,
      SSet.boundary.ι_ι, SSet.boundary.ι_ι]
    exact (SSet.stdSimplex.facePairComplIso_hom_ι' i j h).symm.trans
      (SSet.stdSimplex.facePairComplIso_hom_ι i j h)
  rw [← hz, ← hy, ← singMap_face, ← singMap_face, ← Category.assoc, ← Category.assoc, he]

private theorem geomFace_disjoint_zero (i j : Fin 2) (h : i ≠ j) (x y : Simplex 0) :
    geomFace i x ≠ geomFace j y := by
  intro hxy
  have hz : geomFace i x j = 0 := hxy ▸ geomFace_zero j y
  have ho : geomFace i x i = 0 := geomFace_zero i x
  have hsum := stdSimplex.sum_eq_one (geomFace i x)
  rw [Fin.sum_univ_two] at hsum
  fin_cases i <;> fin_cases j <;> simp_all

private theorem singBoundary_agree {Z : TopCat.{u}} {d : ℕ}
    (a : (SSet.boundary (d + 1) : SSet.{u}) ⟶ TopCat.toSSet.obj Z)
    (i j : Fin (d + 2)) (x y : Simplex d) (hxy : geomFace i x = geomFace j y) :
    singMap (SSet.boundary.ι i ≫ a) x = singMap (SSet.boundary.ι j ≫ a) y := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · cases d with
    | zero => exact (geomFace_disjoint_zero i j hij.ne x y hxy).elim
    | succ d => exact singBoundary_pair a i j hij x y hxy
  · rw [geomFace_inj i hxy]
  · cases d with
    | zero => exact (geomFace_disjoint_zero i j hij.ne' x y hxy).elim
    | succ d => exact (singBoundary_pair a j i hij y x hxy.symm).symm

private noncomputable def glueBoundary {Z : TopCat.{u}} {d : ℕ}
    (a : (SSet.boundary (d + 1) : SSet.{u}) ⟶ TopCat.toSSet.obj Z) :
    {A : C(SimplexBoundary (d + 1), Z) //
      ∀ i x, A ⟨geomFace i x, i, geomFace_zero i x⟩ = singMap (SSet.boundary.ι i ≫ a) x} := by
  let Q : C(Fin (d + 2) × Simplex d, SimplexBoundary (d + 1)) :=
    ⟨fun z => ⟨geomFace z.1 z.2, z.1, geomFace_zero z.1 z.2⟩, by
      rw [continuous_prod_of_discrete_left]
      intro i
      exact (geomFace i).continuous.subtype_mk _⟩
  have hQ : IsQuotientMap Q := .of_surjective_continuous (by
    intro ⟨x, i, hx⟩
    obtain ⟨u, rfl⟩ := geomFace_surj i x hx
    exact ⟨(i, u), rfl⟩) Q.continuous
  let F : C(Fin (d + 2) × Simplex d, Z) :=
    ⟨fun z => singMap (SSet.boundary.ι z.1 ≫ a) z.2, by
      rw [continuous_prod_of_discrete_left]
      intro i
      exact (singMap (SSet.boundary.ι i ≫ a)).continuous⟩
  have hF : FactorsThrough F Q := fun x y h =>
    singBoundary_agree a x.1 y.1 x.2 y.2 (congrArg Subtype.val h)
  exact ⟨hQ.lift F hF, fun i x => DFunLike.congr_fun (hQ.lift_comp F hF) (i, x)⟩

private theorem clockFirst_zero (l : I) : clockFirst l 0 = 0 := by
  apply Subtype.ext
  simp [clockFirst]

private theorem clockFirst_one (l : I) : clockFirst l 1 = l := by
  apply Subtype.ext
  simp [clockFirst]

private theorem clockFirst_one_left (t : I) : clockFirst 1 t = t := by
  apply Subtype.ext
  simp [clockFirst]

private theorem clockSecond_zero (l : I) : clockSecond l 0 = l := by
  apply Subtype.ext
  simp [clockSecond]

private theorem clockSecond_one (l : I) : clockSecond l 1 = 1 := by
  apply Subtype.ext
  simp [clockSecond]

private noncomputable def halfClock : I := ⟨1 / 2, by norm_num⟩

private theorem halfClock_ne_zero : halfClock ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  norm_num [halfClock] at h'

private theorem halfClock_ne_one : halfClock ≠ 1 := by
  intro h
  have h' := congrArg Subtype.val h
  norm_num [halfClock] at h'

private theorem clockSecond_half_eq_one (t : I) (ht : clockSecond halfClock t = 1) : t = 1 := by
  apply Subtype.ext
  have h' := congrArg Subtype.val ht
  change (1 : ℝ) / 2 + (1 - 1 / 2) * (t : ℝ) = 1 at h'
  change (t : ℝ) = 1
  linarith

private theorem transport_comp {X Y : TopCat.{u}} {f : X ⟶ Y} {v w : PathTotal f}
    (h₁ : v.1.1 = w.1.1) (l : I)
    (h₂ : ∀ t : I, v.1.2 (clockFirst l t) = w.1.2 (clockFirst l t))
    (h₃ : ∀ t : I, v.1.2 (clockSecond l t) = w.1.2 (clockSecond l t)) : v = w := by
  apply Subtype.ext
  refine Prod.ext h₁ ?_
  ext t
  obtain ⟨u, hu⟩ := clocks_surj (ContinuousMap.const Unit l) ((), t)
  cases u with
  | inl a =>
    have he : clockFirst l a.2 = t := congrArg Prod.snd hu
    rw [← he, h₂]
  | inr a =>
    have he : clockSecond l a.2 = t := congrArg Prod.snd hu
    rw [← he, h₃]

private noncomputable def transportLift {X Y : TopCat.{u}} {f : X ⟶ Y}
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (a : C(T, PathTotal f)) (b : C(T × I, Y)) (l : C(T, I))
    (ha : ∀ x : T, (a x).1.2 1 = b (x, 0)) (h₀ : ∀ x : T, l x ≠ 0)
    (h₁ : ∀ x : T, l x = 1 → ∀ t : I, b (x, t) = b (x, 0)) :
    {v : C(T, PathTotal f) // (∀ x, (v x).1.1 = (a x).1.1) ∧
      (∀ x t, (v x).1.2 (clockFirst (l x) t) = (a x).1.2 t) ∧
      (∀ x t, (v x).1.2 (clockSecond (l x) t) = b (x, t))} := by
  let A : C(T × I, Y) :=
    ⟨fun p => (a p.1).1.2 p.2, continuous_eval.comp
      (((continuous_snd.comp (continuous_subtype_val.comp a.continuous)).comp
        continuous_fst).prodMk continuous_snd)⟩
  let J := splitJoin l A b ha (fun x h => (h₀ x h).elim) h₁
  let v₀ : C(T, X × C(I, Y)) :=
    ⟨fun x => ((a x).1.1, J.1.curry x),
      ((continuous_fst.comp continuous_subtype_val).comp a.continuous).prodMk
        (J.1.curry).continuous⟩
  have hv (x : T) : (v₀ x).2 0 = f (v₀ x).1 := by
    change J.1 (x, 0) = f (a x).1.1
    have e := J.2.1 x 0
    rw [clockFirst_zero] at e
    exact e.trans (a x).2
  let v : C(T, PathTotal f) := ⟨fun x => ⟨v₀ x, hv x⟩, v₀.continuous.subtype_mk hv⟩
  exact ⟨v, fun _ => rfl, J.2.1, J.2.2⟩

private theorem transport_at_one {X Y : TopCat.{u}} {f : X ⟶ Y}
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (a : C(T, PathTotal f)) (b : C(T × I, Y)) (l : C(T, I)) (ha h₀ h₁)
    (x : T) (hx : l x = 1) : (transportLift a b l ha h₀ h₁).1 x = a x := by
  let v := transportLift a b l ha h₀ h₁
  apply Subtype.ext
  refine Prod.ext (v.2.1 x) ?_
  ext t
  simpa only [hx, clockFirst_one_left] using v.2.2.1 x t

private theorem transport_at_end {X Y : TopCat.{u}} {f : X ⟶ Y}
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (a : C(T, PathTotal f)) (b : C(T × I, Y)) (l : C(T, I)) (ha h₀ h₁)
    (x : T) : (transportLift a b l ha h₀ h₁).1 x |>.1.2 1 = b (x, 1) := by
  simpa only [clockSecond_one] using (transportLift a b l ha h₀ h₁).2.2.2 x 1

private def dropFibre {X Y : TopCat.{u}} {f : X ⟶ Y} {y : Y} :
    C(HomotopyFibre f y, PathTotal f) :=
  ⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩

private theorem continuous_clockFirst : Continuous (fun p : I × I => clockFirst p.1 p.2) := by
  unfold clockFirst
  fun_prop

private theorem continuous_clockSecond : Continuous (fun p : I × I => clockSecond p.1 p.2) := by
  unfold clockSecond
  fun_prop

private noncomputable def rail {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    (b : C(T × I, Z)) (s t : C(T, I)) : C(T × I, Z) :=
  ⟨fun p => b (p.1, ⟨(1 - (p.2 : ℝ)) * (s p.1 : ℝ) + p.2 * (t p.1 : ℝ), by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.2.2.2) (s p.1).2.1)
        (mul_nonneg p.2.2.1 (t p.1).2.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr p.2.2.2) (sub_nonneg.mpr (s p.1).2.2),
        mul_nonneg p.2.2.1 (sub_nonneg.mpr (t p.1).2.2)]⟩), by
    apply b.continuous.comp
    apply continuous_fst.prodMk
    apply Continuous.subtype_mk
    have h₁ : Continuous fun p : T × I => (s p.1 : ℝ) :=
      continuous_subtype_val.comp (s.continuous.comp continuous_fst)
    have h₂ : Continuous fun p : T × I => (t p.1 : ℝ) :=
      continuous_subtype_val.comp (t.continuous.comp continuous_fst)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul h₁).add
      ((continuous_subtype_val.comp continuous_snd).mul h₂)⟩

private theorem rail_zero {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    (b : C(T × I, Z)) (s t : C(T, I)) (x : T) : rail b s t (x, 0) = b (x, s x) := by
  apply congrArg (fun r : I => b (x, r))
  apply Subtype.ext
  simp [rail]

private theorem rail_one {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    (b : C(T × I, Z)) (s t : C(T, I)) (x : T) : rail b s t (x, 1) = b (x, t x) := by
  apply congrArg (fun r : I => b (x, r))
  apply Subtype.ext
  simp [rail]

private theorem rail_constant {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    (b : C(T × I, Z)) (s t : C(T, I)) (x : T) (h : s x = t x) (r : I) :
    rail b s t (x, r) = b (x, s x) := by
  apply congrArg (fun u : I => b (x, u))
  apply Subtype.ext
  change (1 - (r : ℝ)) * (s x : ℝ) + r * (t x : ℝ) = s x
  rw [← h]
  ring

private noncomputable def coneLift {X Y : TopCat.{u}} {f : X ⟶ Y}
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (B : C(T × I, Y)) (y : Y) (hB : ∀ x, B (x, 0) = y)
    (A : C(T, PathTotal f)) (hA : ∀ x, (A x).1.2 1 = B (x, 1))
    (hNull : ∀ g : C(T, HomotopyFibre f y),
      ∃ w, g.Homotopic (ContinuousMap.const _ w)) :
    {v : C(T × I, PathTotal f) // (∀ x r, (v (x, r)).1.2 1 = B (x, r)) ∧
      (∀ x, v (x, 1) = A x) ∧ (∀ x x', v (x, 0) = v (x', 0))} := by
  let zeroT : C(T, I) := ContinuousMap.const _ 0
  let oneT : C(T, I) := ContinuousMap.const _ 1
  let c : C(T, I) := ContinuousMap.const _ halfClock
  let g₀ := transportLift A (rail B oneT zeroT) c
    (fun x => (hA x).trans (rail_zero B oneT zeroT x).symm)
    (fun _ => halfClock_ne_zero) (fun _ h => (halfClock_ne_one h).elim)
  have hg (x : T) : (g₀.1 x).1.2 1 = y :=
    (transport_at_end _ _ _ _ _ _ x).trans ((rail_one _ _ _ x).trans (hB x))
  let g : C(T, HomotopyFibre f y) := ⟨fun x => ⟨(g₀.1 x).1, (g₀.1 x).2, hg x⟩,
    (continuous_subtype_val.comp g₀.1.continuous).subtype_mk (fun x => ⟨(g₀.1 x).2, hg x⟩)⟩
  let w := Classical.choose (hNull g)
  let H := (Classical.choose_spec (hNull g)).some
  let B' : C((T × I) × I, Y) :=
    B.comp ⟨fun p => (p.1.1, p.2), (continuous_fst.comp continuous_fst).prodMk continuous_snd⟩
  let z : C(T × I, I) := ContinuousMap.const _ 0
  let o : C(T × I, I) := ContinuousMap.const _ 1
  let r : C(T × I, I) := ContinuousMap.snd
  let lo : C(T × I, I) := ⟨fun p => clockFirst halfClock p.2,
    continuous_clockFirst.comp (continuous_const.prodMk continuous_snd)⟩
  let hi : C(T × I, I) := ⟨fun p => clockSecond halfClock p.2,
    continuous_clockSecond.comp (continuous_const.prodMk continuous_snd)⟩
  let ic : C(T × I, I) := ⟨fun p => unitInterval.symm (lo p),
    unitInterval.continuous_symm.comp lo.continuous⟩
  have hic (x : T × I) : ic x ≠ 0 := by
    intro h
    have e := congrArg Subtype.val h
    change 1 - (1 / 2 : ℝ) * (x.2 : ℝ) = 0 at e
    linarith [x.2.2.2]
  have hhi (x : T × I) : hi x ≠ 0 := by
    intro h
    have e := congrArg Subtype.val h
    change (1 / 2 : ℝ) + (1 - 1 / 2) * (x.2 : ℝ) = 0 at e
    linarith [x.2.2.1]
  let aI : C(T × I, PathTotal f) :=
    dropFibre.comp (H.toContinuousMap.comp ⟨fun p => (unitInterval.symm p.2, p.1),
      (unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst⟩)
  let vI := transportLift aI (rail B' z lo) ic (fun p => by
    rw [rail_zero]
    exact (H (unitInterval.symm p.2, p.1)).2.2.trans (hB p.1).symm)
    hic (fun p hp t => by
      have e := congrArg Subtype.val hp
      change 1 - (lo p : ℝ) = 1 at e
      have hl : lo p = 0 := Subtype.ext (by change (lo p : ℝ) = 0; linarith)
      rw [rail_constant B' z lo p (by exact hl.symm), rail_zero])
  let aO : C(T × I, PathTotal f) := A.comp ContinuousMap.fst
  let back := transportLift aO (rail B' o r) hi (fun p => by
    rw [rail_zero]
    exact hA p.1)
    hhi (fun p hp t => by
      have hr := clockSecond_half_eq_one p.2 hp
      rw [rail_constant B' o r p hr.symm, rail_zero])
  let vO := transportLift back.1 (rail B' r hi) hi (fun p => by
    exact (transport_at_end _ _ _ _ _ _ p).trans
      ((rail_one B' o r p).trans (rail_zero B' r hi p).symm))
    hhi (fun p hp t => by
      have hr := clockSecond_half_eq_one p.2 hp
      have h : r p = hi p := hr.trans hp.symm
      rw [rail_constant B' r hi p h, rail_zero])
  have hMid (x : T) : back.1 (x, 0) = g₀.1 x := by
    apply transport_comp ((back.2.1 _).trans (g₀.2.1 _).symm) halfClock
    · intro t
      have e := back.2.2.1 (x, 0) t
      change (back.1 (x, 0)).1.2 (clockFirst (clockSecond halfClock 0) t) = (A x).1.2 t at e
      rw [clockSecond_zero] at e
      exact e.trans (g₀.2.2.1 x t).symm
    · intro t
      have e := back.2.2.2 (x, 0) t
      change (back.1 (x, 0)).1.2 (clockSecond (clockSecond halfClock 0) t) =
        rail B oneT zeroT (x, t) at e
      rw [clockSecond_zero] at e
      exact e.trans (g₀.2.2.2 x t).symm
  have hI (x : T) : aI (x, 1) = g₀.1 x := by
    change dropFibre (H (unitInterval.symm 1, x)) = g₀.1 x
    rw [unitInterval.symm_one]
    exact congrArg dropFibre (H.map_zero_left x)
  have hc (p : T) : ic (p, 1) = halfClock := by
    apply Subtype.ext
    norm_num [ic, lo, clockFirst, unitInterval.symm, halfClock]
  have hSeam (x : T) : vI.1 (x, 1) = vO.1 (x, 0) := by
    apply transport_comp ((vI.2.1 _).trans ((congrArg (fun v : PathTotal f => v.1.1) ((hI x).trans
      (hMid x).symm)).trans (vO.2.1 _).symm)) halfClock
    · intro t
      have e := (vI.2.2.1 (x, 1) t).trans (congrArg (fun v : PathTotal f => v.1.2 t)
        ((hI x).trans (hMid x).symm))
      have e' := vO.2.2.1 (x, 0) t
      change (vO.1 (x, 0)).1.2 (clockFirst (clockSecond halfClock 0) t) =
        (back.1 (x, 0)).1.2 t at e'
      rw [hc x] at e
      rw [clockSecond_zero] at e'
      exact e.trans e'.symm
    · intro t
      have e := vI.2.2.2 (x, 1) t
      have e' := vO.2.2.2 (x, 0) t
      change (vO.1 (x, 0)).1.2 (clockSecond (clockSecond halfClock 0) t) =
        rail B' r hi ((x, 0), t) at e'
      rw [hc x] at e
      rw [clockSecond_zero] at e'
      refine (e.trans ?_).trans e'.symm
      apply congrArg (fun u : I => B (x, u))
      apply Subtype.ext
      change (1 - (t : ℝ)) * 0 + t * (clockFirst halfClock 1 : ℝ) =
        (1 - (t : ℝ)) * 0 + t * (clockSecond halfClock 0 : ℝ)
      rw [clockFirst_one, clockSecond_zero]
  let v := splitJoin c vI.1 vO.1 hSeam
    (fun _ h => (halfClock_ne_zero h).elim) (fun _ h => (halfClock_ne_one h).elim)
  refine ⟨v.1, ?_, ?_, ?_⟩
  · intro x t
    obtain ⟨p, hp⟩ := clocks_surj c (x, t)
    rcases p with ⟨x', r'⟩ | ⟨x', r'⟩
    · have ex : x' = x := congrArg Prod.fst hp
      subst x'
      have et : clockFirst halfClock r' = t := congrArg Prod.snd hp
      have ev := v.2.1 x r'
      change v.1 (x, clockFirst halfClock r') = vI.1 (x, r') at ev
      rw [et] at ev
      rw [ev]
      exact (transport_at_end _ _ _ _ _ _ (x, r')).trans
        ((rail_one _ _ _ (x, r')).trans (congrArg (fun u : I => B (x, u)) et))
    · have ex : x' = x := congrArg Prod.fst hp
      subst x'
      have et : clockSecond halfClock r' = t := congrArg Prod.snd hp
      have ev := v.2.2 x r'
      change v.1 (x, clockSecond halfClock r') = vO.1 (x, r') at ev
      rw [et] at ev
      rw [ev]
      exact (transport_at_end _ _ _ _ _ _ (x, r')).trans
        ((rail_one _ _ _ (x, r')).trans (congrArg (fun u : I => B (x, u)) et))
  · intro x
    have ev := v.2.2 x 1
    change v.1 (x, clockSecond halfClock 1) = vO.1 (x, 1) at ev
    rw [clockSecond_one] at ev
    have h : hi (x, 1) = 1 := clockSecond_one halfClock
    exact ev.trans ((transport_at_one _ _ hi _ _ _ (x, 1) h).trans
      (transport_at_one aO _ hi _ _ _ (x, 1) h))
  · have e (x : T) : v.1 (x, 0) = dropFibre w := by
      have ev := v.2.1 x 0
      change v.1 (x, clockFirst halfClock 0) = vI.1 (x, 0) at ev
      rw [clockFirst_zero] at ev
      have h : ic (x, 0) = 1 := by
        change unitInterval.symm (clockFirst halfClock 0) = 1
        rw [clockFirst_zero, unitInterval.symm_zero]
      refine ev.trans ((transport_at_one _ _ _ _ _ _ (x, 0) h).trans ?_)
      change dropFibre (H (unitInterval.symm 0, x)) = dropFibre w
      rw [unitInterval.symm_zero]
      exact congrArg dropFibre (H.map_one_left x)
    intro x x'
    exact (e x).trans (e x').symm

private theorem singMap_postcomp {Z W : TopCat.{u}} {d : ℕ}
    (a : SSet.stdSimplex.obj ⦋d⦌ ⟶ TopCat.toSSet.obj Z) (p : Z ⟶ W)
    (x : Simplex d) : singMap (a ≫ TopCat.toSSet.map p) x = p (singMap a x) := by
  unfold singMap
  rw [SSet.yonedaEquiv_comp]
  rfl

private theorem singMap_inj {Z : TopCat.{u}} {d : ℕ}
    {a b : SSet.stdSimplex.obj ⦋d⦌ ⟶ TopCat.toSSet.obj Z}
    (h : singMap a = singMap b) : a = b :=
  SSet.yonedaEquiv.injective ((Z.toSSetObjEquiv _).injective h)

private theorem pathEnd_boundaryLift {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (hf : ∀ y : Y, IsNConnected n (HomotopyFibre f y)) (d : ℕ) (hd : d ≤ n + 1) :
    HasLiftingProperty (SSet.boundary.{u} d).ι (TopCat.toSSet.map (pathEnd f)) := by
  cases d with
  | zero => exact pathEnd_boundaryLift_zero f n hf
  | succ d =>
    refine ⟨fun {a} {b} sq => ?_⟩
    obtain ⟨h, hh⟩ := simplex_ball (show 0 < d + 1 by omega)
    let e : C(Sphere (d + 1), Ball (d + 1)) :=
      ⟨fun x => ⟨x.val, Metric.sphere_subset_closedBall x.2⟩,
        continuous_subtype_val.subtype_mk _⟩
    let i : C(Sphere (d + 1), SimplexBoundary (d + 1)) :=
      ⟨fun x => ⟨h.symm (e x), (hh _).2 (by simpa [e] using x.2)⟩,
        (h.symm.continuous.comp e.continuous).subtype_mk _⟩
    let A := glueBoundary a
    have hA (x : SimplexBoundary (d + 1)) : pathEnd f (A.1 x) = singMap b x.val := by
      obtain ⟨j, hj⟩ := x.2
      obtain ⟨z, hz⟩ := geomFace_surj j x.val hj
      have hx : x = ⟨geomFace j z, j, geomFace_zero j z⟩ := Subtype.ext hz.symm
      have eq := congrArg (fun p => SSet.boundary.ι j ≫ p) sq.w
      simp only [Category.assoc, SSet.boundary.ι_ι_assoc] at eq
      rw [hx, A.2, ← singMap_postcomp, Category.assoc, eq, singMap_face]
    let B := (singMap b).comp ((⟨h.symm, h.symm.continuous⟩ : C(Ball (d + 1), Simplex (d + 1))).comp (ballRadial (d + 1)))
    let y := singMap b (h.symm ⟨0, mem_ball_zero.mpr (by simp)⟩)
    have hB (x : Sphere (d + 1)) : B (x, 0) = y := by
      change singMap b (h.symm (ballRadial (d + 1) (x, 0))) = _
      rw [ballRadial_zero]
    have hA' (x : Sphere (d + 1)) : ((A.1.comp i) x).1.2 1 = B (x, 1) := by
      have he : ballRadial (d + 1) (x, 1) = e x :=
        Subtype.ext (ballRadial_one x)
      exact (hA (i x)).trans (congrArg (fun p => singMap b (h.symm p)) he.symm)
    have hNull (g : C(Sphere (d + 1), HomotopyFibre f y)) :
        ∃ w, g.Homotopic (ContinuousMap.const _ w) := by
      by_cases hd₀ : d = 0
      · subst d
        letI : PathConnectedSpace (HomotopyFibre f y) := (hf y).1
        exact sphere_zero_nullhomotopic g
      · exact sphere_nullhomotopic d (by omega) ((hf y).2 d (by omega) (by omega)) g
    let v := coneLift B y hB (A.1.comp i) hA' hNull
    have hR : IsQuotientMap (ballRadial (d + 1)) :=
      .of_surjective_continuous (ballRadial_surj (by omega)) (ballRadial _).continuous
    have hv : FactorsThrough v.1 (ballRadial (d + 1)) := by
      rintro ⟨x, s⟩ ⟨x', s'⟩ he
      rcases ballRadial_fibre he with he' | ⟨hs, hs'⟩
      · exact congrArg v.1 he'
      · change s = 0 at hs
        change s' = 0 at hs'
        subst s
        subst s'
        exact v.2.2.2 x x'
    let C := (hR.lift v.1 hv).comp (⟨h, h.continuous⟩ : C(Simplex (d + 1), Ball (d + 1)))
    have hc (x : Sphere (d + 1) × I) :
        C (h.symm (ballRadial _ x)) = v.1 x := by
      have he := DFunLike.congr_fun (hR.lift_comp v.1 hv) x
      change (hR.lift v.1 hv) (h (h.symm (ballRadial _ x))) = v.1 x
      rw [h.apply_symm_apply]
      exact he
    let c : SSet.stdSimplex.obj ⦋d + 1⦌ ⟶ TopCat.toSSet.obj (TopCat.of (PathTotal f)) :=
      SSet.yonedaEquiv.symm ((TopCat.toSSetObjEquiv _ _).symm C)
    have hc' : singMap c = C := by simp [singMap, c]
    refine CommSq.HasLift.mk' ⟨c, ?_, ?_⟩
    · apply SSet.boundary.hom_ext
      intro j
      rw [SSet.boundary.ι_ι_assoc]
      apply singMap_inj
      apply DFunLike.ext
      intro z
      rw [singMap_face, hc']
      let w : SimplexBoundary (d + 1) := ⟨geomFace j z, j, geomFace_zero j z⟩
      let x : Sphere (d + 1) := ⟨(h w.val).val, (hh w.val).1 w.2⟩
      have hx : ballRadial (d + 1) (x, 1) = h w.val :=
        Subtype.ext (ballRadial_one x)
      have hw : i x = w := Subtype.ext (h.symm_apply_apply w.val)
      have he := hc (x, 1)
      rw [hx, h.symm_apply_apply] at he
      exact he.trans ((v.2.2.1 x).trans ((congrArg A.1 hw).trans (A.2 j z)))
    · apply singMap_inj
      ext z
      rw [singMap_postcomp, hc']
      obtain ⟨⟨x, t⟩, he⟩ := ballRadial_surj (show 0 < d + 1 by omega) (h z)
      have hz : h.symm (ballRadial _ (x, t)) = z := by rw [he, h.symm_apply_apply]
      rw [← hz, hc]
      exact v.2.1 x t

theorem OMA.solution : type_of% @OMA.S_mo_333508.main := by
  intro X Y f n hf k hk
  have he : IsIso ((singularCohomology k).map (pathEnd f).op) := by
    change IsIso ((SSet.coho k).map (TopCat.toSSet.map (pathEnd f)).op)
    exact SSet.coho_iso_of_boundaryLifts _ k
      (fun d hd => pathEnd_boundaryLift f n hf d (by omega))
  haveI := pathSection_iso f k
  rw [← pathSection_end f, op_comp, Functor.map_comp]
  infer_instance
