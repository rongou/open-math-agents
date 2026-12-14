import OMAStatements.S_mo_124559

-- Crux: For every universe u, every X Y Z : Scheme.{u}, and every
-- f : X ⟶ Y and g : Y ⟶ Z, the homomorphisms satisfy
-- picardPullback (f ≫ g) = picardPullback g ≫ picardPullback f.

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry TopologicalSpace Opposite OMA.S_mo_124559

universe u w

noncomputable section

section Ext

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasExt.{w} C] [HasExt.{w} D] [HasExt.{w} E] [EnoughInjectives C]

private abbrev injectiveSequence (B : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι B) (cokernel.π (Injective.ι B)) (cokernel.condition _)

private lemma injectiveSequence_exact (B : C) : (injectiveSequence B).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι B))
  mono_f := inferInstanceAs (Mono (Injective.ι B))
  epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι B)))

private lemma ext_one_rep {A B : C} (e : Ext.{w} A B 1) :
    ∃ a : A ⟶ (injectiveSequence B).X₃,
      (Ext.mk₀ a).comp (injectiveSequence_exact B).extClass (zero_add 1) = e := by
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ A (injectiveSequence_exact B) e
    (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  exact ⟨a, hx⟩

variable {F F' : C ⥤ D} {G : D ⥤ E}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private lemma ext_one_map_naturality (t : F ⟶ F') {A B : C} (e : Ext.{w} A B 1) :
    (e.mapExactFunctor F).comp (Ext.mk₀ (t.app B)) (add_zero 1) =
      (Ext.mk₀ (t.app A)).comp (e.mapExactFunctor F') (zero_add 1) := by
  obtain ⟨a, rfl⟩ := ext_one_rep e
  let S := injectiveSequence B
  have hS := injectiveSequence_exact B
  have h := ShortComplex.ShortExact.extClass_naturality
    (hS.map_of_exact F) (hS.map_of_exact F') (S.mapNatTrans t)
  change (hS.map_of_exact F).extClass.comp (Ext.mk₀ (t.app B)) (add_zero 1) =
    (Ext.mk₀ (t.app S.X₃)).comp (hS.map_of_exact F').extClass (zero_add 1) at h
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
  refine (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (F.map a))
    (hS.map_of_exact F).extClass (Ext.mk₀ (t.app B)) (zero_add 1)).trans ?_
  refine (congrArg (fun e => (Ext.mk₀ (F.map a)).comp e (zero_add 1)) h).trans ?_
  refine (Ext.mk₀_comp_mk₀_assoc (F.map a) (t.app S.X₃) (hS.map_of_exact F').extClass).trans ?_
  refine (congrArg (fun m => (Ext.mk₀ m).comp (hS.map_of_exact F').extClass (zero_add 1))
    (t.naturality a)).trans ?_
  exact (Ext.mk₀_comp_mk₀_assoc (t.app A) (F'.map a) (hS.map_of_exact F').extClass).symm

private lemma ext_one_map_comp {A B : C} (e : Ext.{w} A B 1) :
    e.mapExactFunctor (F ⋙ G) = (e.mapExactFunctor F).mapExactFunctor G := by
  obtain ⟨a, rfl⟩ := ext_one_rep e
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
  erw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
  rfl

private lemma ext_one_map_id {A B : C} (e : Ext.{w} A B 1) :
    e.mapExactFunctor (𝟭 C) = e := by
  obtain ⟨a, rfl⟩ := ext_one_rep e
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass]
  rfl

private def ext_one_transport {A B : C} {P Q : D} (e : Ext.{w} A B 1)
    (c : P ⟶ F.obj A) (b : F.obj B ⟶ Q) : Ext.{w} P Q 1 :=
  ((Ext.mk₀ c).comp (e.mapExactFunctor F) (zero_add 1)).comp (Ext.mk₀ b) (add_zero 1)

private lemma ext_one_transport_comp {H : C ⥤ E}
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (t : H ⟶ F ⋙ G) {A B : C} {M N : D} {P Q : E} (e : Ext.{w} A B 1)
    (c : P ⟶ H.obj A) (b : H.obj B ⟶ Q)
    (cF : M ⟶ F.obj A) (bF : F.obj B ⟶ N)
    (cG : P ⟶ G.obj M) (bG : G.obj N ⟶ Q)
    (hc : c ≫ t.app A = cG ≫ G.map cF) (hb : b = t.app B ≫ G.map bF ≫ bG) :
    ext_one_transport (F := H) e c b =
      ext_one_transport (F := G) (ext_one_transport (F := F) e cF bF) cG bG := by
  simp only [ext_one_transport, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀]
  rw [← hc, ← ext_one_map_comp (F := F) (G := G) e, hb,
    ← Ext.mk₀_comp_mk₀ c, ← Ext.mk₀_comp_mk₀ (t.app B),
    ← Ext.comp_assoc_of_second_deg_zero (e.mapExactFunctor H) (Ext.mk₀ (t.app B))
      (Ext.mk₀ (G.map bF ≫ bG)),
    ext_one_map_naturality t e, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_second_deg_zero]

end Ext

private abbrev ASheaf (X : Scheme.{u}) := TopCat.Sheaf AddCommGrpCat.{u} (X : TopCat)

private abbrev sheafPull {X Y : Scheme.{u}} (f : X ⟶ Y) : ASheaf Y ⥤ ASheaf X :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base

private abbrev sheafPush {X Y : Scheme.{u}} (f : X ⟶ Y) : ASheaf X ⥤ ASheaf Y :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.base

private abbrev sheafAdj {X Y : Scheme.{u}} (f : X ⟶ Y) :
    sheafPull f ⊣ sheafPush f :=
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f.base

private instance sheafPull_additive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (sheafPull f).Additive :=
  Functor.additive_of_preserves_binary_products _

private def sheafPullComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    sheafPull (f ≫ g) ≅ sheafPull g ⋙ sheafPull f :=
  (sheafAdj (f ≫ g)).leftAdjointUniq ((sheafAdj g).comp (sheafAdj f))

private def sheafPullId (X : Scheme.{u}) : sheafPull (𝟙 X) ≅ 𝟭 (ASheaf X) :=
  (sheafAdj (𝟙 X)).leftAdjointUniq Adjunction.id

private lemma leftAdjointUniq_comp_homEquiv {C D : Type*} [Category* C] [Category* D]
    {F F' : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) (b : F' ⊣ G)
    {P : C} {M : D} (k : F'.obj P ⟶ M) :
    a.homEquiv _ _ ((a.leftAdjointUniq b).hom.app P ≫ k) = b.homEquiv _ _ k := by
  rw [a.homEquiv_naturality_right, a.homEquiv_leftAdjointUniq_hom_app, b.homEquiv_unit]

private abbrev integerAdj (X : Scheme.{u}) :=
  constantSheafAdj (Opens.grothendieckTopology (X : TopCat))
    AddCommGrpCat.{u} (isTerminalTop (α := Opens (X : TopCat)))

private abbrev integerGroup : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift ℤ)

private abbrev generator (X : Scheme.{u}) :
    integerGroup.{u} ⟶ (constantIntegers X).obj.obj (op ⊤) :=
  (integerAdj X).unit.app integerGroup

private lemma constantPullback_generator {X Y : Scheme.{u}} (f : X ⟶ Y) :
    generator X ≫ (constantPullback f).hom.app (op ⊤) =
      generator Y ≫ ((sheafAdj f).unit.app (constantIntegers Y)).hom.app (op ⊤) := by
  refine (Adjunction.homEquiv_unit (adj := integerAdj X) (f := constantPullback f)).symm.trans ?_
  unfold constantPullback
  rw [Equiv.apply_symm_apply]
  let P := ((sheafPull f).obj (constantIntegers Y)).obj
  change (generator Y ≫ ((sheafAdj f).unit.app (constantIntegers Y)).hom.app (op ⊤)) ≫
    P.map (𝟙 (op ⊤)) = _
  exact (congrArg (_ ≫ ·) (P.map_id (op ⊤))).trans (Category.comp_id _)

private lemma constantPullback_test {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : ASheaf X} (a : (sheafPull f).obj (constantIntegers Y) ⟶ M) :
    (integerAdj X).homEquiv integerGroup M (constantPullback f ≫ a) =
      generator Y ≫ ((sheafAdj f).homEquiv _ _ a).hom.app (op ⊤) := by
  refine ((integerAdj X).homEquiv_unit _ _ (constantPullback f ≫ a)).trans ?_
  refine (Category.assoc (generator X) ((constantPullback f).hom.app (op ⊤))
    (a.hom.app (op ⊤))).symm.trans ?_
  refine (congrArg (· ≫ a.hom.app (op ⊤)) (constantPullback_generator f)).trans ?_
  refine (Category.assoc (generator Y) (((sheafAdj f).unit.app (constantIntegers Y)).hom.app (op ⊤))
    (a.hom.app (op ⊤))).trans ?_
  exact congrArg (fun m => generator Y ≫ m.hom.app (op ⊤))
    ((Adjunction.homEquiv_unit (adj := sheafAdj f) (f := a)).symm)

private lemma constant_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    constantPullback (f ≫ g) ≫ (sheafPullComp f g).hom.app (constantIntegers Z) =
      constantPullback f ≫ (sheafPull f).map (constantPullback g) := by
  apply ((integerAdj X).homEquiv integerGroup _).injective
  let k := (sheafPullComp f g).hom.app (constantIntegers Z)
  let η := (sheafAdj f).unit.app ((sheafPull g).obj (constantIntegers Z))
  have h₁ : (sheafAdj (f ≫ g)).homEquiv _ _ k =
      (sheafAdj g).unit.app (constantIntegers Z) ≫ (sheafPush g).map η :=
    ((sheafAdj (f ≫ g)).homEquiv_leftAdjointUniq_hom_app
      ((sheafAdj g).comp (sheafAdj f)) _).trans (Adjunction.comp_unit_app _ _ _)
  have h₂ : (sheafAdj f).homEquiv _ _ ((sheafPull f).map (constantPullback g)) =
      constantPullback g ≫ η :=
    (congrArg ((sheafAdj f).homEquiv _ _) (Category.comp_id _).symm).trans
      (((sheafAdj f).homEquiv_naturality_left (constantPullback g) (𝟙 _)).trans
        (congrArg (_ ≫ ·) ((sheafAdj f).homEquiv_id _)))
  refine (constantPullback_test (f ≫ g) k).trans ?_
  refine (congrArg (fun m => generator Z ≫ m.hom.app (op ⊤)) h₁).trans ?_
  refine (Category.assoc (generator Z) (((sheafAdj g).unit.app (constantIntegers Z)).hom.app (op ⊤))
    (η.hom.app (op ⊤))).symm.trans ?_
  refine (congrArg (· ≫ η.hom.app (op ⊤)) (constantPullback_generator g).symm).trans ?_
  refine (Category.assoc (generator Y) ((constantPullback g).hom.app (op ⊤))
    (η.hom.app (op ⊤))).trans ?_
  refine (congrArg (fun m => generator Y ≫ m.hom.app (op ⊤)) h₂.symm).trans ?_
  exact (constantPullback_test f ((sheafPull f).map (constantPullback g))).symm

private lemma constant_id (X : Scheme.{u}) :
    constantPullback (𝟙 X) ≫ (sheafPullId X).hom.app (constantIntegers X) = 𝟙 _ := by
  apply ((integerAdj X).homEquiv integerGroup _).injective
  let k := (sheafPullId X).hom.app (constantIntegers X)
  have h := (sheafAdj (𝟙 X)).homEquiv_leftAdjointUniq_hom_app Adjunction.id (constantIntegers X)
  exact (constantPullback_test (𝟙 X) k).trans
    ((congrArg (fun a => generator X ≫ a.hom.app (op ⊤)) h).trans
      (Adjunction.homEquiv_unit (adj := integerAdj X) (f := 𝟙 (constantIntegers X))).symm)

private abbrev unitsDirect {X Y : Scheme.{u}} (f : X ⟶ Y) :
    unitsSheaf Y ⟶ (sheafPush f).obj (unitsSheaf X) :=
  ⟨Functor.whiskerRight f.c unitsFunctor⟩

private lemma unitsPullback_homEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (sheafAdj f).homEquiv _ _ (unitsPullback f) = unitsDirect f :=
  Equiv.apply_symm_apply _ _

private lemma units_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    unitsPullback (f ≫ g) =
      (sheafPullComp f g).hom.app (unitsSheaf Z) ≫
        (sheafPull f).map (unitsPullback g) ≫ unitsPullback f := by
  apply ((sheafAdj (f ≫ g)).homEquiv _ _).injective
  let a := (sheafPull f).map (unitsPullback g) ≫ unitsPullback f
  have hf : (sheafAdj f).homEquiv _ _ a = unitsPullback g ≫ unitsDirect f :=
    ((sheafAdj f).homEquiv_naturality_left (unitsPullback g) (unitsPullback f)).trans
      (congrArg (_ ≫ ·) (unitsPullback_homEquiv f))
  have hg : (sheafAdj g).homEquiv _ _ (unitsPullback g ≫ unitsDirect f) =
      unitsDirect g ≫ (sheafPush g).map (unitsDirect f) :=
    ((sheafAdj g).homEquiv_naturality_right (unitsPullback g) (unitsDirect f)).trans
      (congrArg (· ≫ _) (unitsPullback_homEquiv g))
  have hd : unitsDirect (f ≫ g) = unitsDirect g ≫ (sheafPush g).map (unitsDirect f) := by
    apply Sheaf.homEquiv.injective
    apply NatTrans.ext
    funext U
    exact unitsFunctor.map_comp _ _
  refine (unitsPullback_homEquiv (f ≫ g)).trans (hd.trans (hg.symm.trans ?_))
  refine (congrArg ((sheafAdj g).homEquiv _ _) hf.symm).trans ?_
  refine (congrArg (fun e => e (unitsSheaf Z) (unitsSheaf X) a)
    (Adjunction.comp_homEquiv (sheafAdj g) (sheafAdj f))).symm.trans ?_
  exact (leftAdjointUniq_comp_homEquiv (sheafAdj (f ≫ g))
    ((sheafAdj g).comp (sheafAdj f)) a).symm

private lemma units_id (X : Scheme.{u}) :
    unitsPullback (𝟙 X) = (sheafPullId X).hom.app (unitsSheaf X) := by
  apply ((sheafAdj (𝟙 X)).homEquiv _ _).injective
  have hd : unitsDirect (𝟙 X) = 𝟙 (unitsSheaf X) := by
    apply Sheaf.homEquiv.injective
    apply NatTrans.ext
    funext U
    exact unitsFunctor.map_id _
  exact (unitsPullback_homEquiv (𝟙 X)).trans (hd.trans
    ((sheafAdj (𝟙 X)).homEquiv_leftAdjointUniq_hom_app Adjunction.id _).symm)

private lemma picardPullback_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : Ext.{u} (constantIntegers Y) (unitsSheaf Y) 1) :
    picardPullback f e =
      ((Ext.mk₀ (constantPullback f)).comp (e.mapExactFunctor (sheafPull f)) (zero_add 1)).comp
        (Ext.mk₀ (unitsPullback f)) (add_zero 1) :=
  rfl

private lemma picardPullback_transport {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : Ext.{u} (constantIntegers Y) (unitsSheaf Y) 1) :
    picardPullback f e =
      ext_one_transport (F := sheafPull f) e (constantPullback f) (unitsPullback f) :=
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1024 in
private lemma picardPullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    picardPullback (f ≫ g) = picardPullback g ≫ picardPullback f := by
  apply AddCommGrpCat.ext
  intro e
  change Ext.{u} (constantIntegers Z) (unitsSheaf Z) 1 at e
  change picardPullback (f ≫ g) e = picardPullback f (picardPullback g e)
  erw [picardPullback_transport (f ≫ g) e, picardPullback_transport f,
    picardPullback_transport g e]
  exact ext_one_transport_comp (F := sheafPull g) (G := sheafPull f)
    (H := sheafPull (f ≫ g)) (sheafPullComp f g).hom e
    (constantPullback (f ≫ g)) (unitsPullback (f ≫ g))
    (constantPullback g) (unitsPullback g) (constantPullback f) (unitsPullback f)
    (constant_comp f g) (units_comp f g)

set_option maxHeartbeats 800000 in
private lemma picardPullback_id (X : Scheme.{u}) : picardPullback (𝟙 X) = 𝟙 _ := by
  apply AddCommGrpCat.ext
  intro e
  change Ext.{u} (constantIntegers X) (unitsSheaf X) 1 at e
  change picardPullback (𝟙 X) e = e
  erw [picardPullback_apply]
  erw [units_id, Ext.comp_assoc_of_third_deg_zero, ext_one_map_naturality (sheafPullId X).hom e,
    ext_one_map_id e,
    Ext.mk₀_comp_mk₀_assoc, constant_id, Ext.mk₀_id_comp]

private lemma cokernel_eq_iff {A B : AddCommGrpCat.{u}} (a : A ⟶ B) (L M : B) :
    cokernel.π a L = cokernel.π a M ↔ ∃ N : A, L = M + a N := by
  let e := AddCommGrpCat.cokernelIsoQuotient a
  have h : cokernel.π a ≫ e.hom = AddCommGrpCat.ofHom (QuotientAddGroup.mk' a.hom.range) :=
    cokernel.π_desc _ _ _
  rw [← (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance |>.eq_iff]
  change (cokernel.π a ≫ e.hom) L = (cokernel.π a ≫ e.hom) M ↔ _
  rw [h]
  change ((L : B ⧸ a.hom.range) = (M : B ⧸ a.hom.range)) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change (∃ N : A, a N = L - M) ↔ _
  exact exists_congr fun N => eq_comm.trans (sub_eq_iff_eq_add.trans (by rw [add_comm]))

private lemma base_change_id {S X : Scheme.{u}} (f : X ⟶ S) (T : Over S) :
    baseChangeMap f (𝟙 T) = 𝟙 _ :=
  pullback.map_id

private lemma base_change_comp {S X : Scheme.{u}} (f : X ⟶ S)
    {T U V : Over S} (g : V ⟶ U) (h : U ⟶ T) :
    baseChangeMap f (g ≫ h) = baseChangeMap f g ≫ baseChangeMap f h := by
  symm
  simpa only [baseChangeMap, Category.id_comp, Over.comp_left] using
    (pullback.map_comp (f := f) (g := V.hom) (f' := f) (g' := U.hom)
      (f'' := f) (g'' := T.hom) (𝟙 X) (𝟙 X) g.left h.left (𝟙 S) (𝟙 S)
      (by simp) (by simp) (by simp) (by simp))

private lemma base_change_snd {S X : Scheme.{u}} (f : X ⟶ S) {T U : Over S}
    (g : U ⟶ T) :
    baseChangeMap f g ≫ pullback.snd f T.hom = pullback.snd f U.hom ≫ g.left :=
  pullback.lift_snd _ _ _

private abbrev projection {S X : Scheme.{u}} (f : X ⟶ S) (T : Over S) :=
  picardPullback (pullback.snd f T.hom)

private def picardSquares {S X : Scheme.{u}} (f : X ⟶ S) :
    (Over S)ᵒᵖ ⥤ Arrow AddCommGrpCat.{u} where
  obj T := Arrow.mk (projection f T.unop)
  map {T U} g := Arrow.homMk' (f := projection f T.unop) (g := projection f U.unop)
    (picardPullback g.unop.left) (picardPullback (baseChangeMap f g.unop))
      ((picardPullback_comp _ _).symm.trans
        ((congrArg picardPullback (base_change_snd f g.unop).symm).trans
          (picardPullback_comp _ _)))
  map_id T := by
    apply Arrow.hom_ext
    · exact picardPullback_id T.unop.left
    · exact (congrArg picardPullback (base_change_id f T.unop)).trans (picardPullback_id _)
  map_comp g h := by
    apply Arrow.hom_ext
    · exact picardPullback_comp h.unop.left g.unop.left
    · exact (congrArg picardPullback (base_change_comp f h.unop g.unop)).trans
        (picardPullback_comp _ _)

theorem OMA.solution : type_of% @OMA.S_mo_124559.main := by
  intro S X f
  refine ⟨picardSquares f ⋙ coker AddCommGrpCat,
    fun T => cokernel.π (projection f T), ?_, ?_⟩
  · intro T U g
    exact ((coker.π AddCommGrpCat).naturality ((picardSquares f).map g.op)).symm
  · intro T
    exact ⟨cokernel.condition (projection f T), ⟨cokernelIsCokernel (projection f T)⟩,
      cokernel_eq_iff (projection f T)⟩
