import OMAStatements.S_mo_340284

/- Crux. For every universe v, every simplicial commutative ring B of universe v,
and every pair K and M of simplicial B-modules of universe v, if the alternating
face complex of the underlying simplicial abelian group of K is exact in every
degree n : ℕ, and for every i : SimplexCategoryᵒᵖ the B_i-module M_i is projective,
then the alternating face complex of the underlying simplicial abelian group of
the degreewise tensor product K ⊗_B M is exact in every degree n : ℕ. -/

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open AlgebraicTopology MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v

namespace OMA.Mo340284

private abbrev Modules (B : SimplicialObject CommRingCat.{v}) :=
  PresheafOfModules.{v} (B ⋙ forget₂ CommRingCat RingCat)

private abbrev chains (B : SimplicialObject CommRingCat.{v}) :
    Modules B ⥤ ChainComplex Ab.{v} ℕ :=
  PresheafOfModules.toPresheaf _ ⋙ alternatingFaceMapComplex _

variable {B : SimplicialObject CommRingCat.{v}}

private lemma chains_shortExact (S : ShortComplex (Modules B))
    (h : ∀ i, (S.map (PresheafOfModules.evaluation (B ⋙ forget₂ CommRingCat RingCat) i)).ShortExact) :
    (S.map (chains B)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact (h (op ⦋n⦌)).map_of_exact (forget₂ (ModuleCat.{v} (B.obj (op ⦋n⦌))) Ab)

private def kernelSequence {L N : Modules B} (f : L ⟶ N) : ShortComplex (Modules B) :=
  ShortComplex.mk (kernel.ι f) f (kernel.condition f)

private theorem kernelSequence_shortExact {L N : Modules B} (f : L ⟶ N) [Epi f] :
    (kernelSequence f).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f))
    (inferInstanceAs (Mono (kernel.ι f))) ‹Epi f›

private instance tensorLeftAdditive (K : Modules B) : (tensorLeft K).Additive where
  map_add := by
    intro X Y f g
    ext1 i
    exact (tensorLeft (C := ModuleCat (B.obj i)) (K.obj i)).map_add (f := f.app i) (g := g.app i)

private instance tensorRightAdditive (M : Modules B) : (tensorRight M).Additive where
  map_add := by
    intro X Y f g
    ext1 i
    exact (tensorRight (C := ModuleCat (B.obj i)) (M.obj i)).map_add (f := f.app i) (g := g.app i)

private def evaluatedSplitting (S : ShortComplex (Modules B)) (hS : S.ShortExact)
    (i : SimplexCategoryᵒᵖ) (hP : Module.Projective (B.obj i) (S.X₃.obj i)) :
    (S.map (PresheafOfModules.evaluation (B ⋙ forget₂ CommRingCat RingCat) i)).Splitting := by
  let T := S.map (PresheafOfModules.evaluation (B ⋙ forget₂ CommRingCat RingCat) i)
  have hs := hS.map_of_exact (PresheafOfModules.evaluation (B ⋙ forget₂ CommRingCat RingCat) i)
  letI : Module.Projective ((B ⋙ forget₂ CommRingCat RingCat).obj i) T.X₃ := hP
  have hg : Function.Surjective T.g.hom := (ModuleCat.epi_iff_surjective _).1 hs.epi_g
  let h := T.g.hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  exact ShortComplex.Splitting.ofExactOfSection T hs.exact (ModuleCat.ofHom h.choose)
    (ModuleCat.hom_ext h.choose_spec) hs.mono_f

private theorem exactAt_third (S : ShortComplex (ChainComplex Ab.{v} ℕ)) (hS : S.ShortExact)
    (hM : S.X₂.Acyclic) (n : ℕ)
    (hL : ∀ j, n = j + 1 → S.X₁.ExactAt j) : S.X₃.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have hzero (i : ℕ) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hM i)
  cases n with
  | zero =>
    haveI := hS.epi_g
    haveI := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
    exact IsZero.of_epi (HomologicalComplex.homologyMap S.g 0) (hzero 0)
  | succ n =>
    apply (hS.homology_exact₃ (n + 1) n (by rfl)).isZero_X₂
    · exact (hzero (n + 1)).eq_of_src _ _
    · exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hL n rfl)).eq_of_tgt _ _

-- The free cover splits in each degree because the target is projective there.
-- Its kernel is again degreewise projective, so the homology sequence shifts the induction.
private theorem chains_tensor_acyclic_of_cover (K : Modules B)
    (cover : ∀ M : Modules B, ∃ (F : Modules B) (p : F ⟶ M), Epi p ∧
      (∀ i : SimplexCategoryᵒᵖ, Module.Projective (B.obj i) (F.obj i)) ∧
      ((chains B).obj (K ⊗ F)).Acyclic) :
    ∀ (n : ℕ) (M : Modules B),
      (∀ i : SimplexCategoryᵒᵖ, Module.Projective (B.obj i) (M.obj i)) →
      ((chains B).obj (K ⊗ M)).ExactAt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hM
    obtain ⟨F, p, hp, hF, hKF⟩ := cover M
    letI := hp
    let S := kernelSequence p
    have hS : S.ShortExact := kernelSequence_shortExact p
    have split (i : SimplexCategoryᵒᵖ) := evaluatedSplitting S hS i (hM i)
    have hker (i : SimplexCategoryᵒᵖ) : Module.Projective (B.obj i) (S.X₁.obj i) := by
      letI : Module.Projective (B.obj i) (S.X₂.obj i) := hF i
      exact Module.Projective.of_split (S.f.app i).hom (split i).r.hom
        (congrArg ModuleCat.Hom.hom (split i).f_r)
    let T := S.map (tensorLeft K)
    have hT : (T.map (chains B)).ShortExact := by
      apply chains_shortExact
      intro i
      exact ((split i).map (tensorLeft (C := ModuleCat (B.obj i)) (K.obj i))).shortExact
    exact exactAt_third _ hT hKF n fun j h ↦ ih j (by omega) _ hker

private theorem tensorRight_shortExact (S : ShortComplex (Modules B)) (hS : S.ShortExact)
    (M : Modules B) (hM : ∀ i : SimplexCategoryᵒᵖ, Module.Projective (B.obj i) (M.obj i)) :
    ((S.map (tensorRight M)).map (chains B)).ShortExact := by
  apply chains_shortExact
  intro i
  let T := S.map (PresheafOfModules.evaluation (B ⋙ forget₂ CommRingCat RingCat) i)
  have hT : T.ShortExact := hS.map_of_exact (PresheafOfModules.evaluation (B ⋙ forget₂ CommRingCat RingCat) i)
  letI : Module.Projective ((B ⋙ forget₂ CommRingCat RingCat).obj i) (M.obj i) := hM i
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact Module.Flat.rTensor_shortComplex_exact (M.obj i) T hT.exact
  · exact (ModuleCat.mono_iff_injective _).2
      (Module.Flat.rTensor_preserves_injective_linearMap T.f.hom
        ((ModuleCat.mono_iff_injective _).1 hT.mono_f))
  · exact (ModuleCat.epi_iff_surjective _).2
      (T.g.hom.rTensor_surjective (M.obj i) ((ModuleCat.epi_iff_surjective _).1 hT.epi_g))

private theorem quasiIso_quotient (S : ShortComplex (ChainComplex Ab.{v} ℕ)) (hS : S.ShortExact)
    (hL : S.X₁.Acyclic) : QuasiIso S.g := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let hzero (i : ℕ) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hL i)
  haveI : Mono (HomologicalComplex.homologyMap S.g n) :=
    (ShortComplex.exact_iff_mono _ ((hzero n).eq_of_src _ _)).1 (hS.homology_exact₂ n)
  haveI : Epi (HomologicalComplex.homologyMap S.g n) := by
    cases n with
    | zero =>
      haveI := hS.epi_g
      exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
    | succ n =>
      exact (ShortComplex.exact_iff_epi _ ((hzero n).eq_of_tgt _ _)).1
        (hS.homology_exact₃ (n + 1) n (by rfl))
  exact isIso_of_mono_of_epi _

-- This simplicial set is a coproduct of representable simplices.
private def simplexFamily {I : Type v} (shape : I → SimplexCategory) : SSet.{v} where
  obj i := Σ t : I, i.unop ⟶ shape t
  map f := ↾fun x ↦ ⟨x.1, f.unop ≫ x.2⟩
  map_id i := by
    apply ConcreteCategory.hom_ext
    intro x
    change (⟨x.1, (𝟙 i).unop ≫ x.2⟩ : Σ t : _, i.unop ⟶ shape t) = x
    simp
  map_comp {i j k} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change (⟨x.1, (f ≫ g).unop ≫ x.2⟩ : Σ t : I, k.unop ⟶ shape t) =
      ⟨x.1, g.unop ≫ f.unop ≫ x.2⟩
    simp

private def simplexProject {I : Type v} (shape : I → SimplexCategory) :
    simplexFamily shape ⟶ (Functor.const _).obj I where
  app _ := ↾Sigma.fst
  naturality _ _ _ := rfl

private def simplexInclude {I : Type v} (shape : I → SimplexCategory) :
    (Functor.const _).obj I ⟶ simplexFamily shape where
  app i := ↾fun t ↦ ⟨t, SimplexCategory.const i.unop (shape t) 0⟩
  naturality i j f := by
    ext t
    rfl

private def intervalMap {a b : SimplexCategory} (f : a ⟶ b)
    (t : Fin (a.len + 1) →o Fin 2) : a ⟶ b :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦ if t i = 0 then 0 else f.toOrderHom i
      monotone' := by
        intro i j hij
        have h := t.monotone hij
        dsimp
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact (hi (Fin.le_zero_iff.mp (hj ▸ h))).elim
        · exact f.toOrderHom.monotone hij }

private lemma intervalMap_comp {a b c : SimplexCategory} (g : a ⟶ b) (f : b ⟶ c)
    (t : Fin (b.len + 1) →o Fin 2) :
    g ≫ intervalMap f t = intervalMap (g ≫ f) (t.comp g.toOrderHom) := by
  ext i : 3
  rfl

-- Contract each simplex to its vertex zero, keeping the coproduct index fixed.
private def simplexHomotopy {I : Type v} (shape : I → SimplexCategory) :
    SSet.Homotopy (simplexProject shape ≫ simplexInclude shape) (𝟙 (simplexFamily shape)) where
  h :=
    { app := fun i ↦ ↾fun x ↦ ⟨x.1.1, intervalMap x.1.2 (SSet.stdSimplex.objEquiv x.2).toOrderHom⟩
      naturality := by
        intro i j f
        apply ConcreteCategory.hom_ext
        intro x
        change (⟨x.1.1, intervalMap (f.unop ≫ x.1.2)
          (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj ⦋1⦌).map f x.2)).toOrderHom⟩
            : (simplexFamily shape).obj j) =
          ⟨x.1.1, f.unop ≫ intervalMap x.1.2 (SSet.stdSimplex.objEquiv x.2).toOrderHom⟩
        rw [intervalMap_comp]
        rfl }
  h₀ := by
    ext i : 1
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨⟨n⟩⟩ := i
    change (⟨x.1, intervalMap x.2 _⟩ : Σ t : I, ⦋n⦌ ⟶ shape t) =
      ⟨x.1, SimplexCategory.const ⦋n⦌ (shape x.1) 0⟩
    apply congrArg (Sigma.mk x.1)
    ext k : 3
    rfl
  h₁ := by
    ext i : 1
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨⟨n⟩⟩ := i
    change (⟨x.1, intervalMap x.2 _⟩ : Σ t : I, ⦋n⦌ ⟶ shape t) = x
    rw [← Sigma.eta x]
    apply congrArg (Sigma.mk x.1)
    ext k : 3
    rfl
  rel := by
    ext i x
    exact x.1.2.elim

private def finsuppFunctor : Type v × Ab.{v} ⥤ Ab.{v} where
  obj X := AddCommGrpCat.of (X.1 →₀ X.2)
  map f := AddCommGrpCat.ofHom <|
    (Finsupp.mapDomain.addMonoidHom f.1).comp (Finsupp.mapRange.addMonoidHom f.2.hom)
  map_id X := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro i x
    simp
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro i x
    simp

private def productHomotopy {X Y : SSet.{v}} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) (Z : SimplicialObject Ab.{v}) :
    SimplicialObject.Homotopy (NatTrans.prod' f (𝟙 Z)) (NatTrans.prod' g (𝟙 Z)) := by
  let J := SimplicialObject.Homotopy.refl (𝟙 Z)
  exact
    { h := fun i ↦ CategoryTheory.Prod.mkHom (H.h i) (J.h i)
      h_zero_comp_δ_zero := fun n ↦ Prod.hom_ext (H.h_zero_comp_δ_zero n) (J.h_zero_comp_δ_zero n)
      h_last_comp_δ_last := fun n ↦ Prod.hom_ext (H.h_last_comp_δ_last n) (J.h_last_comp_δ_last n)
      h_succ_comp_δ_castSucc_of_lt := fun i j h ↦ Prod.hom_ext
        (H.h_succ_comp_δ_castSucc_of_lt i j h) (J.h_succ_comp_δ_castSucc_of_lt i j h)
      h_succ_comp_δ_castSucc_succ := fun j ↦ Prod.hom_ext
        (H.h_succ_comp_δ_castSucc_succ j) (J.h_succ_comp_δ_castSucc_succ j)
      h_castSucc_comp_δ_succ_of_lt := fun i j h ↦ Prod.hom_ext
        (H.h_castSucc_comp_δ_succ_of_lt i j h) (J.h_castSucc_comp_δ_succ_of_lt i j h)
      h_comp_σ_castSucc_of_le := fun i j h ↦ Prod.hom_ext
        (H.h_comp_σ_castSucc_of_le i j h) (J.h_comp_σ_castSucc_of_le i j h)
      h_comp_σ_succ_of_lt := fun i j h ↦ Prod.hom_ext
        (H.h_comp_σ_succ_of_lt i j h) (J.h_comp_σ_succ_of_lt i j h) }

private def finsuppFunctor_map_single {X Y : Type v × Ab.{v}} (f : X ⟶ Y)
    (i : X.1) (x : X.2) :
    finsuppFunctor.map f (Finsupp.single i x) = Finsupp.single (f.1 i) (f.2 x) := by
  change Finsupp.mapDomain f.1 (Finsupp.mapRange f.2.hom (map_zero _) (Finsupp.single i x)) = _
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]

private def coefficientFinsupp (I : Type v) : Ab.{v} ⥤ Ab.{v} where
  obj X := AddCommGrpCat.of (I →₀ X)
  map f := AddCommGrpCat.ofHom (Finsupp.mapRange.addMonoidHom f.hom)
  map_id _ := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro i x
    simp
  map_comp _ _ := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro i x
    simp

private instance coefficientFinsupp_additive (I : Type v) : (coefficientFinsupp I).Additive where
  map_add := by
    intro X Y f g
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro i x
    change Finsupp.mapRange (f.hom + g.hom) (map_zero _) (Finsupp.single i x) =
      Finsupp.mapRange f.hom (map_zero _) (Finsupp.single i x) +
        Finsupp.mapRange g.hom (map_zero _) (Finsupp.single i x)
    simp only [Finsupp.mapRange_single, AddMonoidHom.add_apply, Finsupp.single_add]

private lemma coefficientFinsupp_exact (I : Type v) (S : ShortComplex Ab.{v}) (hS : S.Exact) :
    (S.map (coefficientFinsupp I)).Exact := by
  rw [ShortComplex.ab_exact_iff_function_exact] at hS ⊢
  intro x
  let y : I →₀ S.X₂ := x
  change Finsupp.mapRange S.g.hom (map_zero _) y = 0 ↔
    y ∈ Set.range (Finsupp.mapRange S.f.hom (map_zero _))
  rw [Finsupp.range_mapRange]
  constructor
  · intro h i
    exact (hS (y i)).1 (DFunLike.congr_fun h i)
  · intro h
    exact Finsupp.ext fun i ↦ (hS (y i)).2 (h i)

private lemma constantFinsupp_acyclic (I : Type v) (Z : SimplicialObject Ab.{v})
    (hZ : ((alternatingFaceMapComplex _).obj Z).Acyclic) :
    ((alternatingFaceMapComplex _).obj (((Functor.const _).obj I).prod' Z ⋙ finsuppFunctor)).Acyclic := by
  have e : ((Functor.const _).obj I).prod' Z ⋙ finsuppFunctor ≅ Z ⋙ coefficientFinsupp I := by
    refine NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_
    intro i j f
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro t x
    change finsuppFunctor.map ((((Functor.const _).obj I).prod' Z).map f) (Finsupp.single t x) =
      Finsupp.mapRange (Z.map f).hom (map_zero _) (Finsupp.single t x)
    rw [finsuppFunctor_map_single, Finsupp.mapRange_single]
    rfl
  intro n
  apply HomologicalComplex.ExactAt.of_iso _ ((alternatingFaceMapComplex _).mapIso e.symm)
  change (((SimplicialObject.whiskering _ _).obj (coefficientFinsupp I) ⋙
    alternatingFaceMapComplex _).obj Z).ExactAt n
  rw [← map_alternatingFaceMapComplex (coefficientFinsupp I), HomologicalComplex.exactAt_iff]
  exact coefficientFinsupp_exact I _ ((HomologicalComplex.exactAt_iff _ _).1 (hZ n))

-- The homology identity factors through the direct sum of copies of the coefficient complex.
private lemma familyFinsupp_acyclic {I : Type v} (shape : I → SimplexCategory)
    (Z : SimplicialObject Ab.{v}) (hZ : ((alternatingFaceMapComplex _).obj Z).Acyclic) :
    ((alternatingFaceMapComplex _).obj ((simplexFamily shape).prod' Z ⋙ finsuppFunctor)).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  let H := (productHomotopy (simplexHomotopy shape).toSimplicialObjectHomotopy Z).whiskerRight
    finsuppFunctor
  let p := Functor.whiskerRight (NatTrans.prod' (simplexProject shape) (𝟙 Z)) finsuppFunctor
  let s := Functor.whiskerRight (NatTrans.prod' (simplexInclude shape) (𝟙 Z)) finsuppFunctor
  let F := alternatingFaceMapComplex Ab.{v} ⋙ HomologicalComplex.homologyFunctor Ab _ n
  have hp : p ≫ s = Functor.whiskerRight
      (NatTrans.prod' (simplexProject shape ≫ simplexInclude shape) (𝟙 Z)) finsuppFunctor := by
    ext i : 1
    change finsuppFunctor.map ((NatTrans.prod' (simplexProject shape) (𝟙 Z)).app i) ≫
      finsuppFunctor.map ((NatTrans.prod' (simplexInclude shape) (𝟙 Z)).app i) =
      finsuppFunctor.map ((NatTrans.prod' (simplexProject shape ≫ simplexInclude shape) (𝟙 Z)).app i)
    rw [← finsuppFunctor.map_comp]
    congr 1
  have hi : Functor.whiskerRight (NatTrans.prod' (𝟙 (simplexFamily shape)) (𝟙 Z))
      finsuppFunctor = 𝟙 _ := by
    ext i : 1
    exact finsuppFunctor.map_id _
  have h : F.map (p ≫ s) = F.map (𝟙 _) := by
    rw [hp, ← hi]
    exact H.map_homology_eq n
  have hz := (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (constantFinsupp_acyclic I Z hZ n)
  have hz' : F.map p = 0 := hz.eq_of_tgt _ _
  calc
    𝟙 _ = F.map (𝟙 _) := (F.map_id _).symm
    _ = F.map (p ≫ s) := h.symm
    _ = F.map p ≫ F.map s := F.map_comp _ _
    _ = 0 := by rw [hz', zero_comp]

private def freeTensorIso (K : Modules B) (X : SSet.{v}) :
    X.prod' K.presheaf ⋙ finsuppFunctor ≅
      (K ⊗ PresheafOfModules.freeObj X).presheaf := by
  classical
  let e (i : SimplexCategoryᵒᵖ) :=
    TensorProduct.finsuppScalarRight (B.obj i) (B.obj i) (K.obj i) (X.obj i)
  refine NatIso.ofComponents (fun i ↦ (e i).symm.toAddEquiv.toAddCommGrpIso) ?_
  intro i j f
  apply AddCommGrpCat.hom_ext
  apply Finsupp.addHom_ext
  intro t x
  change (e j).symm (finsuppFunctor.map ((X.prod' K.presheaf).map f) (Finsupp.single t x)) =
    (K ⊗ PresheafOfModules.freeObj X).map f ((e i).symm (Finsupp.single t x))
  rw [finsuppFunctor_map_single]
  let F : Modules B := PresheafOfModules.freeObj X
  have he (a : SimplexCategoryᵒᵖ) (y : X.obj a) (z : K.obj a) :
      (e a).symm (Finsupp.single y z) = z ⊗ₜ[B.obj a] (show F.obj a from ModuleCat.freeMk y) :=
    TensorProduct.finsuppScalarRight_symm_apply_single (R := B.obj a) (S := B.obj a) y z
  change (e j).symm (Finsupp.single (X.map f t) (K.map f x)) =
    (K ⊗ F).map f ((e i).symm (Finsupp.single t x))
  rw [he j (X.map f t) (K.map f x), he i t x]
  have hm : F.map f (show F.obj i from ModuleCat.freeMk t) =
      (show F.obj j from ModuleCat.freeMk (X.map f t)) :=
    ModuleCat.freeDesc_apply _ _
  change K.map f x ⊗ₜ[B.obj j] (show F.obj j from ModuleCat.freeMk (X.map f t)) =
    K.map f x ⊗ₜ[B.obj j] F.map f (show F.obj i from ModuleCat.freeMk t)
  rw [hm] <;> rfl

-- Use one representable simplex for every element in every degree of M.
private theorem freeCover (K M : Modules B) (hK : ((chains B).obj K).Acyclic) :
    ∃ (F : Modules B) (p : F ⟶ M), Epi p ∧
      (∀ i : SimplexCategoryᵒᵖ, Module.Projective (B.obj i) (F.obj i)) ∧
      ((chains B).obj (K ⊗ F)).Acyclic := by
  let I := Σ j : SimplexCategory, M.obj (op j)
  let shape : I → SimplexCategory := Sigma.fst
  let X := simplexFamily shape
  let F : Modules B := PresheafOfModules.freeObj X
  let φ : X ⟶ M.presheaf ⋙ forget _ :=
    { app := fun i ↦ ↾fun x ↦ M.map x.2.op x.1.2
      naturality := by
        intro i j f
        apply ConcreteCategory.hom_ext
        intro x
        change M.map (f.unop ≫ x.2).op x.1.2 = M.map f (M.map x.2.op x.1.2)
        rw [op_comp, Quiver.Hom.op_unop, PresheafOfModules.map_comp_apply] }
  let p : F ⟶ M := PresheafOfModules.freeObjDesc φ
  refine ⟨F, p, PresheafOfModules.epi_of_surjective (f := p) ?_, ?_, ?_⟩
  · intro i x
    refine ⟨ModuleCat.freeMk (⟨⟨i.unop, x⟩, 𝟙 _⟩ : X.obj i), ?_⟩
    change ModuleCat.freeDesc (φ.app i) (ModuleCat.freeMk _) = x
    calc
      _ = φ.app i (⟨⟨i.unop, x⟩, 𝟙 _⟩ : X.obj i) := ModuleCat.freeDesc_apply (φ.app i) _
      _ = _ := by
        change M.map (𝟙 i) x = x
        simp <;> rfl
  · intro i
    change Module.Projective (B.obj i) (X.obj i →₀ B.obj i)
    infer_instance
  · intro n
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    let G := alternatingFaceMapComplex Ab.{v} ⋙ HomologicalComplex.homologyFunctor Ab _ n
    exact IsZero.of_iso ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (familyFinsupp_acyclic shape K.presheaf hK n)) (G.mapIso (freeTensorIso K X)).symm

private theorem tensor_acyclic (B : SimplicialObject CommRingCat.{v}) (K M : Modules B)
    (hK : ((chains B).obj K).Acyclic)
    (hM : ∀ i : SimplexCategoryᵒᵖ, Module.Projective (B.obj i) (M.obj i)) :
    ((chains B).obj (K ⊗ M)).Acyclic :=
  fun n ↦ chains_tensor_acyclic_of_cover K (fun N ↦ freeCover K N hK) n M hM

private theorem tensor_quasiIso {K L : Modules B} (f : K ⟶ L) [Epi f]
    (hf : QuasiIso ((chains B).map f)) (M : Modules B)
    (hM : ∀ i : SimplexCategoryᵒᵖ, Module.Projective (B.obj i) (M.obj i)) :
    QuasiIso ((chains B).map (f ▷ M)) := by
  let S := kernelSequence f
  have hS : S.ShortExact := kernelSequence_shortExact f
  have hC : (S.map (chains B)).ShortExact := chains_shortExact S
    (fun i ↦ hS.map_of_exact (PresheafOfModules.evaluation (B ⋙ forget₂ CommRingCat RingCat) i))
  have hK := hC.acyclic_X₁ hf
  exact quasiIso_quotient _ (tensorRight_shortExact S hS M hM) (tensor_acyclic B _ M hK hM)

section Cotangent

open S_mo_340284

variable {R : Type u} [CommRing R] {A : CommAlgCat.{v} R}
  {P : SimplicialObject (CommAlgCat.{v} R)}

private abbrev rings (P : SimplicialObject (CommAlgCat.{v} R)) :=
  P ⋙ forget₂ (CommAlgCat R) CommRingCat

private theorem differential_smul {B C : CommAlgCat.{v} R} (f : B ⟶ C) (r : B)
    (x : Ω[B⁄R]) : differentialMap f (r • x) = f.hom r • differentialMap f x := by
  let l := (differentialMap f).toAddMonoidHom
  let a := l.comp (DistribSMul.toAddMonoidHom Ω[B⁄R] r)
  let b := (DistribSMul.toAddMonoidHom Ω[C⁄R] (f.hom r)).comp l
  change a x = b x
  apply DFunLike.congr_fun (differentialExt a b ?_)
  intro s y
  change differentialMap f (r • (s • KaehlerDifferential.D R B y)) =
    f.hom r • differentialMap f (s • KaehlerDifferential.D R B y)
  rw [smul_smul, differentialMap_smul_D, differentialMap_smul_D, map_mul, mul_smul]

private def differentialModule (P : SimplicialObject (CommAlgCat.{v} R)) : Modules (rings P) := by
  let Z := (P ⋙ differentials R) ⋙ forget₂ (ModuleCat.{v} R) Ab
  letI (i : SimplexCategoryᵒᵖ) : Module (((rings P) ⋙ forget₂ CommRingCat RingCat).obj i) (Z.obj i) :=
    inferInstanceAs (Module (P.obj i) Ω[P.obj i⁄R])
  exact PresheafOfModules.ofPresheaf Z (fun {_ _} f r x ↦ differential_smul (P.map f) r x)

private def differentialSemilinearWithFormula {B C : Type*} [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (f : B →ₐ[R] C) :
    {l : Ω[B⁄R] →ₛₗ[f.toRingHom] Ω[C⁄R] // ∀ b x : B,
      l (b • KaehlerDifferential.D R B x) = f b • KaehlerDifferential.D R C (f x)} := by
  let algebraBC : Algebra B C := f.toRingHom.toAlgebra
  letI := algebraBC
  have towerRBC : IsScalarTower R B C := IsScalarTower.of_algHom f
  letI := towerRBC
  let moduleB : Module B Ω[C⁄R] := Module.compHom _ f.toRingHom
  letI := moduleB
  have towerBC : IsScalarTower B C Ω[C⁄R] := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI := towerBC
  have towerRB : IsScalarTower R B Ω[C⁄R] := IsScalarTower.to₁₂₄ R B C Ω[C⁄R]
  let d := @Derivation.compAlgebraMap R B C Ω[C⁄R] _ _ _ _ _ _ moduleB _ _
    algebraBC towerRBC towerBC (KaehlerDifferential.D R C)
  let l := @Derivation.liftKaehlerDifferential R B _ _ _ Ω[C⁄R] _ _ moduleB towerRB d
  refine ⟨{ toFun := l, map_add' := l.map_add, map_smul' := l.map_smul }, ?_⟩
  intro b x
  change l (b • KaehlerDifferential.D R B x) = _
  rw [l.map_smul]
  have h := @Derivation.liftKaehlerDifferential_comp_D R B _ _ _ Ω[C⁄R] _ _ moduleB towerRB d x
  calc
    _ = b • d x := congrArg (fun z : Ω[C⁄R] ↦ b • z) h
    _ = _ := rfl

private theorem differential_projective {B : CommAlgCat.{v} R} {X : Type v}
    (e : MvPolynomial X R ≃ₐ[R] B) : Module.Projective B Ω[B⁄R] := by
  let f := differentialSemilinearWithFormula e.toAlgHom
  let g := differentialSemilinearWithFormula e.symm.toAlgHom
  let η : MvPolynomial X R ≃+* (B : Type v) := e.toRingEquiv
  letI : RingHomInvPair η.toRingHom η.symm.toRingHom := RingHomInvPair.of_ringEquiv η
  letI : RingHomInvPair η.symm.toRingHom η.toRingHom := RingHomInvPair.of_ringEquiv_symm η
  let ef : Ω[MvPolynomial X R⁄R] ≃ₛₗ[η.toRingHom] Ω[B⁄R] :=
    { toFun := f.val
      invFun := g.val
      left_inv := fun x ↦ by
        apply DFunLike.congr_fun (differentialExt
          (g.val.toAddMonoidHom.comp f.val.toAddMonoidHom) (AddMonoidHom.id _) ?_)
        intro b y
        change g.val (f.val (b • KaehlerDifferential.D _ _ y)) = _
        rw [f.property, g.property]
        simp
      right_inv := fun x ↦ by
        apply DFunLike.congr_fun (differentialExt
          (f.val.toAddMonoidHom.comp g.val.toAddMonoidHom) (AddMonoidHom.id _) ?_)
        intro b y
        change f.val (g.val (b • KaehlerDifferential.D _ _ y)) = _
        rw [g.property, f.property]
        simp
      map_add' := f.val.map_add
      map_smul' := f.val.map_smulₛₗ }
  letI : Module.Free B Ω[B⁄R] := Module.Free.of_equiv ef
  infer_instance

private abbrev ringAugmentation (ε : P ⟶ (Functor.const _).obj A) :
    (rings P ⋙ forget₂ CommRingCat RingCat) ⟶
      (((Functor.const _).obj (CommRingCat.of A)) ⋙ forget₂ CommRingCat RingCat) :=
  Functor.whiskerRight (Functor.whiskerRight ε (forget₂ (CommAlgCat R) CommRingCat))
    (forget₂ CommRingCat RingCat)

private abbrev augmentedModule (ε : P ⟶ (Functor.const _).obj A) : Modules (rings P) :=
  (PresheafOfModules.restrictScalars (ringAugmentation ε)).obj (PresheafOfModules.unit _)

private def moduleAugmentation (ε : P ⟶ (Functor.const _).obj A) :
    (𝟙_ (Modules (rings P))) ⟶ augmentedModule ε where
  app i := ModuleCat.ofHom (Y := (augmentedModule ε).obj i)
    { toFun := (ε.app i).hom
      map_add' := map_add _
      map_smul' := fun r x ↦ map_mul (ε.app i).hom r x }
  naturality := by
    intro i j f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h : P.map f ≫ ε.app j = ε.app i := by simpa using ε.naturality f
    exact congrArg (fun g : P.obj i ⟶ A ↦ g.hom x) h

private lemma augmentation_epi_zero {C : Type*} [Category* C] [Abelian C]
    {X : SimplicialObject C} {Y : C} (ε : X ⟶ (Functor.const _).obj Y)
    (hε : QuasiIso ((alternatingFaceMapComplex _).map ε)) :
    Epi (ε.app (op ⦋0⦌)) := by
  let K := (alternatingFaceMapComplex _).obj X
  let L := (alternatingFaceMapComplex _).obj ((Functor.const _).obj Y)
  let f : K ⟶ L := (alternatingFaceMapComplex _).map ε
  haveI : QuasiIso f := hε
  have hz : L.d 1 0 = 0 := by
    change (AlternatingFaceMapComplex.obj ((Functor.const _).obj Y)).d (0 + 1) 0 = 0
    rw [AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two]
    simp [SimplicialObject.δ]
  letI : IsIso (L.homologyπ 0) := L.isIso_homologyπ 1 0 (by simp) hz
  letI : Epi (HomologicalComplex.cyclesMap f 0) := by
    apply (epi_comp_iff_of_isIso _ (L.homologyπ 0)).1
    rw [← HomologicalComplex.homologyπ_naturality]
    infer_instance
  letI : IsIso (L.iCycles 0) := ChainComplex.isIso_iCycles₀ L
  exact epi_of_epi_fac (HomologicalComplex.cyclesMap_i f 0).symm

-- Surjectivity on H₀ gives surjectivity in degree zero. Degeneracies lift these preimages.
private theorem augmentation_surjective (ε : P ⟶ (Functor.const _).obj A)
    (hε : QuasiIso ((alternatingFaceMapComplex _).map
      (Functor.whiskerRight ε (underlyingModules R)))) (i : SimplexCategoryᵒᵖ) :
    Function.Surjective ((ε.app i).hom) := by
  let f : P ⋙ underlyingModules R ⟶ (Functor.const _).obj ((underlyingModules R).obj A) :=
    { app := fun i ↦ (underlyingModules R).map (ε.app i)
      naturality := (Functor.whiskerRight ε (underlyingModules R)).naturality }
  have hf : QuasiIso ((alternatingFaceMapComplex _).map f) := hε
  have h₀ := (ModuleCat.epi_iff_surjective (f.app (op ⦋0⦌))).1 (augmentation_epi_zero f hf)
  intro a
  obtain ⟨x, hx⟩ := h₀ a
  let t : op ⦋0⦌ ⟶ i := (SimplexCategory.const i.unop ⦋0⦌ 0).op
  refine ⟨(P.map t).hom x, ?_⟩
  have h : P.map t ≫ ε.app i = ε.app (op ⦋0⦌) := by simpa using ε.naturality t
  exact (congrArg (fun g : P.obj (op ⦋0⦌) ⟶ A ↦ g.hom x) h).trans hx

private def comparison (ε : P ⟶ (Functor.const _).obj A) :
    P ⋙ differentials R ⟶ baseChangedDifferentials ε where
  app i := by
    let B := P.obj i
    letI : Algebra B A := (ε.app i).hom.toRingHom.toAlgebra
    exact ModuleCat.ofHom (X := ((P ⋙ differentials R).obj i)) (Y := ((baseChangedDifferentials ε).obj i))
      { toFun := fun x ↦ (1 : A) ⊗ₜ[B] x
        map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
        map_smul' := fun r x ↦ by
          let z : Ω[B⁄R] := x
          change (1 : A) ⊗ₜ[B] (r • z) = ((algebraMap R A r) * 1) ⊗ₜ[B] z
          rw [← IsScalarTower.algebraMap_smul B r z, ← TensorProduct.smul_tmul]
          exact congrArg (fun a : A ↦ (a * 1) ⊗ₜ[B] z) ((ε.app i).hom.commutes r) }
  naturality := by
    intro i j f
    apply ModuleCat.hom_ext
    ext x
    letI : Algebra (P.obj i) A := (ε.app i).hom.toRingHom.toAlgebra
    letI : Algebra (P.obj j) A := (ε.app j).hom.toRingHom.toAlgebra
    have h : P.map f ≫ ε.app j = ε.app i := by simpa using ε.naturality f
    exact (baseChangedMap_tmul _ _ (P.map f) h 1 x).symm

private theorem alternating_quasiIso_congr {X Y X' Y' : SimplicialObject Ab.{v}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (l : X ≅ X') (r : Y ≅ Y')
    (h : l.hom ≫ g = f ≫ r.hom) :
    QuasiIso ((alternatingFaceMapComplex _).map f) ↔
      QuasiIso ((alternatingFaceMapComplex _).map g) := by
  let F := alternatingFaceMapComplex Ab.{v}
  have hw : F.map l.hom ≫ F.map g = F.map f ≫ F.map r.hom := by
    rw [← F.map_comp, ← F.map_comp, h]
  calc
    QuasiIso (F.map f) ↔ QuasiIso (F.map f ≫ F.map r.hom) := (quasiIso_iff_comp_right _ _).symm
    _ ↔ QuasiIso (F.map l.hom ≫ F.map g) := by rw [hw]
    _ ↔ QuasiIso (F.map g) := quasiIso_iff_comp_left _ _

private theorem moduleAugmentation_quasiIso (ε : P ⟶ (Functor.const _).obj A)
    (hε : QuasiIso ((alternatingFaceMapComplex _).map
      (Functor.whiskerRight (Functor.whiskerRight ε (underlyingModules R))
        (forget₂ (ModuleCat.{v} R) Ab)))) :
    QuasiIso ((chains (rings P)).map (moduleAugmentation ε)) := by
  let f := Functor.whiskerRight (Functor.whiskerRight ε (underlyingModules R))
    (forget₂ (ModuleCat.{v} R) Ab)
  let g := (PresheafOfModules.toPresheaf _).map (moduleAugmentation ε)
  let l : (P ⋙ underlyingModules R) ⋙ forget₂ (ModuleCat.{v} R) Ab ≅
      (𝟙_ (Modules (rings P))).presheaf :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro i j t
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)
  let r : (((Functor.const _).obj A) ⋙ underlyingModules R) ⋙ forget₂ (ModuleCat.{v} R) Ab ≅
      (augmentedModule ε).presheaf :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro i j t
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply AddCommGrpCat.hom_ext
    ext x
    rfl)
  change QuasiIso ((alternatingFaceMapComplex _).map g)
  apply (alternating_quasiIso_congr (f := f) (g := g) l r ?_).1 hε
  ext i : 1
  apply AddCommGrpCat.hom_ext
  ext x
  rfl

private theorem comparison_quasiIso (ε : P ⟶ (Functor.const _).obj A)
    (h : QuasiIso ((chains (rings P)).map (moduleAugmentation ε ▷ differentialModule P))) :
    QuasiIso ((alternatingFaceMapComplex _).map
      (Functor.whiskerRight (comparison ε) (forget₂ (ModuleCat.{v} R) Ab))) := by
  let M := differentialModule P
  let V := augmentedModule ε
  let U : Modules (rings P) := 𝟙_ _
  let F := PresheafOfModules.toPresheaf (rings P ⋙ forget₂ CommRingCat RingCat)
  let f := F.map (moduleAugmentation ε ▷ M)
  let g := Functor.whiskerRight (comparison ε) (forget₂ (ModuleCat.{v} R) Ab)
  let l : (P ⋙ differentials R) ⋙ forget₂ (ModuleCat.{v} R) Ab ≅ (U ⊗ M).presheaf :=
    (F.mapIso (λ_ M)).symm
  let r : (V ⊗ M).presheaf ≅ baseChangedDifferentials ε ⋙ forget₂ (ModuleCat.{v} R) Ab :=
    NatIso.ofComponents (fun i ↦ Iso.refl ((V ⊗ M).presheaf.obj i)) (by
      intro i j t
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro z
      have ht : P.map t ≫ ε.app j = ε.app i := by simpa using ε.naturality t
      change ((V ⊗ M).map t).hom z = (baseChangedMap _ _ (P.map t) ht) z
      letI : Algebra (P.obj i) A := (ε.app i).hom.toRingHom.toAlgebra
      letI : Algebra (P.obj j) A := (ε.app j).hom.toRingHom.toAlgebra
      induction z using TensorProduct.induction_on with
      | zero => exact ((V ⊗ M).map t).hom.map_zero.trans (map_zero _).symm
      | tmul a x => exact (baseChangedMap_tmul _ _ _ ht a x).symm
      | add x y hx hy =>
        exact (((V ⊗ M).map t).hom.map_add x y).trans
          ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm))
  change QuasiIso ((alternatingFaceMapComplex _).map g)
  apply (alternating_quasiIso_congr (f := g) (g := f) l r.symm ?_).2 h
  ext i : 1
  apply AddCommGrpCat.hom_ext
  ext x
  letI : Algebra (P.obj i) A := (ε.app i).hom.toRingHom.toAlgebra
  exact congrArg (fun a : A ↦ TensorProduct.tmul (P.obj i : Type v) a (show Ω[P.obj i⁄R] from x))
    ((ε.app i).hom.map_one)

end Cotangent

private theorem normalized_iff_alternating {C : Type*} [Category* C] [Abelian C]
    {X Y : SimplicialObject C} (f : X ⟶ Y) :
    QuasiIso ((normalizedMooreComplex C).map f) ↔
      QuasiIso ((alternatingFaceMapComplex C).map f) := by
  let eX := DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := X)
  let eY := DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := Y)
  letI := eX.quasiIso_hom
  letI := eY.quasiIso_hom
  have hc : (normalizedMooreComplex C).map f ≫ eY.hom =
      eX.hom ≫ (alternatingFaceMapComplex C).map f :=
    (inclusionOfMooreComplex C).naturality f
  rw [← quasiIso_iff_comp_right _ eY.hom, hc, quasiIso_iff_comp_left]

private theorem alternating_iff_forget {R : Type u} [CommRing R]
    {X Y : SimplicialObject (ModuleCat.{v} R)} (f : X ⟶ Y) :
    QuasiIso ((alternatingFaceMapComplex _).map f) ↔
      QuasiIso ((alternatingFaceMapComplex _).map
        (Functor.whiskerRight f (forget₂ (ModuleCat.{v} R) Ab))) := by
  let F := forget₂ (ModuleCat.{v} R) Ab
  have h := (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    ((alternatingFaceMapComplex _).map f) F).symm
  change QuasiIso ((alternatingFaceMapComplex _).map f) ↔
    QuasiIso ((((SimplicialObject.whiskering _ _).obj F) ⋙ alternatingFaceMapComplex _).map f)
  rw [← map_alternatingFaceMapComplex F]
  exact h

private theorem derived_iso_of_quasiIso {R : Type u} [CommRing R]
    {X Y : SimplicialObject (ModuleCat.{v} R)} (f : X ⟶ Y)
    (hf : QuasiIso ((normalizedMooreComplex _).map f)) :
    Nonempty (S_mo_340284.derivedObject X ≅ S_mo_340284.derivedObject Y) := by
  letI := HasDerivedCategory.standard (ModuleCat.{v} R)
  let g := HomologicalComplex.extendMap ((normalizedMooreComplex _).map f)
    (ComplexShape.embeddingUpIntLE 0)
  letI : QuasiIso g := (HomologicalComplex.quasiIso_extendMap_iff _ _).2 hf
  letI : IsIso (DerivedCategory.Q.map g) := (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{v} R) g).2 inferInstance
  let e := asIso (DerivedCategory.Q.map g)
  exact ⟨e⟩

end OMA.Mo340284

open OMA.Mo340284 in
theorem OMA.solution : type_of% @OMA.S_mo_340284.main := by
  intro R _ A P ε hP hε
  have hAlt := (normalized_iff_alternating _).1 hε
  have hAb := (alternating_iff_forget _).1 hAlt
  let f := moduleAugmentation ε
  let M := differentialModule P
  haveI : Epi f := PresheafOfModules.epi_of_surjective fun i ↦
    augmentation_surjective ε hAlt i
  have hM (i : SimplexCategoryᵒᵖ) : Module.Projective ((rings P).obj i) (M.obj i) := by
    obtain ⟨X, ⟨e⟩⟩ := hP i
    exact differential_projective e
  have hTensor := tensor_quasiIso f (moduleAugmentation_quasiIso ε hAb) M hM
  have hComparison := comparison_quasiIso ε hTensor
  exact derived_iso_of_quasiIso (comparison ε)
    ((normalized_iff_alternating _).2 ((alternating_iff_forget _).2 hComparison))
