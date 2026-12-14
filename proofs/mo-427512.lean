import OMAStatements.S_mo_427512
import Mathlib

-- Problem: mo-427512
-- Upstream: https://mathoverflow.net/questions/427512
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.MonoidalCategory
universe u


namespace OMA.Aux_mo_427512

open CategoryTheory.Limits OMA.S_mo_427512
open scoped Classical

universe v

variable {k G : Type v} [Field k] [Group G]

private noncomputable def gradedEquiv :
    GrVec k G ≌ (Discrete (Additive G) ⥤ ModuleCat.{v} k) :=
  piEquivalenceFunctorDiscrete _ _

omit [Group G] in
theorem gradedAbelian : Nonempty (Abelian (GrVec k G)) := by
  let e := gradedEquiv (k := k) (G := G)
  let : Preadditive (GrVec k G) := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  let : HasFiniteProducts (GrVec k G) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact ⟨abelianOfEquivalence e.functor⟩

theorem unitSimple : Simple (𝟙_ (ModuleCat.{v} k)) := by
  change Simple (ModuleCat.of k k)
  exact simple_iff_isSimpleModule.mpr
    (isSimpleModule_self_iff_isUnit.mpr ⟨inferInstance, fun _ h => isUnit_iff_ne_zero.mpr h⟩)

theorem lineZero (i j : Additive G) (h : j ≠ i) : IsZero (line k i j) := by
  classical
  have e : line k i j = ⊥_ (ModuleCat.{v} k) := if_neg h
  rw [e]
  exact (isZero_zero (ModuleCat.{v} k)).of_iso
    (initialIsInitial.uniqueUpToIso (isZero_zero (ModuleCat.{v} k)).isInitial)

noncomputable def lineAt (i : Additive G) : line k i i ≅ 𝟙_ (ModuleCat.{v} k) := by
  classical
  exact GradedObject.singleObjApplyIso i _

theorem lineSimple (i : Additive G) : Simple (line k i) := by
  classical
  let : Simple (𝟙_ (ModuleCat.{v} k)) := unitSimple
  let : Simple (line k i i) := Simple.of_iso (lineAt i)
  constructor
  intro Y f hf
  constructor
  · intro hi hz
    exact (Simple.not_isZero (line k i i))
      (IsZero.of_epi_eq_zero (f i) (congrFun hz i))
  · intro hn
    have hm (j : Additive G) : Mono (f j) := by
      let F := (gradedEquiv (k := k) (G := G)).functor
      have hF : Mono (F.map f) := inferInstance
      exact ((NatTrans.mono_iff_mono_app (F.map f)).mp hF) ⟨j⟩
    have hni : f i ≠ 0 := by
      intro hi
      apply hn
      apply GradedObject.hom_ext
      intro j
      by_cases hj : j = i
      · subst j
        exact hi
      · exact (lineZero i j hj).eq_zero_of_tgt (f j)
    let hj (j : Additive G) : IsIso (f j) := by
      by_cases hj : j = i
      · subst j
        exact isIso_of_mono_of_nonzero hni
      · have hz := lineZero (k := k) i j hj
        have hY := IsZero.of_mono (f j) hz
        rw [show f j = (hY.iso hz).hom from hY.eq_of_src _ _]
        infer_instance
    exact GradedObject.isIso_of_isIso_apply f

theorem simpleIsLine (X : GrVec k G) [Simple X] :
    ∃ i : Additive G, Nonempty (line k i ≅ X) := by
  classical
  have hex : ∃ i : Additive G, ¬ IsZero (X i) := by
    by_contra h
    push Not at h
    apply Simple.not_isZero X
    apply (IsZero.iff_id_eq_zero X).mpr
    exact GradedObject.hom_ext _ _ fun i => (IsZero.iff_id_eq_zero _).mp (h i)
  obtain ⟨i, hi⟩ := hex
  have : Nontrivial (X i) :=
    not_subsingleton_iff_nontrivial.mp (fun h => hi (ModuleCat.isZero_iff_subsingleton.mpr h))
  obtain ⟨x, hx⟩ := exists_ne (0 : X i)
  let a : (𝟙_ (ModuleCat.{v} k)) ⟶ X i := ModuleCat.ofHom (LinearMap.toSpanSingleton k (X i) x)
  have ha : a ≠ 0 := by
    intro e
    have he := congrArg (fun m : (𝟙_ (ModuleCat.{v} k)) ⟶ X i => m (1 : k)) e
    change LinearMap.toSpanSingleton k (X i) x (1 : k) = (0 : X i) at he
    exact hx ((LinearMap.toSpanSingleton_apply_one _ _ _).symm.trans he)
  let f : line k i ⟶ X := fun j =>
    if h : j = i then
      (eqToHom (congrArg (line k i) h)) ≫ (lineAt i).hom ≫ a ≫ eqToHom (congrArg X h.symm)
    else 0
  have hf : f ≠ 0 := by
    intro h
    have he : f i = 0 := congrFun h i
    have he' : (lineAt i).hom ≫ a = 0 := by simpa [f] using he
    exact ha ((cancel_epi (lineAt i).hom).mp (he'.trans (by simp)))
  let : Simple (𝟙_ (ModuleCat.{v} k)) := unitSimple
  have : Mono a := mono_of_nonzero_from_simple ha
  have : Mono f := by
    constructor
    intro W p q h
    apply GradedObject.hom_ext
    intro j
    by_cases hj : j = i
    · subst j
      have hfi : f i = (lineAt i).hom ≫ a := by simp [f]
      have he : p i ≫ f i = q i ≫ f i := congrFun h i
      rw [hfi] at he
      exact (cancel_mono ((lineAt i).hom ≫ a)).mp he
    · exact (lineZero i j hj).eq_of_tgt _ _
  have : IsIso f := isIso_of_mono_of_nonzero hf
  exact ⟨i, ⟨asIso f⟩⟩

theorem lineIndex {i j : Additive G} (e : line k i ≅ line k j) : i = j := by
  by_contra h
  let : Simple (𝟙_ (ModuleCat.{v} k)) := unitSimple
  have hz := ((GradedObject.eval i).mapIso e).isZero_iff.mpr (lineZero j i h)
  exact Simple.not_isZero _ ((lineAt (k := k) i).isZero_iff.mp hz)

private theorem tensorZero {A B : ModuleCat.{v} k} (h : IsZero A ∨ IsZero B) :
    IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id]
  rcases h with h | h
  · rw [(IsZero.iff_id_eq_zero _).mp h, MonoidalPreadditive.zero_tensor]
  · rw [(IsZero.iff_id_eq_zero _).mp h, MonoidalPreadditive.tensor_zero]

open GradedObject.Monoidal hiding tensorObj in
noncomputable def lineTensor (i j : Additive G) :
    line k i ⊗ line k j ≅ line k (i + j) := by
  classical
  let X := line k i
  let Y := line k j
  change GradedObject.Monoidal.tensorObj X Y ≅ line k (i + j)
  apply GradedObject.isoMk
  intro d
  by_cases hd : d = i + j
  · subst d
    let d := i + j
    let ι := ιTensorObj X Y i j d rfl
    let r : GradedObject.Monoidal.tensorObj X Y d ⟶ X i ⊗ Y j := tensorObjDesc
      (fun a b _ => if ha : a = i then
        if hb : b = j then eqToHom (congrArg₂ (fun a b => X a ⊗ Y b) ha hb)
        else 0
      else 0)
    have hι : ι ≫ r = 𝟙 _ := by
      dsimp only [ι, r]
      rw [ι_tensorObjDesc]
      simp
    have e : GradedObject.Monoidal.tensorObj X Y d ≅ X i ⊗ Y j :=
      { hom := r
        inv := ι
        hom_inv_id := by
          apply tensorObj_ext
          intro a b hab
          by_cases ha : a = i
          · subst a
            by_cases hb : b = j
            · subst b
              change ι ≫ (r ≫ ι) = ι ≫ 𝟙 _
              rw [← Category.assoc, hι, Category.id_comp, Category.comp_id]
            · exact (tensorZero (Or.inr (lineZero j b hb))).eq_of_src _ _
          · exact (tensorZero (Or.inl (lineZero i a ha))).eq_of_src _ _
        inv_hom_id := hι }
    exact e ≪≫ (lineAt (k := k) i ⊗ᵢ lineAt (k := k) j) ≪≫ λ_ _ ≪≫ (lineAt (k := k) (i+j)).symm
  · have hz : IsZero (GradedObject.Monoidal.tensorObj X Y d) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply tensorObj_ext
      intro a b hab
      by_cases ha : a = i
      · subst a
        have hb : b ≠ j := by
          intro h
          subst b
          exact hd hab.symm
        exact (tensorZero (Or.inr (lineZero j b hb))).eq_of_src _ _
      · exact (tensorZero (Or.inl (lineZero i a ha))).eq_of_src _ _
    exact hz.iso (lineZero (i+j) d hd)

end OMA.Aux_mo_427512

theorem OMA.solution : type_of% @OMA.S_mo_427512.main := by
  intro k G hk hG
  classical
  let f : G →* Skeleton (OMA.S_mo_427512.GrVec k G) :=
    { toFun := fun g => toSkeleton (OMA.S_mo_427512.line k (Additive.ofMul g))
      map_one' := rfl
      map_mul' := fun g h => by
        change toSkeleton (OMA.S_mo_427512.line k (Additive.ofMul g + Additive.ofMul h)) = _
        rw [← Skeleton.toSkeleton_tensorObj (C := OMA.S_mo_427512.GrVec k G)]
        exact congr_toSkeleton_of_iso (C := OMA.S_mo_427512.GrVec k G)
          (OMA.Aux_mo_427512.lineTensor (k := k) (Additive.ofMul g) (Additive.ofMul h)).symm }
  refine ⟨OMA.Aux_mo_427512.gradedAbelian, f, ?_, fun _ => rfl, ?_⟩
  · intro g h e
    change toSkeleton (OMA.S_mo_427512.line k (Additive.ofMul g)) =
      toSkeleton (OMA.S_mo_427512.line k (Additive.ofMul h)) at e
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp e
    exact congrArg Additive.toMul (OMA.Aux_mo_427512.lineIndex e)
  · intro X
    constructor
    · rintro ⟨g, rfl⟩
      change Simple ((fromSkeleton _).obj (toSkeleton (OMA.S_mo_427512.line k (Additive.ofMul g))))
      let := OMA.Aux_mo_427512.lineSimple (k := k) (Additive.ofMul g)
      exact Simple.of_iso (fromSkeletonToSkeletonIso _)
    · intro h
      obtain ⟨i, ⟨e⟩⟩ := OMA.Aux_mo_427512.simpleIsLine ((fromSkeleton _).obj X)
      exact ⟨i.toMul, toSkeleton_eq_iff.mpr ⟨e⟩⟩
