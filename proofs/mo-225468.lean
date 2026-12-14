import OMAStatements.S_mo_225468

/-
Crux. For every E : Type (u + 1) with a normed field structure, every X Y : Scheme.{u},
every étale separated f : X ⟶ Y with X nonempty and subsingleton on points, and every
τ : X ⟶ X satisfying τ ≫ f = f and τ ≠ 𝟙 X, the pushforward of
SheafOfModules.unit (coefficientSheaf E X) along coefficientMap E f has an endomorphism
σ distinct from the identity such that
SheafOfModules.unitToPushforwardObjUnit (coefficientMap E f) ≫ σ =
  SheafOfModules.unitToPushforwardObjUnit (coefficientMap E f).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_225468

universe u

noncomputable section

private def deckMap {X Y U : Scheme.{u}} (f : X ⟶ Y) (τ : X ⟶ X)
    (hτ : τ ≫ f = f) (g : U ⟶ Y) : pullback g f ⟶ pullback g f :=
  pullback.lift (pullback.fst g f) (pullback.snd g f ≫ τ) (by
    rw [Category.assoc, hτ, pullback.condition])

private lemma deckMap_fst {X Y U : Scheme.{u}} (f : X ⟶ Y)
    (τ : X ⟶ X) (hτ : τ ≫ f = f) (g : U ⟶ Y) :
    deckMap f τ hτ g ≫ pullback.fst g f = pullback.fst g f := pullback.lift_fst _ _ _

private lemma deckMap_snd {X Y U : Scheme.{u}} (f : X ⟶ Y)
    (τ : X ⟶ X) (hτ : τ ≫ f = f) (g : U ⟶ Y) :
    deckMap f τ hτ g ≫ pullback.snd g f = pullback.snd g f ≫ τ := pullback.lift_snd _ _ _

private lemma deck_moves_diagonal {X Y : Scheme.{u}} (f : X ⟶ Y) (τ : X ⟶ X)
    (hτ : τ ≫ f = f) (hne : τ ≠ 𝟙 X) [Subsingleton X] [Nonempty X] [Etale f]
    [IsSeparated f] (x : X) :
    deckMap f τ hτ f (pullback.diagonal f x) ∉ Set.range (pullback.diagonal f) := by
  intro hx
  let d := pullback.diagonal f
  let g := d ≫ deckMap f τ hτ f
  have hr : Set.range g ⊆ Set.range d := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y x]
    exact hx
  let a := IsOpenImmersion.lift d g hr
  have ha : a ≫ d = g := IsOpenImmersion.lift_fac d g hr
  have h₁ : a = 𝟙 X := by
    simpa [d, g, deckMap_fst] using congrArg (fun m => m ≫ pullback.fst f f) ha
  have h₂ : a = τ := by
    simpa [d, g, deckMap_snd] using congrArg (fun m => m ≫ pullback.snd f f) ha
  exact hne (h₂.symm.trans h₁)

private lemma exists_moved_section {X Y : Scheme.{u}} (f : X ⟶ Y) (τ : X ⟶ X)
    (hτ : τ ≫ f = f) (hne : τ ≠ 𝟙 X) [Subsingleton X] [Nonempty X] [Etale f]
    [IsSeparated f] (E : Type (u + 1)) [NormedField E] :
    ∃ s : C(↥(pullback f f), E), s.comp (deckMap f τ hτ f).base.hom ≠ s := by
  let d := pullback.diagonal f
  have hc : IsClopen (Set.range d) := by
    constructor
    · exact d.isClosedEmbedding.isClosed_range
    · exact IsOpenImmersion.isOpen_range d
  let s : C(↥(pullback f f), E) := ⟨Set.indicator (Set.range d) (fun _ => 1),
    hc.continuous_indicator continuous_const⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨s, fun e => zero_ne_one (α := E) ?_⟩
  have he := congrArg (fun z : C(↥(pullback f f), E) => z (d x)) e
  change Set.indicator (Set.range d) (fun _ => (1 : E)) (deckMap f τ hτ f (d x)) =
    Set.indicator (Set.range d) (fun _ => (1 : E)) (d x) at he
  have hz : deckMap f τ hτ f (d x) ∉ Set.range d := deck_moves_diagonal f τ hτ hne x
  rw [Set.indicator_of_notMem hz, Set.indicator_of_mem (Set.mem_range_self x)] at he
  exact he

private abbrev testScheme {Y : Scheme.{u}} (U : AdicSite Y) : Scheme.{u} :=
  ((adicSiteDown Y).obj U).left

private abbrev testMap {Y : Scheme.{u}} (U : AdicSite Y) : testScheme U ⟶ Y :=
  ((adicSiteDown Y).obj U).hom

private abbrev pushedUnit (E : Type (u + 1)) [NormedField E] {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  (SheafOfModules.pushforward.{u + 1} (coefficientMap E f)).obj
    (SheafOfModules.unit (coefficientSheaf E X))

private lemma deck_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) (τ : X ⟶ X)
    (hτ : τ ≫ f = f) {U V : AdicSite Y} (g : U ⟶ V) :
    let m := ((baseChange f).map ((adicSiteDown Y).map g)).left
    deckMap f τ hτ (testMap U) ≫ m = m ≫ deckMap f τ hτ (testMap V) := by
  let m : pullback (testMap U) f ⟶ pullback (testMap V) f :=
    ((baseChange f).map ((adicSiteDown Y).map g)).left
  let m₀ : testScheme U ⟶ testScheme V := ((adicSiteDown Y).map g).left
  change deckMap f τ hτ (testMap U) ≫ m = m ≫ deckMap f τ hτ (testMap V)
  have hfst : m ≫ pullback.fst (testMap V) f = pullback.fst (testMap U) f ≫ m₀ :=
    pullback.lift_fst _ _ _
  have hsnd : m ≫ pullback.snd (testMap V) f = pullback.snd (testMap U) f :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · change (deckMap f τ hτ (testMap U) ≫ m) ≫ pullback.fst (testMap V) f =
      (m ≫ deckMap f τ hτ (testMap V)) ≫ pullback.fst (testMap V) f
    simp only [Category.assoc, hfst, deckMap_fst]
    rw [← Category.assoc, deckMap_fst]
  · change (deckMap f τ hτ (testMap U) ≫ m) ≫ pullback.snd (testMap V) f =
      (m ≫ deckMap f τ hτ (testMap V)) ≫ pullback.snd (testMap V) f
    simp only [Category.assoc, hsnd, deckMap_snd]
    rw [← Category.assoc, hsnd]

set_option maxHeartbeats 1000000 in
private def pushforwardDeck (E : Type (u + 1)) [NormedField E] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (τ : X ⟶ X) (hτ : τ ≫ f = f) : pushedUnit E f ⟶ pushedUnit E f where
  val.app U := by
    let M := (pushedUnit E f).val.obj U
    change M ⟶ M
    letI : Module ((coefficientSheaf E Y).obj.obj U) M := M.isModule
    refine ModuleCat.ofHom (X := M) (Y := M)
      { toFun := ?_, map_add' := ?_, map_smul' := ?_ }
    · change C(↥(pullback (testMap U.unop) f), E) → C(↥(pullback (testMap U.unop) f), E)
      exact fun s => s.comp (deckMap f τ hτ (testMap U.unop)).base.hom
    · intro a b
      rfl
    · intro r s
      apply ContinuousMap.ext
      intro p
      change C(↥(testScheme U.unop), E) at r
      change C(↥(pullback (testMap U.unop) f), E) at s
      change r (pullback.fst (testMap U.unop) f (deckMap f τ hτ (testMap U.unop) p)) *
          s (deckMap f τ hτ (testMap U.unop) p) =
        r (pullback.fst (testMap U.unop) f p) * s (deckMap f τ hτ (testMap U.unop) p)
      exact congrArg (fun q : pullback (testMap U.unop) f ⟶ testScheme U.unop =>
        r (q p) * s (deckMap f τ hτ (testMap U.unop) p)) (deckMap_fst f τ hτ (testMap U.unop))
  val.naturality {U V} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply ContinuousMap.ext
    intro p
    let m : pullback (testMap V.unop) f ⟶ pullback (testMap U.unop) f :=
      ((baseChange f).map ((adicSiteDown Y).map g.unop)).left
    change C(↥(pullback (testMap U.unop) f), E) at s
    change s (m (deckMap f τ hτ (testMap V.unop) p)) =
      s (deckMap f τ hτ (testMap U.unop) (m p))
    exact congrArg (fun q : pullback (testMap V.unop) f ⟶ pullback (testMap U.unop) f => s (q p))
      (deck_naturality f τ hτ g.unop)

set_option maxHeartbeats 1000000 in
private lemma unit_comp_pushforwardDeck (E : Type (u + 1)) [NormedField E] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (τ : X ⟶ X) (hτ : τ ≫ f = f) :
    SheafOfModules.unitToPushforwardObjUnit (coefficientMap E f) ≫ pushforwardDeck E f τ hτ =
      SheafOfModules.unitToPushforwardObjUnit (coefficientMap E f) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply ContinuousMap.ext
  intro p
  change C(↥(testScheme U.unop), E) at s
  change s (pullback.fst (testMap U.unop) f (deckMap f τ hτ (testMap U.unop) p)) =
    s (pullback.fst (testMap U.unop) f p)
  exact congrArg (fun q : pullback (testMap U.unop) f ⟶ testScheme U.unop => s (q p))
    (deckMap_fst f τ hτ (testMap U.unop))

set_option maxHeartbeats 1000000 in
private lemma pushforwardDeck_ne_id (E : Type (u + 1)) [NormedField E] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (τ : X ⟶ X) (hτ : τ ≫ f = f) (hne : τ ≠ 𝟙 X)
    [Subsingleton X] [Nonempty X] [Etale f] [IsSeparated f] : pushforwardDeck E f τ hτ ≠ 𝟙 _ := by
  obtain ⟨s, hs⟩ := exists_moved_section f τ hτ hne E
  let U := (adicSiteEquivalence Y).functor.obj (Scheme.ProEt.mk f)
  intro h
  exact hs (congrArg (fun p : pushedUnit E f ⟶ pushedUnit E f => p.val.app (op U) s) h)

private instance liftNormedField (F : Type*) [NormedField F] : NormedField (ULift.{u} F) where
  __ := ULift.field
  __ := MetricSpace.induced ULift.down ULift.down_injective inferInstance
  __ := ULift.norm
  dist_eq a b := NormedField.dist_eq a.down b.down
  norm_mul a b := norm_mul a.down b.down

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : FiniteDimensional ℚ_[2] (ULift.{u + 1} ℚ_[2]) :=
  Module.Finite.equiv (ULift.moduleEquiv (R := ℚ_[2])).symm

local instance : Algebra (ULift.{u} ℝ) (ULift.{u} ℂ) := ULift.algebra' ℝ (ULift.{u} ℂ)
private instance : FiniteDimensional (ULift.{u} ℝ) (ULift.{u} ℂ) := by
  let e : ℝ →+* ULift.{u} ℝ := ULift.ringEquiv.symm.toRingHom
  let a : ℂ →ₛₗ[e] ULift.{u} ℂ :=
    { toFun := ULift.up, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective a (fun x => ⟨x.down, rfl⟩)

private instance : CharZero (ULift.{u} ℝ) :=
  ⟨fun _ _ h => Nat.cast_injective (R := ℝ) (congrArg ULift.down h)⟩

private def fieldMap : spectrum (ULift.{u} ℂ) ⟶ spectrum (ULift.{u} ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℝ) (ULift.{u} ℂ)))

private def fieldDeck : spectrum (ULift.{u} ℂ) ⟶ spectrum (ULift.{u} ℂ) :=
  Spec.map (CommRingCat.ofHom (Complex.conjAe.toAlgHom.ulift.toRingHom))

private theorem fieldDeck_over : fieldDeck.{u} ≫ fieldMap.{u} = fieldMap.{u} := by
  rw [fieldDeck, fieldMap, ← Spec.map_comp]
  congr 1
  ext x
  exact congrArg ULift.down (Complex.conjAe.toAlgHom.ulift.commutes x)

private theorem fieldDeck_ne_id : fieldDeck.{u} ≠ 𝟙 _ := by
  intro h
  rw [fieldDeck, ← Spec.map_id] at h
  have e := Spec.map_inj.mp h
  have e' := congrArg (fun g : CommRingCat.of (ULift.{u} ℂ) ⟶ CommRingCat.of (ULift.{u} ℂ) => (g.hom ⟨Complex.I⟩).down) e
  change Complex.conjAe Complex.I = Complex.I at e'
  have e'' := congrArg Complex.im e'
  simp [Complex.conjAe] at e''
  norm_num at e''

private instance : Etale fieldMap.{u} := by
  apply HasRingHomProperty.Spec_iff.mpr
  apply RingHom.etale_algebraMap.mpr
  letI := Algebra.FormallyEtale.of_isSeparable (ULift.{u} ℝ) (ULift.{u} ℂ)
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

private instance : IsSeparated fieldMap.{u} := by unfold fieldMap; infer_instance
private theorem fieldMap_variety : IsSmoothVarietyOver fieldMap.{u} := ⟨inferInstance, inferInstance, by unfold fieldMap; infer_instance, by unfold fieldMap; infer_instance⟩
private theorem fieldTarget_variety : IsSmoothVarietyOver (𝟙 (spectrum (ULift.{u} ℝ))) := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

private theorem fieldMap_connected (y : spectrum (ULift.{u} ℝ)) : ConnectedSpace (fieldMap.fiber y) := by
  let x : spectrum (ULift.{u} ℂ) := default
  have hy : fieldMap x = y := Subsingleton.elim _ _
  rw [← hy]
  letI : Nonempty (fieldMap.fiber (fieldMap x)) := ⟨fieldMap.asFiber x⟩
  letI : Subsingleton (fieldMap.fiber (fieldMap x)) :=
    (fieldMap.fiberHomeo (fieldMap x)).injective.subsingleton
  exact { toPreconnectedSpace := ⟨Set.subsingleton_univ.isPreconnected⟩, toNonempty := inferInstance }

set_option maxHeartbeats 1000000 in
private instance adicBaseChange_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (adicBaseChange f) := by
  let : PreservesFiniteLimits (baseChange f) := by
    constructor
    intro J _ _
    let : PreservesLimitsOfShape J (baseChange f ⋙ Scheme.ProEt.forget X) :=
      inferInstanceAs (PreservesLimitsOfShape J (Scheme.ProEt.forget Y ⋙ Over.pullback f))
    exact preservesLimitsOfShape_of_reflects_of_preserves (baseChange f) (Scheme.ProEt.forget X)
  infer_instance

private def unitIsoFree (E : Type (u + 1)) [NormedField E] (X : Scheme.{u}) :
    SheafOfModules.unit (coefficientSheaf E X) ≅
      SheafOfModules.free (ULift.{u + 1} (Fin 1)) := by
  let j : ULift.{u + 1} (Fin 1) := ⟨0⟩
  let R := coefficientSheaf E X
  let d : Discrete (ULift.{u + 1} (Fin 1)) := Discrete.mk j
  let h : IsTerminal d := IsTerminal.ofUniqueHom (fun a => Discrete.eqToHom (Subsingleton.elim _ _))
    (fun a p => Subsingleton.elim _ _)
  haveI : IsIso (SheafOfModules.ιFree (R := R) j) :=
    isIso_ι_of_isTerminal h (Discrete.functor (fun _ => SheafOfModules.unit R))
  exact asIso (SheafOfModules.ιFree (R := R) j)

private lemma pullback_unit_constant (E : Type (u + 1)) [NormedField E]
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    AdicConstant ((SheafOfModules.pullback.{u + 1} (coefficientMap E f)).obj
      (SheafOfModules.unit (coefficientSheaf E Y))) :=
  ⟨1, ⟨asIso (SheafOfModules.pullbackObjUnitToUnit (coefficientMap E f)) ≪≫ unitIsoFree E X⟩⟩

private lemma unit_localSystem (E : Type (u + 1)) [NormedField E] (X : Scheme.{u}) :
    IsAdicLocalSystem (SheafOfModules.unit (coefficientSheaf E X)) := by
  have hc : Presieve.singleton (𝟙 X) ∈ Scheme.proetalePrecoverage X :=
    Precoverage.HasIsos.mem_coverings_of_isIso _
  let 𝒰 : X.Cover Scheme.proetalePrecoverage :=
    { I₀ := PUnit, X := fun _ => X, f := fun _ => 𝟙 X, mem₀ := by
        change Presieve.ofArrows (fun _ : PUnit => X) (fun _ => 𝟙 X) ∈ _
        rw [Presieve.ofArrows_pUnit]
        exact hc }
  exact ⟨𝒰, fun i => pullback_unit_constant E (𝒰.f i)⟩

set_option maxHeartbeats 1000000 in
private theorem pushforward_counit_not_iso (E : Type (u + 1)) [NormedField E] {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    (σ : pushedUnit E f ⟶ pushedUnit E f)
    (hσ : σ ≠ 𝟙 _)
    (hfix : SheafOfModules.unitToPushforwardObjUnit (coefficientMap E f) ≫ σ =
      SheafOfModules.unitToPushforwardObjUnit (coefficientMap E f)) :
    ¬ IsIso ((adicAdjunction E f).counit.app (SheafOfModules.unit (coefficientSheaf E X))) := by
  intro h
  let φ := coefficientMap E f
  let U := SheafOfModules.unit (coefficientSheaf E X)
  let F := SheafOfModules.pullback.{u + 1} φ
  let adj := adicAdjunction E f
  let i := SheafOfModules.unitToPushforwardObjUnit φ
  haveI : IsIso (adj.counit.app U) := h
  have hc : F.map i ≫ adj.counit.app U = SheafOfModules.pullbackObjUnitToUnit φ :=
    (adj.homEquiv_counit _ _ i).symm
  haveI : IsIso (F.map i ≫ adj.counit.app U) := by rw [hc]; infer_instance
  haveI : IsIso (F.map i) := IsIso.of_isIso_comp_right (F.map i) (adj.counit.app U)
  have he : i ≫ σ = i ≫ 𝟙 _ := hfix.trans (Category.comp_id i).symm
  apply hσ
  apply (adj.homEquiv _ U).symm.injective
  apply (cancel_epi (F.map i)).mp
  rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_left_symm, he]

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225468.main) := by
  intro h
  let E := ULift ℚ_[2]
  let f := fieldMap
  let τ := fieldDeck
  have hτ : τ ≫ f = f := fieldDeck_over
  let σ := pushforwardDeck E f τ hτ
  refine pushforward_counit_not_iso E f σ
    (pushforwardDeck_ne_id E f τ hτ fieldDeck_ne_id)
    (unit_comp_pushforwardDeck E f τ hτ) ?_
  exact h f (𝟙 _) f (Category.comp_id f) fieldMap_variety fieldTarget_variety
    fieldMap_connected 2 E (SheafOfModules.unit (coefficientSheaf E _))
    (unit_localSystem E _) (fun _ _ _ y => pullback_unit_constant E (pullback.fst f y))
