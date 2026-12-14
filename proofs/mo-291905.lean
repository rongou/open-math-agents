import OMAStatements.S_mo_291905

/- Crux. For every I : Type v with Category.{w} I and every model structure
on I ⥤ SSet.{max u v w} whose cofibrations are objectwise monomorphisms,
for all fibrant A B : I ⥤ SSet.{max u v w} and every diagram weak
equivalence f : A ⟶ B, the objects Q.obj (limit A) and Q.obj (limit B)
are isomorphic, where Q is localization at simplicialWeakEquivalences. -/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open OMA.S_mo_291905 FibrantObject.HoCat

universe u v w

private theorem limitOfTrivialFibration
    {I : Type v} [Category.{w} I]
    [HasLimitsOfShape I SSet.{u}] [ModelCategory (I ⥤ SSet.{u})]
    (hCof : cofibrations (I ⥤ SSet.{u}) =
      (MorphismProperty.monomorphisms SSet.{u}).functorCategory I)
    {A B : I ⥤ SSet.{u}} (p : A ⟶ B)
    [Fibration p] [WeakEquivalence p] :
    simplicialWeakEquivalences (limMap p) := by
  refine ⟨⟨limit A, 𝟙 _, limMap p, Category.id_comp _,
    SSet.anodyneExtensions.of_isIso _, ?_⟩⟩
  intro K L i hi
  letI : Cofibration ((Functor.const I).map i) :=
    (cofibration_iff _).2 (by
      rw [hCof]
      exact fun _ => hi)
  exact (constLimAdj.hasLiftingProperty_iff i p).1 inferInstance

private theorem localizedLimitIso
    {I : Type v} [Category.{w} I]
    [HasLimitsOfShape I SSet.{u}] [ModelCategory (I ⥤ SSet.{u})]
    (hCof : cofibrations (I ⥤ SSet.{u}) =
      (MorphismProperty.monomorphisms SSet.{u}).functorCategory I)
    {A B : I ⥤ SSet.{u}} [IsFibrant A] [IsFibrant B]
    (f : A ⟶ B) [WeakEquivalence f] :
    Nonempty (simplicialWeakEquivalences.Q.obj (limit A) ≅
      simplicialWeakEquivalences.Q.obj (limit B)) := by
  let h : FibrantBrownFactorization f := Classical.arbitrary _
  letI := simplicialWeakEquivalences.Q_inverts _ (limitOfTrivialFibration hCof h.r)
  letI := simplicialWeakEquivalences.Q_inverts _ (limitOfTrivialFibration hCof h.p)
  exact ⟨(asIso (simplicialWeakEquivalences.Q.map (limMap h.r))).symm ≪≫
    asIso (simplicialWeakEquivalences.Q.map (limMap h.p))⟩

theorem OMA.solution : type_of% @OMA.S_mo_291905.main := by
  intro I _ _ _ hSource hTarget hQuillen X
  let F := (Functor.whiskeringRight I _ _).obj diagonal
  let Y := resolutionObj X
  let e : X ⋙ diagonal ⟶ F.obj Y := F.map (iResolutionObj X)
  have he := mem_weakEquivalences (iResolutionObj X)
  rw [hSource.2] at he
  letI : WeakEquivalence e := (weakEquivalence_iff _).2 (by
    rw [hTarget.2]
    exact fun j => he j)
  letI : F.IsRightAdjoint := hQuillen.1
  haveI : IsFibrant (F.obj Y) := by
    rw [isFibrant_iff_of_isTerminal (F.map (terminal.from Y))
      (terminalIsTerminal.isTerminalObj F)]
    exact (fibration_iff _).2 (hQuillen.2.1 _ (mem_fibrations (terminal.from Y)))
  have sq : CommSq e (iResolutionObj (X ⋙ diagonal))
      (terminal.from (F.obj Y)) (terminal.from _) := ⟨by simp⟩
  letI : WeakEquivalence sq.lift := weakEquivalence_of_precomp_of_fac sq.fac_left
  obtain ⟨comparison⟩ := localizedLimitIso hTarget.1 sq.lift
  haveI : PreservesLimit Y diagonal := by
    unfold diagonal
    infer_instance
  exact ⟨simplicialWeakEquivalences.Q.mapIso (preservesLimitIso diagonal Y) ≪≫
    comparison.symm⟩
