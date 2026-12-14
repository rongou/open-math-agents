import OMAStatements.S_mo_492494

open OMA.S_mo_492494
open CategoryTheory Opposite
open scoped TensorProduct MonoidalCategory

namespace OMA.P_mo_492494

universe u

lemma mixed {S : CompHaus.{u}} (p : S) (hd : Dense ({p}ᶜ : Set S))
    (α : Type) [Finite α] (Y : α → CompHaus.{u}) (π : ∀ a, Y a ⟶ S)
    (hs : ∀ s : S, ∃ a x, π a x = s) :
    ∃ a x y, π a x = p ∧ π a y ≠ p := by
  classical
  by_contra h
  let U : α → Set S := fun a =>
    if p ∈ Set.range (π a) then ∅ else Set.range (π a)
  have hc : IsClosed (⋃ a, U a) := by
    apply isClosed_iUnion_of_finite
    intro a
    dsimp [U]
    split_ifs
    · exact isClosed_empty
    · exact (isCompact_range (π a).hom.hom.continuous).isClosed
  have hsub : {p}ᶜ ⊆ ⋃ a, U a := by
    intro s hs'
    obtain ⟨a, y, hy⟩ := hs s
    have hn : p ∉ Set.range (π a) := by
      rintro ⟨x, hx⟩
      exact h ⟨a, x, y, hx, hy ▸ hs'⟩
    exact Set.mem_iUnion.mpr ⟨a, by simp only [U, if_neg hn]; exact ⟨y, hy⟩⟩
  have hp : p ∈ ⋃ a, U a := by
    have hh := closure_minimal hsub hc
    rw [hd.closure_eq] at hh
    exact hh (Set.mem_univ _)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp
  change p ∈ (if p ∈ Set.range (π a) then ∅ else Set.range (π a)) at ha
  by_cases hh : p ∈ Set.range (π a)
  · rw [if_pos hh] at ha
    exact ha
  · rw [if_neg hh] at ha
    exact hh ha

set_option maxHeartbeats 1000000 in
theorem counter : ¬ (∀ (X Y : Type (u + 1)) [AddCommGroup X] [AddCommGroup Y]
      [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalAddGroup X]
      [IsTopologicalAddGroup Y] [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y]
      [CompactlyGeneratedSpace (X × Y)], IsIso (comparison X Y)) := by
  classical
  intro h
  let R := Integers.{u}
  letI : TopologicalSpace R := ⊤
  letI : IndiscreteTopology R := ⟨rfl⟩
  letI : IsTopologicalAddGroup R := inferInstance
  letI : IndiscreteTopology (R × R) := inferInstance
  letI : FirstCountableTopology R := IndiscreteTopology.toAlexandrovDiscrete.toFirstCountable
  letI : FirstCountableTopology (R × R) := IndiscreteTopology.toAlexandrovDiscrete.toFirstCountable
  letI : CompactlyGeneratedSpace R := inferInstance
  letI : CompactlyGeneratedSpace (R × R) := inferInstance
  have hi := h R R
  letI := hi
  let J := TopologyOfTests.{u}
  let P := presheafTensor (continuousSections R) (continuousSections R)
  let Q := projectiveCondensation R R
  let A := sheafificationAdjunction J (ModuleCat.{u + 1} R)
  have hW : J.W (presheafComparison R R) := by
    apply (J.W_iff _).mpr
    have he : comparison R R =
        (presheafToSheaf J (ModuleCat.{u + 1} R)).map (presheafComparison R R) ≫ A.counit.app Q := by
      exact A.homEquiv_counit P Q (presheafComparison R R)
    haveI : IsIso ((presheafToSheaf J (ModuleCat.{u + 1} R)).map (presheafComparison R R) ≫
        A.counit.app Q) := he ▸ hi
    exact IsIso.of_isIso_comp_right _ (A.counit.app Q)
  letI := hW.isLocallyInjective
  let S : CompHaus.{u} := CompHaus.of (OnePoint (ULift.{u} ℤ))
  let p : S := OnePoint.infty
  haveI : NoncompactSpace (ULift.{u} ℤ) := ⟨fun hc => Set.infinite_univ (isCompact_iff_finite.mp hc)⟩
  have hd : Dense ({p}ᶜ : Set S) := by
    change Dense ({OnePoint.infty}ᶜ : Set (OnePoint (ULift.{u} ℤ)))
    rw [OnePoint.compl_infty]
    exact OnePoint.denseRange_coe
  let f : C(S, R) := ⟨fun s => if s = p then 1 else 0, continuous_of_indiscreteTopology⟩
  let g : C(S, R) := ⟨fun s => if s = p then 0 else 1, continuous_of_indiscreteTopology⟩
  let z : P.obj (op S) := f ⊗ₜ[R] g
  letI : TopologicalSpace (R ⊗[R] R) := (projectiveTopology R R).toTopologicalSpace
  letI : IsTopologicalAddGroup (R ⊗[R] R) := (projectiveTopology R R).toIsTopologicalAddGroup
  have hz : (presheafComparison R R).app (op S) z =
      (presheafComparison R R).app (op S) 0 := by
    change (TensorProduct.lift (sectionPairing R R S)) (f ⊗ₜ[R] g) = _
    rw [TensorProduct.lift.tmul, map_zero]
    apply ContinuousMap.ext
    intro s
    change f s ⊗ₜ[R] g s = 0
    by_cases hs : s = p <;> simp [f, g, hs]
  have hc := Presheaf.equalizerSieve_mem J (presheafComparison R R) z 0 hz
  obtain ⟨α, hα, Y, π, hep, hπ⟩ :=
    (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily _).mp hc
  letI := hα
  have hs := ((CompHaus.effectiveEpiFamily_tfae Y π).out 0 2).mp hep
  obtain ⟨a, x, y, hx, hy⟩ := mixed p hd α Y π hs
  have ha := hπ a
  change P.map (π a).op z = P.map (π a).op 0 at ha
  have hh : (f.comp (π a).hom.hom) ⊗ₜ[R] (g.comp (π a).hom.hom) = 0 := by
    rw [map_zero] at ha
    exact ha
  let ev (t : Y a) : C(Y a, R) →ₗ[R] R :=
    { toFun := fun k => k t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hh' := congrArg (TensorProduct.map (ev x) (ev y)) hh
  rw [TensorProduct.map_tmul, map_zero] at hh'
  have h1 : ev x (f.comp (π a).hom.hom) = 1 := by
    change (if π a x = p then 1 else 0) = 1
    simp [hx]
  have h2 : ev y (g.comp (π a).hom.hom) = 1 := by
    change (if π a y = p then 0 else 1) = 1
    simp [hy]
  rw [h1, h2] at hh'
  have hbad := congrArg (TensorProduct.lid R R) hh'
  simpa using hbad

end OMA.P_mo_492494

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492494.main) :=
  OMA.P_mo_492494.counter
