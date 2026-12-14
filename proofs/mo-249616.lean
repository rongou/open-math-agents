import OMAStatements.S_mo_249616

/- Crux. For all schemes X Y in universe 0, every p : X ⟶ Spec (.of ℂ)
and every i : Y ⟶ X, if Y is integral, i is a closed immersion, and
i ≫ p is locally of finite presentation, then there exists U : X.Opens
such that Dense (i ⁻¹' (U : Set X)) and Smooth ((i ⁻¹ᵁ U).ι ≫ i ≫ p).
The ambient morphism may be the inclusion of this open. -/

open CategoryTheory AlgebraicGeometry OMA.S_mo_249616

private theorem smoothAmbientOpen {X Y : Scheme.{0}} (p : X ⟶ Spec (.of ℂ))
    (i : Y ⟶ X) [IsIntegral Y] [IsClosedImmersion i]
    [LocallyOfFinitePresentation (i ≫ p)] :
    ∃ U : X.Opens, Dense (i ⁻¹' (U : Set X)) ∧ Smooth ((i ⁻¹ᵁ U).ι ≫ i ≫ p) := by
  obtain ⟨V, hV, h⟩ := (IsClosedImmersion.isClosedEmbedding i).isInducing.isOpen_iff.mp
    (i ≫ p).smoothLocus.2
  let U : X.Opens := ⟨V, hV⟩
  have he : i ⁻¹ᵁ U = (i ≫ p).smoothLocus := TopologicalSpace.Opens.ext h
  refine ⟨U, ?_, ?_⟩
  · change Dense (i ⁻¹' V)
    rw [h]
    exact (i ≫ p).dense_smoothLocus_of_perfectField
  · apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq, ← he, Scheme.Opens.ι_preimage_self]

private theorem openRestrictionIso {X : Scheme.{0}} (U : X.Opens) :
    IsIso (U.ι ∣_ U) := by
  have h : (U.ι ∣_ U) = (U.ι ⁻¹ᵁ U).ι :=
    (cancel_mono U.ι).mp (morphismRestrict_ι U.ι U)
  rw [h, Scheme.Opens.ι_preimage_self, ← Scheme.topIso_hom]
  infer_instance

private theorem restrictionRange {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i]
    (U : X.Opens) :
    Set.range (i ∣_ U) = closure (U.ι ⁻¹' (Set.range i ∩ (U : Set X))) := by
  have comm (z : (i ⁻¹ᵁ U).toScheme) :
      U.ι ((i ∣_ U) z) = i ((i ⁻¹ᵁ U).ι z) := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  suffices he : Set.range (i ∣_ U) = U.ι ⁻¹' (Set.range i ∩ (U : Set X)) by
    rw [← he, (IsClosedImmersion.isClosedEmbedding (i ∣_ U)).isClosed_range.closure_eq]
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, (comm y).symm⟩, ((i ∣_ U) y).2⟩
  · rintro ⟨⟨y, hy⟩, hx⟩
    have hyU : y ∈ i ⁻¹ᵁ U := by
      change i y ∈ U
      rw [hy]
      exact hx
    refine ⟨⟨y, hyU⟩, U.ι.isOpenEmbedding.injective ?_⟩
    exact (comm ⟨y, hyU⟩).trans hy

theorem OMA.solution : type_of% @OMA.S_mo_249616.main := by
  intro X Y p i hX _ _ hY hi _
  obtain ⟨hInt, hSep, hFT, hQC⟩ := hX
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨U, hD, hS⟩ := smoothAmbientOpen p i
  obtain ⟨y, hy⟩ := hD.nonempty
  haveI : Nonempty U := ⟨⟨i y, hy⟩⟩
  haveI : Nonempty (i ⁻¹ᵁ U) := ⟨⟨y, hy⟩⟩
  refine ⟨U.toScheme, U.ι, ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    (i ⁻¹ᵁ U).toScheme, i ∣_ U, ?_, ?_⟩
  · exact ⟨inferInstance, inferInstance, U, U.2.dense ⟨i y, hy⟩,
      openRestrictionIso U, hD, restrictionRange i U⟩
  · rw [morphismRestrict_ι_assoc]
    exact hS
