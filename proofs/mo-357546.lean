import OMAStatements.S_mo_357546

open OMA.S_mo_357546

theorem OMA.solution : type_of% @OMA.S_mo_357546.main := by
  intro Ω _ P _ X Y hY s hs _
  have hm₁₂ : MeasurableSpace.comap (Y s) inferInstance ≤
      ⨆ τ ∈ Set.Icc (0 : ℝ) s, MeasurableSpace.comap (Y τ) inferInstance :=
    le_biSup (fun τ => MeasurableSpace.comap (Y τ) inferInstance) ⟨hs.le, le_rfl⟩
  have hm₂ : (⨆ τ ∈ Set.Icc (0 : ℝ) s, MeasurableSpace.comap (Y τ) inferInstance) ≤
      (inferInstance : MeasurableSpace Ω) :=
    iSup₂_le fun τ _ => (hY τ).comap_le
  exact (MeasureTheory.condExp_condExp_of_le hm₁₂ hm₂).symm
