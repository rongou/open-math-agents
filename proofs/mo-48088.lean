import OMAStatements.S_mo_48088

theorem OMA.solution : type_of% @OMA.S_mo_48088.main := by
  open MeasureTheory in
  intro X _ T μ _ hT hinv ⟨S, hS, hSpos, hSlt⟩
  let diag : X → X × X := fun x => (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  let ν : Measure (X × X) := Measure.map diag μ
  have hν_prob : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map hdiag.aemeasurable
  have hν_inv : Measure.map (Prod.map T T) ν = ν := by
    dsimp only [ν]
    rw [Measure.map_map (hT.prodMap hT) hdiag]
    have hcomp : Prod.map T T ∘ diag = diag ∘ T := rfl
    rw [hcomp, ← Measure.map_map hdiag hT, hinv]
  have hprod_inv : Measure.map (Prod.map T T) (μ.prod μ) = μ.prod μ := by
    have hmp : MeasurePreserving T μ μ := ⟨hT, hinv⟩
    exact (hmp.prod hmp).map_eq
  have hne : ν ≠ μ.prod μ := by
    intro heq
    have hrect_meas : MeasurableSet (S ×ˢ Sᶜ) := hS.prod hS.compl
    have h1 : ν (S ×ˢ Sᶜ) = 0 := by
      dsimp only [ν]
      rw [Measure.map_apply hdiag hrect_meas]
      have hpre : diag ⁻¹' (S ×ˢ Sᶜ) = ∅ := by
        ext x; simp [diag]
      rw [hpre, measure_empty]
    have h2 : (μ.prod μ) (S ×ˢ Sᶜ) ≠ 0 := by
      rw [Measure.prod_prod]
      have hSc_pos : 0 < μ Sᶜ := by
        rw [measure_compl hS (measure_ne_top μ S), measure_univ]
        exact tsub_pos_of_lt hSlt
      exact mul_ne_zero hSpos.ne' hSc_pos.ne'
    rw [heq] at h1
    exact h2 h1
  exact ⟨ν, hν_prob, hν_inv, hprod_inv, hne⟩
