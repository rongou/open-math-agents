import OMAStatements.S_mo_129069

open OMA.S_mo_129069

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_129069.main := by
  intro Ω m₀ μ _ m hm Y hY
  have hX : Measurable[m₀, m] (fun ω : Ω => ω) := fun s hs => hm s hs
  refine ⟨@condDistrib Ω Ω ℝ _ _ _ m₀ m Y (fun ω => ω) μ _, ?_, ?_, ?_⟩
  · exact @ProbabilityTheory.instIsMarkovKernelCondDistrib Ω Ω ℝ _ _ _ m₀ μ _ (fun ω => ω) Y m
  · have h := condExp_ae_eq_integral_condDistrib' (mβ := m) (μ := μ) (X := fun ω : Ω => ω) hX hY
    have hc : MeasurableSpace.comap (fun ω : Ω => ω) m = m := MeasurableSpace.comap_id
    rw [hc] at h
    exact h
  · intro A B hA hB
    exact @setLIntegral_preimage_condDistrib Ω Ω ℝ _ _ _ m₀ μ _ (fun ω => ω) Y m B A hX
      hY.1.aemeasurable hB hA
