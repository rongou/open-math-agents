import OMAStatements.S_mo_343887

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_343887.main := by
  intro α β γ _ _ _ _ _ _ _ μ _ f h hf hh
  letI : IsFiniteMeasure (μ.map f) := μ.isFiniteMeasure_map f
  calc
    condDistrib id h (μ.map f) =ᵐ[μ.map (h ∘ f)] condDistrib f (h ∘ f) μ :=
      condDistrib_map hh.aemeasurable measurable_id.aemeasurable hf.aemeasurable
    _ =ᵐ[μ.map (h ∘ f)] (condDistrib id (h ∘ f) μ).map f :=
      condDistrib_comp (h ∘ f) measurable_id.aemeasurable hf
