import OMAStatements.S_arxiv_2302_03539

open OMA.S_arxiv_2302_03539

open MeasureTheory

namespace OMA.P_arxiv_2302_03539

theorem wd_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (ν : Measure A)
    (φ : A → B) (hφ : Measurable φ) (w : B → ENNReal) (hw : Measurable w) :
    (ν.withDensity (fun a => w (φ a))).map φ = (ν.map φ).withDensity w := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    setLIntegral_map hs hw hφ]

end OMA.P_arxiv_2302_03539

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03539.main := by
  intro X Y _ _ G H _ _ _ _ E _ _ ρ f hf heq hact ψ β hw
  have hfirst : Measurable (first : Graph f → X) :=
    measurable_fst.comp measurable_subtype_coe
  have hgm : Measurable (graphMap f) :=
    (measurable_id.prodMk hf).subtype_mk
  have hga : ∀ g : G, graphAction ρ f heq g = fun p => graphMap f (g • first p) := by
    intro g
    funext p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · show ρ g • p.val.2 = f (g • p.val.1)
      rw [heq, p.property]
  have hgam : ∀ g : G, Measurable (graphAction ρ f heq g) := by
    intro g
    rw [hga g]
    exact hgm.comp ((hact g).comp hfirst)
  have hgf : ∀ p : Graph f, graphMap f (first p) = p := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact p.property
  refine ⟨?_, ?_⟩
  · intro μ ⟨hprob, hconf⟩
    refine ⟨Measure.isProbabilityMeasure_map hgm.aemeasurable, ?_⟩
    intro g
    have hcomp : (graphAction ρ f heq g) ∘ graphMap f = graphMap f ∘ (fun x => g • x) := by
      rw [hga g]
      rfl
    rw [Measure.map_map (hgam g) hgm, hcomp, ← Measure.map_map hgm (hact g), hconf g]
    exact OMA.P_arxiv_2302_03539.wd_map μ (graphMap f) hgm (fun p => weight ψ β g (first p))
      ((hw g).comp hfirst)
  · intro ν ⟨hprob, hconf⟩
    refine ⟨ν.map first, ⟨Measure.isProbabilityMeasure_map hfirst.aemeasurable, ?_⟩, ?_⟩
    · intro g
      have hcomp : (fun x => g • x) ∘ (first : Graph f → X) = first ∘ graphAction ρ f heq g := by
        rw [hga g]
        rfl
      rw [Measure.map_map (hact g) hfirst, hcomp, ← Measure.map_map hfirst (hgam g), hconf g]
      exact OMA.P_arxiv_2302_03539.wd_map ν first hfirst (weight ψ β g) (hw g)
    · rw [Measure.map_map hgm hfirst]
      have : graphMap f ∘ (first : Graph f → X) = id := funext hgf
      rw [this, Measure.map_id]
