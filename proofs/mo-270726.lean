import OMAStatements.S_mo_270726

open OMA.S_mo_270726 MeasureTheory Filter
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_270726.main := by
  classical
  intro p hp _ f hF hf
  have congrRep {u v} (h : u =ᵐ[volume] v) :
      representative u = representative v := by
    have hm : ballMean u = ballMean v := by
      funext
      exact average_congr (ae_restrict_of_ae (h.fun_comp EReal.toReal))
    funext
    simp only [representative, hm]
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average volume (hf.locallyIntegrable hp) 0
  have ha : representative f =ᵐ[volume] f := by
    filter_upwards [hdiff, hF] with x hx hfin
    have h : Tendsto (ballMean f x) _ _ := hx (fun _ => x) id tendsto_id (by simp)
    rw [representative, if_pos ⟨_, h⟩, h.limUnder_eq, EReal.coe_toReal hfin.1 hfin.2]
  refine ⟨representative f, ⟨ha, congrFun (congrRep ha).symm⟩, ?_⟩
  rintro g ⟨hg, hfixed⟩
  exact (funext hfixed).trans (congrRep hg)

