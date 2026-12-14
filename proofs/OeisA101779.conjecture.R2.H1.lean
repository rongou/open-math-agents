import OMAReductions.R_OeisA101779_conjecture_R2
import Mathlib

-- Step OeisA101779.conjecture.R2.H1: hypothesis H1 of reduction OeisA101779.conjecture.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OeisA101779


namespace OMA.AuxStep

theorem ak8 : OeisA101779.Ak 8 2894219 := by
  intro i hi hi8
  interval_cases i <;> norm_num

end OMA.AuxStep

theorem OMA.solution : OMA.R_OeisA101779_conjecture_R2.H1 := by
  unfold OMA.R_OeisA101779_conjecture_R2.H1
  intro n h6 h8
  exact ⟨2894219, fun i hi hin => OMA.AuxStep.ak8 i hi (le_trans hin h8)⟩
