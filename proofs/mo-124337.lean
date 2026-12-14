import OMAStatements.S_mo_124337
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  refine ⟨by unfold OMA.S_mo_124337.good; decide +kernel,
    ⟨{(1,0),(0,1)}, by unfold OMA.S_mo_124337.good; decide, by decide⟩⟩
