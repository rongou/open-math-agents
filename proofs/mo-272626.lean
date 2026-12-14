-- Credit: @zhibuzhibu
import OMAStatements.S_mo_272626

namespace OMA.Work

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  constructor
  · intro V _ H e
    rfl
  · refine ⟨∅, {∅}, ?_, ?_⟩
    · simp
    · ext a b
      simp [OMA.S_mo_272626.twoSection]
