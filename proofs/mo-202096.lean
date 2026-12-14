import OMAStatements.S_mo_202096
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_fin_three]
      revert s
      decide +kernel
    · intro i
      simp [OMA.S_mo_202096.matrix]
  · intro s i j hij
    unfold OMA.S_mo_202096.matrix
    rw [if_neg hij]
    split_ifs <;> norm_num
  · decide +kernel
  · decide +kernel
