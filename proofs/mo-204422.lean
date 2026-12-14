import OMAStatements.S_mo_204422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_204422.main := by
  intro μ _ _ _ ⟨C, hC⟩
  have h := hC (fun _ => (1 : ℝ)) (differentiable_const _)
  simp at h
  exact absurd h (by norm_num)

