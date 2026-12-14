import OMAStatements.S_mo_450773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hl hr
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have := hl (b x) (by simpa using hx)
    exact a.bijective.comp (this.comp c.bijective)
  · have := hr (c y) (by simpa using hy)
    exact a.bijective.comp (this.comp b.bijective)
