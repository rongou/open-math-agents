import OMAStatements.S_mo_259119

-- Problem: symmetries of the double cosine sum
-- Credit: Mistral Vibe

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mul_add, mul_neg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
