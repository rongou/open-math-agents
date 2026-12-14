import OMAStatements.S_mse_4238053

open OMA.S_mse_4238053

theorem OMA.solution : type_of% @OMA.S_mse_4238053.main := by
  intro t ht
  unfold Decomposes
  have htc : 0 < (t : ℚ) := by exact_mod_cast ht
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, fun k => ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    first | positivity | (push_cast; field_simp; ring)
