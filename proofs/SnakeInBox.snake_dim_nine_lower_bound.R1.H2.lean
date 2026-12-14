import OMAReductions.R_SnakeInBox_snake_dim_nine_lower_bound_R1

-- Step SnakeInBox.snake_dim_nine_lower_bound.R1.H2: hypothesis H2 of reduction SnakeInBox.snake_dim_nine_lower_bound.R1
-- Credit: @scipher888

theorem OMA.solution : OMA.R_SnakeInBox_snake_dim_nine_lower_bound_R1.H2 := by
  intro S hS
  apply le_csSup
  · refine ⟨Fintype.card (Finset (Fin 9)), ?_⟩
    rintro k ⟨T, -, u, v, P, hPath, -, rfl⟩
    have hcard : P.support.length ≤ Fintype.card (Finset (Fin 9)) :=
      hPath.support_nodup.length_le_card
    have hlen : P.support.length = P.length + 1 := P.length_support
    omega
  · exact ⟨S, hS⟩
