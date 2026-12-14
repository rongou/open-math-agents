import OMAReductions.R_mse_5154430_R1

theorem OMA.solution : OMA.R_mse_5154430_R1.H2 := by
  intro h n hn hn5
  rcases h n hn hn5 with ⟨p, hp, hlo, hhi⟩
  refine ⟨p, hp, hlo, ?_⟩
  exact hhi.trans (Nat.add_le_add_left
    (Nat.div_le_div_left (by norm_num : 2 ≤ 3) (by norm_num : 0 < 2)) (n ^ 2))
