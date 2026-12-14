import OMAReductions.R_mo_241958_R1

open OMA.S_mo_241958

theorem OMA.solution : OMA.R_mo_241958_R1.H2 := by
  refine ⟨by decide, ?_⟩
  rintro n t G loc ht (x | ⟨i, a⟩) (y | ⟨j, b⟩) (z | ⟨k, c⟩) <;> simp only [edge] <;> intro h1 h2 h3
  · exact (ht _ _ _ h1 h2 h3).elim
  all_goals subst_vars; simp_all
