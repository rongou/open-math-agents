import OMAReductions.R_SteinerSystems_infinitely_many_steiner_t4_R1_H1_R1

theorem OMA.solution : OMA.R_SteinerSystems_infinitely_many_steiner_t4_R1_H1_R1.H1 := by
  unfold OMA.R_SteinerSystems_infinitely_many_steiner_t4_R1_H1_R1.H1
  refine ⟨100001, fun n h1 h2 _ => ?_⟩
  exfalso
  omega
