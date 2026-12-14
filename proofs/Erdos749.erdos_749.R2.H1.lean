import OMAReductions.R_Erdos749_erdos_749_R2

open Filter Asymptotics Set Pointwise AdditiveCombinatorics

theorem OMA.solution : OMA.R_Erdos749_erdos_749_R2.H1 := fun h ε hε =>
  let ⟨A, d, C, hC⟩ := h ε hε
  ⟨A, d, .of_bound C (.of_forall fun n => by simpa using hC n)⟩
