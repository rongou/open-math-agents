import OMAStatements.S_oeis_a000382

open OMA.S_oeis_a000382

theorem OMA.solution : type_of% @OMA.S_oeis_a000382.main := by
  refine Nat.le_induction rfl fun n h _ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp_all! [a]
  omega
