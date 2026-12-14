import OMAStatements.S_oeis_a275122

open OMA.S_oeis_a275122

/-- Layer 3 has 25 odd cells, whereas any finite hexaflake depth has a power of seven
tile centers. The contradiction already holds at the level of the required bijection. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a275122.main) := by
  intro h
  obtain ⟨depth, matchCells, _⟩ := h 2
  have hsize := Fintype.card_congr matchCells
  simp only [Fintype.card_fin] at hsize
  have hcount : (oddCells (2 ^ 2 - 1)).length = 25 := by decide +kernel
  rw [hcount] at hsize
  cases depth with
  | zero => simp at hsize
  | succ depth =>
    rw [Nat.pow_succ] at hsize
    omega
