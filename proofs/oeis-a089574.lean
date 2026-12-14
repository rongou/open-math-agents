import OMAStatements.S_oeis_a089574

open OMA.S_oeis_a089574

theorem OMA.solution : type_of% @OMA.S_oeis_a089574.main := by
  intro m
  have h0 : (m + 1).choose 1 = m.choose 0 + m.choose 1 := Nat.choose_succ_succ m 0
  have h1 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
  have h2 : (m + 1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ m 2
  have h3 : (m + 1).choose 4 = m.choose 3 + m.choose 4 := Nat.choose_succ_succ m 3
  have h4 : (m + 1).choose 5 = m.choose 4 + m.choose 5 := Nat.choose_succ_succ m 4
  have h5 : (m + 1).choose 6 = m.choose 5 + m.choose 6 := Nat.choose_succ_succ m 5
  have hz : m.choose 0 = 1 := Nat.choose_zero_right m
  have hs : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  unfold a P
  rw [hs, h0, h1, h2, h3, h4, h5, hz]
  omega
