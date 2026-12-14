import OMAStatements.S_oeis_a004125

open OMA.S_oeis_a004125 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a004125.main := by
  rintro (_ | m) h
  · omega
  have e : ∑ k ∈ Icc 1 (m + 1), ((m + 1) % k + if k ∣ m + 1 then k else 0) =
      ∑ k ∈ Icc 1 (m + 1), (m % k + 1) :=
    sum_congr rfl fun k _ => by
      have := Nat.mod_add_div m k
      have g := Nat.mod_add_div (m + 1) k
      rw [Nat.succ_div] at g
      split_ifs at g ⊢ <;> simp only [mul_add, mul_one, add_zero] at g <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter,
    sum_Icc_succ_top (Nat.succ_pos m) (m % ·), Nat.mod_eq_of_lt (Nat.lt_succ_self m)] at e
  simp [Nat.card_Icc] at e
  change a (m + 1) + σ (m + 1) = a m + m + (m + 1) at e
  simp only [Nat.add_sub_cancel]
  omega
