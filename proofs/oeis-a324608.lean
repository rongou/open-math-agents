import OMAStatements.S_oeis_a324608

open OMA.S_oeis_a324608 in
theorem OMA.solution : type_of% @OMA.S_oeis_a324608.main := by
  have A (m b : ℕ) (hb : b ≤ 1) : ones (2 * m + b) = ones m + b := by
    by_cases h : m = 0 ∧ b = 0
    · simp [h]
    rw [add_comm, ones, Nat.digits_add 2 (by decide) b m (by omega) (by omega)]
    interval_cases b <;> simp [ones]
  have B (m : ℕ) : ones (2 * m) = ones m := by simpa using A m 0
  have E (m : ℕ) : ones (2 * m + 1 + 1) = ones (m + 1) := by rw [← B (m + 1)]; ring_nf
  have C (m : ℕ) : ones (m + 1) ≤ ones m + 1 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rw [A k 1 le_rfl, B]
      · rw [E, A k 1 le_rfl]
        linarith [ih k (by omega)]
  have S (p b c : ℕ) (hb : b ≤ 1) (hc : c ≤ 1) : ones (p + b) ≤ ones (2 * p + b + c) := by
    interval_cases b <;> interval_cases c <;> simp [A, B, C, E]
  have N (q : List ℕ) : nextBit q ≤ 1 := by unfold nextBit; split <;> decide
  apply monotone_nat_of_le_succ
  rintro (_ | _ | n)
  · decide +kernel
  · decide +kernel
  exact S _ _ _ (N _) (N _)
