import OMAStatements.S_oeis_a161580

open OMA.S_oeis_a161580

theorem P (a : ℕ) (h : a % 2 = 0) : A010060 a + A010060 (a + 1) = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i := ⟨a / 2, by omega⟩
  rcases i.eq_zero_or_pos with rfl | h
  · rfl
  simp only [A010060, Nat.digits_def' one_lt_two (by omega : 0 < 2 * i),
    Nat.digits_def' one_lt_two (by omega : 0 < 2 * i + 1), List.sum_cons,
    show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a161580.main := by
  intro k hk n m hnm hn hm hgap
  let W j := if j % 2 = 1 then A010060 j else A010060 (j + k - 1)
  have t j : A010060 j < 2 := Nat.mod_lt _ two_pos
  have F j : (W (j + 1) + W j + A010060 j + A010060 (j + k)) % 2 = 0 ∧
      (A010060 j + A010060 (j + k) = 1 → (W j + A010060 j) % 2 = 0) := by
    have := P (j + k - 1); have := P j; have := P (j + 1)
    simp only [W, show j + k - 1 + 1 = j + k by omega, show j + 1 + k - 1 = j + k by omega] at *
    split_ifs <;> omega
  have c d (h : n + 1 + d ≤ m) : (W (n + 1 + d) + W n + 1) % 2 = 0 := by
    induction d with
    | zero => have := F n; rw [add_zero]; omega
    | succ d ih =>
      have := ih (by omega); have := F (n + 1 + d); have := hgap (n + 1 + d) (by omega) (by omega)
      have := t (n + 1 + d); have := t (n + 1 + d + k)
      rw [← add_assoc]; omega
  have := c (m - n - 1) (by omega)
  rw [show n + 1 + (m - n - 1) = m by omega] at this
  have := (F m).2 hm; have := (F n).2 hn; have := t m; have := t n
  omega
