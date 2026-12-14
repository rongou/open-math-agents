import OMAStatements.S_oeis_a254074

open OMA.S_oeis_a254074 in
theorem OMA.solution : type_of% @OMA.S_oeis_a254074.main := by
  rintro n ⟨⟨h5, -, h⟩, -, -, g⟩ d
  have p : n ≠ 0 := by rintro rfl; simp at h5
  have := h (n % 10) (by rw [Nat.digits_def' (by norm_num) (by omega)]; simp)
  obtain ⟨q, rfl⟩ : ∃ q, n = 10 * q + 5 := ⟨n / 10, by omega⟩
  have := g 2 (by
    rw [show (10 * q + 5) ^ 2 = 5 + 10 * (2 + 10 * (q ^ 2 + q)) by ring,
      Nat.digits_add _ (by omega) _ _ (by omega) (by omega),
      Nat.digits_add _ (by omega) _ _ (by omega) (by omega)]
    simp)
  omega
