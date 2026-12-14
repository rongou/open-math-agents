import OMAStatements.S_mo_210037

open OMA.S_mo_210037

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210037.main) := by
  rintro ⟨θ, h⟩
  obtain ⟨C, hC, hb⟩ := h 1 one_pos
  set n : ℕ := ⌈C⌉₊ + 1 with hn
  have hX : (1:ℝ) ≤ (n:ℝ) := by
    rw [hn]; push_cast; linarith [(Nat.cast_nonneg ⌈C⌉₊ : (0:ℝ) ≤ _)]
  have key := hb (n:ℝ) 1 hX le_rfl (0:ℤ) 1 one_pos (by simp) 0
  have hS : S (((0:ℤ):ℝ) / ((1:ℕ):ℝ) + 0) (n:ℝ) 1 = (n : ℂ) := by
    simp [S, e]
  have hM : major 0 1 0 (n:ℝ) 1 = 0 := by
    simp [major]
  rw [hS, hM] at key
  simp at key
  have hc : C < (n:ℝ) := by
    have := Nat.le_ceil C
    rw [hn]; push_cast; linarith
  linarith
