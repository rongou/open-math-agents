import OMAStatements.S_mo_449617

namespace OMA.X_mo_449617

open OMA.S_mo_449617

theorem sep (m x y : ℕ) (hx : x < 2 ^ m) (hy : y < 2 ^ m) (hxy : x ≠ y) :
    ∃ t : Fin m, (x.testBit t = true ↔ ¬ y.testBit t = true) := by
  by_contra hne
  push_neg at hne
  apply hxy
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · have := hne ⟨i, hi⟩
    simp only at this
    cases hxb : x.testBit i <;> cases hyb : y.testBit i <;> simp_all
  · have h1 : x < 2 ^ i := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : y < 2 ^ i := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

end OMA.X_mo_449617

open OMA.S_mo_449617 in
theorem OMA.solution : type_of% @OMA.S_mo_449617.main := by
  intro n m hn hm
  refine ⟨.imp (.imp (.var ⟨0, by omega⟩) .bot) .bot,
    fun t p => p.1 ≤ n - 3 ∨ (p.1 = n - 2 ∧ p.2.testBit t = true), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv
    have h00 : ((0 : ℕ), (0 : ℕ)) ∈ lanternSet n m := by
      left; simp
    have := hv (fun _ _ => False) (by intro a w _ w' _ _ h; exact h) _ h00
    simp only [forces] at this
    exact this _ h00 (Or.inl rfl) (fun _ _ _ h => h)
  · intro a w hw w' hw' hle hv
    rcases hle with rfl | hlt
    · exact hv
    · left
      rcases hv with h | ⟨h, _⟩ <;> omega
  · intro x y hx hy hxy
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    obtain ⟨t, ht⟩ := OMA.X_mo_449617.sep m x y (by omega) (by omega) hxy
    refine ⟨t, ?_⟩
    have hne : ¬ (n - 2 ≤ n - 3) := by omega
    simp only [hne, false_or, true_and]
    exact ht
  · intro i j _ hi t
    exact Or.inl hi
  · intro t h
    rcases h with h | ⟨h, _⟩ <;> simp at h <;> omega
  · intro w hw
    simp only [forces]
    intro w' hw' hle hneg
    by_cases h0 : w'.1 = 0
    · apply hneg w' hw' (Or.inl rfl)
      left; omega
    · have h00 : ((0 : ℕ), (0 : ℕ)) ∈ lanternSet n m := by
        left; simp
      apply hneg _ h00 (Or.inr (by simp; omega))
      left; simp
