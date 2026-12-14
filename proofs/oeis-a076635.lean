import OMAStatements.S_oeis_a076635

open OMA.S_oeis_a076635 (b)

private theorem recurrence (n k : ℕ) :
    b n (k + 3) = |b n (k + 2)| - b n (k + 1) ^ 2 := by
  rw [b] <;> first | rfl | omega

/-- For n = 1 the terms from b(2) onward repeat the block (1, 0, -1). -/
private theorem cycle (m : ℕ) :
    b 1 (3 * m + 2) = 1 ∧ b 1 (3 * m + 3) = 0 ∧ b 1 (3 * m + 4) = -1 := by
  induction m with
  | zero => norm_num [b]
  | succ m ih =>
    obtain ⟨_, h₃, h₄⟩ := ih
    change b 1 (3 * m + 5) = 1 ∧ b 1 (3 * m + 6) = 0 ∧ b 1 (3 * m + 7) = -1
    have h₅ : b 1 (3 * m + 5) = 1 := by
      rw [recurrence 1 (3 * m + 2), h₄, h₃]
      norm_num
    have h₆ : b 1 (3 * m + 6) = 0 := by
      rw [recurrence 1 (3 * m + 3), h₅, h₄]
      norm_num
    have h₇ : b 1 (3 * m + 7) = -1 := by
      rw [recurrence 1 (3 * m + 4), h₆, h₅]
      norm_num
    exact ⟨h₅, h₆, h₇⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076635.main) := by
  intro h
  obtain ⟨A, hA⟩ := (h 1 (by decide)).1
  have hp := hA (3 * A + 3) (by omega)
  simp [(cycle A).2.1] at hp
