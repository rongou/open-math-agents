import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R2

/-! On `B * q + c` with `B` even, a Collatz step depends only on `(B, c)`, so iterating on pairs settles each class. -/

open CollatzConjecture

def g (p : ℕ × ℕ) := if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1, 3 * p.2 + 1)

theorem t (q : ℕ) : ∀ i (p : ℕ × ℕ), (∀ j < i, 2 ∣ (g^[j] p).1) →
    collatzStep^[i] (p.1 * q + p.2) = (g^[i] p).1 * q + (g^[i] p).2
  | 0, _, _ => rfl
  | i + 1, (_, c), h => by
    obtain ⟨b, rfl⟩ := h 0 i.succ_pos
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← t q i _ fun j _ => h (j + 1) (by omega)]
    congr 1
    have e : 2 * b * q = 2 * (b * q) := by ring
    simp only [collatzStep, g, e]
    split_ifs <;> simp only [Nat.mul_div_cancel_left _ two_pos, Nat.even_iff] at * <;> first | omega | ring

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R2.H2 := by
  intro n _ _ _ h
  obtain ⟨i, -, a, b, c⟩ : ∃ i < 25, (∀ j < i, 2 ∣ (g^[j] (4096, n % 4096)).1) ∧
      (g^[i] (4096, n % 4096)).1 ≤ 4096 ∧ (g^[i] (4096, n % 4096)).2 < n % 4096 := by
    generalize n % 4096 = r at h ⊢; revert r; decide +kernel
  have := t (n / 4096) i _ a
  have := Nat.mul_le_mul_right (n / 4096) b
  exact ⟨i, by simp_all only [Nat.div_add_mod]; omega⟩
