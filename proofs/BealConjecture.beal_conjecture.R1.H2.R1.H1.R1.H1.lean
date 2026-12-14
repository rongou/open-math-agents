import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro A B C p _ _ _ hp hpp hab hC heq
  obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 3 := ⟨(p - 3) / 2, by have := hpp.eq_two_or_odd; omega⟩
  rw [← ZMod.val_natCast] at hC
  have hs := (by decide : ∀ a b : ZMod 16, a.val % 2 = 1 ∨ b.val % 2 = 1 → a ^ 4 + b ^ 4 = 1 ∨ a ^ 4 + b ^ 4 = 2) A B (by
    simp [ZMod.val_natCast]; by_contra h
    exact (by decide : ¬2 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd ⟨A / 2, by omega⟩ ⟨B / 2, by omega⟩))
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, heq, Nat.cast_pow] at hs
  set c : ZMod 16 := (C : ZMod 16)
  have hp3 : ∀ n, c ^ (2 * n + 3) = c ^ 3 ∨ c ^ (2 * n + 3) = c ^ 5 := fun n => by
    induction n with
    | zero => left; rfl
    | succ n ih =>
      rw [Nat.mul_succ, add_right_comm, pow_add]
      rcases ih with e | e <;> rw [e]
      · right; ring
      · exact (by decide : ∀ x : ZMod 16, x ^ 5 * x ^ 2 = x ^ 3 ∨ x ^ 5 * x ^ 2 = x ^ 5) c
  exact hC ((by decide : ∀ x : ZMod 16, x ^ 3 = 1 ∨ x ^ 3 = 2 ∨ x ^ 5 = 1 ∨ x ^ 5 = 2 → x.val = 1) c
    (by rcases hp3 k with e | e <;> rw [e] at hs <;> tauto))
