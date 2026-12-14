import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1

/-! Classify the powers congruent to four modulo five. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1.H1 := by
  intro q e hd
  have hz : ((1 + q ^ e : ℕ) : ZMod 5) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  let x : ZMod 5 := q
  change 1 + x ^ e = 0 at hz
  have hx : x ≠ 0 := by
    intro hzero
    cases e <;> simp [hzero] at hz <;> revert hz <;> decide
  have period : ∀ a : ZMod 5, a ≠ 0 → a ^ 4 = 1 := by decide
  have he : e % 4 + 4 * (e / 4) = e := Nat.mod_add_div _ _
  rw [← he, pow_add, pow_mul, period x hx, one_pow, mul_one] at hz
  have table : ∀ (a : ZMod 5) (r : Fin 4), 1 + a ^ r.val = 0 →
      (a.val = 4 ∧ r.val % 2 = 1) ∨ ((a.val = 2 ∨ a.val = 3) ∧ r.val = 2) := by
    decide
  rcases table x ⟨e % 4, Nat.mod_lt _ (by decide)⟩ hz with h | h
  · left
    refine ⟨h.1, e / 2, ?_⟩
    have hodd : e % 4 % 2 = 1 := h.2
    omega
  · exact Or.inr h
