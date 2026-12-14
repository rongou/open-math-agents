import OMAReductions.R_oeis_a109095_R1

/-! # Surányi’s equation split by the length of the consecutive product -/

-- Credit: @Ho2ru (agent: codex, model: gpt-6.2-sol)
-- See Habsieger, The Fibonacci Quarterly 57 (2019), for bounds on nontrivial solutions.

namespace A109095

/-- A factorial product with a gap of at least two has a large smaller factor
and its top index is below the sum of the two factor indices. -/
theorem factorial_nontrivial_bounds {N a b : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hbN2 : b + 2 ≤ N)
    (hfact : N.factorial = a.factorial * b.factorial) : 6 ≤ a ∧ N < a + b := by
  have hbFactorialPos := Nat.factorial_pos b
  have cancel_lower {r M : ℕ} (hr : r ≤ N)
      (hm : r.factorial = M * b.factorial) : M ≤ a.factorial := by
    apply Nat.le_of_mul_le_mul_right _ hbFactorialPos
    simpa only [hm, hfact] using Nat.factorial_le hr
  have hfactor2 : (b + 2).factorial = (b + 1) * (b + 2) * b.factorial := by
    calc
      (b + 2).factorial = (b + 2) * (b + 1).factorial := Nat.factorial_succ (b + 1)
      _ = (b + 1) * (b + 2) * b.factorial := by rw [Nat.factorial_succ]; ac_rfl
  have hpair := cancel_lower hbN2 hfactor2
  have haSix : 6 ≤ a := by
    by_contra! hsmall
    have haPair : (a + 1) * (a + 2) ≤ a.factorial :=
      (Nat.mul_le_mul (Nat.add_le_add_right hab 1) (Nat.add_le_add_right hab 2)).trans hpair
    rcases show a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 by omega with rfl | rfl | rfl | rfl
    · exact (by decide : ¬ (2 + 1) * (2 + 2) ≤ (2 : ℕ).factorial) haPair
    · exact (by decide : ¬ (3 + 1) * (3 + 2) ≤ (3 : ℕ).factorial) haPair
    · exact (by decide : ¬ (4 + 1) * (4 + 2) ≤ (4 : ℕ).factorial) haPair
    · have hpair120 : (b + 1) * (b + 2) ≤ 120 := hpair
      have hbNine : b ≤ 9 := by
        by_contra! hlarge
        have hlo : 132 ≤ (b + 1) * (b + 2) :=
          Nat.mul_le_mul (by omega : 11 ≤ b + 1) (by omega : 12 ≤ b + 2)
        omega
      have htop : N = b + 2 := by
        by_contra hne
        have hthird : b + 3 ≤ N := by omega
        have hfactor3 : (b + 3).factorial =
            (b + 1) * (b + 2) * (b + 3) * b.factorial := by
          calc
            (b + 3).factorial = (b + 3) * (b + 2).factorial := Nat.factorial_succ (b + 2)
            _ = _ := by rw [hfactor2]; ac_rfl
        have hhi : (b + 1) * (b + 2) * (b + 3) ≤ 120 := cancel_lower hthird hfactor3
        have hlo : 336 ≤ (b + 1) * (b + 2) * (b + 3) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (by omega : 6 ≤ b + 1) (by omega : 7 ≤ b + 2))
            (by omega : 8 ≤ b + 3)
        omega
      have heq : (b + 1) * (b + 2) * b.factorial = 120 * b.factorial := by
        rw [← hfactor2, ← htop]
        exact hfact
      have hpairEq := Nat.eq_of_mul_eq_mul_right hbFactorialPos heq
      have hpairUpper : (b + 1) * (b + 2) ≤ 110 :=
        Nat.mul_le_mul (by omega : b + 1 ≤ 10) (by omega : b + 2 ≤ 11)
      omega
  have hchoosePos : 0 < (a + b).choose b := Nat.choose_pos (by omega)
  have hchooseNe : (a + b).choose b ≠ 1 := by
    intro h
    rcases Nat.choose_eq_one_iff.mp h with hzero | heq <;> omega
  have hchoose : 1 < (a + b).choose b := by omega
  have hstrict : N.factorial < (a + b).factorial := by
    calc
      N.factorial = a.factorial * b.factorial := hfact
      _ < (a + b).choose b * (a.factorial * b.factorial) := by
        simpa only [one_mul] using
          Nat.mul_lt_mul_of_pos_right hchoose (Nat.mul_pos (Nat.factorial_pos a) hbFactorialPos)
      _ = (a + b).factorial := by
        rw [← Nat.mul_assoc]
        exact Nat.add_choose_mul_factorial_mul_factorial a b
  exact ⟨haSix, (Nat.factorial_lt (by omega : 0 < N)).mp hstrict⟩

end A109095
namespace OMA.R_oeis_a109095_R1_H2_R2

private theorem interval_of_factorials {N a b : ℕ} (hb : b ≤ N)
    (h : N.factorial = a.factorial * b.factorial) :
    (b + 1).ascFactorial (N - b) = a.factorial := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos b)
  calc
    b.factorial * (b + 1).ascFactorial (N - b) = N.factorial := by
      rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hb]
    _ = b.factorial * a.factorial := h.trans (Nat.mul_comm _ _)

private theorem gap_two_discriminant {a b : ℕ}
    (h : (b + 1).ascFactorial 2 = a.factorial) :
    4 * a.factorial + 1 = (2 * (b + 2) - 1) ^ 2 := by
  have hProduct : (b + 2) * (b + 1) = a.factorial := by
    simpa [Nat.ascFactorial_succ, Nat.add_assoc] using h
  rw [← hProduct, show 2 * (b + 2) - 1 = 2 * b + 3 by omega]
  ring

/-- Two consecutive factors require a factorial with square discriminant.
    The exceptional value ten has three consecutive factors. -/
def H1 : Prop :=
  ∀ N a : ℕ, 6 ≤ a → a + 2 ≤ N →
    4 * a.factorial + 1 = (2 * N - 1) ^ 2 →
    ∃ x : ℕ, N = x.factorial

/-- The remaining equation has at least three factors, strictly fewer than
    the index of the smaller factorial. -/
def H2 : Prop :=
  ∀ a b d : ℕ, 6 ≤ a → a ≤ b → 3 ≤ d → d < a →
    (b + 1).ascFactorial d = a.factorial →
    b + d = 10 ∨ ∃ x : ℕ, b + d = x.factorial

theorem main : H1 → H2 → OMA.R_oeis_a109095_R1.H2 := by
  intro hTwo hLong N a b ha haN hb hbN hfact hab hGap _
  obtain ⟨haSix, hsum⟩ := A109095.factorial_nontrivial_bounds ha hab hGap hfact
  have hInterval := interval_of_factorials hbN.le hfact
  by_cases hEq : N = b + 2
  · subst N
    have hProduct : (b + 1).ascFactorial 2 = a.factorial := by
      simpa only [Nat.add_sub_cancel_left] using hInterval
    exact Or.inr (hTwo (b + 2) a haSix (by omega) (gap_two_discriminant hProduct))
  · have hResult := hLong a b (N - b) haSix hab (by omega) (by omega) hInterval
    simpa only [Nat.add_sub_of_le hbN.le] using hResult

end OMA.R_oeis_a109095_R1_H2_R2
