import OMAStatements.S_mo_396643
import Mathlib

open OMA.S_mo_396643
private lemma diag₁ (a : ℕ) (ha : 0 < a) : k1 a a = 1 := by
  simp only [k1, Nat.gcd_self]; field_simp <;> ring
private lemma diag₂ (a : ℕ) (ha : 0 < a) : k2 a a = 1 := by
  simp only [k2, Nat.gcd_self]; field_simp <;> ring
private lemma bounds (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : (Nat.gcd a b : ℝ) ≤ a ∧ (Nat.gcd a b : ℝ) ≤ b := by
  constructor
  · exact_mod_cast Nat.gcd_le_left b ha
  · exact_mod_cast Nat.gcd_le_right a hb

theorem OMA.solution : type_of% @OMA.S_mo_396643.main := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, diag₁, ?_⟩
    · intro a b ha hb; unfold k1; positivity
    · intro a b ha hb; simp [k1, Nat.gcd_comm, add_comm]
    · intro a b ha hb; rw [diag₁ a ha, k1, div_le_iff₀ (by positivity)]; obtain ⟨h,j⟩ := bounds a b ha hb; linarith
    · intro a b ha hb; constructor
      · intro e; rw [diag₁ a ha, k1, div_eq_iff (by positivity)] at e
        obtain ⟨h,j⟩ := bounds a b ha hb
        have : (a : ℝ) = b := by linarith
        exact_mod_cast this
      · rintro rfl; rfl
    · intro a b c ha hb hc; simp [k1, Nat.gcd_mul_right]; field_simp <;> ring
  · refine ⟨?_, ?_, ?_, ?_, diag₂, ?_⟩
    · intro a b ha hb; unfold k2; positivity
    · intro a b ha hb; simp [k2, Nat.gcd_comm, mul_comm]
    · intro a b ha hb; rw [diag₂ a ha, k2, div_le_iff₀ (by positivity), one_mul, pow_two]; obtain ⟨h,j⟩ := bounds a b ha hb; exact mul_le_mul h j (by positivity) (by positivity)
    · intro a b ha hb; constructor
      · intro e; rw [diag₂ a ha, k2, div_eq_iff (by positivity), one_mul, pow_two] at e
        obtain ⟨h,j⟩ := bounds a b ha hb
        have p : (0:ℝ) < Nat.gcd a b := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
        have x := mul_le_mul_of_nonneg_left j (le_of_lt p)
        have y := mul_le_mul_of_nonneg_right h (le_of_lt p)
        have A : (Nat.gcd a b : ℝ) = a := by by_contra! n; have := mul_lt_mul_of_pos_right (lt_of_le_of_ne h n) (show (0:ℝ)<b by positivity); linarith
        have B : (Nat.gcd a b : ℝ) = b := by by_contra! n; have := mul_lt_mul_of_pos_left (lt_of_le_of_ne j n) (show (0:ℝ)<a by positivity); linarith
        exact_mod_cast A.symm.trans B
      · rintro rfl; rfl
    · intro a b c ha hb hc; simp [k2, Nat.gcd_mul_right]; field_simp <;> ring
