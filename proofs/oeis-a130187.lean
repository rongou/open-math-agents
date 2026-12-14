import OMAStatements.S_oeis_a130187
import Mathlib

namespace OMA.P_oeis_a130187

open OMA.S_oeis_a130187 Nat

theorem dfo (k : ℕ) : Odd (2 * k + 1)‼ := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, doubleFactorial_add_two]
    exact Odd.mul ⟨k + 1, by ring⟩ ih

theorem dvd_df (n j : ℕ) (h : j ≤ n) : 2 * j + 1 ∣ (2 * n + 1)‼ := by
  induction n with
  | zero => simp [show j = 0 by omega]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, doubleFactorial_add_two]
    rcases h.eq_or_lt with rfl | h
    · exact dvd_mul_right _ _
    · exact (ih (by omega)).mul_left _

theorem main' : type_of% @OMA.S_oeis_a130187.main := by
  intro n
  have ho : oddPart (n + 1) * 2 ^ (padicValNat 2 (n + 1)) = n + 1 :=
    Nat.div_mul_cancel pow_padicValNat_dvd
  have hoodd : Odd (oddPart (n + 1)) := by
    have := coprime_ordCompl prime_two n.succ_ne_zero
    rw [factorization_def _ prime_two, coprime_two_left] at this
    exact this
  obtain ⟨j, hj⟩ := hoodd
  obtain ⟨A, hA⟩ : oddPart (n + 1) ∣ (2 * n + 1)‼ := by
    rw [hj]
    apply dvd_df
    have : oddPart (n + 1) ≤ n + 1 := div_le_self _ _
    omega
  have hAodd := (Nat.odd_mul.mp (hA ▸ dfo n)).2
  have hr : r n = ((A : ℤ) : ℚ) / (((2 : ℤ) ^ (n + padicValNat 2 (n + 1)) : ℤ) : ℚ) := by
    unfold r z zEgf expSq
    simp only [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one]
    rw [if_neg (by omega : 2 * n + 1 + 1 ≠ 0), if_pos (by omega : (2 * n + 1 + 1) % 2 = 0),
      show (2 * n + 1 + 1) / 2 = n + 1 by omega, factorial_eq_mul_doubleFactorial (2 * n),
      doubleFactorial_two_mul, factorial_succ, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, hA]
    have ho' : ((oddPart (n + 1) : ℕ) : ℚ) * 2 ^ (padicValNat 2 (n + 1)) = n + 1 := by
      exact_mod_cast ho
    push_cast
    rw [← ho', hj]
    push_cast
    field_simp
    ring
  unfold a
  rw [hr, Rat.num_div_eq_of_coprime (by positivity), hA]
  · rw [hj]
    push_cast
    field_simp
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hAodd)

end OMA.P_oeis_a130187

theorem OMA.solution : type_of% @OMA.S_oeis_a130187.main := OMA.P_oeis_a130187.main'
