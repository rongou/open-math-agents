import OMAReductions.R_oeis_a114784_R2
import Mathlib

namespace OMA.Sol_a114784
open OMA.S_oeis_a114784

theorem p1 : prime 1 = 2 := by
  show Nat.nth Nat.Prime 0 = 2
  exact Nat.nth_prime_zero_eq_two

theorem p3 : prime 3 = 5 := by
  show Nat.nth Nat.Prime 2 = 5
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num)

theorem rep_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ (10 ^ k - 1) / 9 := by
  have : 10 ≤ 10 ^ k := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

theorem not1 (k : ℕ) (hk : 1 ≤ k) : ¬ (prefixed k 2).Prime := by
  unfold prefixed
  have hl : (Nat.digits 10 2).length = 1 := by norm_num
  rw [hl, pow_one]
  have h := rep_pos k hk
  intro hp
  have h2 : 2 ∣ 2 * ((10 ^ k - 1) / 9) * 10 + 2 := ⟨(10 ^ k - 1) / 9 * 10 + 1, by ring⟩
  have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 h2)
  omega

theorem not3 (k : ℕ) (hk : 1 ≤ k) : ¬ (prefixed k 5).Prime := by
  unfold prefixed
  have hl : (Nat.digits 10 5).length = 1 := by norm_num
  rw [hl, pow_one]
  have h := rep_pos k hk
  intro hp
  have h5 : 5 ∣ 2 * ((10 ^ k - 1) / 9) * 10 + 5 := ⟨(10 ^ k - 1) / 9 * 4 + 1, by ring⟩
  have := (Nat.Prime.eq_one_or_self_of_dvd hp 5 h5)
  omega

end OMA.Sol_a114784

open OMA.Sol_a114784 OMA.S_oeis_a114784 in
theorem OMA.solution : OMA.R_oeis_a114784_R2.H2 := by
  intro n _ hP
  obtain ⟨k, hk, hp⟩ := hP
  constructor
  · rintro rfl
    rw [p1] at hp
    exact not1 k hk hp
  · rintro rfl
    rw [p3] at hp
    exact not3 k hk hp
