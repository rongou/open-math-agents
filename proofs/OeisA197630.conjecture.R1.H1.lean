import OMAReductions.R_OeisA197630_conjecture_R1
import Mathlib

/-! The indices `2, ..., 6` correspond to the primes `3, 5, 7, 11, 13`; the kernel evaluates the
Lerch quotients `0, 13, 1356, 123229034, 79417031713`, and only `13` is prime. -/

namespace OMA.Helpers.A197630H1

theorem a_eq (n : ℕ) (h : 1 < n) :
    OeisA197630.a n = OeisA197630.lerchQuotient (Nat.nth Nat.Prime (n - 1)) := by
  simp [OeisA197630.a, h]

theorem nth_five : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num)

theorem lq3 : OeisA197630.lerchQuotient 3 = 0 := by decide +kernel
theorem lq5 : OeisA197630.lerchQuotient 5 = 13 := by decide +kernel
theorem lq7 : OeisA197630.lerchQuotient 7 = 1356 := by decide +kernel
theorem lq11 : OeisA197630.lerchQuotient 11 = 123229034 := by decide +kernel
theorem lq13 : OeisA197630.lerchQuotient 13 = 79417031713 := by decide +kernel

end OMA.Helpers.A197630H1

open OMA.Helpers.A197630H1 in
theorem OMA.solution : OMA.R_OeisA197630_conjecture_R1.H1 := by
  intro n h1 h6 hp
  rw [a_eq n h1] at hp ⊢
  interval_cases n
  · rw [show 2 - 1 = 1 from rfl, Nat.nth_prime_one_eq_three, lq3] at hp
    exact absurd hp Nat.not_prime_zero
  · rw [show 3 - 1 = 2 from rfl, Nat.nth_prime_two_eq_five, lq5]
  · rw [show 4 - 1 = 3 from rfl, Nat.nth_prime_three_eq_seven, lq7] at hp
    norm_num at hp
  · rw [show 5 - 1 = 4 from rfl, Nat.nth_prime_four_eq_eleven, lq11] at hp
    norm_num at hp
  · rw [show 6 - 1 = 5 from rfl, nth_five, lq13] at hp
    norm_num at hp
