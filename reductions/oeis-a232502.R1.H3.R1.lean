import OMAReductions.R_oeis_a232502_R1
import Mathlib

/-
Every n with 4 < n <= 20 has k with 2k < n such that 2 * prime(n-k) + prime(k) is prime.
The leftover is every n > 20.
-/

namespace OMA.R_oeis_a232502_R1_H3_R1

open OMA.S_oeis_a232502

private theorem prime_eq (k p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = k - 1) :
    prime k = p := by
  unfold prime
  simpa [hc] using Nat.nth_count hp

private theorem at_5 :
    ∃ k, 0 < k ∧ 2 * k < 5 ∧ (2 * prime (5 - k) + prime k).Prime := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 3 = 5 := prime_eq 3 5 (by decide) (by decide +kernel)
  refine ⟨2, by decide, by decide, ?_⟩
  rw [show 5 - 2 = 3 by decide, hk, hm]
  norm_num

private theorem at_6 :
    ∃ k, 0 < k ∧ 2 * k < 6 ∧ (2 * prime (6 - k) + prime k).Prime := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 4 = 7 := prime_eq 4 7 (by decide) (by decide +kernel)
  refine ⟨2, by decide, by decide, ?_⟩
  rw [show 6 - 2 = 4 by decide, hk, hm]
  norm_num

private theorem at_7 :
    ∃ k, 0 < k ∧ 2 * k < 7 ∧ (2 * prime (7 - k) + prime k).Prime := by
  have hk : prime 3 = 5 := prime_eq 3 5 (by decide) (by decide +kernel)
  have hm : prime 4 = 7 := prime_eq 4 7 (by decide) (by decide +kernel)
  refine ⟨3, by decide, by decide, ?_⟩
  rw [show 7 - 3 = 4 by decide, hk, hm]
  norm_num

private theorem at_8 :
    ∃ k, 0 < k ∧ 2 * k < 8 ∧ (2 * prime (8 - k) + prime k).Prime := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 6 = 13 := prime_eq 6 13 (by decide) (by decide +kernel)
  refine ⟨2, by decide, by decide, ?_⟩
  rw [show 8 - 2 = 6 by decide, hk, hm]
  norm_num

private theorem at_9 :
    ∃ k, 0 < k ∧ 2 * k < 9 ∧ (2 * prime (9 - k) + prime k).Prime := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 7 = 17 := prime_eq 7 17 (by decide) (by decide +kernel)
  refine ⟨2, by decide, by decide, ?_⟩
  rw [show 9 - 2 = 7 by decide, hk, hm]
  norm_num

private theorem at_10 :
    ∃ k, 0 < k ∧ 2 * k < 10 ∧ (2 * prime (10 - k) + prime k).Prime := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 8 = 19 := prime_eq 8 19 (by decide) (by decide +kernel)
  refine ⟨2, by decide, by decide, ?_⟩
  rw [show 10 - 2 = 8 by decide, hk, hm]
  norm_num

private theorem at_11 :
    ∃ k, 0 < k ∧ 2 * k < 11 ∧ (2 * prime (11 - k) + prime k).Prime := by
  have hk : prime 3 = 5 := prime_eq 3 5 (by decide) (by decide +kernel)
  have hm : prime 8 = 19 := prime_eq 8 19 (by decide) (by decide +kernel)
  refine ⟨3, by decide, by decide, ?_⟩
  rw [show 11 - 3 = 8 by decide, hk, hm]
  norm_num

private theorem at_12 :
    ∃ k, 0 < k ∧ 2 * k < 12 ∧ (2 * prime (12 - k) + prime k).Prime := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 10 = 29 := prime_eq 10 29 (by decide) (by decide +kernel)
  refine ⟨2, by decide, by decide, ?_⟩
  rw [show 12 - 2 = 10 by decide, hk, hm]
  norm_num

private theorem at_13 :
    ∃ k, 0 < k ∧ 2 * k < 13 ∧ (2 * prime (13 - k) + prime k).Prime := by
  have hk : prime 4 = 7 := prime_eq 4 7 (by decide) (by decide +kernel)
  have hm : prime 9 = 23 := prime_eq 9 23 (by decide) (by decide +kernel)
  refine ⟨4, by decide, by decide, ?_⟩
  rw [show 13 - 4 = 9 by decide, hk, hm]
  norm_num

private theorem at_14 :
    ∃ k, 0 < k ∧ 2 * k < 14 ∧ (2 * prime (14 - k) + prime k).Prime := by
  have hk : prime 3 = 5 := prime_eq 3 5 (by decide) (by decide +kernel)
  have hm : prime 11 = 31 := prime_eq 11 31 (by decide) (by decide +kernel)
  refine ⟨3, by decide, by decide, ?_⟩
  rw [show 14 - 3 = 11 by decide, hk, hm]
  norm_num

private theorem at_15 :
    ∃ k, 0 < k ∧ 2 * k < 15 ∧ (2 * prime (15 - k) + prime k).Prime := by
  have hk : prime 3 = 5 := prime_eq 3 5 (by decide) (by decide +kernel)
  have hm : prime 12 = 37 := prime_eq 12 37 (by decide) (by decide +kernel)
  refine ⟨3, by decide, by decide, ?_⟩
  rw [show 15 - 3 = 12 by decide, hk, hm]
  norm_num

private theorem at_16 :
    ∃ k, 0 < k ∧ 2 * k < 16 ∧ (2 * prime (16 - k) + prime k).Prime := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 14 = 43 := prime_eq 14 43 (by decide) (by decide +kernel)
  refine ⟨2, by decide, by decide, ?_⟩
  rw [show 16 - 2 = 14 by decide, hk, hm]
  norm_num

private theorem at_17 :
    ∃ k, 0 < k ∧ 2 * k < 17 ∧ (2 * prime (17 - k) + prime k).Prime := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 15 = 47 := prime_eq 15 47 (by decide) (by decide +kernel)
  refine ⟨2, by decide, by decide, ?_⟩
  rw [show 17 - 2 = 15 by decide, hk, hm]
  norm_num

private theorem at_18 :
    ∃ k, 0 < k ∧ 2 * k < 18 ∧ (2 * prime (18 - k) + prime k).Prime := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 16 = 53 := prime_eq 16 53 (by decide) (by decide +kernel)
  refine ⟨2, by decide, by decide, ?_⟩
  rw [show 18 - 2 = 16 by decide, hk, hm]
  norm_num

private theorem at_19 :
    ∃ k, 0 < k ∧ 2 * k < 19 ∧ (2 * prime (19 - k) + prime k).Prime := by
  have hk : prime 4 = 7 := prime_eq 4 7 (by decide) (by decide +kernel)
  have hm : prime 15 = 47 := prime_eq 15 47 (by decide) (by decide +kernel)
  refine ⟨4, by decide, by decide, ?_⟩
  rw [show 19 - 4 = 15 by decide, hk, hm]
  norm_num

private theorem at_20 :
    ∃ k, 0 < k ∧ 2 * k < 20 ∧ (2 * prime (20 - k) + prime k).Prime := by
  have hk : prime 4 = 7 := prime_eq 4 7 (by decide) (by decide +kernel)
  have hm : prime 16 = 53 := prime_eq 16 53 (by decide) (by decide +kernel)
  refine ⟨4, by decide, by decide, ?_⟩
  rw [show 20 - 4 = 16 by decide, hk, hm]
  norm_num

private theorem block (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 20) :
    ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime := by
  interval_cases n
  · exact at_5
  · exact at_6
  · exact at_7
  · exact at_8
  · exact at_9
  · exact at_10
  · exact at_11
  · exact at_12
  · exact at_13
  · exact at_14
  · exact at_15
  · exact at_16
  · exact at_17
  · exact at_18
  · exact at_19
  · exact at_20

private theorem band (n : ℕ) (hgt : 4 < n) (hle : n ≤ 20) :
    ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime := by
  exact block n (Nat.succ_le_of_lt hgt) hle

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 20 →
    ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 20 < n →
    ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime

theorem H1_holds : H1 := by
  intro n hgt hle
  exact band n hgt hle

theorem main : H1 → H2 → OMA.R_oeis_a232502_R1.H3 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 20
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a232502_R1_H3_R1
