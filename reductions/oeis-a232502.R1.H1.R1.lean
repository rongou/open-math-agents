import OMAReductions.R_oeis_a232502_R1
import Mathlib

/-
Every n with 4 < n <= 20 has a(n) > 0, by one explicit summand.
The leftover is every n > 20.
-/

namespace OMA.R_oeis_a232502_R1_H1_R1

open OMA.S_oeis_a232502

private theorem prime_eq (k p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = k - 1) :
    prime k = p := by
  unfold prime
  simpa [hc] using Nat.nth_count hp

private theorem at_5 : 0 < a 5 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 3 = 5 := prime_eq 3 5 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 5 - 2 = 3 by decide, hk, hm]
    norm_num

private theorem at_6 : 0 < a 6 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 4 = 7 := prime_eq 4 7 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 6 - 2 = 4 by decide, hk, hm]
    norm_num

private theorem at_7 : 0 < a 7 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 5 = 11 := prime_eq 5 11 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 7 - 2 = 5 by decide, hk, hm]
    norm_num

private theorem at_8 : 0 < a 8 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 6 = 13 := prime_eq 6 13 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 8 - 2 = 6 by decide, hk, hm]
    norm_num

private theorem at_9 : 0 < a 9 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 7 = 17 := prime_eq 7 17 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 9 - 2 = 7 by decide, hk, hm]
    norm_num

private theorem at_10 : 0 < a 10 := by
  have hk : prime 3 = 5 := prime_eq 3 5 (by decide) (by decide +kernel)
  have hm : prime 7 = 17 := prime_eq 7 17 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨3, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 10 - 3 = 7 by decide, hk, hm]
    norm_num

private theorem at_11 : 0 < a 11 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 9 = 23 := prime_eq 9 23 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 11 - 2 = 9 by decide, hk, hm]
    norm_num

private theorem at_12 : 0 < a 12 := by
  have hk : prime 3 = 5 := prime_eq 3 5 (by decide) (by decide +kernel)
  have hm : prime 9 = 23 := prime_eq 9 23 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨3, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 12 - 3 = 9 by decide, hk, hm]
    norm_num

private theorem at_13 : 0 < a 13 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 11 = 31 := prime_eq 11 31 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 13 - 2 = 11 by decide, hk, hm]
    norm_num

private theorem at_14 : 0 < a 14 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 12 = 37 := prime_eq 12 37 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 14 - 2 = 12 by decide, hk, hm]
    norm_num

private theorem at_15 : 0 < a 15 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 13 = 41 := prime_eq 13 41 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 15 - 2 = 13 by decide, hk, hm]
    norm_num

private theorem at_16 : 0 < a 16 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 14 = 43 := prime_eq 14 43 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 16 - 2 = 14 by decide, hk, hm]
    norm_num

private theorem at_17 : 0 < a 17 := by
  have hk : prime 7 = 17 := prime_eq 7 17 (by decide) (by decide +kernel)
  have hm : prime 10 = 29 := prime_eq 10 29 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨7, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 17 - 7 = 10 by decide, hk, hm]
    norm_num

private theorem at_18 : 0 < a 18 := by
  have hk : prime 2 = 3 := prime_eq 2 3 (by decide) (by decide +kernel)
  have hm : prime 16 = 53 := prime_eq 16 53 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨2, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 18 - 2 = 16 by decide, hk, hm]
    norm_num

private theorem at_19 : 0 < a 19 := by
  have hk : prime 3 = 5 := prime_eq 3 5 (by decide) (by decide +kernel)
  have hm : prime 16 = 53 := prime_eq 16 53 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨3, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 19 - 3 = 16 by decide, hk, hm]
    norm_num

private theorem at_20 : 0 < a 20 := by
  have hk : prime 3 = 5 := prime_eq 3 5 (by decide) (by decide +kernel)
  have hm : prime 17 = 59 := prime_eq 17 59 (by decide) (by decide +kernel)
  refine Finset.card_pos.mpr ⟨3, ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact Finset.mem_Ioo.mpr ⟨by decide, by decide⟩
  · decide
  · rw [show 20 - 3 = 17 by decide, hk, hm]
    norm_num

private theorem block (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 20) : 0 < a n := by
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

def H1 : Prop := ∀ n : ℕ, 4 < n → n ≤ 20 → 0 < a n

def H2 : Prop := ∀ n : ℕ, 20 < n → 0 < a n

theorem H1_holds : H1 := by
  intro n hgt hle
  exact block n (Nat.succ_le_of_lt hgt) hle

theorem main : H1 → H2 → OMA.R_oeis_a232502_R1.H1 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 20
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a232502_R1_H1_R1
