import OMAReductions.R_oeis_a234308_R1
import Mathlib

/-
Every n with 4 < n <= 40 has k with 2k <= n such that phi(k^2) * phi(n-k) - 1 is Sophie Germain.
The leftover is every n > 40.
-/

namespace OMA.R_oeis_a234308_R1_H1_R1

open OMA.S_oeis_a234308

private theorem at_5 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 5 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (5 - k) - 1) := by
  refine ⟨2, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_6 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 6 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (6 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_7 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 7 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (7 - k) - 1) := by
  refine ⟨3, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_8 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 8 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (8 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_9 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 9 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (9 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_10 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 10 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (10 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_11 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 11 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (11 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_12 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 12 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (12 - k) - 1) := by
  refine ⟨6, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_13 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 13 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (13 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_14 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 14 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (14 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_15 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 15 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (15 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_16 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 16 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (16 - k) - 1) := by
  refine ⟨2, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_17 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 17 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (17 - k) - 1) := by
  refine ⟨8, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_18 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 18 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (18 - k) - 1) := by
  refine ⟨5, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_19 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 19 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (19 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_20 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 20 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (20 - k) - 1) := by
  refine ⟨2, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_21 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 21 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (21 - k) - 1) := by
  refine ⟨7, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_22 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 22 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (22 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_23 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 23 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (23 - k) - 1) := by
  refine ⟨2, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_24 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 24 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (24 - k) - 1) := by
  refine ⟨5, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_25 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 25 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (25 - k) - 1) := by
  refine ⟨7, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_26 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 26 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (26 - k) - 1) := by
  refine ⟨3, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_27 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 27 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (27 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_28 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 28 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (28 - k) - 1) := by
  refine ⟨2, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_29 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 29 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (29 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_30 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 30 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (30 - k) - 1) := by
  refine ⟨2, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_31 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 31 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (31 - k) - 1) := by
  refine ⟨5, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_32 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 32 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (32 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_33 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 33 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (33 - k) - 1) := by
  refine ⟨5, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_34 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 34 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (34 - k) - 1) := by
  refine ⟨3, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_35 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 35 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (35 - k) - 1) := by
  refine ⟨4, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_36 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 36 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (36 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_37 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 37 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (37 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_38 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 38 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (38 - k) - 1) := by
  refine ⟨2, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_39 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 39 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (39 - k) - 1) := by
  refine ⟨4, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem at_40 :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ 40 ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (40 - k) - 1) := by
  refine ⟨1, by decide, by decide, ?_⟩
  unfold IsSophieGermain
  set_option maxRecDepth 20000 in decide

private theorem block_5_16 (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 16) :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1) := by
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

private theorem block_17_28 (n : ℕ) (hlo : 17 ≤ n) (hhi : n ≤ 28) :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1) := by
  interval_cases n
  · exact at_17
  · exact at_18
  · exact at_19
  · exact at_20
  · exact at_21
  · exact at_22
  · exact at_23
  · exact at_24
  · exact at_25
  · exact at_26
  · exact at_27
  · exact at_28

private theorem block_29_40 (n : ℕ) (hlo : 29 ≤ n) (hhi : n ≤ 40) :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1) := by
  interval_cases n
  · exact at_29
  · exact at_30
  · exact at_31
  · exact at_32
  · exact at_33
  · exact at_34
  · exact at_35
  · exact at_36
  · exact at_37
  · exact at_38
  · exact at_39
  · exact at_40

private theorem band (n : ℕ) (hgt : 4 < n) (hle : n ≤ 40) :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1) := by
  have h5 : 5 ≤ n := Nat.succ_le_of_lt hgt
  rcases Nat.lt_or_ge n 17 with h17 | h17
  · exact block_5_16 n h5 (Nat.lt_succ_iff.mp h17)
  rcases Nat.lt_or_ge n 29 with h29 | h29
  · exact block_17_28 n h17 (Nat.lt_succ_iff.mp h29)
  exact block_29_40 n h29 hle

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 40 →
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 40 < n →
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1)

theorem H1_holds : H1 := by
  intro n hgt hle
  exact band n hgt hle

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1.H1 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 40
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a234308_R1_H1_R1
