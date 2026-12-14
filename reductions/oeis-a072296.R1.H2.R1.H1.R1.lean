import OMAReductions.R_oeis_a072296_R1_H2_R1
import Mathlib

/-
Every n <= 30 for which 6*n+1 is prime and 2*(6*n+1)-3 is composite
has a symmetric prime pair in the same residue class.
The leftover is every n > 30.
-/

namespace OMA.R_oeis_a072296_R1_H2_R1_H1_R1

private theorem at_0
    (hp : (6 * 0 + 1).Prime) (hq : ¬ (2 * (6 * 0 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 0 ∧ (6 * (0 - d) + 1).Prime ∧ (6 * (0 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_1
    (hp : (6 * 1 + 1).Prime) (hq : ¬ (2 * (6 * 1 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 1 ∧ (6 * (1 - d) + 1).Prime ∧ (6 * (1 + d) + 1).Prime :=
  absurd hq (by norm_num)

private theorem at_2
    (hp : (6 * 2 + 1).Prime) (hq : ¬ (2 * (6 * 2 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2 ∧ (6 * (2 - d) + 1).Prime ∧ (6 * (2 + d) + 1).Prime :=
  absurd hq (by norm_num)

private theorem at_3
    (hp : (6 * 3 + 1).Prime) (hq : ¬ (2 * (6 * 3 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 3 ∧ (6 * (3 - d) + 1).Prime ∧ (6 * (3 + d) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_4
    (hp : (6 * 4 + 1).Prime) (hq : ¬ (2 * (6 * 4 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 4 ∧ (6 * (4 - d) + 1).Prime ∧ (6 * (4 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_5
    (hp : (6 * 5 + 1).Prime) (hq : ¬ (2 * (6 * 5 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 5 ∧ (6 * (5 - d) + 1).Prime ∧ (6 * (5 + d) + 1).Prime :=
  absurd hq (by norm_num)

private theorem at_6
    (hp : (6 * 6 + 1).Prime) (hq : ¬ (2 * (6 * 6 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 6 ∧ (6 * (6 - d) + 1).Prime ∧ (6 * (6 + d) + 1).Prime :=
  absurd hq (by norm_num)

private theorem at_7
    (hp : (6 * 7 + 1).Prime) (hq : ¬ (2 * (6 * 7 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 7 ∧ (6 * (7 - d) + 1).Prime ∧ (6 * (7 + d) + 1).Prime :=
  absurd hq (by norm_num)

private theorem at_8
    (hp : (6 * 8 + 1).Prime) (hq : ¬ (2 * (6 * 8 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 8 ∧ (6 * (8 - d) + 1).Prime ∧ (6 * (8 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_9
    (hp : (6 * 9 + 1).Prime) (hq : ¬ (2 * (6 * 9 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 9 ∧ (6 * (9 - d) + 1).Prime ∧ (6 * (9 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_10
    (hp : (6 * 10 + 1).Prime) (hq : ¬ (2 * (6 * 10 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 10 ∧ (6 * (10 - d) + 1).Prime ∧ (6 * (10 + d) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_11
    (hp : (6 * 11 + 1).Prime) (hq : ¬ (2 * (6 * 11 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 11 ∧ (6 * (11 - d) + 1).Prime ∧ (6 * (11 + d) + 1).Prime :=
  absurd hq (by norm_num)

private theorem at_12
    (hp : (6 * 12 + 1).Prime) (hq : ¬ (2 * (6 * 12 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 12 ∧ (6 * (12 - d) + 1).Prime ∧ (6 * (12 + d) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_13
    (hp : (6 * 13 + 1).Prime) (hq : ¬ (2 * (6 * 13 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 13 ∧ (6 * (13 - d) + 1).Prime ∧ (6 * (13 + d) + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_14
    (hp : (6 * 14 + 1).Prime) (hq : ¬ (2 * (6 * 14 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 14 ∧ (6 * (14 - d) + 1).Prime ∧ (6 * (14 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_15
    (hp : (6 * 15 + 1).Prime) (hq : ¬ (2 * (6 * 15 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 15 ∧ (6 * (15 - d) + 1).Prime ∧ (6 * (15 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_16
    (hp : (6 * 16 + 1).Prime) (hq : ¬ (2 * (6 * 16 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 16 ∧ (6 * (16 - d) + 1).Prime ∧ (6 * (16 + d) + 1).Prime :=
  absurd hq (by norm_num)

private theorem at_17
    (hp : (6 * 17 + 1).Prime) (hq : ¬ (2 * (6 * 17 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 17 ∧ (6 * (17 - d) + 1).Prime ∧ (6 * (17 + d) + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_18
    (hp : (6 * 18 + 1).Prime) (hq : ¬ (2 * (6 * 18 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 18 ∧ (6 * (18 - d) + 1).Prime ∧ (6 * (18 + d) + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_19
    (hp : (6 * 19 + 1).Prime) (hq : ¬ (2 * (6 * 19 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 19 ∧ (6 * (19 - d) + 1).Prime ∧ (6 * (19 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_20
    (hp : (6 * 20 + 1).Prime) (hq : ¬ (2 * (6 * 20 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 20 ∧ (6 * (20 - d) + 1).Prime ∧ (6 * (20 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_21
    (hp : (6 * 21 + 1).Prime) (hq : ¬ (2 * (6 * 21 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 21 ∧ (6 * (21 - d) + 1).Prime ∧ (6 * (21 + d) + 1).Prime :=
  absurd hq (by norm_num)

private theorem at_22
    (hp : (6 * 22 + 1).Prime) (hq : ¬ (2 * (6 * 22 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 22 ∧ (6 * (22 - d) + 1).Prime ∧ (6 * (22 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_23
    (hp : (6 * 23 + 1).Prime) (hq : ¬ (2 * (6 * 23 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 23 ∧ (6 * (23 - d) + 1).Prime ∧ (6 * (23 + d) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_24
    (hp : (6 * 24 + 1).Prime) (hq : ¬ (2 * (6 * 24 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 24 ∧ (6 * (24 - d) + 1).Prime ∧ (6 * (24 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_25
    (hp : (6 * 25 + 1).Prime) (hq : ¬ (2 * (6 * 25 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 25 ∧ (6 * (25 - d) + 1).Prime ∧ (6 * (25 + d) + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_26
    (hp : (6 * 26 + 1).Prime) (hq : ¬ (2 * (6 * 26 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 26 ∧ (6 * (26 - d) + 1).Prime ∧ (6 * (26 + d) + 1).Prime :=
  absurd hq (by norm_num)

private theorem at_27
    (hp : (6 * 27 + 1).Prime) (hq : ¬ (2 * (6 * 27 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 27 ∧ (6 * (27 - d) + 1).Prime ∧ (6 * (27 + d) + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_28
    (hp : (6 * 28 + 1).Prime) (hq : ¬ (2 * (6 * 28 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 28 ∧ (6 * (28 - d) + 1).Prime ∧ (6 * (28 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_29
    (hp : (6 * 29 + 1).Prime) (hq : ¬ (2 * (6 * 29 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 29 ∧ (6 * (29 - d) + 1).Prime ∧ (6 * (29 + d) + 1).Prime :=
  absurd hp (by norm_num)

private theorem at_30
    (hp : (6 * 30 + 1).Prime) (hq : ¬ (2 * (6 * 30 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 30 ∧ (6 * (30 - d) + 1).Prime ∧ (6 * (30 + d) + 1).Prime :=
  absurd hq (by norm_num)

private theorem block_0_14 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 14)
    (hp : (6 * n + 1).Prime) (hq : ¬ (2 * (6 * n + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime := by
  interval_cases n
  · exact at_0 hp hq
  · exact at_1 hp hq
  · exact at_2 hp hq
  · exact at_3 hp hq
  · exact at_4 hp hq
  · exact at_5 hp hq
  · exact at_6 hp hq
  · exact at_7 hp hq
  · exact at_8 hp hq
  · exact at_9 hp hq
  · exact at_10 hp hq
  · exact at_11 hp hq
  · exact at_12 hp hq
  · exact at_13 hp hq
  · exact at_14 hp hq

private theorem block_15_30 (n : ℕ) (hlo : 15 ≤ n) (hhi : n ≤ 30)
    (hp : (6 * n + 1).Prime) (hq : ¬ (2 * (6 * n + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime := by
  interval_cases n
  · exact at_15 hp hq
  · exact at_16 hp hq
  · exact at_17 hp hq
  · exact at_18 hp hq
  · exact at_19 hp hq
  · exact at_20 hp hq
  · exact at_21 hp hq
  · exact at_22 hp hq
  · exact at_23 hp hq
  · exact at_24 hp hq
  · exact at_25 hp hq
  · exact at_26 hp hq
  · exact at_27 hp hq
  · exact at_28 hp hq
  · exact at_29 hp hq
  · exact at_30 hp hq

private theorem band (n : ℕ) (hle : n ≤ 30)
    (hp : (6 * n + 1).Prime) (hq : ¬ (2 * (6 * n + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime := by
  rcases Nat.lt_or_ge n 15 with h15 | h15
  · exact block_0_14 n (Nat.zero_le _) (Nat.lt_succ_iff.mp h15) hp hq
  exact block_15_30 n h15 hle hp hq

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 30 → (6 * n + 1).Prime → ¬ (2 * (6 * n + 1) - 3).Prime →
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 30 < n → (6 * n + 1).Prime → ¬ (2 * (6 * n + 1) - 3).Prime →
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime

theorem H1_holds : H1 := by
  intro n hle hp hq
  exact band n hle hp hq

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H2_R1.H1 := by
  intro h1 h2 n hp hq
  by_cases hle : n ≤ 30
  · exact h1 n hle hp hq
  · exact h2 n (Nat.lt_of_not_ge hle) hp hq

end OMA.R_oeis_a072296_R1_H2_R1_H1_R1
