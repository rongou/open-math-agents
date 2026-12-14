import OMAReductions.R_oeis_a187808_R1
import Mathlib

/-
Every odd n with 5 < n <= 35, except 9, has a four-prime witness.
The leftover is every odd n > 35 outside the exceptional set.
-/

namespace OMA.R_oeis_a187808_R1_H3_R1

private theorem at_7 :
    ∃ k : ℕ, 0 < k ∧ k < 7 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (7 * (7 - k) - 1).Prime ∧ (7 * (7 + k) - 1).Prime := by
  exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_11 :
    ∃ k : ℕ, 0 < k ∧ k < 11 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (11 * (11 - k) - 1).Prime ∧ (11 * (11 + k) - 1).Prime := by
  exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_13 :
    ∃ k : ℕ, 0 < k ∧ k < 13 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (13 * (13 - k) - 1).Prime ∧ (13 * (13 + k) - 1).Prime := by
  exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_15 :
    ∃ k : ℕ, 0 < k ∧ k < 15 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (15 * (15 - k) - 1).Prime ∧ (15 * (15 + k) - 1).Prime := by
  exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_17 :
    ∃ k : ℕ, 0 < k ∧ k < 17 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (17 * (17 - k) - 1).Prime ∧ (17 * (17 + k) - 1).Prime := by
  exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_19 :
    ∃ k : ℕ, 0 < k ∧ k < 19 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (19 * (19 - k) - 1).Prime ∧ (19 * (19 + k) - 1).Prime := by
  exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_21 :
    ∃ k : ℕ, 0 < k ∧ k < 21 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (21 * (21 - k) - 1).Prime ∧ (21 * (21 + k) - 1).Prime := by
  exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_23 :
    ∃ k : ℕ, 0 < k ∧ k < 23 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (23 * (23 - k) - 1).Prime ∧ (23 * (23 + k) - 1).Prime := by
  exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_25 :
    ∃ k : ℕ, 0 < k ∧ k < 25 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (25 * (25 - k) - 1).Prime ∧ (25 * (25 + k) - 1).Prime := by
  exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_27 :
    ∃ k : ℕ, 0 < k ∧ k < 27 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (27 * (27 - k) - 1).Prime ∧ (27 * (27 + k) - 1).Prime := by
  exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_29 :
    ∃ k : ℕ, 0 < k ∧ k < 29 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (29 * (29 - k) - 1).Prime ∧ (29 * (29 + k) - 1).Prime := by
  exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_31 :
    ∃ k : ℕ, 0 < k ∧ k < 31 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (31 * (31 - k) - 1).Prime ∧ (31 * (31 + k) - 1).Prime := by
  exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_33 :
    ∃ k : ℕ, 0 < k ∧ k < 33 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (33 * (33 - k) - 1).Prime ∧ (33 * (33 + k) - 1).Prime := by
  exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_35 :
    ∃ k : ℕ, 0 < k ∧ k < 35 ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (35 * (35 - k) - 1).Prime ∧ (35 * (35 + k) - 1).Prime := by
  exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_6_20 (n : ℕ) (hlo : 6 ≤ n) (hhi : n ≤ 20)
    (hodd : n % 2 = 1) (hne : n ≠ 9) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧
      (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧
      (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact ((by decide : ¬ ((6 : ℕ) % 2 = 1)) hodd).elim
  · exact at_7
  · exact ((by decide : ¬ ((8 : ℕ) % 2 = 1)) hodd).elim
  · exact (hne rfl).elim
  · exact ((by decide : ¬ ((10 : ℕ) % 2 = 1)) hodd).elim
  · exact at_11
  · exact ((by decide : ¬ ((12 : ℕ) % 2 = 1)) hodd).elim
  · exact at_13
  · exact ((by decide : ¬ ((14 : ℕ) % 2 = 1)) hodd).elim
  · exact at_15
  · exact ((by decide : ¬ ((16 : ℕ) % 2 = 1)) hodd).elim
  · exact at_17
  · exact ((by decide : ¬ ((18 : ℕ) % 2 = 1)) hodd).elim
  · exact at_19
  · exact ((by decide : ¬ ((20 : ℕ) % 2 = 1)) hodd).elim

private theorem block_21_35 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 35)
    (hodd : n % 2 = 1) (hne : n ≠ 9) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧
      (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧
      (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact at_21
  · exact ((by decide : ¬ ((22 : ℕ) % 2 = 1)) hodd).elim
  · exact at_23
  · exact ((by decide : ¬ ((24 : ℕ) % 2 = 1)) hodd).elim
  · exact at_25
  · exact ((by decide : ¬ ((26 : ℕ) % 2 = 1)) hodd).elim
  · exact at_27
  · exact ((by decide : ¬ ((28 : ℕ) % 2 = 1)) hodd).elim
  · exact at_29
  · exact ((by decide : ¬ ((30 : ℕ) % 2 = 1)) hodd).elim
  · exact at_31
  · exact ((by decide : ¬ ((32 : ℕ) % 2 = 1)) hodd).elim
  · exact at_33
  · exact ((by decide : ¬ ((34 : ℕ) % 2 = 1)) hodd).elim
  · exact at_35

private theorem band (n : ℕ) (hgt : 5 < n) (hle : n ≤ 35) (hodd : n % 2 = 1) (hne : n ≠ 9) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧
      (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧
      (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  have h6 : 6 ≤ n := Nat.succ_le_of_lt hgt
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact block_6_20 n h6 (Nat.lt_succ_iff.mp h21) hodd hne
  exact block_21_35 n h21 hle hodd hne

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n % 2 = 1 → n ≤ 35 → n ≠ 9 →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧
    (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧
    (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 35 < n → n % 2 = 1 → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 2 = 1 ∧ k % 3 ≠ 0 ∧
    (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧
    (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

theorem H1_holds : H1 := by
  intro n hgt hodd hle hne
  exact band n hgt hle hodd hne

theorem main : H1 → H2 → OMA.R_oeis_a187808_R1.H3 := by
  intro h1 h2 n hn hodd hnin
  by_cases hle : n ≤ 35
  · have hne : n ≠ 9 := by
      rintro rfl
      exact hnin (by decide : 9 ∈ ({9, 191, 329, 641, 711, 979} : Finset ℕ))
    exact h1 n hn hodd hle hne
  · exact h2 n (Nat.lt_of_not_ge hle) hodd hnin

end OMA.R_oeis_a187808_R1_H3_R1
