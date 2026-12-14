import OMAReductions.R_oeis_a239328_R1
import Mathlib

/-
Every n with 4 < n <= 24 has a prime p < n whose prime count on (p*n, (p+1)*n] is prime.
The leftover is every n > 24.
-/

namespace OMA.R_oeis_a239328_R1_H2_R1

private theorem at_5 :
    ∃ p, p < 5 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 5) - Nat.primeCounting (p * 5)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 5) - Nat.primeCounting (2 * 5) = 2 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_6 :
    ∃ p, p < 6 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 6) - Nat.primeCounting (p * 6)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 6) - Nat.primeCounting (2 * 6) = 2 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_7 :
    ∃ p, p < 7 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 7) - Nat.primeCounting (p * 7)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 7) - Nat.primeCounting (2 * 7) = 2 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_8 :
    ∃ p, p < 8 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 8) - Nat.primeCounting (p * 8)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 8) - Nat.primeCounting (2 * 8) = 3 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_9 :
    ∃ p, p < 9 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 9) - Nat.primeCounting (p * 9)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 9) - Nat.primeCounting (2 * 9) = 2 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_10 :
    ∃ p, p < 10 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 10) - Nat.primeCounting (p * 10)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 10) - Nat.primeCounting (2 * 10) = 2 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_11 :
    ∃ p, p < 11 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 11) - Nat.primeCounting (p * 11)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 11) - Nat.primeCounting (2 * 11) = 3 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_12 :
    ∃ p, p < 12 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 12) - Nat.primeCounting (p * 12)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 12) - Nat.primeCounting (2 * 12) = 2 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_13 :
    ∃ p, p < 13 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 13) - Nat.primeCounting (p * 13)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 13) - Nat.primeCounting (2 * 13) = 3 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_14 :
    ∃ p, p < 14 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 14) - Nat.primeCounting (p * 14)).Prime := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((3 + 1) * 14) - Nat.primeCounting (3 * 14) = 3 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_15 :
    ∃ p, p < 15 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 15) - Nat.primeCounting (p * 15)).Prime := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((3 + 1) * 15) - Nat.primeCounting (3 * 15) = 3 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_16 :
    ∃ p, p < 16 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 16) - Nat.primeCounting (p * 16)).Prime := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((3 + 1) * 16) - Nat.primeCounting (3 * 16) = 3 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_17 :
    ∃ p, p < 17 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 17) - Nat.primeCounting (p * 17)).Prime := by
  refine ⟨5, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((5 + 1) * 17) - Nat.primeCounting (5 * 17) = 3 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_18 :
    ∃ p, p < 18 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 18) - Nat.primeCounting (p * 18)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 18) - Nat.primeCounting (2 * 18) = 5 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_19 :
    ∃ p, p < 19 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 19) - Nat.primeCounting (p * 19)).Prime := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((3 + 1) * 19) - Nat.primeCounting (3 * 19) = 5 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_20 :
    ∃ p, p < 20 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 20) - Nat.primeCounting (p * 20)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 20) - Nat.primeCounting (2 * 20) = 5 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_21 :
    ∃ p, p < 21 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 21) - Nat.primeCounting (p * 21)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 21) - Nat.primeCounting (2 * 21) = 5 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_22 :
    ∃ p, p < 22 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 22) - Nat.primeCounting (p * 22)).Prime := by
  refine ⟨3, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((3 + 1) * 22) - Nat.primeCounting (3 * 22) = 5 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_23 :
    ∃ p, p < 23 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 23) - Nat.primeCounting (p * 23)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 23) - Nat.primeCounting (2 * 23) = 5 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem at_24 :
    ∃ p, p < 24 ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * 24) - Nat.primeCounting (p * 24)).Prime := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hdiff : Nat.primeCounting ((2 + 1) * 24) - Nat.primeCounting (2 * 24) = 5 := by
    decide +kernel
  rw [hdiff]
  norm_num

private theorem block (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 24) :
    ∃ p, p < n ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * n) - Nat.primeCounting (p * n)).Prime := by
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
  · exact at_21
  · exact at_22
  · exact at_23
  · exact at_24

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 24 →
    ∃ p, p < n ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * n) - Nat.primeCounting (p * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 24 < n →
    ∃ p, p < n ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * n) - Nat.primeCounting (p * n)).Prime

theorem H1_holds : H1 := by
  intro n hgt hle
  exact block n (Nat.succ_le_of_lt hgt) hle

theorem main : H1 → H2 → OMA.R_oeis_a239328_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 24
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a239328_R1_H2_R1
