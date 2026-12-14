import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1
import Mathlib

/-! Separate a fixed small divisor, a crowded support, and an excessive rational product. -/
-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3.R1.lean

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H1_R1

open Finset
open scoped BigOperators

/-- Fixed repeated primes below the absolute threshold. -/
def H1 : Prop :=
  ∀ z : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    z < 128 → z ∈ S →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 →
    S.card ≤ K

/-- A repeated prime is small relative to the support size. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) → (∃ z ∈ S, z < S.card + 3) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 →
    S.card ≤ K

/-- All denominators are positive but the product is too large. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    2101 / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 →
    S.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1.H1 := by
  classical
  rintro localBound ⟨B, hB⟩ ⟨C, hC⟩
  unfold H1 at localBound
  choose A hA using localBound
  refine ⟨max ((range 128).sup A) (max B C), ?_⟩
  intro n perf ns S spec bad no sq fact dv pos bal ne sub count
  by_cases large : ∀ z ∈ S, 128 ≤ z
  · by_cases gap : ∀ z ∈ S, S.card + 3 ≤ z
    · have both := fun z hz => And.intro (large z hz) (gap z hz)
      have excess : 2101 / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
        lt_of_not_ge (fun h => bad ⟨both, h⟩)
      exact (hC n perf ns S spec both excess no sq fact dv pos bal ne sub count).trans
        ((le_max_right B C).trans (le_max_right _ _))
    · push Not at gap
      exact (hB n perf ns S spec large gap no sq fact dv pos bal ne sub count).trans
        ((le_max_left B C).trans (le_max_right _ _))
  · push Not at large
    obtain ⟨z, hz, small⟩ := large
    exact (hA z n perf ns S spec small hz no sq fact dv pos bal ne sub count).trans
      ((Finset.le_sup (f := A) (mem_range.mpr small)).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H1_R1
