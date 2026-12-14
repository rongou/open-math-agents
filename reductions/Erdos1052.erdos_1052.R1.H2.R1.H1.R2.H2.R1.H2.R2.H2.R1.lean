import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R2
import Mathlib

/-! Bound chain length by distinct factors, and separate the two-adic budget. -/
-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R2.lean

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1

open Finset
open scoped BigOperators

/-- Uniform two-adic bound for the exceptional configurations with a fixed repeated prime. -/
def H1 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    padicValNat 2 n ≤ B

/-- Each odd prime factor contributes a factor of two in the unitary divisor sum. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ padicValNat 2 n + 2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R2.H2 := by
  intro uniform budget K z
  obtain ⟨B, hB⟩ := uniform K z
  refine ⟨B + 2, ?_⟩
  intro n perfect even divides nonsq S hS bad size hz p hp _ i chain
  have limit := (budget n perfect).trans
    (Nat.add_le_add_right (hB n perfect even divides nonsq S hS bad size hz) 2)
  have prime : p.Prime := ((hS p).mp hp).1
  have hpos : 0 < p - 1 := by have := prime.two_le; omega
  let q := fun j : ℕ => 2 ^ (j + 1) * (p - 1) + 1
  have mono : StrictMono q := by
    apply strictMono_nat_of_lt_succ
    intro j
    have h : 0 < 2 ^ (j + 1) * (p - 1) := by positivity
    change 2 ^ (j + 1) * (p - 1) + 1 < 2 ^ (j + 1 + 1) * (p - 1) + 1
    rw [pow_succ 2 (j + 1)]
    nlinarith
  have incl : (range (i + 1)).image q ⊆ n.primeFactors := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact (chain j (Nat.le_of_lt_succ (mem_range.mp hj))).1
  have many := card_le_card incl
  rw [card_image_of_injective _ mono.injective, card_range] at many
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1
