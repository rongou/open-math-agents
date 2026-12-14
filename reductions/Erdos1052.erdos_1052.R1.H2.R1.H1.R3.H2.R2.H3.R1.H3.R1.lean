import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1
import Mathlib

/-! Uniformity over finitely many least primes and a two-adic sum bound. -/
-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3.R1.lean

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H3_R1

open Finset
open scoped BigOperators

/-- Control the full odd support at a fixed minimum repeated prime. -/
def H1 : Prop :=
  ∀ K z : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    S.card ≤ K → z ∈ S → (∀ r ∈ S, z ≤ r) →
    (n.primeFactors.erase 2).card ≤ L

/-- Bound the valuation sum at bounded odd support size. -/
def H2 : Prop :=
  ∀ R : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ R →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1.H3 := by
  classical
  intro fixed sumBound K M
  unfold H1 at fixed
  specialize fixed K
  choose L hL using fixed
  obtain ⟨D, hD⟩ := sumBound ((range (M + 1)).sup L)
  refine ⟨D, ?_⟩
  intro n perf ns S spec bad avoid sq fact dv _ balance _ _ _ size witness
  obtain ⟨z, hz, _, _, small, least⟩ := witness
  have count := hL z n perf ns S spec bad avoid sq fact dv size hz least
  have bound := hD n perf (count.trans
    (Finset.le_sup (f := L) (mem_range.mpr (Nat.lt_succ_of_le small))))
  exact (Nat.le_succ _).trans (balance.le.trans bound)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H3_R1
