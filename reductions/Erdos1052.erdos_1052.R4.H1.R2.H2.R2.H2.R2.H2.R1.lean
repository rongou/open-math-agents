import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1

/-- Bound the number of distinct prime divisors in the many simple primes case. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.primeFactors.card ≤ K

/-- Fixed-length solutions of the unitary product equation have bounded entries.
After expansion and division by the product, the nonempty subsets give a
unit fraction sum equal to one. Its length bounds its largest denominator. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ (S : Finset ℕ) (q : ℕ → ℕ), S.card ≤ K →
    (∀ p ∈ S, 0 < q p) →
    (∏ p ∈ S, (1 + q p)) = 2 * (∏ p ∈ S, q p) →
    ∀ p ∈ S, q p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2.H2 := by
  rintro ⟨K, hK⟩ h
  obtain ⟨B, hB⟩ := h K
  refine ⟨B, fun n hn hthree => ?_⟩
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases ht : 2 ∈ n.primeFactors
  · have bound := hB n.primeFactors (fun p => p ^ n.factorization p) (hK n hn hthree)
      (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      (by rw [OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hn.2.ne']
          exact OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn) 2 ht
    exact (Nat.le_of_lt (Nat.lt_two_pow_self)).trans bound
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at ht
    simp [ht]

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1
