import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1_H2_R1

-- A square divisor away from the exponent must be a base-two Wieferich prime.
def H1 : Prop :=
  ∀ q a : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ 1 + 2 ^ a →
    q ∣ a ∨ q ^ 2 ∣ 2 ^ (q - 1) - 1

-- Bound repeated prime factors shared with the exponent of two.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ∣ n.factorization 2 → q ≤ A

-- Bound base-two Wieferich primes among the maximal repeated factors.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ^ 2 ∣ 2 ^ (q - 1) - 1 → q ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1.H2 := by
  rintro h ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn hc q hq hm hd
  obtain ⟨hp, ho, -⟩ := Finset.mem_filter.mp hq
  rcases h q _ (Nat.prime_of_mem_primeFactors hp) ho hd with he | hw
  · exact (ha n hn hc q hq hm he).trans (le_max_left _ _)
  · exact (hb n hn hc q hq hm hw).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1_H2_R1
