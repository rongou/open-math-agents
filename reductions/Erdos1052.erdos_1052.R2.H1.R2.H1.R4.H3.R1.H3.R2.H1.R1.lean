import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H1_R1

def H1 : Prop :=
  ∃ B K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
        r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
      (∃ s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ∃ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), s ≠ t ∧ q ∣ 1 + s ∧ q ∣ 1 + t) → B < q → (∑ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)), (1 + p).factorization 2) ≤ K

def H2 : Prop :=
  ∃ B K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
        r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
      (∃ s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ∃ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), s ≠ t ∧ q ∣ 1 + s ∧ q ∣ 1 + t) → B < q → (∑ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)), (1 + p ^ n.factorization p).factorization 2) ≤ K

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 ≤ (∑ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)), (1 + p).factorization 2) + (∑ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)), (1 + p ^ n.factorization p).factorization 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2.H1 := by
  rintro ⟨B, K, h⟩ ⟨C, L, j⟩ f
  refine ⟨max B C, K + L, ?_⟩
  intro n hn hc q hq hm ha hp ht
  exact (f n hn).trans (Nat.add_le_add (h n hn hc q hq hm ha hp (lt_of_le_of_lt (le_max_left _ _) ht)) (j n hn hc q hq hm ha hp (lt_of_le_of_lt (le_max_right _ _) ht)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H1_R1
