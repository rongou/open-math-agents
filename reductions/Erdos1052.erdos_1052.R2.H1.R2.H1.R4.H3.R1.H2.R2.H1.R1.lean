import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
        r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
      (∃ s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), q ^ 2 ∣ 1 + s) → n.factorization 2 ≤ C

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ n.factorization 2 + 2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H2_R2.H1 := by
  rintro ⟨C, hC⟩ h
  refine ⟨C + 2, ?_⟩
  intro n hn hc q hq hm hi hs
  exact (h n hn).trans (Nat.add_le_add_right (hC n hn hc q hq hm hi hs) 2)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H2_R2_H1_R1
