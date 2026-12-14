import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n ∧
    (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n

def H2 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ (s : Finset ℕ) (a : ℕ → ℕ), s.card ≤ k →
    (∏ i ∈ s, (a i + 1)) = 2 * (∏ i ∈ s, a i) →
    (∏ i ∈ s, a i) ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2.H3 := by
  intro hprod hbound k
  obtain ⟨M, hM⟩ := hbound k
  refine ⟨M, ?_⟩
  intro n hn hk
  obtain ⟨ha, hb⟩ := hprod n hn
  have h := hM n.primeFactors (fun p => p ^ n.factorization p) hk
  rw [ha] at h
  exact h hb

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2_H3_R1
