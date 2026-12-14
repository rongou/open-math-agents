import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H2_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
        r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
      (∃ s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), q ^ 2 ∣ 1 + s) → n.primeFactors.card ≤ C

def H2 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1.H2 := by
  rintro ⟨k, hk⟩ hfinite
  obtain ⟨C, hC⟩ := (hfinite k).bddAbove
  refine ⟨C, ?_⟩
  intro n hn hc q hq hmax hin hs
  have hcard := hk n hn hc q hq hmax hin hs
  have hqn := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact (Nat.le_of_dvd hn.2 hqn).trans (hC ⟨hn, hcard⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H2_R1
