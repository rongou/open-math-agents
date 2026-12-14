import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2

-- Above a fixed prime threshold, control the exponent of the even component.
def H1 : Prop :=
  ∃ B K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
        r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
      (∃ s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ∃ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), s ≠ t ∧ q ∣ 1 + s ∧ q ∣ 1 + t) → B < q → n.factorization 2 ≤ K

-- Every odd prime-power component contributes an even unitary divisor sum.
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ n.factorization 2 + 2

-- Finiteness at bounded support for the unitary divisor-sum equation.
def H3 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ k → n ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1.H3 := by
  rintro ⟨B, K, hK⟩ hcard hfinite
  obtain ⟨M, hM⟩ := hfinite (K + 2)
  refine ⟨max B M, ?_⟩
  intro n hn hc q hq hmax hall hpair
  by_cases hsmall : q ≤ B
  · exact hsmall.trans (le_max_left _ _)
  have he := hK n hn hc q hq hmax hall hpair (Nat.lt_of_not_ge hsmall)
  have hc' := hcard n hn
  have hnM := hM n hn (by omega)
  exact ((Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors
    (Finset.mem_filter.mp hq).1)).trans hnM).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2
