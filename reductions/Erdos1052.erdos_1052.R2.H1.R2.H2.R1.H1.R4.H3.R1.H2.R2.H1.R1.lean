import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H1_R1

-- Each selected prime supplies a factor of 2p in its unitary divisor sum.
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p % 8 = 5 →
    (2 * p) ^ (n.primeFactors.filter
      (fun q => n.factorization q % 2 = 1 ∧ p ∣ q + 1)).card ∣ 2 * n

-- Exclude simultaneous large powers of 2 and p in the relevant family.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 5 → ¬ (2 * p) ^ (K + 1) ∣ 2 * n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2.H1 := by
  rintro hprod ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro n hn hc p hp hm
  by_contra! h
  exact hK n hn hc p hp hm ((pow_dvd_pow _ h).trans (hprod n p hn hp hm))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H1_R1
