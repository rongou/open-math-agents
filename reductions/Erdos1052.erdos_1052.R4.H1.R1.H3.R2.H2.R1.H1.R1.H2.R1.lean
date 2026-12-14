import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1

/-- A primitive divisor of the power difference at index twice the exponent
divides the corresponding unitary divisor sum factor, hence divides n. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      ∃ r ∈ n.primeFactors, 2 * n.factorization q ∣ r - 1

/-- Uniformly bound prime multiplicities in the predecessors of prime divisors
of unitary perfect numbers. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ r ∈ n.primeFactors, ∀ p : ℕ, (r - 1).factorization p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1.H2 := by
  rintro hprim ⟨B, hB⟩
  refine ⟨B, ?_⟩
  intro n hn q hq hodd he p _
  obtain ⟨r, hr, hd⟩ := hprim n hn q hq hodd he
  have hrge := (Nat.prime_of_mem_primeFactors hr).two_le
  exact ((Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hd p).trans (hB n hn r hr p)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1
