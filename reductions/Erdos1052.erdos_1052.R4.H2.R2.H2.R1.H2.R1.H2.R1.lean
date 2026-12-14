import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R1

-- The factor p^e + 1 divides p^(4*e) - 1. Lifting the exponent
-- at p^4 bounds the contribution by a base term and an exponent term.
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Prime p → 0 < e → 5 ∣ 1 + p ^ e →
    (1 + p ^ e).factorization 5 ≤
      (p ^ 4 - 1).factorization 5 + e.factorization 5

-- Bound the depth of the fourth-root congruence for contributing bases.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p →
      (p ^ 4 - 1).factorization 5 ≤ B

-- Bound the power of five in the multiplicities of contributing primes.
def H3 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p →
      (n.factorization p).factorization 5 ≤ E

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1.H2 := by
  rintro hl ⟨B, hb⟩ ⟨E, he⟩
  refine ⟨B + E + 1, ?_⟩
  intro n hn p hp hd
  have hf : Nat.Prime 5 := by decide
  have hpos : 1 + p ^ n.factorization p ≠ 0 := by positivity
  have hlarge := (hf.pow_dvd_iff_le_factorization hpos).mp hd
  have hfive : 5 ∣ 1 + p ^ n.factorization p := by
    simpa using (hf.pow_dvd_iff_le_factorization hpos).mpr (show 1 ≤ _ by omega)
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hmult := (hpp.pow_dvd_iff_le_factorization hn.2.ne').mp
    (show p ^ 1 ∣ n by simpa using Nat.dvd_of_mem_primeFactors hp)
  have hu := hl p (n.factorization p) hpp hmult hfive
  have hbase := hb n hn p hp hfive
  have hexp := he n hn p hp hfive
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R1
