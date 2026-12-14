import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2_H2_R1

/- Write e = m * 5^v. For each j from 1 to v a primitive divisor
of p^(2*m*5^j) - 1 has order 2*m*5^j. These primes are distinct,
are one modulo five, and divide 1 + p^e since the remaining power is odd. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → 0 < e →
    padicValNat 5 e ≤ ((1 + p ^ e).primeFactors.filter (fun q => q % 5 = 1)).card

/- Bound the number of distinct primes one modulo five in a single
contributing factor of the unitary divisor sum. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p →
      ((1 + p ^ n.factorization p).primeFactors.filter (fun q => q % 5 = 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2.H2 := by
  rintro hcount ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro n hn p hp hd
  have prime := Nat.prime_of_mem_primeFactors hp
  have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  exact (hcount p _ prime pos).trans (hC n hn p hp hd)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2_H2_R1
