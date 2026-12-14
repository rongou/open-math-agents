import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2_H3_R1

-- Each fifth-power layer has a primitive prime divisor of order twice a
-- power of five, relative to the base with the five-part of e removed.
-- The orders distinguish the witnesses and force them to be one modulo five.
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → 0 < e →
    e.factorization 5 ≤ ((1 + p ^ e).primeFactors.filter (fun q => q % 5 = 1)).card

-- Count only primes from this residue class in a single contributing shift.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p →
      ((1 + p ^ n.factorization p).primeFactors.filter (fun q => q % 5 = 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2.H3 := by
  rintro hl ⟨C, hc⟩
  refine ⟨C, ?_⟩
  intro n hn p hp hd
  have hprime := Nat.prime_of_mem_primeFactors hp
  have he := (hprime.pow_dvd_iff_le_factorization hn.2.ne').mp
    (show p ^ 1 ∣ n by simpa using Nat.dvd_of_mem_primeFactors hp)
  exact (hl p _ hprime he).trans (hc n hn p hp hd)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2_H3_R1
