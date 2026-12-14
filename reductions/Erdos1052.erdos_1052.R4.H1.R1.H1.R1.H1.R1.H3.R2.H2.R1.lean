import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

-- For each level j from 2 through v₃(a), a primitive prime divisor
-- of p^(2 * 3^j) - 1 has order 2 * 3^j and divides 1 + p^a.
-- These orders distinguish the primes and force them to be 1 modulo 9.
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → Odd a →
    a.factorization 3 ≤
      (((1 + p ^ a).primeFactors.filter fun q => q % 9 = 1).card + 1)

-- Bound the number of prime divisors congruent to 1 modulo 9 that
-- receive a contribution from the same odd-exponent prime power.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Odd (n.factorization p) →
      (n.primeFactors.filter fun q =>
        q % 9 = 1 ∧ q ∣ 1 + p ^ n.factorization p).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2.H2 := by
  rintro hlevels ⟨B, hB⟩
  refine ⟨B + 1, fun n hn p hp hmod hodd => ?_⟩
  have hd : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact Finset.dvd_prod_of_mem _ hp
  apply (hlevels p _ (Nat.prime_of_mem_primeFactors hp) hodd).trans
  apply Nat.add_le_add_right _ 1
  apply le_trans (Finset.card_le_card _) (hB n hn p hp hmod hodd)
  intro q hq
  obtain ⟨hq, hres⟩ := Finset.mem_filter.mp hq
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hdiv := Nat.dvd_of_mem_primeFactors hq
  have hqn : q ∣ n := (hprime.dvd_mul.mp (hdiv.trans hd)).resolve_left (by
    intro ht
    have heq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp ht
    omega)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hqn, hn.2.ne'⟩, hres, hdiv⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1
