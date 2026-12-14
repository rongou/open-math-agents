import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3_H2_R2

/- The unitary divisor product supplies the missing copies of q from
the odd prime-power blocks. The block at q itself contributes none. -/
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ≠ 2 →
    (1 + 2 ^ n.factorization 2).factorization q < n.factorization q →
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ q ∧ q ∣ 1 + p ^ n.factorization p

/- Bound the size of the support in the presence of a common prime
divisor of two different shifted prime powers. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n p q : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ^ n.factorization r % 3 = 1) →
    p ∈ n.primeFactors → p ≠ 2 → p ≠ q →
    q ∈ (1 + 2 ^ n.factorization 2).primeFactors →
    q % 24 = 17 → Odd ((1 + 2 ^ n.factorization 2).factorization q) →
    q ∣ 1 + p ^ n.factorization p → n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3.H2 := by
  rintro hs ⟨K, hb⟩
  refine ⟨K, ?_⟩
  rintro n hn ha hfour hmod ⟨q, hq, hr, ho, hd⟩
  obtain ⟨p, hp, hp2, hpq, hdiv⟩ :=
    hs n q hn (Nat.prime_of_mem_primeFactors hq) (by omega) hd
  exact hb n p q hn ha hfour hmod hp hp2 hpq hq hr ho hdiv

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3_H2_R2
