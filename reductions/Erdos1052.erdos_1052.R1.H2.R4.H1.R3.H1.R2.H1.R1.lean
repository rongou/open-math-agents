import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H1_R1

/-- Only finitely many Fermat numbers occur as full divisors in this family. -/
def H1 : Prop :=
  {k : ℕ | ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧ (2 ^ (2 ^ k) + 1) ∣ n}.Finite

/-- A least exponent giving minus one forces the corresponding full Fermat
number into the unitary divisor sum and hence into the perfect number. -/
def H2 : Prop :=
  ∀ n p a s u : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 →
    a = n.factorization 2 → p ∣ 1 + 2 ^ a → Odd u →
    p ∣ 1 + 2 ^ (2 ^ s * u) →
    (∀ j < 2 ^ s * u, ¬ p ∣ 1 + 2 ^ j) → (2 ^ (2 ^ s) + 1) ∣ n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2.H1 := by
  intro hfinite hdiv
  obtain ⟨K, hK⟩ := Set.Finite.bddAbove hfinite
  refine ⟨2 ^ K, ?_⟩
  intro n hn hns p hp hodd _ hsource s u hu hd hmin
  apply Nat.pow_le_pow_right (by decide)
  apply hK
  exact ⟨n, hn, hns, hdiv n p _ s u hn (Nat.prime_of_mem_primeFactors hp)
    hodd rfl hsource hu hd hmin⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H1_R1
