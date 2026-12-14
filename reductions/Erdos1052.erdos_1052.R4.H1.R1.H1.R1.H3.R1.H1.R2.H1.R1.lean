import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2

/-! Count prime divisors of the binary exponent using multiplicative orders. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1

open scoped Classical

/-- Primitive divisors at indices twice the primes above three give distinct witnesses.
The additive allowance covers the primes two and three. -/
def H1 : Prop :=
  ∀ a : ℕ, Odd a →
    (2 * a).primeFactors.card ≤ 2 +
      ((2 ^ a + 1).primeFactors.filter fun p =>
        ∃ q : ℕ, q.Prime ∧ 3 < q ∧ orderOf (2 : ZMod p) = 2 * q).card

/-- Uniformly bound the primes of the binary unitary divisor sum whose order
is twice a prime above three. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Odd (n.factorization 2) →
    (((2 ^ n.factorization 2 + 1).primeFactors.filter fun p =>
      ∃ q : ℕ, q.Prime ∧ 3 < q ∧ orderOf (2 : ZMod p) = 2 * q).card) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2.H1 := by
  rintro h ⟨B, hb⟩
  exact ⟨2 + B, fun n hn ha =>
    (h _ ha).trans (Nat.add_le_add_left (hb n hn ha) 2)⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1
