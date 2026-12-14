import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R3_H1_R1

/-- Bound the number of distinct multiplicative orders realized by 2
modulo the prime divisors of the two-power component sum. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → Nat.Coprime a (2 ^ a + 1) →
    (((2 ^ a + 1 : ℕ).primeFactors).image fun p => orderOf (2 : ZMod p)).card ≤ D

/-- Bound the number of primes contributed at any one order. For odd p
of order d, p is a primitive prime divisor of the d-th Mersenne number. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → Nat.Coprime a (2 ^ a + 1) → ∀ d : ℕ,
    (((2 ^ a + 1 : ℕ).primeFactors).filter fun p => orderOf (2 : ZMod p) = d).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R3.H1 := by
  rintro ⟨D, hD⟩ ⟨B, hB⟩
  refine ⟨D * B, fun n hn hs hc => ?_⟩
  let P := (2 ^ padicValNat 2 n + 1 : ℕ).primeFactors
  let ord := fun p : ℕ => orderOf (2 : ZMod p)
  calc
    P.card = ∑ d ∈ P.image ord, (P.filter fun p => ord p = d).card :=
      Finset.card_eq_sum_card_image ord P
    _ ≤ ∑ _d ∈ P.image ord, B := Finset.sum_le_sum fun d _ => hB n hn hs hc d
    _ = (P.image ord).card * B := by simp
    _ ≤ D * B := Nat.mul_le_mul_right B (hD n hn hs hc)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R3_H1_R1
