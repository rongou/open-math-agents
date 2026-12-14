import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H1_R1

/-- Uniformly bound the number of distinct primes in the doubled exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      (2 * n.factorization q).primeFactors.card ≤ A

/-- Uniformly bound the multiplicity of each prime in the doubled exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      ∀ p ∈ (2 * n.factorization q).primeFactors, (2 * n.factorization q).factorization p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨(B + 1) ^ A, fun n hn q hq hodd he => ?_⟩
  let m := 2 * n.factorization q
  change m.divisors.card ≤ _
  rw [Nat.card_divisors (show m ≠ 0 by dsimp [m]; omega)]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, (B + 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      exact Nat.succ_le_succ (hB n hn q hq hodd he p hp)
    _ = (B + 1) ^ m.primeFactors.card := Finset.prod_const _
    _ ≤ (B + 1) ^ A := Nat.pow_le_pow_right (by omega) (hA n hn q hq hodd he)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H1_R1
