import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R2_H2_R1

open Finset

-- Take the odd prime valuation of the unitary divisor sum identity.
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → 2 < p →
    n.factorization p =
      ∑ q ∈ n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1),
        (q ^ n.factorization q + 1).factorization p

-- Bound the number of distinct prime powers supplying a factor of p.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors →
    p % 4 = 1 → p ≠ 5 →
    (n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1)).card ≤ K

-- Bound the multiplicity supplied by a single prime power.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors →
    p % 4 = 1 → p ≠ 5 → ∀ q ∈ n.primeFactors, p ∣ q ^ n.factorization q + 1 →
      (q ^ n.factorization q + 1).factorization p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R2.H2 := by
  rintro hsum ⟨K, hK⟩ ⟨B, hB⟩
  refine ⟨K * B, ?_⟩
  intro n p hn hp hr hne
  have hprime := Nat.prime_of_mem_primeFactors hp
  have htwo := hprime.two_le
  rw [hsum n p hn hprime (by omega)]
  calc
    _ ≤ ∑ q ∈ n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1), B := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq, hd⟩ := mem_filter.mp hq
      exact hB n p hn hp hr hne q hq hd
    _ ≤ K * B := by
      simpa using Nat.mul_le_mul_right B (hK n p hn hp hr hne)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R2_H2_R1
