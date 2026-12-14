import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1

-- Bound the valuation at the Fermat exponent for the contributing primes q.
def H1 : Prop :=
  ∀ p : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    ∀ q ∈ n.primeFactors, p ∣ 1 + q ^ n.factorization q →
      (q ^ (p - 1) - 1).factorization p ≤ B

-- Bound the power of p in the exponent of a contributing prime q.
def H2 : Prop :=
  ∀ p : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    ∀ q ∈ n.primeFactors, p ∣ 1 + q ^ n.factorization q →
      (n.factorization q).factorization p ≤ C

-- The incoming factor divides q raised to a * (p - 1), minus one.
-- Lifting the exponent from q ^ (p - 1) bounds its valuation.
def H3 : Prop :=
  ∀ p q a : ℕ, p.Prime → p ≠ 2 → q.Prime → p ∣ 1 + q ^ a →
    (1 + q ^ a).factorization p ≤ (q ^ (p - 1) - 1).factorization p + a.factorization p

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2.H2 := by
  intro hbase hexp hlift p
  obtain ⟨B, hB⟩ := hbase p
  obtain ⟨C, hC⟩ := hexp p
  refine ⟨B + C, ?_⟩
  intro n hn hfour hp hodd hrep q hq
  by_cases hd : p ∣ 1 + q ^ n.factorization q
  · exact (hlift p q _ (Nat.prime_of_mem_primeFactors hp) hodd
      (Nat.prime_of_mem_primeFactors hq) hd).trans
      (Nat.add_le_add (hB n hn hfour hp hodd hrep q hq hd)
        (hC n hn hfour hp hodd hrep q hq hd))
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1
