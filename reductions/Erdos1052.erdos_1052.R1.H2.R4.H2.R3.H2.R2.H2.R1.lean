import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2_H2_R1

/-- Two distinct Euler factors occur together in the unitary divisor sum. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
      (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n

/-- Bound the repeated primes of the total sum seen by one shifted prime power. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors,
      ((1 + p ^ n.factorization p).primeFactors.filter fun q => q * q ∣ 2 * n).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2.H2 := by
  rintro hprod ⟨C, hC⟩
  refine ⟨C, fun n hn hs p hp r hr hne => ?_⟩
  apply le_trans (Finset.card_le_card ?_) (hC n hn hs p hp)
  intro q hq
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hq
  have hleft := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hright := hdvd.trans (Nat.gcd_dvd_right _ _)
  exact Finset.mem_filter.mpr ⟨hprime.mem_primeFactors hleft (by positivity),
    (Nat.mul_dvd_mul hleft hright).trans (hprod n hn p hp r hr hne)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2_H2_R1
