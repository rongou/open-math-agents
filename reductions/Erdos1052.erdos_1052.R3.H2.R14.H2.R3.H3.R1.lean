import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R1

/- Count the primes outside the divisors of the factor supplied by two.
This count does not depend on the multiplicities of the primes. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 →
    (n.primeFactors \ (2 ^ padicValNat 2 n + 1).primeFactors).card ≤ C

/- For odd multiplicities, limit how close a remaining base can be to
minus one modulo powers of two. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ p ∈ n.primeFactors \ (2 ^ padicValNat 2 n + 1).primeFactors,
      Odd (n.factorization p) → padicValNat 2 (p + 1) ≤ K

/- An odd power preserves the valuation of the successor. For an even
power the square is zero or one modulo four. -/
def H3 : Prop :=
  ∀ p e : ℕ, padicValNat 2 (p ^ e + 1) ≤
    if Odd e then padicValNat 2 (p + 1) else 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3.H3 := by
  rintro ⟨C, hc⟩ ⟨K, hk⟩ hval
  refine ⟨C * max K 1, ?_⟩
  intro n P hn hP hmax hd
  let S := n.primeFactors \ (2 ^ padicValNat 2 n + 1).primeFactors
  change (∑ p ∈ S, _) ≤ _
  calc
    _ ≤ ∑ _p ∈ S, max K 1 := by
      apply Finset.sum_le_sum
      intro p hp
      apply (hval p (n.factorization p)).trans
      split_ifs with ho
      · exact (hk n P hn hP hmax hd p hp ho).trans (le_max_left _ _)
      · exact le_max_right _ _
    _ = S.card * max K 1 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hc n P hn hP hmax hd)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R1
