import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/- The unitary balance equation supplies an incoming factor for each eligible
prime q. Bound the size of a cover by such factors and the number of eligible
prime divisors in a single factor. Both bounds are necessary: from a bound on
the eligible primes one can select one incoming factor per prime. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ T ⊆ n.primeFactors, T.card ≤ C ∧
      ∀ q ∈ n.primeFactors, Even (n.factorization q) → 5 ∣ q + 1 →
        q + 1 ∣ 2 * n → ∃ r ∈ T, q ∣ 1 + r ^ n.factorization r

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ r ∈ n.primeFactors,
    ((1 + r ^ n.factorization r).primeFactors.filter (fun q =>
      q ∣ n ∧ Even (n.factorization q) ∧ 5 ∣ q + 1 ∧ q + 1 ∣ 2 * n)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨C, hc⟩ ⟨D, hd⟩
  refine ⟨C * D, fun n hn => ?_⟩
  obtain ⟨T, hT, hC, hcover⟩ := hc n hn
  let F := fun r : ℕ => (1 + r ^ n.factorization r).primeFactors.filter (fun q =>
    q ∣ n ∧ Even (n.factorization q) ∧ 5 ∣ q + 1 ∧ q + 1 ∣ 2 * n)
  apply le_trans _ (Nat.mul_le_mul_right D hC)
  calc
    _ ≤ (T.biUnion F).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hp, he, h5, hs⟩ := Finset.mem_filter.mp hq
      obtain ⟨r, hr, hdiv⟩ := hcover q hp he h5 hs
      obtain ⟨hqprime, hqn, _⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hqprime, hdiv, by omega⟩, hqn, he, h5, hs⟩⟩
    _ ≤ ∑ r ∈ T, (F r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ T, D := Finset.sum_le_sum fun r hr => hd n hn r (hT hr)
    _ = T.card * D := by simp

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
