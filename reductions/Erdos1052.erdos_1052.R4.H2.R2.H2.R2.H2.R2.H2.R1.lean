import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2_H2_R1

-- A bounded collection of components covers all incidences on the prime side.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ Q ⊆ n.primeFactors, Q.card ≤ K ∧
      ∀ p ∈ n.primeFactors, 3 < p → (∃ r ∈ n.primeFactors, 2 * p ∣ r - 1) →
        (∃ q ∈ n.primeFactors, p ∣ n.factorization q ∧ p ∣ q ^ (n.factorization q / p) + 1) →
        ∃ q ∈ Q, p ∣ n.factorization q ∧ p ∣ q ^ (n.factorization q / p) + 1

-- Local multiplicity counts distinct eligible prime divisors of a single exponent.
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    (n.primeFactors.filter (fun p => 3 < p ∧
      (∃ r ∈ n.primeFactors, 2 * p ∣ r - 1) ∧
      p ∣ n.factorization q ∧ p ∣ q ^ (n.factorization q / p) + 1)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2.H2 := by
  classical
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨K * L, fun n hn => ?_⟩
  obtain ⟨Q, hQ, hcard, hcover⟩ := hK n hn
  let F := fun q : ℕ => n.primeFactors.filter (fun p => 3 < p ∧
      (∃ r ∈ n.primeFactors, 2 * p ∣ r - 1) ∧
      p ∣ n.factorization q ∧ p ∣ q ^ (n.factorization q / p) + 1)
  apply le_trans (Finset.card_le_card (t := Q.biUnion F) ?_)
  · calc
      (Q.biUnion F).card ≤ ∑ q ∈ Q, (F q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Q, L := Finset.sum_le_sum fun q hq => hL n hn q (hQ hq)
      _ ≤ K * L := by simpa using Nat.mul_le_mul_right L hcard
  · intro p hp
    obtain ⟨hm, hlarge, hex, hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hq, he⟩ := hcover p hm hlarge hr hex
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hm, hlarge, hr, he⟩⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2_H2_R1
