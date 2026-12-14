import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2_H2_R1

-- Bound the number of shifts carrying at least one eligible prime.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      (S.filter (fun q => ∃ p ∈ S, p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2 ∧
        p < q ∧ p ∣ q + 1)).card ≤ K

-- Bound the number of distinct eligible prime divisors carried by one shift.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ∀ q ∈ S, (S.filter (fun p => p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2 ∧
        p < q ∧ p ∣ q + 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2.H2 := by
  classical
  intro carriers fibers c hc powerful U hthree hmass
  obtain ⟨B, hB⟩ := carriers c hc powerful hthree hmass
  obtain ⟨D, hD⟩ := fibers c hc powerful hthree hmass
  refine ⟨B * D, ?_⟩
  intro a S ha hcard hp E
  let F := fun q : ℕ => S.filter (fun p => p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2 ∧
    p < q ∧ p ∣ q + 1)
  let Q := S.filter (fun q => ∃ p ∈ S, p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2 ∧
    p < q ∧ p ∣ q + 1)
  have cover : S.filter (fun p => p % 3 = 1 ∧ p + 1 = 2 ^ (p + 1).log2 ∧
      ∃ q ∈ S, p < q ∧ p ∣ q + 1) ⊆ Q.biUnion F := by
    intro p h
    obtain ⟨hps, hm, he, q, hqs, hlt, hd⟩ := Finset.mem_filter.mp h
    exact Finset.mem_biUnion.mpr ⟨q,
      Finset.mem_filter.mpr ⟨hqs, p, hps, hm, he, hlt, hd⟩,
      Finset.mem_filter.mpr ⟨hps, hm, he, hlt, hd⟩⟩
  calc
    _ ≤ (Q.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ q ∈ Q, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, D := Finset.sum_le_sum fun q hq =>
      hD a S ha hcard hp E q (Finset.filter_subset _ _ hq)
    _ = Q.card * D := by simp
    _ ≤ B * D := Nat.mul_le_mul_right D (hB a S ha hcard hp E)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2_H2_R1
