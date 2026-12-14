import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2

open scoped BigOperators

-- Bound the number of distinct contributing prime bases.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter fun p =>
      p % 3 = 2 ∧ Odd (n.factorization p) ∧ 3 ∣ n.factorization p).card ≤ K

-- Bound the depth of repeated cubing at any one contributing prime base.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Odd (n.factorization p) →
      (n.factorization p).factorization 3 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨K, hK⟩ ⟨D, hD⟩
  refine ⟨K * D, fun n hn => ?_⟩
  let s := n.primeFactors.filter fun p =>
    p % 3 = 2 ∧ Odd (n.factorization p) ∧ 3 ∣ n.factorization p
  have hcard : s.card ≤ K := hK n hn
  calc
    _ ≤ ∑ p ∈ n.primeFactors, if p ∈ s then D else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hc : p % 3 = 2 ∧ Odd (n.factorization p)
      · rw [if_pos hc]
        by_cases hd : 3 ∣ n.factorization p
        · have hm : p ∈ s := Finset.mem_filter.mpr ⟨hp, hc.1, hc.2, hd⟩
          simpa [hm] using hD n hn p hp hc.1 hc.2
        · simp [Nat.factorization_eq_zero_of_not_dvd hd]
      · simp [hc]
    _ = s.card * D := by
      rw [← Finset.sum_filter]
      have heq : n.primeFactors.filter (fun p => p ∈ s) = s := by
        ext p
        exact Finset.mem_filter.trans ⟨And.right, fun hp => ⟨(Finset.mem_filter.mp hp).1, hp⟩⟩
      simp [heq]
    _ ≤ K * D := Nat.mul_le_mul_right D hcard

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2
