import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H3_R1

open scoped BigOperators

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q) ∧
      3 ∣ n.factorization q)).card ≤ C

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q % 3 = 2 → Odd (n.factorization q) →
      (n.factorization q).factorization 3 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1.H3 := by
  rintro ⟨C, hc⟩ ⟨D, hd⟩
  refine ⟨C * D, fun n hn => ?_⟩
  let s := n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))
  let t := n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q) ∧
    3 ∣ n.factorization q)
  have sub : t ⊆ s := by
    intro q h
    obtain ⟨hq, hm, ho, _⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hq, hm, ho⟩
  change ∑ q ∈ s, (n.factorization q).factorization 3 ≤ C * D
  rw [← Finset.sum_subset sub (by
    intro q hs ht
    obtain ⟨hq, hm, ho⟩ := Finset.mem_filter.mp hs
    exact Nat.factorization_eq_zero_of_not_dvd (fun h =>
      ht (Finset.mem_filter.mpr ⟨hq, hm, ho, h⟩)))]
  calc
    _ ≤ ∑ _q ∈ t, D := Finset.sum_le_sum (fun q h => by
      obtain ⟨hq, hm, ho, _⟩ := Finset.mem_filter.mp h
      exact hd n hn q hq hm ho)
    _ = t.card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right D (hc n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H3_R1
