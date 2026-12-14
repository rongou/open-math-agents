import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤ C

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q % 3 = 2 → Odd (n.factorization q) →
      ¬ 3 ^ (D + 1) ∣ q + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1.H2 := by
  rintro ⟨C, hc⟩ ⟨D, hd⟩
  refine ⟨C * D, fun n hn => ?_⟩
  let s := n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))
  calc
    ∑ q ∈ s, (q + 1).factorization 3 ≤ ∑ _q ∈ s, D := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hq', hr, ho⟩ := Finset.mem_filter.mp hq
      apply Nat.le_of_not_gt
      intro h
      exact hd n hn q hq' hr ho ((Nat.prime_three.pow_dvd_iff_le_factorization
        (Nat.succ_ne_zero q)).mpr h)
    _ = s.card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right D (hc n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H1_R1_H2_R1
