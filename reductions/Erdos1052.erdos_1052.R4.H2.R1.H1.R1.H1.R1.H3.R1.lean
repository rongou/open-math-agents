import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R1

-- Compare the contributing factor with q raised to the power 4 * e minus one.
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → 0 < e → 5 ∣ 1 + q ^ e →
    (1 + q ^ e).factorization 5 ≤
      (q ^ 4 - 1).factorization 5 + e.factorization 5

-- Bound the depth of the fourth root of unity represented by a contributing prime.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    5 ∣ 1 + q ^ n.factorization q → (q ^ 4 - 1).factorization 5 ≤ A

-- Bound the five-part of the exponent of a contributing prime.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    5 ∣ 1 + q ^ n.factorization q → (n.factorization q).factorization 5 ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1.H3 := by
  rintro h ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n hn q hq => ?_⟩
  by_cases hd : 5 ∣ 1 + q ^ n.factorization q
  · have hp := Nat.prime_of_mem_primeFactors hq
    have he : 0 < n.factorization q := by
      exact hp.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp hq).2.1
    exact (h q _ hp he hd).trans (Nat.add_le_add (hA n hn q hq hd) (hB n hn q hq hd))
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R1
