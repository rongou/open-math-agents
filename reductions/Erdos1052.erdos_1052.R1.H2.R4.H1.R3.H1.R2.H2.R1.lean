import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1

def H1 : Prop :=
  ∀ p a d : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 2 ^ a →
    p ∣ 1 + 2 ^ d → (∀ j < d, ¬ p ∣ 1 + 2 ^ j) →
    d ∣ Nat.gcd a (p - 1)

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      p ∣ 1 + 2 ^ n.factorization 2 →
      ∀ v : ℕ, Odd v → v ∣ Nat.gcd (n.factorization 2) (p - 1) → v ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2.H2 := by
  rintro h ⟨B, hB⟩
  refine ⟨B, ?_⟩
  intro n hn hns p hp ho he ha s u hu hd hm
  apply hB n hn hns p hp ho he ha u hu
  exact dvd_trans (dvd_mul_left u (2 ^ s))
    (h p _ _ (Nat.prime_of_mem_primeFactors hp) ho ha hd hm)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1
