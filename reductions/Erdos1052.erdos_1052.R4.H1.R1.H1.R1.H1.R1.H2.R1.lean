import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R1

open Finset

-- Bound the number of contributing prime divisors.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ A

-- A fixed power of three excludes the deepest congruence class.
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Odd (n.factorization p) → ¬ 3 ^ k ∣ 1 + p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨k, hk⟩
  refine ⟨A * k, fun n hn => ?_⟩
  rw [← Finset.sum_filter]
  let S := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  change ∑ p ∈ S, (1 + p).factorization 3 ≤ A * k
  calc
    _ ≤ ∑ _p ∈ S, k := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpn, hr, ho⟩ := Finset.mem_filter.mp hp
      have h := hk n hn p hpn hr ho
      rw [Nat.prime_three.pow_dvd_iff_le_factorization (by omega : 1 + p ≠ 0)] at h
      omega
    _ = S.card * k := by simp
    _ ≤ A * k := Nat.mul_le_mul_right k (hA n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R1
