import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R1

/-- Bound the power of two in the least exponent at which two reaches minus one. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      p ∣ 1 + 2 ^ n.factorization 2 →
      ∀ k v : ℕ, Odd v → p ∣ 1 + 2 ^ (2 ^ k * v) →
        (∀ j < 2 ^ k * v, ¬ p ∣ 1 + 2 ^ j) → 2 ^ k ≤ B

/-- Bound the odd factor in the least exponent at which two reaches minus one. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      p ∣ 1 + 2 ^ n.factorization 2 →
      ∀ k v : ℕ, Odd v → p ∣ 1 + 2 ^ (2 ^ k * v) →
        (∀ j < 2 ^ k * v, ¬ p ∣ 1 + 2 ^ j) → v ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨1 + 2 ^ (A * B), ?_⟩
  intro n hn hns p hp hodd hs hsrc
  have hex : ∃ d : ℕ, p ∣ 1 + 2 ^ d := ⟨_, hsrc⟩
  have hd := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro hz
    rw [hz] at hd
    have ht : p ∣ 2 := by simpa using hd
    exact hodd (((Nat.dvd_prime Nat.prime_two).mp ht).resolve_left
      (Nat.prime_of_mem_primeFactors hp).ne_one)
  obtain ⟨k, v, hv, heq⟩ := Nat.exists_eq_two_pow_mul_odd hpos
  have hmin : ∀ j < Nat.find hex, ¬ p ∣ 1 + 2 ^ j := fun j hj => Nat.find_min hex hj
  rw [heq] at hd hmin
  have hk := hA n hn hns p hp hodd hs hsrc k v hv hd hmin
  have hl := hB n hn hns p hp hodd hs hsrc k v hv hd hmin
  exact (Nat.le_of_dvd (by positivity) hd).trans
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hk hl)) 1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R1
