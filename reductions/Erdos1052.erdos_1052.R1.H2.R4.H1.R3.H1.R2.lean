import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      p ∣ 1 + 2 ^ n.factorization 2 →
      ∀ s u : ℕ, Odd u → p ∣ 1 + 2 ^ (2 ^ s * u) →
        (∀ j < 2 ^ s * u, ¬ p ∣ 1 + 2 ^ j) → 2 ^ s ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      p ∣ 1 + 2 ^ n.factorization 2 →
      ∀ s u : ℕ, Odd u → p ∣ 1 + 2 ^ (2 ^ s * u) →
        (∀ j < 2 ^ s * u, ¬ p ∣ 1 + 2 ^ j) → u ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨1 + 2 ^ (A * B), ?_⟩
  intro n hn hns p hp hodd hs hsource
  have hex : ∃ d : ℕ, p ∣ 1 + 2 ^ d := ⟨_, hsource⟩
  have hd := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hd
    have hdiv : p ∣ 2 := by simpa using hd
    exact hodd ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left
      (Nat.prime_of_mem_primeFactors hp).ne_one)
  obtain ⟨s, u, hu, he⟩ := Nat.exists_eq_two_pow_mul_odd hpos
  rw [he] at hd
  have hmin : ∀ j < 2 ^ s * u, ¬ p ∣ 1 + 2 ^ j := by
    rw [← he]
    exact fun j hj => Nat.find_min hex hj
  have hle := Nat.mul_le_mul (hA n hn hns p hp hodd hs hsource s u hu hd hmin)
    (hB n hn hns p hp hodd hs hsource s u hu hd hmin)
  exact (Nat.le_of_dvd (by positivity) hd).trans
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hle) 1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2
