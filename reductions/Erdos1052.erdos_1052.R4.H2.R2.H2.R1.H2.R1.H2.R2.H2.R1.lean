import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1

-- Exclude sufficiently deep lifts of the root of order two.
def H1 : Prop :=
  ∃ a : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p →
      ¬ 5 ^ a ∣ p + 1

-- Exclude sufficiently deep lifts of the roots of order four.
def H2 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p →
      ¬ 5 ^ b ∣ p ^ 2 + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨max a b, ?_⟩
  intro n hn p hp hd
  have hprime := Nat.prime_of_mem_primeFactors hp
  have htwo := hprime.two_le
  have hf : Nat.Prime 5 := by decide
  have hu : ¬ 5 ∣ p - 1 := by
    intro h
    have hm : p ≡ 1 [MOD 5] := by
      change p % 5 = 1 % 5
      omega
    have he := hm.pow (n.factorization p)
    simp only [one_pow, Nat.ModEq] at he
    omega
  have hz := Nat.factorization_eq_zero_of_not_dvd hu
  have hfac : p ^ 4 - 1 = (p - 1) * (p + 1) * (p ^ 2 + 1) := by
    cases p with
    | zero => omega
    | succ k => simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring_nf <;> omega
  have hleft : p - 1 ≠ 0 := by omega
  have hright : p + 1 ≠ 0 := by omega
  have hquad : p ^ 2 + 1 ≠ 0 := by positivity
  rw [hfac, Nat.factorization_mul (mul_ne_zero hleft hright) hquad,
    Nat.factorization_mul hleft hright]
  simp only [Finsupp.add_apply, hz, zero_add]
  have hx := mt (hf.pow_dvd_iff_le_factorization hright).mpr (ha n hn p hp hd)
  have hy := mt (hf.pow_dvd_iff_le_factorization hquad).mpr (hb n hn p hp hd)
  by_cases h : 5 ∣ p + 1
  · have hmod : p % 5 = 4 := by omega
    have hq : ¬ 5 ∣ p ^ 2 + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hmod]
      decide
    rw [Nat.factorization_eq_zero_of_not_dvd hq]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd h]
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1
