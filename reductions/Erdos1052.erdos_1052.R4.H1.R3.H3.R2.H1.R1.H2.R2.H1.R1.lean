import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2_H1_R1

-- Exclude a fixed neighborhood of the linear root minus one.
def H1 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p →
      ¬ 5 ^ k ∣ p + 1

-- Exclude simultaneous lifts of the two roots of the fourth cyclotomic polynomial.
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p →
      ¬ 5 ^ k ∣ p ^ 2 + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2.H1 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  intro n hn p hp hd
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hlarge := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hminus : ¬ 5 ∣ p - 1 := by
    intro h
    have hmod : Nat.ModEq 5 p 1 := by change p % 5 = 1 % 5; omega
    have hpow := hmod.pow (n.factorization p)
    change p ^ n.factorization p % 5 = 1 ^ n.factorization p % 5 at hpow
    rw [one_pow] at hpow
    omega
  have hlin := mt (padicValNat_dvd_iff_le (by positivity : p + 1 ≠ 0)).mpr (ha n hn p hp hd)
  have hquad := mt (padicValNat_dvd_iff_le (by positivity : p ^ 2 + 1 ≠ 0)).mpr (hb n hn p hp hd)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hfac : p ^ 4 - 1 = (p - 1) * (p + 1) * (p ^ 2 + 1) := by
    rw [ht]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    apply Nat.sub_eq_of_eq_add
    ring
  have hpos : 0 < p - 1 := by omega
  rw [hfac, padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by omega) (by positivity), padicValNat.eq_zero_of_not_dvd hminus]
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H1_R1_H2_R2_H1_R1
