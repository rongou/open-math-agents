import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R2.H1: 1 + q = 2 ^ v r with v at least 5 and r at least 3 gives q at least 95; mod 3 fixes the parity of v

theorem key (m : ℕ) (h : 32 ∣ m) (hm : m ≠ 0) : 32 * ordCompl[2] m ≤ m := by
  have h5 : 5 ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp (by
      have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
      rw [h32]
      exact h)
  have h6 : 32 ≤ 2 ^ m.factorization 2 :=
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ m.factorization 2 := Nat.pow_le_pow_right (by norm_num) h5
  have h7 := Nat.ordProj_mul_ordCompl_eq_self m 2
  calc 32 * (m / 2 ^ m.factorization 2)
      ≤ 2 ^ m.factorization 2 * (m / 2 ^ m.factorization 2) := Nat.mul_le_mul_right _ h6
    _ = m := h7

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3.H1 := by
  intro q r hq hr h32 hc
  have hk := key (1 + q) h32 (by omega)
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc] at hk hm
  have h95 : 95 ≤ q := by omega
  have h3 : q % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h5 : q % 5 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  refine ⟨h95, h3, h5, ?_⟩
  intro hr1
  have hmod : (2 ^ (1 + q).factorization 2 % 3) * (r % 3) % 3 = (1 + q) % 3 := by
    rw [← Nat.mul_mod, hm]
  rw [hr1, mul_one, Nat.mod_mod] at hmod
  rcases Nat.even_or_odd' ((1 + q).factorization 2) with ⟨k, hk2 | hk2⟩
  · exfalso
    rw [hk2, pow_mul, Nat.pow_mod] at hmod
    norm_num at hmod
    omega
  · refine ⟨⟨k, hk2⟩, ?_⟩
    rw [hk2, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at hmod
    norm_num at hmod
    omega
