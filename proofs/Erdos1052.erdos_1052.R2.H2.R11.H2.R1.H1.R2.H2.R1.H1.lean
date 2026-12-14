import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1

/-
# A prime q ≥ 4 with 1 + q a power of 2 is a Mersenne prime 2^k - 1 (k ≥ 3), which never divides 2^a + 1
-/

theorem OMA.W1212.mers_not_dvd (m a : ℕ) (hm : 3 ≤ m) : ¬ (2 ^ m - 1 ∣ 2 ^ a + 1) := by
  intro h
  have h1 : 2 ^ m ≡ 1 [MOD 2 ^ m - 1] := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' this]
  have h2 : 2 ^ a + 1 ≡ 2 ^ (a % m) + 1 [MOD 2 ^ m - 1] := by
    have : 2 ^ a = (2 ^ m) ^ (a / m) * 2 ^ (a % m) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [this]
    have := (h1.pow (a / m)).mul_right (2 ^ (a % m))
    rw [one_pow, one_mul] at this
    exact this.add_right 1
  have h3 : 2 ^ m - 1 ∣ 2 ^ (a % m) + 1 :=
    (Nat.modEq_zero_iff_dvd.mp ((h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))))
  have hr : a % m ≤ m - 1 := by
    have := Nat.mod_lt a (by omega : m > 0); omega
  have h4 : 2 ^ (a % m) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) hr
  have h5 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h6 : 4 ≤ 2 ^ (m - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 := Nat.le_of_dvd (by positivity) h3
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1.H1 := by
  intro q a _hq hd h2
  by_contra hlt
  obtain ⟨k, e⟩ : ∃ k : ℕ, 1 + q = 2 ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega : 1 + q ≠ 0)
      (fun {d} hd' hdd => h2 d hd' hdd)⟩
  have hk : 3 ≤ k := by
    by_contra hc
    have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hq' : q = 2 ^ k - 1 := by omega
  rw [hq'] at hd
  exact OMA.W1212.mers_not_dvd k a hk hd
