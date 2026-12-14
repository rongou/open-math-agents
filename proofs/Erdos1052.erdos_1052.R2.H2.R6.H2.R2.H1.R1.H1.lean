import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H1_R1.H1
  intro p a _hp hp3 hpow hd
  generalize (p + 1).log2 = m at hpow
  have hm3 : 3 ≤ m := by
    by_contra h
    have h22 : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    omega
  have h1 : 2 ^ m ≡ 1 [MOD p] := by
    rw [← hpow]
    exact Nat.add_modEq_left
  have h2 : 2 ^ a ≡ 2 ^ (a % m) [MOD p] := by
    have e : (2 : ℕ) ^ a = (2 ^ m) ^ (a / m) * 2 ^ (a % m) := by
      conv_lhs => rw [← Nat.div_add_mod a m]
      rw [pow_add, pow_mul]
    rw [e]
    have := (h1.pow (a / m)).mul_right (2 ^ (a % m))
    rw [one_pow, one_mul] at this
    exact this
  have h3 : 2 ^ a + 1 ≡ 2 ^ (a % m) + 1 [MOD p] := h2.add_right 1
  have hd' : p ∣ 2 ^ (a % m) + 1 := (Nat.ModEq.dvd_iff h3 dvd_rfl).mp hd
  have hlt : a % m < m := Nat.mod_lt _ (by omega)
  have hb : 2 ^ (a % m) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hd4 : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd'
  omega
