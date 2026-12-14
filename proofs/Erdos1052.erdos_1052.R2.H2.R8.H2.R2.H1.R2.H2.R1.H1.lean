import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2_H2_R1.H1 := by
  intro a seed P h3 hP heq
  have h1 : (∏ p ∈ P.filter (fun p => p % 3 = 2), (3:ℕ)) ∣
      ∏ p ∈ P.filter (fun p => p % 3 = 2), (p + 1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    exact Nat.dvd_of_mod_eq_zero (by omega)
  rw [Finset.prod_const] at h1
  have h2 : (∏ p ∈ P.filter (fun p => p % 3 = 2), (p + 1)) ∣ ∏ p ∈ P, (p + 1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have h4 : 3 ^ ((P.filter fun p => p % 3 = 2).card + 1) ∣
      2 ^ 20 * seed * ∏ p ∈ P, (p + 1) := by
    rw [pow_succ', mul_assoc]
    exact Dvd.dvd.mul_left (mul_dvd_mul h3 (h1.trans h2)) _
  rw [heq] at h4
  have hre : 2 ^ a * 1565001 * ∏ p ∈ P, p = 1565001 * (2 ^ a * ∏ p ∈ P, p) := by ring
  rw [hre] at h4
  have hcop : Nat.Coprime (3 ^ ((P.filter fun p => p % 3 = 2).card + 1))
      (2 ^ a * ∏ p ∈ P, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (by norm_num)
    · apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (hP p hp)
  have h5 := Nat.Coprime.dvd_of_dvd_mul_right hcop h4
  have h81 : (1565001:ℕ) = 81 * 19321 := by norm_num
  rw [h81] at h5
  have hcop2 : Nat.Coprime (3 ^ ((P.filter fun p => p % 3 = 2).card + 1)) 19321 :=
    Nat.Coprime.pow_left _ (by norm_num)
  have h6 := Nat.Coprime.dvd_of_dvd_mul_right hcop2 h5
  have h7 := Nat.le_of_dvd (by norm_num) h6
  generalize (P.filter fun p => p % 3 = 2).card = c at h7 ⊢
  by_contra hc
  have h243 : (243:ℕ) ≤ 3 ^ (c + 1) := by
    calc (243:ℕ) = 3 ^ 5 := by norm_num
      _ ≤ 3 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
