import OMAReductions.R_Erdos699_erdos_699_R1_H2_R3_H1_R1

namespace OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1

private def CommonCarries (n j : ℕ) : Prop :=
  ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧ n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b

private theorem carry_sixteen {j : ℕ} (hj : 4 < j) (hj2 : 2 * j < 16) :
    CommonCarries 16 j := by
  by_cases hj7 : j = 7
  · subst hj7
    exact ⟨5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · have hjlt7 : j < 7 := by omega
    refine ⟨7, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    have hjm : j % 7 ^ 1 = j := by
      rw [pow_one]
      exact Nat.mod_eq_of_lt hjlt7
    rw [hjm]
    norm_num
    omega

private theorem carry_thirtytwo {j : ℕ} (hj : 4 < j) (hj2 : 2 * j < 32) :
    CommonCarries 32 j := by
  refine ⟨31, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hjlt31 : j < 31 := by omega
  have hjm : j % 31 ^ 1 = j := by
    rw [pow_one]
    exact Nat.mod_eq_of_lt hjlt31
  rw [hjm]
  norm_num
  omega

private theorem carry_sixtyfour {j : ℕ} (hj : 4 < j) (hj2 : 2 * j < 64) (_hj3 : 64 ≤ j ^ 2) :
    CommonCarries 64 j := by
  by_cases hj31 : j = 31
  · subst hj31
    exact ⟨7, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · have hjlt31 : j < 31 := by omega
    refine ⟨31, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    have hjm : j % 31 ^ 1 = j := by
      rw [pow_one]
      exact Nat.mod_eq_of_lt hjlt31
    rw [hjm]
    norm_num
    omega

private theorem small_pow2_carry {h j : ℕ} (hh : h = 4 ∨ h = 5 ∨ h = 6)
    (hj : 4 < j) (hj2 : 2 * j < 2 ^ h) (hj3 : 2 ^ h ≤ j ^ 2) :
    CommonCarries (2 ^ h) j := by
  rcases hh with rfl | rfl | rfl
  · have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [h16] at hj2
    rw [h16]
    exact carry_sixteen hj hj2
  · have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
    rw [h32] at hj2
    rw [h32]
    exact carry_thirtytwo hj hj2
  · have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rw [h64] at hj2 hj3
    rw [h64]
    exact carry_sixtyfour hj hj2 hj3

def H1 : Prop :=
  ∀ m j : ℕ, 4 ≤ m → 4 < j → 2 * j < 2 ^ (2 * m) → 2 ^ (2 * m) ≤ j ^ 2 →
    (2 ^ (2 * m) - 1) ∣ 27 * j * (2 ^ (2 * m) - j) →
    (2 ^ (2 * m) - 1) * (2 ^ (2 * m - 1) - 1) ∣
      81 * j * (2 ^ (2 * m) - j) * (2 ^ (2 * m) - 2 * j) →
    CommonCarries (2 ^ (2 * m)) j

def H2 : Prop :=
  ∀ m j : ℕ, 3 ≤ m → 4 < j → 2 * j < 2 ^ (2 * m + 1) → 2 ^ (2 * m + 1) ≤ j ^ 2 →
    (2 ^ (2 * m + 1) - 1) ∣ 27 * j * (2 ^ (2 * m + 1) - j) →
    (2 ^ (2 * m + 1) - 1) * (2 ^ (2 * m) - 1) ∣
      81 * j * (2 ^ (2 * m + 1) - j) * (2 ^ (2 * m + 1) - 2 * j) →
    CommonCarries (2 ^ (2 * m + 1)) j

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1.H1 := by
  intro hEven hOdd h j hh hj hle hsq hbounds
  show CommonCarries (2 ^ h) j
  have hpow_pos : 0 < 2 ^ h := by positivity
  have hh4 : 4 ≤ h := by
    by_contra hcon
    push_neg at hcon
    have hle3 : 2 ^ h ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hle3
    omega
  have hfact : (2 ^ h).factorization 2 = h := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  have h4dvd_pow : 4 ∣ 2 ^ h := by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
    rw [pow_add]
    exact ⟨2 ^ k, by ring⟩
  obtain ⟨d, _hdpos, hdC, hCj, hdvd1raw, _hineq1, h4imp⟩ := hbounds
  simp only [hfact] at hdC hCj hdvd1raw h4imp
  have hd_eq : d = 3 * j := by
    apply Nat.mul_left_cancel hpow_pos
    rw [← hCj]
    ring
  have hlt : 2 * j < 2 ^ h := by omega
  have hpow_eq : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ h by omega)]
    rw [pow_succ]
    ring
  have hpos_prev : 0 < 2 ^ (h - 1) := by positivity
  have hdiv_eq : (2 ^ h - 2) / 2 = 2 ^ (h - 1) - 1 := by omega
  have hsub1 : 3 * 2 ^ h - 3 * j = 3 * (2 ^ h - j) := by omega
  have hsub2 : 3 * 2 ^ h - 2 * (3 * j) = 3 * (2 ^ h - 2 * j) := by omega
  have hdvd1 : (2 ^ h - 1) ∣ 27 * j * (2 ^ h - j) := by
    have h1 := hdvd1raw
    have heq1 : 3 * (d * (3 * 2 ^ h - d)) = 27 * j * (2 ^ h - j) := by
      rw [hd_eq, hsub1]
      ring
    rw [heq1] at h1
    exact h1
  have hdvd2 : (2 ^ h - 1) * (2 ^ (h - 1) - 1) ∣ 81 * j * (2 ^ h - j) * (2 ^ h - 2 * j) := by
    have h2 := (h4imp h4dvd_pow).1
    have heq2 : 3 * (d * (3 * 2 ^ h - d) * (3 * 2 ^ h - 2 * d)) =
        81 * j * (2 ^ h - j) * (2 ^ h - 2 * j) := by
      rw [hd_eq, hsub1, hsub2]
      ring
    rw [heq2, hdiv_eq] at h2
    exact h2
  by_cases hsmall : h ≤ 6
  · have hhcases : h = 4 ∨ h = 5 ∨ h = 6 := by omega
    exact small_pow2_carry hhcases hj hlt hsq
  · have hh7 : 7 ≤ h := by omega
    rcases Nat.even_or_odd h with hev | hodd
    · obtain ⟨m, hm⟩ := hev
      have hm2 : h = 2 * m := by omega
      rw [hm2] at hlt hsq hdvd1 hdvd2
      rw [hm2]
      exact hEven m j (by omega) hj hlt hsq hdvd1 hdvd2
    · obtain ⟨m, hm⟩ := hodd
      rw [hm] at hlt hsq hdvd1 hdvd2
      rw [show 2 * m + 1 - 1 = 2 * m by omega] at hdvd2
      rw [hm]
      exact hOdd m j (by omega) hj hlt hsq hdvd1 hdvd2

end OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1
