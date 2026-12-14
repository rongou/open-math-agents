import OMAStatements.S_mo_308899

private lemma sq_mod_four_ne_three (x : ℤ) : x ^ 2 % 4 ≠ 3 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
    (have hsq : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by simp [sq, Int.mul_emod];
     rw [hsq, h]; norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_308899.main := by
  intro n k x y hn hcop heq
  set m : ℕ := k * n + 4 with hm_def
  have hm4 : 4 ≤ m := by omega
  have hpow : (16 : ℤ) * ((2 : ℤ) ^ k) ^ n = (2 : ℤ) ^ m := by
    rw [hm_def, pow_add, ← pow_mul]
    norm_num
    ring
  have hprod : (y - x ^ 2) * (y + x ^ 2) = (2 : ℤ) ^ m := by
    linarith [heq, hpow]
  have hx_odd : ¬ (2 : ℤ) ∣ x := by
    intro hx2
    have hy2 : (2 : ℤ) ∣ y ^ 2 := by
      have h2m : (2 : ℤ) ∣ (2 : ℤ) ^ m := dvd_pow_self 2 (by omega)
      have hx4 : (2 : ℤ) ∣ x ^ 4 := dvd_pow hx2 (by norm_num)
      rw [← heq, hpow]
      exact dvd_add hx4 h2m
    have hy : (2 : ℤ) ∣ y := Int.prime_two.dvd_of_dvd_pow hy2
    have hunit : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' hx2 hy
    rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h
  have hy_odd : ¬ (2 : ℤ) ∣ y := by
    intro hy2
    have hx4 : (2 : ℤ) ∣ x ^ 4 := by
      have h2m : (2 : ℤ) ∣ (2 : ℤ) ^ m := dvd_pow_self 2 (by omega)
      have hy2' : (2 : ℤ) ∣ y ^ 2 := dvd_pow hy2 (by norm_num)
      have hsub : x ^ 4 = y ^ 2 - (2 : ℤ) ^ m := by linarith [heq, hpow]
      rw [hsub]
      exact dvd_sub hy2' h2m
    exact hx_odd (Int.prime_two.dvd_of_dvd_pow hx4)
  have hmul_nat : (y - x ^ 2).natAbs * (y + x ^ 2).natAbs = 2 ^ m := by
    have h1 : ((y - x ^ 2) * (y + x ^ 2)).natAbs = ((2 : ℤ) ^ m).natAbs :=
      congrArg Int.natAbs hprod
    rw [Int.natAbs_mul, Int.natAbs_pow] at h1
    simpa using h1
  have ha_dvd : (y - x ^ 2).natAbs ∣ 2 ^ m := ⟨(y + x ^ 2).natAbs, hmul_nat.symm⟩
  have hb_dvd : (y + x ^ 2).natAbs ∣ 2 ^ m := ⟨(y - x ^ 2).natAbs, by linarith⟩
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp ha_dvd with ⟨i, hi_le, ha_eq⟩
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hb_dvd with ⟨j, hj_le, hb_eq⟩
  have hij : i + j = m := by
    have h2 : 2 ^ (i + j) = 2 ^ m := by
      rw [pow_add, ← ha_eq, ← hb_eq, hmul_nat]
    exact Nat.pow_right_injective (by norm_num) h2
  have hx_mod : x % 2 = 1 := by omega
  have hy_mod : y % 2 = 1 := by omega
  have hx2_mod : x ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hx_mod]; norm_num
  have h2_sub : (2 : ℤ) ∣ (y - x ^ 2) := Int.dvd_of_emod_eq_zero (by omega)
  have h2_add : (2 : ℤ) ∣ (y + x ^ 2) := Int.dvd_of_emod_eq_zero (by omega)
  have hi_pos : 1 ≤ i := by
    by_contra hi0
    have hi' : i = 0 := by omega
    rw [hi', pow_zero] at ha_eq
    have h2nat : 2 ∣ (y - x ^ 2).natAbs := Int.natCast_dvd.mp h2_sub
    rw [ha_eq] at h2nat
    omega
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    have hj' : j = 0 := by omega
    rw [hj', pow_zero] at hb_eq
    have h2nat : 2 ∣ (y + x ^ 2).natAbs := Int.natCast_dvd.mp h2_add
    rw [hb_eq] at h2nat
    omega
  have hnot_both_four : i = 1 ∨ j = 1 := by
    by_contra h
    push Not at h
    have hi2 : 2 ≤ i := by omega
    have hj2 : 2 ≤ j := by omega
    have h4a : 4 ∣ (y - x ^ 2).natAbs := by
      rw [ha_eq]
      exact pow_dvd_pow 2 hi2
    have h4b : 4 ∣ (y + x ^ 2).natAbs := by
      rw [hb_eq]
      exact pow_dvd_pow 2 hj2
    have h4a' : (4 : ℤ) ∣ (y - x ^ 2) := Int.natCast_dvd.mpr h4a
    have h4b' : (4 : ℤ) ∣ (y + x ^ 2) := Int.natCast_dvd.mpr h4b
    have h4diff : (4 : ℤ) ∣ 2 * x ^ 2 := by
      have : 2 * x ^ 2 = (y + x ^ 2) - (y - x ^ 2) := by ring
      rw [this]
      exact dvd_sub h4b' h4a'
    have h2x2 : (2 : ℤ) ∣ x ^ 2 := by
      rcases h4diff with ⟨t, ht⟩
      exact ⟨t, by linarith⟩
    exact hx_odd (Int.prime_two.dvd_of_dvd_pow h2x2)
  have h2m1_ge : (8 : ℤ) ≤ (2 : ℤ) ^ (m - 1) := by
    have h3 : 3 ≤ m - 1 := by omega
    calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
      _ ≤ (2 : ℤ) ^ (m - 1) := by gcongr; norm_num
  have h2m2_div : (4 : ℤ) ∣ (2 : ℤ) ^ (m - 2) := by
    have h2 : 2 ≤ m - 2 := by omega
    exact pow_dvd_pow (2 : ℤ) h2
  have h2m1_eq : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this, pow_succ]
    ring
  have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
  have hno : ∀ u v : ℤ, u * v = (2 : ℤ) ^ m → u.natAbs = 2 → v.natAbs = 2 ^ (m - 1) →
      (v - u = 2 * x ^ 2 ∨ u - v = 2 * x ^ 2) → False := by
    intro u v huv hu hv hdiff
    have hu' : u = 2 ∨ u = -2 := by
      rcases Int.natAbs_eq u with h | h <;> rw [hu] at h <;> omega
    have hv' : v = (2 : ℤ) ^ (m - 1) ∨ v = -((2 : ℤ) ^ (m - 1)) := by
      rcases Int.natAbs_eq v with h | h <;> rw [hv] at h
      · left; simpa using h
      · right; simpa using h
    have huv_pos : 0 < u * v := by
      rw [huv]
      positivity
    have h2x2_eq : 2 * x ^ 2 = (2 : ℤ) ^ (m - 1) - 2 := by
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · rcases hdiff with h | h <;> linarith only [h, h2m1_ge, hx2_nn]
      · linarith only [huv_pos, h2m1_ge]
      · linarith only [huv_pos, h2m1_ge]
      · rcases hdiff with h | h <;> linarith only [h, h2m1_ge, hx2_nn]
    have hx2_eq : x ^ 2 = (2 : ℤ) ^ (m - 2) - 1 := by linarith only [h2x2_eq, h2m1_eq]
    have hmod : x ^ 2 % 4 = 3 := by
      rcases h2m2_div with ⟨t, ht⟩
      rw [hx2_eq, ht]
      omega
    exact sq_mod_four_ne_three x hmod
  rcases hnot_both_four with rfl | rfl
  · have hj_eq : j = m - 1 := by omega
    rw [hj_eq] at hb_eq
    exact hno (y - x ^ 2) (y + x ^ 2) hprod (by simpa using ha_eq) hb_eq (Or.inl (by ring))
  · have hi_eq : i = m - 1 := by omega
    rw [hi_eq] at ha_eq
    exact hno (y + x ^ 2) (y - x ^ 2) (by linarith only [hprod]) (by simpa using hb_eq) ha_eq (Or.inr (by ring))
