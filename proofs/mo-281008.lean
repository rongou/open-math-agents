import OMAStatements.S_mo_281008

open OMA.S_mo_281008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  classical
  rintro ⟨c, hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (32 / c ^ 2))
  have hm2 : (2 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  let j : Fin m := ⟨0, hm0⟩
  let x (i : Fin m) : ℝ := if i = j then 1 else 0
  have hx (i : Fin m) : 0 ≤ x i ∧ x i ≤ 1 := by
    by_cases hi : i = j <;> simp [x, hi]
  have hmean : sampleMean m 1 x = 1 / (m : ℝ) := by
    simp [sampleMean, x]
  let eps : ℝ := (m : ℝ) - 1
  have heps : 0 < eps := by dsimp [eps]; linarith
  have hthr : (1 + eps) * sampleMean m 1 x = 1 := by
    rw [hmean, show 1 + eps = (m : ℝ) by dsimp [eps]; ring]
    field_simp
  have htail : (1 : ℝ) / (m : ℝ) ≤ sampleTail m 1 x eps := by
    unfold sampleTail
    rw [Nat.choose_one_right]
    have hcard : 1 ≤ (((Finset.univ : Finset (Fin m)).powersetCard 1).filter
        (fun S => (1 + eps) * sampleMean m 1 x ≤ S.sum x)).card := by
      refine Finset.card_pos.2 ⟨({j} : Finset (Fin m)), Finset.mem_filter.2 ⟨?_, ?_⟩⟩
      · simp [Finset.mem_powersetCard]
      · rw [hthr, Finset.sum_singleton]
        simp [x]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hmR.le
  have hbound := h m 1 x (by norm_num) hm1 hx eps heps
  rw [hmean] at hbound
  let t : ℝ := c * eps ^ 2 / m
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have harg : -c * eps ^ 2 * (1 / (m : ℝ)) = -t := by
    dsimp [t]
    ring
  rw [harg, Real.exp_neg] at hbound
  have hUpper : Real.exp t ≤ m := by
    have hh := htail.trans hbound
    rw [one_div] at hh
    exact (inv_le_inv₀ hmR (Real.exp_pos t)).mp hh
  have hquarter : c * m / 4 ≤ t := by
    dsimp [t, eps]
    apply (le_div_iff₀ hmR).2
    have he : ((m : ℝ) / 2) ^ 2 ≤ ((m : ℝ) - 1) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) / 2 by positivity)
        (show 0 ≤ (m : ℝ) / 2 - 1 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left he hc.le]
  have hmc2 : 32 < c ^ 2 * (m : ℝ) := by
    have hh := lt_of_le_of_lt (le_max_right 2 (32 / c ^ 2)) hm
    have h' := (div_lt_iff₀ (sq_pos_of_pos hc)).1 hh
    rwa [mul_comm] at h'
  have hsq : (c * (m : ℝ) / 4) ^ 2 ≤ t ^ 2 := by
    have hh : 0 ≤ c * (m : ℝ) / 4 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hquarter) (show 0 ≤ t + c * (m : ℝ) / 4 by positivity)]
  have hquad := Real.quadratic_le_exp_of_nonneg ht
  nlinarith [mul_lt_mul_of_pos_right hmc2 hmR]
