import OMAStatements.S_mo_435049

theorem OMA.solution : type_of% @OMA.S_mo_435049.main := by
  intro n c_n v p hn hc hv hp hcyl
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set L : ℝ := 2 * ((n : ℝ) - 1) * v / p
  have hL_pos : 0 < L := by positivity
  have h1 := hcyl L hL_pos
  have hsurf : 2 * v + L * p = 2 * (n : ℝ) * v := by
    dsimp [L]
    have hpne : p ≠ 0 := ne_of_gt hp
    field_simp [hpne]
    ring
  rw [hsurf, Real.mul_rpow (by positivity) (le_of_lt hv)] at h1
  set K : ℝ := c_n * (2 * (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) - 1)) / (2 * ((n : ℝ) - 1))
  have hK_pos : 0 < K := by positivity
  -- Rearrange h1 to v ^ ((n - 2) / (n - 1)) ≤ K * p
  have hmid : v ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) ≤ K * p := by
    have hv_pow_pos : 0 < v ^ ((n : ℝ) / ((n : ℝ) - 1)) := Real.rpow_pos_of_pos hv _
    have hsplit : v ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) * v ^ ((n : ℝ) / ((n : ℝ) - 1)) = v * v := by
      rw [← Real.rpow_add hv]
      have hexp : ((n : ℝ) - 2) / ((n : ℝ) - 1) + (n : ℝ) / ((n : ℝ) - 1) = 2 := by
        have hne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
        field_simp [hne]
        ring
      rw [hexp, Real.rpow_two, sq]
    have h2 : 2 * ((n : ℝ) - 1) * (v * v) ≤
        c_n * (2 * (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) - 1)) * v ^ ((n : ℝ) / ((n : ℝ) - 1)) * p := by
      have hpne : p ≠ 0 := ne_of_gt hp
      have h1' : (2 * ((n : ℝ) - 1) * (v * v)) / p ≤
          c_n * (2 * (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) - 1)) * v ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
        calc (2 * ((n : ℝ) - 1) * (v * v)) / p = L * v := by
              dsimp [L]; ring
          _ ≤ c_n * ((2 * (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) - 1)) *
                v ^ ((n : ℝ) / ((n : ℝ) - 1))) := h1
          _ = c_n * (2 * (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) - 1)) *
                v ^ ((n : ℝ) / ((n : ℝ) - 1)) := by ring
      exact (div_le_iff₀ hp).mp h1'
    have h3 : (2 * ((n : ℝ) - 1) * v ^ ((n : ℝ) / ((n : ℝ) - 1))) *
          v ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) ≤
        (2 * ((n : ℝ) - 1) * v ^ ((n : ℝ) / ((n : ℝ) - 1))) * (K * p) := by
      calc (2 * ((n : ℝ) - 1) * v ^ ((n : ℝ) / ((n : ℝ) - 1))) *
              v ^ (((n : ℝ) - 2) / ((n : ℝ) - 1))
          = 2 * ((n : ℝ) - 1) * (v ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) *
              v ^ ((n : ℝ) / ((n : ℝ) - 1))) := by ring
        _ = 2 * ((n : ℝ) - 1) * (v * v) := by rw [hsplit]
        _ ≤ c_n * (2 * (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) - 1)) *
              v ^ ((n : ℝ) / ((n : ℝ) - 1)) * p := h2
        _ = (2 * ((n : ℝ) - 1) * v ^ ((n : ℝ) / ((n : ℝ) - 1))) * (K * p) := by
              dsimp [K]
              have hne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
              field_simp [hne]
    exact le_of_mul_le_mul_left h3 (by positivity)
  -- Raise both sides to the power (n - 1) / (n - 2) > 0
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hv) _) hmid
    (show (0 : ℝ) ≤ ((n : ℝ) - 1) / ((n : ℝ) - 2) by positivity)
  rw [← Real.rpow_mul (le_of_lt hv), Real.mul_rpow (le_of_lt hK_pos) (le_of_lt hp)] at hpow
  have hcancel : ((n : ℝ) - 2) / ((n : ℝ) - 1) * (((n : ℝ) - 1) / ((n : ℝ) - 2)) = 1 := by
    have h1ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1_pos
    have h2ne : (n : ℝ) - 2 ≠ 0 := ne_of_gt hn2_pos
    field_simp [h1ne, h2ne]
  rw [hcancel, Real.rpow_one] at hpow
  exact hpow
