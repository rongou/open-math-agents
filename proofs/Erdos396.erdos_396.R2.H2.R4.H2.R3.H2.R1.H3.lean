import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R4.H2.R3.H2.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R4.H2.R3.H2.R1
-- H3 := the boundary, square-root and (2/3)^r error terms fit below T / L for suitable B, r and large T.
-- Proof: with K = k+1 and C = L K take B = 4C + 2k + 2, r with 48 K L (2/3)^r < 1 and
-- T >= 64 C^2 M + 8C + 1; then L K (T/B + sqrt(MT) + 1) <= T/2 and L 12 K T (2/3)^r < T/4.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R3_H2_R1.H3 := by
  intro k L hL
  set C := L * (k + 1) with hC
  refine ⟨4 * C + 2 * k + 2, by omega, ?_⟩
  intro M
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hc : (0 : ℚ) < 48 * ((k : ℚ) + 1) * L := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hc) (by norm_num : (2 / 3 : ℚ) < 1)
  refine ⟨n + 1, by omega, 64 * C ^ 2 * M + 8 * C + 1, ?_⟩
  intro T hT
  -- the natural-number part
  have hnat : 2 * (L * ((k + 1) * (T / (4 * C + 2 * k + 2) + Nat.sqrt (M * T) + 1))) ≤ T := by
    have e : L * ((k + 1) * (T / (4 * C + 2 * k + 2) + Nat.sqrt (M * T) + 1))
        = C * (T / (4 * C + 2 * k + 2)) + C * Nat.sqrt (M * T) + C := by
      rw [hC]; ring
    rw [e]
    have h1 : 4 * (C * (T / (4 * C + 2 * k + 2))) ≤ T := by
      have a := Nat.div_mul_le_self T (4 * C + 2 * k + 2)
      have b : 4 * (C * (T / (4 * C + 2 * k + 2))) ≤ T / (4 * C + 2 * k + 2) * (4 * C + 2 * k + 2) := by
        nlinarith [Nat.zero_le (T / (4 * C + 2 * k + 2))]
      omega
    have hs := Nat.sqrt_le (M * T)
    have h2 : 8 * (C * Nat.sqrt (M * T)) ≤ T := by
      rw [← mul_assoc]
      have hT2 : 64 * C ^ 2 * M ≤ T := by omega
      have : (8 * C * Nat.sqrt (M * T)) * (8 * C * Nat.sqrt (M * T)) ≤ T * T := by
        have c1 : (8 * C * Nat.sqrt (M * T)) * (8 * C * Nat.sqrt (M * T))
            = 64 * C ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
        rw [c1]
        calc 64 * C ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) ≤ 64 * C ^ 2 * (M * T) :=
              Nat.mul_le_mul_left _ hs
          _ = (64 * C ^ 2 * M) * T := by ring
          _ ≤ T * T := Nat.mul_le_mul_right _ hT2
      exact Nat.mul_self_le_mul_self_iff.mp this
    have h3 : 8 * C ≤ T := by omega
    omega
  generalize hA : (k + 1) * (T / (4 * C + 2 * k + 2) + Nat.sqrt (M * T) + 1) = A at hnat ⊢
  have hAq : 2 * ((L : ℚ) * (A : ℚ)) ≤ (T : ℚ) := by exact_mod_cast hnat
  have hTq : (0 : ℚ) < T := by
    have : 0 < T := by omega
    exact_mod_cast this
  set q := (2 / 3 : ℚ) ^ (n + 1) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hqle : q ≤ (2 / 3 : ℚ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  have hq : q * (48 * ((k : ℚ) + 1) * L) < 1 := by
    have := lt_of_le_of_lt hqle hn
    rwa [lt_div_iff₀ hc] at this
  have h4 : (q * (48 * ((k : ℚ) + 1) * L)) * T < 1 * T := mul_lt_mul_of_pos_right hq hTq
  rw [lt_div_iff₀ hLq]
  push_cast
  nlinarith
