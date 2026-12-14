import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R2

open Asymptotics Filter

theorem OMA.solution :
    OMA.R_Erdos325_erdos_325_variants_weaker_R2.H1 := by
  intro hcore ε hε k hk
  obtain ⟨j0, hj0⟩ := exists_nat_gt (1 / ε)
  set j : ℕ := max j0 1
  have hj_pos : 0 < j := by omega
  have hjR_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1j : 1 / (j : ℝ) ≤ ε := by
    have hj0' : 1 / ε < (j : ℝ) := lt_of_lt_of_le hj0 (by exact_mod_cast le_max_left j0 1)
    rw [div_le_iff₀ hjR_pos]
    have := (div_lt_iff₀ hε).mp hj0'
    linarith
  obtain ⟨C, N, hCN⟩ := hcore k hk j hj_pos
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), eventually_atTop.mpr ⟨max N 1, fun x hx => ?_⟩⟩
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hnat := hCN x hxN
  have hR : (x : ℝ) ^ (3 * j) ≤
      ((C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ)) ^ (j * k) * (x : ℝ) ^ k := by
    rw [mul_pow]
    exact_mod_cast hnat
  have hpow : ((x : ℝ) ^ ((3 / (k : ℝ)) - 1 / (j : ℝ))) ^ (j * k) * (x : ℝ) ^ k =
      (x : ℝ) ^ (3 * j) := by
    rw [← Real.rpow_natCast ((x : ℝ) ^ _) (j * k), ← Real.rpow_mul hx_pos.le,
      ← Real.rpow_natCast (x : ℝ) k, ← Real.rpow_add hx_pos, ← Real.rpow_natCast (x : ℝ) (3 * j)]
    congr 1
    push_cast
    field_simp [hkR_pos.ne', hjR_pos.ne']
    ring
  have hle_pow : ((x : ℝ) ^ ((3 / (k : ℝ)) - 1 / (j : ℝ))) ^ (j * k) ≤
      ((C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ)) ^ (j * k) := by
    rw [← hpow] at hR
    exact le_of_mul_le_mul_right hR (by positivity)
  have hle_j : (x : ℝ) ^ ((3 / (k : ℝ)) - 1 / (j : ℝ)) ≤
      (C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) :=
    le_of_pow_le_pow_left₀ (by positivity : j * k ≠ 0) (by positivity) hle_pow
  have hle_eps : (x : ℝ) ^ ((3 / (k : ℝ)) - ε) ≤ (x : ℝ) ^ ((3 / (k : ℝ)) - 1 / (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1R (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact le_trans hle_eps hle_j
