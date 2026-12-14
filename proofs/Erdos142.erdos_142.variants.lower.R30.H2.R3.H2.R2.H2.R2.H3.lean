import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2

/-! With `y = log (log M)` take `j = ⌈y^17 / log 2⌉ + J + 3`: then `2^j ≥ 8 exp (y^17)`, and
`j ≤ 3 y^17` gives `j^C log 2 ≤ 3^C y^(17C) < exp y = log M` for large `M`
(`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`). -/

open Filter Real

namespace OMA.ProverW31

theorem e30 : ∀ C J : ℕ, ∀ᶠ M : ℕ in atTop, ∃ j ≥ J,
    (4 * (M : ℝ) + 1) * exp ((log (log M)) ^ 17) ≤ M * (2 : ℝ) ^ j ∧
    2 ^ (j ^ C) ≤ M := by
  intro C J
  have hl2 : (1/2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < log 2 := by linarith
  have hy : ∀ᶠ y : ℝ in atTop, (3 : ℝ) ^ C * y ^ (17 * C) < exp y := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (17 * C)).const_mul ((3 : ℝ) ^ C)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (zero_lt_one' ℝ))] with y hlt
    have hexp : 0 < exp y := exp_pos y
    rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one hexp] at hlt
    exact hlt
  have hll : Tendsto (fun M : ℕ => log (log (M : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hll.eventually hy, hll.eventually (eventually_ge_atTop ((J : ℝ) + 4)),
    eventually_ge_atTop 3] with M hM hMJ hM3
  set y := log (log (M : ℝ)) with hydef
  have hJ0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hM3r : (3 : ℝ) ≤ M := by exact_mod_cast hM3
  have hlogM : 0 < log (M : ℝ) := log_pos (by linarith)
  have hexpy : exp y = log (M : ℝ) := exp_log hlogM
  set x := y ^ 17 / log 2 with hx
  have hy17 : 0 ≤ y ^ 17 := pow_nonneg (by linarith) _
  have hx0 : 0 ≤ x := div_nonneg hy17 hl2p.le
  refine ⟨⌈x⌉₊ + J + 3, by omega, ?_, ?_⟩
  · have h2c : exp (y ^ 17) ≤ (2 : ℝ) ^ ⌈x⌉₊ := by
      have h2e : (2:ℝ) ^ ⌈x⌉₊ = exp (⌈x⌉₊ * log 2) := by
        rw [Real.exp_nat_mul, exp_log (by norm_num)]
      rw [h2e]
      apply exp_le_exp.mpr
      have hc := Nat.le_ceil x
      calc y ^ 17 = x * log 2 := by rw [hx]; field_simp
        _ ≤ ⌈x⌉₊ * log 2 := mul_le_mul_of_nonneg_right hc hl2p.le
    have h8 : (8 : ℝ) ≤ 2 ^ (J + 3) := by
      calc (8:ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (J + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hE : 0 < exp (y ^ 17) := exp_pos _
    rw [show ⌈x⌉₊ + J + 3 = ⌈x⌉₊ + (J + 3) by ring, pow_add]
    calc (4 * (M : ℝ) + 1) * exp (y ^ 17) ≤ ((M : ℝ) * 8) * exp (y ^ 17) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ = (M : ℝ) * (exp (y ^ 17) * 8) := by ring
      _ ≤ (M : ℝ) * (2 ^ ⌈x⌉₊ * 2 ^ (J + 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul h2c h8 (by norm_num) (by positivity)
  · have hj : ((⌈x⌉₊ + J + 3 : ℕ) : ℝ) ≤ 3 * y ^ 17 := by
      have hc := Nat.ceil_lt_add_one hx0
      have hxle : x ≤ 2 * y ^ 17 := by
        rw [hx, div_le_iff₀ hl2p]
        nlinarith
      have hyy : y ≤ y ^ 17 := le_self_pow₀ hy1 (by norm_num)
      push_cast
      linarith
    have hjC : (((⌈x⌉₊ + J + 3) ^ C : ℕ) : ℝ) ≤ 3 ^ C * y ^ (17 * C) := by
      rw [Nat.cast_pow]
      calc ((⌈x⌉₊ + J + 3 : ℕ) : ℝ) ^ C ≤ (3 * y ^ 17) ^ C :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hj C
        _ = 3 ^ C * y ^ (17 * C) := by rw [mul_pow, pow_mul]
    have hreal : (2 : ℝ) ^ ((⌈x⌉₊ + J + 3) ^ C) ≤ M := by
      have h2e : (2:ℝ) ^ ((⌈x⌉₊ + J + 3) ^ C) =
          exp ((((⌈x⌉₊ + J + 3) ^ C : ℕ) : ℝ) * log 2) := by
        rw [Real.exp_nat_mul, exp_log (by norm_num)]
      rw [h2e, ← exp_log (by linarith : (0:ℝ) < M)]
      apply exp_le_exp.mpr
      have hnn : (0:ℝ) ≤ (((⌈x⌉₊ + J + 3) ^ C : ℕ) : ℝ) := Nat.cast_nonneg _
      calc (((⌈x⌉₊ + J + 3) ^ C : ℕ) : ℝ) * log 2 ≤ (((⌈x⌉₊ + J + 3) ^ C : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hl2'.le hnn
        _ ≤ 3 ^ C * y ^ (17 * C) := by rw [mul_one]; exact hjC
        _ ≤ exp y := hM.le
        _ = log M := hexpy
    exact_mod_cast hreal

end OMA.ProverW31

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R2.H3 := OMA.ProverW31.e30
