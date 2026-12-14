import OMAStatements.S_arxiv_2305_17272
import Mathlib

open Filter Topology Real

private lemma up {y : ℝ} (hy : 0 < y) : Gamma (y + 1 / 2) ≤ Gamma y * √y := by
  have hG := Gamma_pos_of_pos hy
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hy (by linarith : 0 < y + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) * y + 1 / 2 * (y + 1) = y + 1 / 2 by ring, Gamma_add_one hy.ne',
    ← mul_rpow hG.le (by positivity), ← sqrt_eq_rpow,
    show Gamma y * (y * Gamma y) = Gamma y ^ 2 * y by ring, sqrt_mul (by positivity),
    sqrt_sq hG.le] at h
  exact h

private lemma lo {y : ℝ} (hy : 0 < y) : y * Gamma y ≤ Gamma (y + 1 / 2) * √(y + 1 / 2) := by
  have hy' : 0 < y + 1 / 2 := by linarith
  have hG := Gamma_pos_of_pos hy'
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hy' (by linarith : 0 < y + 1 / 2 + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) * (y + 1 / 2) + 1 / 2 * (y + 1 / 2 + 1) = y + 1 by ring,
    Gamma_add_one hy.ne', Gamma_add_one hy'.ne',
    ← mul_rpow hG.le (by positivity), ← sqrt_eq_rpow,
    show Gamma (y + 1 / 2) * ((y + 1 / 2) * Gamma (y + 1 / 2)) =
      Gamma (y + 1 / 2) ^ 2 * (y + 1 / 2) by ring, sqrt_mul (by positivity),
    sqrt_sq hG.le] at h
  exact h

/-- `Γ(y + 1/2) / (Γ(y) √y) → 1` along `y = (k + 1)/2`. -/
private lemma wendel : Tendsto (fun k : ℕ => Gamma (((k : ℝ) + 1) / 2 + 1 / 2) /
    (Gamma (((k : ℝ) + 1) / 2) * √(((k : ℝ) + 1) / 2))) atTop (𝓝 1) := by
  have hlow : Tendsto (fun k : ℕ => √((((k : ℝ) + 1) / 2) / (((k : ℝ) + 1) / 2 + 1 / 2)))
      atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := h.sqrt
    rw [sqrt_one] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply]
    congr 1
    push_cast
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k => ?_)
    (fun k => ?_)
  · have hy : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
    have hG := Gamma_pos_of_pos hy
    have h := lo hy
    rw [sqrt_div hy.le, div_le_div_iff₀ (by positivity) (by positivity)]
    have hs := sq_sqrt hy.le
    nlinarith [sqrt_nonneg (((k : ℝ) + 1) / 2), sqrt_nonneg (((k : ℝ) + 1) / 2 + 1 / 2)]
  · have hy : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
    rw [div_le_one (by have := Gamma_pos_of_pos hy; positivity)]
    exact up hy

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_17272.main := by
  have hA : Tendsto (fun k : ℕ => √(((k : ℝ) + 1) / 2) / √(2 * k)) atTop (𝓝 (1 / 2)) := by
    have h : Tendsto (fun k : ℕ => √(1 / 4 + 1 / 4 * (1 / (k : ℝ)))) atTop (𝓝 (1 / 2)) := by
      have := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)).const_add (1 / 4)
      have h2 := this.sqrt
      rwa [show (1 / 4 : ℝ) + 1 / 4 * 0 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)] at h2
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [← sqrt_div' _ (by positivity)]
    congr 1
    field_simp
    ring
  have hQ := (((tendsto_const_nhds (x := 4 * √π)).mul wendel).mul hA).div
    Stirling.tendsto_stirlingSeq_sqrt_pi (by positivity)
  rw [show 4 * √π * 1 * (1 / 2) / √π = 2 by field_simp; ring] at hQ
  have h2 := hQ.sqrt
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hy : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
  have hG := Gamma_pos_of_pos hy
  have hdup := Gamma_mul_Gamma_add_half (((k : ℝ) + 1) / 2)
  rw [show 2 * (((k : ℝ) + 1) / 2) = (k : ℝ) + 1 by ring,
    show (1 : ℝ) - ((k : ℝ) + 1) = -(k : ℝ) by ring, Gamma_nat_eq_factorial,
    rpow_neg (by norm_num), rpow_natCast] at hdup
  have hH : Gamma (((k : ℝ) + 1) / 2 + 1 / 2) =
      (Nat.factorial k : ℝ) * ((2 : ℝ) ^ k)⁻¹ * √π / Gamma (((k : ℝ) + 1) / 2) := by
    rw [eq_div_iff hG.ne', ← hdup]; ring
  have ha : (0 : ℝ) ≤ (k : ℝ) / (2 * rexp 1) := by positivity
  have hpow : (((k : ℝ) / (2 * rexp 1)) ^ ((k : ℝ) / 2)) ^ 2 = ((k : ℝ) / (2 * rexp 1)) ^ k := by
    rw [← rpow_natCast _ 2, ← rpow_mul ha, ← rpow_natCast]
    congr 1; push_cast; ring
  have hlam : 0 ≤ √(4 * π) * ((k : ℝ) / (2 * rexp 1)) ^ ((k : ℝ) / 2) /
      Gamma (((k : ℝ) + 1) / 2) := by positivity
  rw [eq_comm, ← sqrt_sq hlam]
  congr 1
  simp only [Pi.div_apply]
  rw [div_pow, mul_pow, sq_sqrt (by positivity), hpow, hH]
  unfold Stirling.stirlingSeq
  rw [div_pow, mul_pow, div_pow]
  field_simp
  rw [sq_sqrt pi_pos.le]
