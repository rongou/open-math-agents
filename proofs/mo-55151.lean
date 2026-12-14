import OMAStatements.S_mo_55151
import Mathlib
open OMA.S_mo_55151 MeasureTheory Filter Topology
private theorem a (μ) [IsProbabilityMeasure μ] (n) : IsProbabilityMeasure (sums μ n) := by
  induction n <;> dsimp [sums] <;> infer_instance
private theorem b (μ) [IsProbabilityMeasure μ] (t) (n) : charFun (sums μ n) t = charFun μ t ^ n := by
  induction n with
  | zero => simp [sums, charFun_apply_real]
  | succ n ih => haveI := a μ n; rw [sums, charFun_conv, ih, pow_succ]
private theorem c (a b : ℂ) (d : ‖a‖ ≤ 1) (e : ‖b‖ ≤ 1) (n : ℕ) : ‖a^n-b^n‖ ≤ n * ‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := norm_add_le ((a^n-b^n)*a) (b^n*(a-b))
    rw [norm_mul, norm_mul, norm_pow] at h
    have z : a^(n+1)-b^(n+1) = (a^n-b^n)*a+b^n*(a-b) := by ring
    rw [z]; apply h.trans
    have f := mul_le_mul_of_nonneg_left d (norm_nonneg (a^n-b^n))
    have g := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg b) e (n:=n)) (norm_nonneg (a-b))
    push_cast; linarith

theorem OMA.solution : type_of% @OMA.S_mo_55151.main := by
  intro S D k ⟨C,m,v⟩ A l
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (C*t^2))
  · exact Eventually.of_forall fun n => norm_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with n p
    have o : 0 < (n : ℝ) := by exact_mod_cast p
    let u := (n : ℝ)⁻¹ * t
    have q : charFun (S : Measure ℝ) u ^ n = charFun (S : Measure ℝ) t := by
      rw [k,k, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2
      dsimp [u]; rw [abs_mul, abs_of_pos (inv_pos.mpr o)]; field_simp
    rw [l, averages, charFun_map_mul, b, ← q]
    apply (c _ _ (norm_charFun_le_one _) (norm_charFun_le_one _) n).trans
    calc
      _ ≤ (n:ℝ)*(C*u^2) := mul_le_mul_of_nonneg_left (v u) o.le
      _ = _ := by dsimp [u]; field_simp
