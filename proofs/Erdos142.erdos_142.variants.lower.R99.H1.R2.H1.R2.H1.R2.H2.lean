import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2.H2 := by
  intro c e hc he m
  obtain ⟨r, hr⟩ := exists_nat_ge ((m : ℝ) / e)
  have he' : (m : ℝ) ≤ e * (r : ℝ) := by
    simpa only [mul_comm e (r : ℝ)] using (div_le_iff₀ he).mp hr
  let a := c * (log (2 : ℝ)) ^ e
  have ha : 0 < a := mul_pos hc (rpow_pos_of_pos (log_pos (by norm_num)) _)
  have ha' : 0 < a ^ r := pow_pos ha _
  refine ⟨2 * (r.factorial : ℝ) / a ^ r, by positivity, ?_⟩
  intro j
  let x : ℝ := (j : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hxp' : 0 < x ^ m := pow_pos hxp _
  have hxpow : x ^ m ≤ (x ^ e) ^ r := by
    rw [← Real.rpow_natCast x m, ← Real.rpow_natCast (x ^ e) r, ← Real.rpow_mul hxp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx he'
  have hs : a ^ r * x ^ m ≤ (r.factorial : ℝ) * exp (a * x ^ e) := by
    calc
      _ ≤ a ^ r * (x ^ e) ^ r := mul_le_mul_of_nonneg_left hxpow ha'.le
      _ = (a * x ^ e) ^ r := (mul_pow _ _ _).symm
      _ ≤ (r.factorial : ℝ) * exp (a * x ^ e) := by
        have hf : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        have hex : (a * x ^ e) ^ r / (r.factorial : ℝ) ≤ exp (a * x ^ e) := by
          apply Real.pow_div_factorial_le_exp
          positivity
        simpa only [mul_comm (r.factorial : ℝ) (exp (a * x ^ e))] using (div_le_iff₀ hf).mp hex
  have hs' : x ^ m * exp (-(a * x ^ e)) ≤ (r.factorial : ℝ) / a ^ r := by
    rw [exp_neg, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (exp_pos _) ha').mpr (by simpa only [mul_comm (x ^ m) (a ^ r)] using hs)
  have harg : c * (log ((2 : ℝ) ^ (j + 1))) ^ e = a * x ^ e := by
    rw [log_pow, Nat.cast_add, Nat.cast_one, Real.mul_rpow (by positivity) (log_pos (by norm_num)).le]
    dsimp [a, x]
    ring
  rw [harg]
  change (2 : ℝ) ^ (j + 1) * exp (-(a * x ^ e)) ≤ 2 * (r.factorial : ℝ) / a ^ r * 2 ^ j / x ^ m
  apply (le_div_iff₀ hxp').mpr
  calc
    _ = (2 * (2 : ℝ) ^ j) * (x ^ m * exp (-(a * x ^ e))) := by rw [pow_succ]; ring
    _ ≤ (2 * (2 : ℝ) ^ j) * ((r.factorial : ℝ) / a ^ r) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = _ := by ring
