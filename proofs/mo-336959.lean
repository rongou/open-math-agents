import OMAStatements.S_mo_336959
import Mathlib

/-!
# Asymptotics of the log-log phase sum

Multiplying a consecutive phase difference by its index gives a quantity
of order at most π / log n. The Cesàro average of these differences
telescopes to the normalized error in the proposed asymptotic formula.
-/

open Filter Finset
open scoped Topology
open OMA.S_mo_336959

private theorem unit_phase (n : ℕ) : ‖phase n‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem phase_chord (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u-v| := by
  have split : Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ)) =
      (Complex.exp (Complex.I * ((u-v : ℝ) : ℂ)) - 1) * Complex.exp (Complex.I * (v : ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    ring_nf
  rw [split, norm_mul, Complex.norm_exp (Complex.I * (v : ℂ))]
  simpa using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u-v))

private theorem log_increment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ (b-a)/a := by
  rw [← Real.log_div hb.ne' ha.ne']
  convert Real.log_le_sub_one_of_pos (div_pos hb ha) using 1
  field_simp

private theorem weighted_step (n : ℕ) (hn : 2 ≤ n) :
    ‖(n : ℂ) * (phase (n+1) - phase n)‖ ≤ Real.pi / Real.log n := by
  let x : ℝ := n
  have hx : 1 < x := by
    dsimp [x]
    exact_mod_cast (show 1 < n from hn)
  have posx : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hx' : 1 < x+1 := by linarith
  have h1 : Real.log (x+1) - Real.log x ≤ 1/x := by
    simpa using (log_increment posx (by linarith : 0 < x+1))
  have h2 : Real.log (Real.log (x+1)) - Real.log (Real.log x) ≤ 1/x/Real.log x :=
    (log_increment hl (Real.log_pos hx')).trans (div_le_div_of_nonneg_right h1 hl.le)
  have mono : Real.log (Real.log x) ≤ Real.log (Real.log (x+1)) :=
    Real.log_le_log hl (Real.log_le_log posx (by linarith))
  have chord := phase_chord (Real.pi * Real.log (Real.log (x+1)))
    (Real.pi * Real.log (Real.log x))
  rw [← mul_sub, abs_of_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr mono))] at chord
  rw [norm_mul, Complex.norm_natCast]
  change x * ‖phase (n+1) - phase n‖ ≤ Real.pi / Real.log x
  have est : ‖phase (n+1) - phase n‖ ≤ Real.pi * (1/x/Real.log x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le)
    simpa only [phase, Nat.cast_add, Nat.cast_one, x] using chord
  calc
    _ ≤ x * (Real.pi * (1/x/Real.log x)) := mul_le_mul_of_nonneg_left est posx.le
    _ = _ := by field_simp

private theorem partial_step (n : ℕ) (hn : 1 ≤ n) :
    partialSum (n+1) = partialSum n + phase (n+1) :=
  Finset.sum_Icc_succ_top (by omega) _

theorem OMA.solution : type_of% @OMA.S_mo_336959.main := by
  constructor
  · rintro ⟨z,hz⟩
    have h := ((hz.comp (tendsto_add_atTop_nat 1)).sub hz).norm
    have h' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      apply (show Tendsto (fun n => ‖partialSum (n+1) - partialSum n‖) atTop (𝓝 0) from
        by simpa using h).congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [partial_step n hn, unit_phase]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
  · let E (n : ℕ) : ℂ := partialSum n - n * phase n
    have diff (n : ℕ) (hn : 2 ≤ n) :
        E (n+1) - E n = -((n : ℂ) * (phase (n+1) - phase n)) := by
      dsimp [E]
      rw [partial_step n (by omega)]
      push_cast
      ring
    have decay : Tendsto (fun n : ℕ => Real.pi / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hE : Tendsto (fun n => E (n+1) - E n) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ decay
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [diff n hn, norm_neg]
      exact weighted_step n hn
    have hmean := hE.cesaro_smul
    simp only [Finset.sum_range_sub] at hmean
    have hzero : E 0 = 0 := by simp [E, partialSum]
    rw [hzero] at hmean
    apply hmean.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [E, sub_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp
