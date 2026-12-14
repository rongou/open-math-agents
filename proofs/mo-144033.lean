import OMAStatements.S_mo_144033
import Mathlib
open Complex
open OMA.S_mo_144033 Filter
open scoped Topology
private lemma good (k : ℂ) (hk : k.im ≠ 0) (t : unitInterval) :
  0 < (1 - (t.1 : ℂ) - t.1*k^2).re ∨ (1 - (t.1 : ℂ) - t.1*k^2).im ≠ 0 := by
  simp only [pow_two, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im, mul_re, mul_im, zero_mul, sub_zero, zero_sub, add_zero]
  by_cases h : t.1 = 0
  · left; simp [h]
  by_cases a : k.re = 0
  · left; simp [a]; nlinarith [t.2.2, mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm h)) (sq_pos_of_ne_zero hk)]
  · right; intro he; apply h; rcases mul_eq_zero.1 (neg_eq_zero.1 he) with q|q
    · exact q
    · exfalso; exact (mul_ne_zero a hk) (by linarith [mul_comm k.im k.re])
private lemma cont (k : ℂ) (hk : k.im ≠ 0) : Continuous (fun t : unitInterval => profile k t) := by
  unfold profile
  apply continuous_iff_continuousAt.2; intro t
  apply ContinuousAt.div
  · fun_prop
  · let u (s : unitInterval) : ℂ := 1 - (s.1 : ℂ) - s.1*k^2
    have hc : ContinuousAt u t := by dsimp [u]; fun_prop
    have hs : ContinuousAt sqrt (u t) := continuousAt_sqrt ((good k hk t).imp le_of_lt id)
    exact ContinuousAt.comp (f := u) (g := sqrt) hs hc
  · apply cpow_ne_zero_iff.2; left; intro h; rcases good k hk t with a|a <;> simp_all
private lemma scale (t : ℝ) (h : 0 < t) (z : ℂ) : sqrt ((t:ℂ)*z) = (Real.sqrt t : ℂ)*sqrt z := by
  by_cases hz : z = 0
  · simp [hz, sqrt]
  have ht : (t:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  unfold sqrt
  rw [Real.sqrt_eq_rpow, ofReal_cpow h.le]; push_cast; norm_num
  rw [cpow_def_of_ne_zero (mul_ne_zero ht hz), cpow_def_of_ne_zero ht, cpow_def_of_ne_zero hz, ← exp_add, ← add_mul, log_mul]
  all_goals simp [arg_ofReal_of_nonneg h.le, neg_pi_lt_arg, arg_le_pi, ht, hz]
private lemma val_eq (k : ℂ) (x : ℝ) : profile k (1+x^2)⁻¹ = 1 / sqrt ((x:ℂ)^2-k^2) := by
  unfold profile
  let t := (1+x^2)⁻¹
  have h : 0 < t := by dsimp [t]; positivity
  have hx : (1+(x:ℂ)^2) ≠ 0 := by exact_mod_cast (show (1+x^2) ≠ 0 by positivity)
  have e : 1 - (t : ℂ) - (t : ℂ)*k^2 = (t : ℂ)*((x:ℂ)^2-k^2) := by dsimp [t]; push_cast; field_simp; ring
  change (Real.sqrt t : ℂ) / _ = _
  rw [e, scale t h]; have hn : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h).ne'
  rw [div_mul_eq_div_div, div_self hn]
theorem OMA.solution : type_of% @OMA.S_mo_144033.main := by
  intro k hk ε hε
  let f : C(unitInterval, ℂ) := ⟨_, cont k hk⟩
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.1 (bernsteinApproximation_uniform f)) ε hε
  refine ⟨N, fun n hn x => ?_⟩
  let t : unitInterval := ⟨(1+x^2)⁻¹, by constructor <;> first | positivity | exact inv_le_one_of_one_le₀ (by nlinarith)⟩
  have hh := ContinuousMap.dist_apply_le_dist (f := bernsteinApproximation n f) (g := f) t
  rw [dist_eq_norm] at hh
  rw [← val_eq k x]
  apply le_trans _ (hN n hn).le
  simpa [approx, bernsteinApproximation, bernstein, bernsteinPolynomial, bernstein.z, f, t] using hh
