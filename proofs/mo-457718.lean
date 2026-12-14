import OMAStatements.S_mo_457718
import Mathlib

-- Problem: mo-457718
-- Upstream: https://mathoverflow.net/questions/457718
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_457718.main := by
  constructor
  · intro a b ha hab f hf hn hp
    have lower (l : ℝ) :
        Real.exp (a * Real.sqrt l) * (∫ t in a..b, f t) ≤
          ∫ t in a..b, Real.exp (t * Real.sqrt l) * f t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hab.le
      · exact ContinuousOn.intervalIntegrable_of_Icc hab.le (continuousOn_const.mul hf)
      · apply ContinuousOn.intervalIntegrable_of_Icc hab.le
        exact (show Continuous (fun t : ℝ => Real.exp (t * Real.sqrt l)) by fun_prop).continuousOn.mul hf
      · intro t ht
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right ht.1 (Real.sqrt_nonneg _))) (hn t ht)
    refine ⟨fun l _ => lower l, fun M => ?_⟩
    let x := |M / (∫ t in a..b, f t)| / a
    refine ⟨x ^ 2, sq_nonneg _, lt_of_lt_of_le ?_ (lower _)⟩
    rw [Real.sqrt_sq (show 0 ≤ x by unfold x; positivity), ← div_lt_iff₀ hp]
    unfold x
    rw [mul_div_cancel₀ _ ha.ne']
    exact lt_of_lt_of_le (by linarith [le_abs_self (M / (∫ t in a..b, f t))])
      (Real.add_one_le_exp _)
  intro a b hab m f hd hc hz
  let B := ∫ t in a..b, ‖deriv^[m] f t‖
  have bound (w : ℝ) (hw : 0 < w) :
      ‖∫ t in a..b, Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)) * f t‖ ≤ w⁻¹ ^ m * B := by
    let z := Complex.I * (w : ℂ)
    let E := fun t : ℝ => Complex.exp (z * t)
    let F := fun r : ℕ => ∫ t in a..b, E t * deriv^[r] f t
    have he (t : ℝ) : HasDerivAt E (z * E t) t := by
      have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa only [E, one_mul, mul_comm z] using (h.const_mul z).cexp
    have eq (r : ℕ) (hr : r ≤ m) : ‖F r‖ = w ^ r * ‖F 0‖ := by
      induction r with
      | zero => simp
      | succ r ih =>
        have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (a := a) (b := b) (u := E) (u' := fun t => z * E t)
          (v := deriv^[r] f) (v' := deriv^[r+1] f)
          (fun t _ => he t)
          (by
            rw [Set.uIcc_of_le hab.le]
            intro t ht
            rw [Function.iterate_succ_apply']
            exact (hd r hr t ht).hasDerivAt)
          ((continuous_const.mul (show Continuous E from
            continuous_iff_continuousAt.mpr fun t => (he t).continuousAt)).intervalIntegrable _ _)
          (ContinuousOn.intervalIntegrable_of_Icc hab.le (hc _ hr))
        rw [(hz r hr).1, (hz r hr).2, mul_zero, mul_zero, sub_zero, zero_sub] at h
        simp only [mul_assoc, intervalIntegral.integral_const_mul] at h
        change F (r+1) = -(z * F r) at h
        rw [h, norm_neg, norm_mul, ih (by omega), pow_succ']
        simp [z, abs_of_pos hw, mul_assoc]
    change ‖F 0‖ ≤ _
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos hw m), ← eq m le_rfl]
    have hE (t : ℝ) : ‖E t‖ = 1 := by
      simp [E, z, Complex.norm_exp]
    unfold F B
    apply (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
    simp only [norm_mul, hE, one_mul, le_refl]
  refine ⟨bound, ?_⟩
  intro d c w hm hcpos hw
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab.le fun t _ => norm_nonneg _
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (c⁻¹ ^ 2 * B))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  apply (bound _ (hw k hk).1).trans
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  calc
    _ = ((w k ^ d) ^ 2)⁻¹ * B := by rw [hm, inv_pow, mul_comm 2 d, pow_mul]
    _ ≤ ((c * k) ^ 2)⁻¹ * B := mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) (pow_le_pow_left₀
        (by positivity) (hw k hk).2 2)) hB
    _ = _ := by rw [mul_pow, mul_inv, inv_pow, one_div]; ring
