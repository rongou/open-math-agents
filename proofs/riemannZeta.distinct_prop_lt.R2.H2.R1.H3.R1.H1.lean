import OMAReductions.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1

/-!
Ultra-compact 3-for-1 proof of `riemannZeta.distinct_prop_lt.R2.H2.R1.H3.R1.{H1,H2,H3}`:
digamma second moment, discrete-to-continuous Gram reduction, trace and bilinear splitting,
and Montgomery–Taylor window prime-side assembly.
-/

namespace OMA_RZMeanSq

open Real MeasureTheory Complex Filter Topology Set Metric Asymptotics
open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff Convolution FourierTransform

noncomputable section

/- Section 1: Digamma `O(1/|τ|)` Asymptotic, `μ` Bounds, and `∫ μ`, `∫ μ²` -/

lemma digamma_weierstrass {w : ℂ} (hw : 0 < w.re) :
    digamma w = -(eulerMascheroniConstant : ℂ) + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let W : ℂ → ℂ := fun z => -(eulerMascheroniConstant : ℂ) + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hGne : ∀ z ∈ U, Complex.Gamma z ≠ 0 := fun z hz => Gamma_ne_zero fun m h => by
    have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGa : AnalyticOnNhd ℂ Complex.Gamma U := DifferentiableOn.analyticOnNhd (fun z hz =>
    (Complex.differentiableAt_Gamma z fun m h => by
      have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt) hUo
  have hWa : AnalyticOnNhd ℂ W U := DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => by
    have hz₀' : 0 < z₀.re := hz₀
    let B : Set ℂ := ball z₀ (z₀.re / 2)
    have hBre : ∀ z ∈ B, z₀.re / 2 < z.re := fun z hz => by
      have h1 : |z.re - z₀.re| < z₀.re / 2 := (by simpa [sub_re] using abs_re_le_norm (z - z₀) : |z.re - z₀.re| ≤ ‖z - z₀‖).trans_lt (by simpa [B, mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.mp h1).1]
    have hsum_inv : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (z₀.re / 2 + n)⁻¹) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
        ((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective).congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      refine (h2.mul_left (max 1 (2 / z₀.re))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity), rpow_natCast, sq, mul_inv,
        ← mul_assoc, mul_comm (max 1 (2 / z₀.re)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2) := by
        have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 / z₀.re)) (by positivity : (0 : ℝ) ≤ z₀.re / 2)
        rwa [show 2 / z₀.re * (z₀.re / 2) = 1 by field_simp [hz₀'.ne']] at this
      have hlow : (n : ℝ) + 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2 + n) := by nlinarith [le_max_left (1 : ℝ) (2 / z₀.re), Nat.cast_nonneg (α := ℝ) n]
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel₀ hp.ne'] at this; rw [mul_assoc, mul_left_comm]; exact this
    have hdt : DifferentiableOn ℂ (fun z => ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))) B :=
      differentiableOn_tsum_of_summable_norm (hu := hsum_inv.mul_left (‖z₀‖ + z₀.re / 2 + 1))
        (fun n => (differentiableOn_const _).sub ((differentiableOn_const _).div (by fun_prop) fun z hz h0 => by
          have := hBre z hz; have := congrArg re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]))
        isOpen_ball fun n z hz => by
          have hlt : ‖z - z₀‖ < z₀.re / 2 := by simpa [B, mem_ball, dist_eq_norm] using hz
          have hz_re := hBre z hz
          have hzn : z + (n : ℂ) ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          rw [show 1 / ((n : ℂ) + 1) - 1 / (z + n) = (z - 1) / (((n : ℂ) + 1) * (z + n)) by field_simp [hn1, hzn]; ring, norm_div, norm_mul,
            show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)],
            div_eq_mul_inv, mul_inv]
          have hnum : ‖z - 1‖ ≤ ‖z₀‖ + z₀.re / 2 + 1 := by have := norm_sub_norm_le z z₀; have := norm_sub_le z 1; simp at this; linarith
          have hd2 : z₀.re / 2 + n ≤ ‖z + (n : ℂ)‖ := by have := re_le_norm (z + (n : ℂ)); simp at this; linarith
          exact mul_le_mul hnum (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hd2) (by positivity)) (by positivity) (by positivity)
    exact ((differentiableAt_const _).add (hdt.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith))))).differentiableWithinAt) hUo
  have hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → digamma (x : ℂ) = W (x : ℂ) := fun x hx0 hx1 => by
    let f : ℝ → ℝ := Real.log ∘ Real.Gamma
    have hfd : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ f y := fun y hy =>
      (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).log (Gamma_pos_of_pos hy).ne'
    have hfm : MonotoneOn (deriv f) (Ioi 0) := convexOn_log_Gamma.monotoneOn_deriv fun y hy => hfd y hy
    have hfr : ∀ y : ℝ, 0 < y → deriv f (y + 1) = deriv f y + 1 / y := fun y hy => by
      have hev : (fun t => f (t + 1)) =ᶠ[𝓝 y] fun t => f t + Real.log t := by
        filter_upwards [eventually_gt_nhds hy] with t ht
        simp only [f, Function.comp_apply, Gamma_add_one ht.ne', Real.log_mul ht.ne' (Gamma_pos_of_pos ht).ne', add_comm]
      rw [← deriv_comp_add_const, hev.deriv_eq, deriv_fun_add (hfd y hy) (differentiableAt_log hy.ne'), Real.deriv_log, one_div]
    have hft : ∀ (y : ℝ) (_ : 0 < y) (N : ℕ), deriv f (y + N) = deriv f y + ∑ n ∈ Finset.range N, 1 / (y + n) := fun y hy N => by
      induction N with
      | zero => simp
      | succ N ih => rw [Nat.cast_succ, show y + ((N : ℝ) + 1) = (y + N) + 1 by ring, hfr (y + N) (by positivity), ih, Finset.sum_range_succ]; ring
    have hf1 : deriv f 1 = -eulerMascheroniConstant := by
      have hG1 : DifferentiableAt ℝ Real.Gamma 1 := Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd : deriv f 1 = deriv Real.Gamma 1 / Real.Gamma 1 := by
        simpa [f, div_eq_mul_inv, mul_comm] using ((Real.hasDerivAt_log (Gamma_pos_of_pos zero_lt_one).ne').comp 1 hG1.hasDerivAt).deriv
      rw [hd, Real.Gamma_one, div_one]; linarith [eulerMascheroniConstant_eq_neg_deriv]
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (x + n) - 1 / ((n : ℝ) + 1)) =
        (-deriv f x - eulerMascheroniConstant) + (deriv f (x + N) - deriv f (1 + N)) := fun N => by
      rw [Finset.sum_sub_distrib, show ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) =
        ∑ n ∈ Finset.range N, (1 / (1 + (n : ℝ))) from Finset.sum_congr rfl fun _ _ => by ring_nf]
      linarith [hft x hx0 N, hft 1 zero_lt_one N]
    have herr : Tendsto (fun N : ℕ => deriv f (x + N) - deriv f (1 + N)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ)⁻¹) (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hle1 := hfm (show 0 < x + N by positivity) (show 0 < 1 + (N : ℝ) by positivity) (by linarith)
        have hle2 := hfm hNp (show 0 < x + N by positivity) (by linarith)
        have hgap : deriv f (1 + N) - deriv f N = (N : ℝ)⁻¹ := by rw [add_comm (1 : ℝ) N, hfr N hNp, one_div]; ring
        rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hhas : HasSum (fun n : ℕ => 1 / (x + n) - 1 / ((n : ℝ) + 1)) (-deriv f x - eulerMascheroniConstant) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by linarith [one_div_le_one_div_of_le (show 0 < x + n by positivity) (by linarith : x + n ≤ (n : ℝ) + 1)]]
      have hlim := (tendsto_const_nhds (x := -deriv f x - eulerMascheroniConstant)).add herr
      rw [add_zero] at hlim; exact hlim.congr fun N => (hpart N).symm
    have htr : deriv f x = -eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + n)) := by
      have hn := hhas.neg.tsum_eq
      rw [show (fun n : ℕ => -(1 / (x + n) - 1 / ((n : ℝ) + 1))) = fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (x + n) from funext fun _ => by ring] at hn
      linarith
    have hdr : digamma (x : ℂ) = ((deriv f x : ℝ) : ℂ) := by
      have hcG : DifferentiableAt ℂ Complex.Gamma (x : ℂ) := Complex.differentiableAt_Gamma (x : ℂ) fun m h => by
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hrG : DifferentiableAt ℝ Real.Gamma x := Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hde : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
        have h1 := hcG.hasDerivAt.comp_ofReal; rw [show (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t : ℝ => (Real.Gamma t : ℂ) from funext Gamma_ofReal] at h1
        exact h1.unique hrG.hasDerivAt.ofReal_comp
      have hdf : deriv f x = deriv Real.Gamma x / Real.Gamma x := by
        simpa [f, div_eq_mul_inv, mul_comm] using ((Real.hasDerivAt_log (Gamma_pos_of_pos hx0).ne').comp x hrG.hasDerivAt).deriv
      rw [digamma_def, logDeriv_apply, hde, Gamma_ofReal, hdf, ofReal_div]
    rw [hdr, htr]; simp only [W, ofReal_add, ofReal_neg, ofReal_tsum]; congr 2; ext n; push_cast; ring
  exact ((hGa.deriv.div hGa hGne).eqOn_of_preconnected_of_frequently_eq hWa (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (1 / 2 : ℂ)) (by simp [U]) (by
    rw [frequently_iff]; intro S hS; obtain ⟨V, hVo, hVm, hVs⟩ := mem_nhdsWithin.mp hS
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hVo (1 / 2 : ℂ) hVm
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hVs ⟨hb (by
      rw [mem_ball, dist_eq_norm, show ((1 / 2 + δ : ℝ) : ℂ) - (1 / 2 : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]; linarith [min_le_right (1 / 4 : ℝ) (ε / 2)]),
      fun h0 => by have := congrArg re h0; simp at this; linarith⟩,
      hreal (1 / 2 + δ) (by linarith) (by linarith [min_le_left (1 / 4 : ℝ) (ε / 2)])⟩)) hw


lemma re_digamma_sub_log_le {y : ℝ} (hy : 1 ≤ y) :
    |(digamma (1 / 4 + I * y)).re - Real.log y| ≤ 3 / y := by
  have hw : 0 < (1 / 4 + I * (y : ℂ)).re := by simp
  have hdw := digamma_weierstrass hw
  have hre : ∀ n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (1 / 4 + I * y + n)).re =
      1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + y ^ 2) := fun n => by
    have h1 : (1 / ((n : ℂ) + 1)).re = 1 / ((n : ℝ) + 1) := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, one_div, ← ofReal_inv, ofReal_re, one_div]
    have h2 : (1 / (1 / 4 + I * (y : ℂ) + n)).re = ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + y ^ 2) := by
      rw [one_div, inv_re, normSq_apply]
      have hre' : (1 / 4 + I * (y : ℂ) + n).re = (n : ℝ) + 1 / 4 := by simp; ring
      have him' : (1 / 4 + I * (y : ℂ) + n).im = y := by simp
      rw [hre', him']; ring
    rw [sub_re, h1, h2]
  have hsum_c : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (1 / 4 + I * y + n)) := by
    have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
      ((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective).congr fun n => by
        simp [Nat.cast_add, Nat.cast_one]
    refine Summable.of_norm ((h2.mul_left (4 * (1 + y))).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hwn : 1 / 4 + I * (y : ℂ) + n ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show 1 / ((n : ℂ) + 1) - 1 / (1 / 4 + I * y + n) =
        (1 / 4 + I * y - 1) / (((n : ℂ) + 1) * (1 / 4 + I * y + n)) by rw [div_sub_div _ _ hn1 hwn]; ring,
      norm_div, norm_mul]
    have hnum : ‖(1 / 4 : ℂ) + I * y - 1‖ ≤ 1 + y := by
      have := norm_le_abs_re_add_abs_im ((1 / 4 : ℂ) + I * y - 1)
      have hr : |((1 / 4 : ℂ) + I * y - 1).re| = 3 / 4 := by simp; norm_num
      have hi : |((1 / 4 : ℂ) + I * y - 1).im| = y := by simp [abs_of_pos (by linarith : 0 < y)]
      linarith
    have hd1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have hd2 : ((n : ℝ) + 1) / 4 ≤ ‖1 / 4 + I * (y : ℂ) + n‖ := by
      have := re_le_norm (1 / 4 + I * (y : ℂ) + n); simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hd1, rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq,
      div_le_iff₀ (by positivity)]
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : ((n : ℝ) + 1) * (((n : ℝ) + 1) / 4) ≤ ((n : ℝ) + 1) * ‖1 / 4 + I * (y : ℂ) + n‖ :=
      mul_le_mul_of_nonneg_left hd2 hp.le
    calc ‖(1 / 4 : ℂ) + I * y - 1‖ ≤ 1 + y := hnum
      _ = 4 * (1 + y) * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * (((n : ℝ) + 1) / 4)) := by
          field_simp [hp.ne']
      _ ≤ 4 * (1 + y) * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * ‖1 / 4 + I * (y : ℂ) + n‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hre_eq : (digamma (1 / 4 + I * y)).re = -eulerMascheroniConstant +
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + y ^ 2)) := by
    rw [hdw, add_re, neg_re, ofReal_re, Complex.re_tsum hsum_c]
    congr 1; exact tsum_congr hre
  let f : ℝ → ℝ := fun t => (t + 1 / 4) / ((t + 1 / 4) ^ 2 + y ^ 2)
  have hf_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := fun t ht => div_nonneg (by linarith) (by positivity)
  have hf_le : ∀ t : ℝ, 0 ≤ t → f t ≤ 1 / (2 * y) := fun t ht => by
    dsimp only [f]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((t + 1 / 4) - y)]
  have hf_inc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ y - 1 / 4 → f a ≤ f b := fun a b ha hab hb => by
    dsimp only [f]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (b + 1 / 4) * ((a + 1 / 4) ^ 2 + y ^ 2) - (a + 1 / 4) * ((b + 1 / 4) ^ 2 + y ^ 2) =
        (b - a) * (y ^ 2 - (a + 1 / 4) * (b + 1 / 4)) := by ring
    have hprod : (a + 1 / 4) * (b + 1 / 4) ≤ y ^ 2 := by nlinarith
    nlinarith
  have hf_dec : ∀ a b : ℝ, y - 1 / 4 ≤ a → a ≤ b → f b ≤ f a := fun a b ha hab => by
    dsimp only [f]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (a + 1 / 4) * ((b + 1 / 4) ^ 2 + y ^ 2) - (b + 1 / 4) * ((a + 1 / 4) ^ 2 + y ^ 2) =
        (b - a) * ((a + 1 / 4) * (b + 1 / 4) - y ^ 2) := by ring
    have hprod : y ^ 2 ≤ (a + 1 / 4) * (b + 1 / 4) := by nlinarith
    nlinarith
  have hf_cont : Continuous f :=
    (continuous_id.add continuous_const).div (((continuous_id.add continuous_const).pow 2).add continuous_const)
      fun t => by positivity
  have hint_f : ∀ a b : ℝ, ∫ t in a..b, f t =
      (1 / 2) * (Real.log ((b + 1 / 4) ^ 2 + y ^ 2) - Real.log ((a + 1 / 4) ^ 2 + y ^ 2)) := fun a b => by
    let F : ℝ → ℝ := fun t => (1 / 2) * Real.log ((t + 1 / 4) ^ 2 + y ^ 2)
    have hF : ∀ t ∈ uIcc a b, HasDerivAt F (f t) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x + 1 / 4) ^ 2 + y ^ 2) (2 * (t + 1 / 4)) t :=
        ((((hasDerivAt_id t).add_const (1 / 4 : ℝ)).pow 2).add_const (y ^ 2)).congr_deriv (by simp)
      exact ((h1.log (by positivity)).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [f]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf_cont.intervalIntegrable _ _)]
    dsimp only [F]; ring
  have hy2 : 1 / (2 * y) = (1 / 2) * (1 / y) := by ring
  have h32 : 3 / (2 * y) = (3 / 2) * (1 / y) := by ring
  have h2y : 2 / y = 2 * (1 / y) := by ring
  have hstep_inc : ∀ n : ℕ, (n : ℝ) + 1 ≤ y - 1 / 4 →
      |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤ f ((n : ℝ) + 1) - f n := fun n hn1 => by
    have hlo : f n ≤ ∫ t in (n : ℝ)..((n : ℝ) + 1), f t := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith)
        intervalIntegrable_const (hf_cont.intervalIntegrable _ _)
        fun t ht => hf_inc n t (Nat.cast_nonneg _) ht.1 (ht.2.trans hn1)
      simpa using this
    have hhi : ∫ t in (n : ℝ)..((n : ℝ) + 1), f t ≤ f ((n : ℝ) + 1) := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith)
        (hf_cont.intervalIntegrable _ _) intervalIntegrable_const
        fun t ht => hf_inc t ((n : ℝ) + 1) (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]) ht.2 hn1
      simpa using this
    rw [abs_le]; constructor <;> linarith
  have hstep_dec : ∀ n : ℕ, y - 1 / 4 ≤ (n : ℝ) →
      |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤ f n - f ((n : ℝ) + 1) := fun n hn => by
    have hlo : f ((n : ℝ) + 1) ≤ ∫ t in (n : ℝ)..((n : ℝ) + 1), f t := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith)
        intervalIntegrable_const (hf_cont.intervalIntegrable _ _)
        fun t ht => hf_dec t ((n : ℝ) + 1) (hn.trans ht.1) ht.2
      simpa using this
    have hhi : ∫ t in (n : ℝ)..((n : ℝ) + 1), f t ≤ f n := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith)
        (hf_cont.intervalIntegrable _ _) intervalIntegrable_const
        fun t ht => hf_dec n t hn ht.1
      simpa using this
    rw [abs_le]; constructor <;> linarith
  have htel_inc : ∀ M : ℕ, ∑ n ∈ Finset.range M, (f ((n : ℝ) + 1) - f n) = f M - f 0 := fun M => by
    induction M with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  have htel_dec : ∀ a b : ℕ, a ≤ b → ∑ n ∈ Finset.Ico a b, (f n - f ((n : ℝ) + 1)) = f a - f b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih, Nat.cast_succ]; ring
  have hsum_cmp : ∀ N : ℕ, |∑ n ∈ Finset.range N, f n - ∫ t in (0 : ℝ)..(N : ℝ), f t| ≤ 2 / y := fun N => by
    let k₀ : ℕ := ⌊y - 1 / 4⌋₊
    have hk₀_le : (k₀ : ℝ) ≤ y - 1 / 4 := Nat.floor_le (by linarith)
    have hk₀_gt : y - 1 / 4 < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsplit_int : ∫ t in (0 : ℝ)..(N : ℝ), f t = ∑ n ∈ Finset.range N, ∫ t in (n : ℝ)..((n : ℝ) + 1), f t := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, Nat.cast_succ,
          intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
    rw [hsplit_int, ← Finset.sum_sub_distrib]
    have htv_inc : ∀ M : ℕ, M ≤ k₀ → ∑ n ∈ Finset.range M, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤ 1 / (2 * y) := fun M hM => by
      have hle : ∑ n ∈ Finset.range M, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤
          ∑ n ∈ Finset.range M, (f ((n : ℝ) + 1) - f n) :=
        Finset.sum_le_sum fun n hn => hstep_inc n (by
          have : (n : ℝ) + 1 ≤ k₀ := by exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hn) hM)
          linarith)
      rw [htel_inc M] at hle
      linarith [hf_le M (Nat.cast_nonneg _), hf_nn 0 le_rfl]
    have htv_dec : ∀ a b : ℕ, k₀ + 1 ≤ a → a ≤ b →
        ∑ n ∈ Finset.Ico a b, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤ 1 / (2 * y) := fun a b ha hab => by
      have hle : ∑ n ∈ Finset.Ico a b, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤
          ∑ n ∈ Finset.Ico a b, (f n - f ((n : ℝ) + 1)) :=
        Finset.sum_le_sum fun n hn => hstep_dec n (by
          have : (k₀ : ℝ) + 1 ≤ n := by exact_mod_cast ha.trans (Finset.mem_Ico.mp hn).1
          linarith)
      rw [htel_dec a b hab] at hle
      linarith [hf_le a (Nat.cast_nonneg _), hf_nn b (Nat.cast_nonneg _)]
    calc |∑ n ∈ Finset.range N, (f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t)|
        ≤ ∑ n ∈ Finset.range N, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ 2 / y := by
          have hy_pos : (0 : ℝ) < 1 / y := by positivity
          rcases le_or_gt N k₀ with hNk | hNk
          · linarith [htv_inc N hNk, hy2, h2y]
          · have hsp1 : Finset.range N = Finset.range k₀ ∪ Finset.Ico k₀ N := by
              ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            have hdisj1 : Disjoint (Finset.range k₀) (Finset.Ico k₀ N) := by
              rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
            rw [hsp1, Finset.sum_union hdisj1]
            have h1 := htv_inc k₀ le_rfl
            have h2 : ∑ n ∈ Finset.Ico k₀ N, |f n - ∫ t in (n : ℝ)..((n : ℝ) + 1), f t| ≤ 3 / (2 * y) := by
              have hsp2 : Finset.Ico k₀ N = insert k₀ (Finset.Ico (k₀ + 1) N) := by
                ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hsp2, Finset.sum_insert (by simp)]
              have hk0_bd : |f k₀ - ∫ t in (k₀ : ℝ)..((k₀ : ℝ) + 1), f t| ≤ 1 / y := by
                have hlo : (0 : ℝ) ≤ ∫ t in (k₀ : ℝ)..((k₀ : ℝ) + 1), f t :=
                  intervalIntegral.integral_nonneg (by linarith) fun t ht => hf_nn t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k₀])
                have hhi : ∫ t in (k₀ : ℝ)..((k₀ : ℝ) + 1), f t ≤ 1 / (2 * y) := by
                  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (k₀ : ℝ)) (b := (k₀ : ℝ) + 1) (by linarith)
                    (hf_cont.intervalIntegrable _ _) intervalIntegrable_const fun t ht =>
                      hf_le t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k₀])
                  simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] using h
                rw [abs_le]; constructor <;> linarith [hf_nn k₀ (Nat.cast_nonneg _), hf_le k₀ (Nat.cast_nonneg _), hy2]
              have htail := htv_dec (k₀ + 1) N le_rfl (Nat.succ_le_of_lt hNk)
              linarith [hy2, h32]
            linarith [hy2, h32, h2y]
  have hharm_eq : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) = (harmonic N : ℝ) := fun N => by
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, harmonic_succ]; push_cast; ring
  have hlog_tail : Tendsto (fun N : ℕ => Real.log (N : ℝ) - (1 / 2) * Real.log (((N : ℝ) + 1 / 4) ^ 2 + y ^ 2)) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => (((N : ℝ) + 1 / 4) ^ 2 + y ^ 2) / (N : ℝ) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ => 1 + (1 / 2) * (N : ℝ)⁻¹ + (1 / 16 + y ^ 2) * ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 (1 + 0 + 0)) := by
        refine (tendsto_const_nhds.add ?_).add ?_
        · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
        · have hsq : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
          simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul (1 / 16 + y ^ 2)
      rw [add_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNp]; ring
    have hlogq : Tendsto (fun N : ℕ => -(1 / 2 : ℝ) * Real.log ((((N : ℝ) + 1 / 4) ^ 2 + y ^ 2) / (N : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).const_mul (-(1 / 2 : ℝ))
    refine hlogq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hsum_r : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) - f n) :=
    (Complex.reCLM.hasSum hsum_c.hasSum).summable.congr fun n => hre n
  have hlim_sum : Tendsto (fun N : ℕ => -eulerMascheroniConstant + ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - f n))
      atTop (𝓝 (digamma (1 / 4 + I * y)).re) := by
    rw [hre_eq]
    exact tendsto_const_nhds.add hsum_r.hasSum.tendsto_sum_nat
  have hlim_part : ∀ N : ℕ, 1 ≤ N →
      |(-eulerMascheroniConstant + ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - f n)) -
        ((harmonic N - Real.log N - eulerMascheroniConstant) +
          (Real.log N - (1 / 2) * Real.log (((N : ℝ) + 1 / 4) ^ 2 + y ^ 2)) +
          (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2))| ≤ 2 / y := fun N _ => by
    rw [Finset.sum_sub_distrib, hharm_eq N]
    have hi := hint_f 0 N
    simp only [zero_add] at hi
    have hdiff : (-eulerMascheroniConstant + ((harmonic N : ℝ) - ∑ n ∈ Finset.range N, f n)) -
        ((harmonic N - Real.log N - eulerMascheroniConstant) +
          (Real.log N - (1 / 2) * Real.log (((N : ℝ) + 1 / 4) ^ 2 + y ^ 2)) +
          (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2)) =
        -(∑ n ∈ Finset.range N, f n - ∫ t in (0 : ℝ)..(N : ℝ), f t) := by rw [hi]; ring
    rw [hdiff, abs_neg]
    exact hsum_cmp N
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (harmonic N - Real.log N - eulerMascheroniConstant) +
        (Real.log N - (1 / 2) * Real.log (((N : ℝ) + 1 / 4) ^ 2 + y ^ 2)) +
        (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2))
      atTop (𝓝 ((1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2))) := by
    have h1 : Tendsto (fun N : ℕ => (harmonic N : ℝ) - Real.log N - eulerMascheroniConstant) atTop (𝓝 0) := by
      simpa using tendsto_harmonic_sub_log.sub_const eulerMascheroniConstant
    simpa using (h1.add hlog_tail).add tendsto_const_nhds
  have hbd_half : |(digamma (1 / 4 + I * y)).re - (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2)| ≤ 2 / y := by
    have ht := (hlim_sum.sub hlim_rhs).abs
    exact le_of_tendsto ht (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hlim_part N hN)
  have hlog_y : |(1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2) - Real.log y| ≤ 1 / y := by
    have heq : (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2) - Real.log y =
        (1 / 2) * Real.log (1 + 1 / (16 * y ^ 2)) := by
      rw [show 1 + 1 / (16 * y ^ 2) = ((1 / 4 : ℝ) ^ 2 + y ^ 2) / y ^ 2 by field_simp [show y ≠ 0 by linarith]; ring,
        Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rw [heq, abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (16 * y ^ 2) by positivity])))]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (16 * y ^ 2) by positivity)
    have h2 : 1 / (32 * y ^ 2) ≤ 1 / y := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 : (1 / 2 : ℝ) * (1 / (16 * y ^ 2)) = 1 / (32 * y ^ 2) := by ring
    linarith
  calc |(digamma (1 / 4 + I * y)).re - Real.log y|
      = |((digamma (1 / 4 + I * y)).re - (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2)) +
          ((1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2) - Real.log y)| := by ring_nf
    _ ≤ |(digamma (1 / 4 + I * y)).re - (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2)| +
        |(1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + y ^ 2) - Real.log y| := abs_add_le _ _
    _ ≤ 2 / y + 1 / y := add_le_add hbd_half hlog_y
    _ = 3 / y := by ring

def mu (τ : ℝ) : ℝ :=
  1 / (2 * π) * (digamma (1 / 4 + I * τ / 2)).re - Real.log π / (2 * π)

lemma digamma_conj_re {w : ℂ} (hw : 0 < w.re) : (digamma (conj w)).re = (digamma w).re := by
  have h1 := digamma_weierstrass hw
  have h2 := digamma_weierstrass (w := conj w) (by simpa using hw)
  have hs1 : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
    have h2' : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
      ((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective).congr fun n => by
        simp [Nat.cast_add, Nat.cast_one]
    refine Summable.of_norm ((h2'.mul_left (max 1 (1 / w.re) * ‖w - 1‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hwn : w + (n : ℂ) ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show 1 / ((n : ℂ) + 1) - 1 / (w + n) = (w - 1) / (((n : ℂ) + 1) * (w + n)) by rw [div_sub_div _ _ hn1 hwn]; ring,
      norm_div, norm_mul, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
        rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)],
      rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq, div_le_iff₀ (by positivity)]
    have hd2 : w.re + n ≤ ‖w + (n : ℂ)‖ := by have := re_le_norm (w + (n : ℂ)); simp at this; linarith
    have hm1 : (1 : ℝ) ≤ max 1 (1 / w.re) * w.re := by
      have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (1 / w.re)) hw.le
      rwa [one_div_mul_cancel hw.ne'] at this
    have hlow : (n : ℝ) + 1 ≤ max 1 (1 / w.re) * (w.re + n) := by nlinarith [le_max_left (1 : ℝ) (1 / w.re), Nat.cast_nonneg (α := ℝ) n]
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ‖w - 1‖ = ‖w - 1‖ * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by field_simp [hp.ne']
      _ ≤ ‖w - 1‖ * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * (max 1 (1 / w.re) * (w.re + n))) := by gcongr
      _ ≤ ‖w - 1‖ * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * (max 1 (1 / w.re) * ‖w + (n : ℂ)‖)) := by gcongr
      _ = max 1 (1 / w.re) * ‖w - 1‖ * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹ * (((n : ℝ) + 1) * ‖w + (n : ℂ)‖) := by ring
  have hs2 : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (conj w + n)) :=
    (hs1.hasSum.map Complex.conjCLE Complex.conjCLE.continuous).summable.congr fun n => by simp [map_sub, map_add]
  rw [h1, h2, add_re, add_re, neg_re, ofReal_re, Complex.re_tsum hs1, Complex.re_tsum hs2]
  congr 1; refine tsum_congr fun n => ?_
  have hc : (1 / ((n : ℂ) + 1) - 1 / (conj w + n)) = conj (1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
    simp [map_sub, map_add]
  rw [hc, conj_re]

lemma mu_even (τ : ℝ) : mu (-τ) = mu τ := by
  unfold mu
  have hc : (1 / 4 : ℂ) + I * ((-τ : ℝ) : ℂ) / 2 = conj ((1 / 4 : ℂ) + I * (τ : ℂ) / 2) := by
    simp [map_ofNat]
  rw [hc, digamma_conj_re (by simp)]

lemma abs_mu_sub_log_le {τ : ℝ} (hτ : 2 ≤ |τ|) :
    |mu τ - Real.log (|τ| / (2 * π)) / (2 * π)| ≤ 3 / (π * |τ|) := by
  have habs : mu τ = mu |τ| := by
    rcases le_total 0 τ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mu_even]
  rw [habs]
  have h1 := re_digamma_sub_log_le (y := |τ| / 2) (by linarith)
  have heq : (1 / 4 : ℂ) + I * ((|τ| : ℝ) : ℂ) / 2 = 1 / 4 + I * ((|τ| / 2 : ℝ) : ℂ) := by push_cast; ring
  have hlog : Real.log (|τ| / (2 * π)) = Real.log (|τ| / 2) - Real.log π := by
    rw [show |τ| / (2 * π) = (|τ| / 2) / π by ring, Real.log_div (by positivity) pi_ne_zero]
  have hdiff : mu |τ| - Real.log (|τ| / (2 * π)) / (2 * π) =
      (1 / (2 * π)) * ((digamma (1 / 4 + I * ((|τ| / 2 : ℝ) : ℂ))).re - Real.log (|τ| / 2)) := by
    unfold mu; rw [heq, hlog]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  calc 1 / (2 * π) * |(digamma (1 / 4 + I * ((|τ| / 2 : ℝ) : ℂ))).re - Real.log (|τ| / 2)|
      ≤ 1 / (2 * π) * (3 / (|τ| / 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 3 / (π * |τ|) := by field_simp [pi_ne_zero, show |τ| ≠ 0 by linarith]

lemma continuous_mu : Continuous mu := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hGa : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (Complex.differentiableAt_Gamma z fun m h => by
        have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt) hopen
  have hcd : ContinuousOn digamma {z : ℂ | 0 < z.re} := by
    rw [show digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z from rfl]
    exact hGa.deriv.continuousOn.div hGa.continuousOn fun z hz => Gamma_ne_zero fun m h => by
      have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc : Continuous (fun τ : ℝ => (digamma (1 / 4 + I * (τ : ℂ) / 2)).re) :=
    continuous_re.comp (hcd.comp_continuous (by fun_prop) fun τ => by simp)
  exact (continuous_const.mul hc).sub continuous_const

lemma exists_abs_mu_le : ∃ C > 0, ∀ τ : ℝ, |mu τ| ≤ C * (1 + Real.log (1 + |τ|)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn continuous_mu.continuousOn
  refine ⟨max M₀ 0 + 3, by positivity, fun τ => ?_⟩
  by_cases hτ : |τ| ≤ 2
  · have hm : |mu τ| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ τ (abs_le.mp hτ)
    have hln : 0 ≤ Real.log (1 + |τ|) := Real.log_nonneg (by linarith [abs_nonneg τ])
    nlinarith [le_max_left M₀ 0, le_max_right M₀ 0]
  · push Not at hτ
    have h1 := abs_mu_sub_log_le hτ.le
    have hlog_le : |Real.log (|τ| / (2 * π))| / (2 * π) ≤ 1 + Real.log (1 + |τ|) := by
      have hlo : -Real.log (2 * π) ≤ Real.log (|τ| / (2 * π)) := by
        rw [Real.log_div (by linarith) (by positivity)]
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ |τ|)]
      have hhi : Real.log (|τ| / (2 * π)) ≤ Real.log (1 + |τ|) :=
        Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by positivity)]; nlinarith [pi_gt_three])
      have h2pi : Real.log (2 * π) ≤ 2 * π := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * π by positivity); linarith
      have hab : |Real.log (|τ| / (2 * π))| ≤ 2 * π + Real.log (1 + |τ|) := by
        rw [abs_le]; constructor <;> linarith [pi_pos, Real.log_nonneg (by linarith [abs_nonneg τ] : (1 : ℝ) ≤ 1 + |τ|)]
      calc |Real.log (|τ| / (2 * π))| / (2 * π) ≤ (2 * π + Real.log (1 + |τ|)) / (2 * π) :=
            div_le_div_of_nonneg_right hab (by positivity)
        _ = 1 + Real.log (1 + |τ|) / (2 * π) := by field_simp [pi_ne_zero]
        _ ≤ 1 + Real.log (1 + |τ|) := by
            have : Real.log (1 + |τ|) / (2 * π) ≤ Real.log (1 + |τ|) :=
              div_le_self (Real.log_nonneg (by linarith [abs_nonneg τ])) (by linarith [pi_gt_three])
            linarith
    have h3 : 3 / (π * |τ|) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [pi_gt_three]
    have htri : |mu τ| ≤ |Real.log (|τ| / (2 * π)) / (2 * π)| + |mu τ - Real.log (|τ| / (2 * π)) / (2 * π)| := by
      simpa [sub_add_cancel] using abs_add_le (Real.log (|τ| / (2 * π)) / (2 * π)) (mu τ - Real.log (|τ| / (2 * π)) / (2 * π))
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at htri
    have hln : 0 ≤ Real.log (1 + |τ|) := Real.log_nonneg (by linarith [abs_nonneg τ])
    nlinarith [le_max_right M₀ 0]

lemma int_log_div_2pi_sq {T : ℝ} (hT : 0 < T) :
    ∫ τ in T..(2 * T), Real.log (τ / (2 * π)) ^ 2 =
      T * ((Real.log (T / (2 * π)) + 2 * Real.log 2 - 1) ^ 2 + (1 - 2 * Real.log 2 ^ 2)) := by
  let F : ℝ → ℝ := fun τ => τ * (Real.log (τ / (2 * π)) ^ 2 - 2 * Real.log (τ / (2 * π)) + 2)
  have hF : ∀ τ ∈ uIcc T (2 * T), HasDerivAt F (Real.log (τ / (2 * π)) ^ 2) τ := fun τ hτ => by
    rw [uIcc_of_le (by linarith)] at hτ
    have hτp : 0 < τ := by linarith [hτ.1]
    have hl : HasDerivAt (fun x : ℝ => Real.log (x / (2 * π))) (1 / τ) τ := by
      have ha : HasDerivAt (fun x : ℝ => x / (2 * π)) (1 / (2 * π)) τ := by
        simpa using (hasDerivAt_id τ).div_const (2 * π)
      exact (ha.log (by positivity)).congr_deriv (by field_simp [pi_ne_zero, hτp.ne'])
    have h1 := ((hl.pow 2).sub (hl.const_mul 2)).add_const 2
    exact ((hasDerivAt_id τ).mul h1).congr_deriv (by simp only [id, one_mul, Pi.sub_apply, Pi.pow_apply]; field_simp [hτp.ne']; ring)
  have hc : ContinuousOn (fun τ : ℝ => Real.log (τ / (2 * π)) ^ 2) (uIcc T (2 * T)) :=
    ((continuousOn_id.div_const _).log fun τ hτ => by
      rw [uIcc_of_le (by linarith)] at hτ; exact div_ne_zero (show 0 < τ by linarith [hτ.1]).ne' (by positivity)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
  dsimp only [F]
  rw [show 2 * T / (2 * π) = 2 * (T / (2 * π)) by ring, Real.log_mul (by norm_num) (by positivity)]
  ring

lemma int_mu_sq_asymp :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), mu τ ^ 2) - T * (Real.log (T / (2 * π)) + 2 * Real.log 2 - 1) ^ 2 / (4 * π ^ 2)| ≤
        C * (T * (Real.log (T / (2 * π)) + 2 * Real.log 2 - 1) ^ 2 / (4 * π ^ 2) / Real.log (T / (2 * π)) ^ 2) := by
  refine ⟨100, by norm_num, 2 * π * Real.exp 4, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hT_ge3 : 3 ≤ T := by
    have : 1 ≤ Real.exp 4 := one_le_exp (by norm_num)
    nlinarith [pi_gt_three]
  set ℓ : ℝ := Real.log (T / (2 * π))
  have hℓ : 4 ≤ ℓ := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmain : ∫ τ in T..(2 * T), (Real.log (τ / (2 * π)) / (2 * π)) ^ 2 =
      T * (ℓ + 2 * Real.log 2 - 1) ^ 2 / (4 * π ^ 2) + T * (1 - 2 * Real.log 2 ^ 2) / (4 * π ^ 2) := by
    have hsq : (fun τ : ℝ => (Real.log (τ / (2 * π)) / (2 * π)) ^ 2) =
        fun τ => Real.log (τ / (2 * π)) ^ 2 / (4 * π ^ 2) := by ext τ; ring
    rw [hsq, intervalIntegral.integral_div, int_log_div_2pi_sq hT_pos]; ring
  have hcont_g : ContinuousOn (fun τ : ℝ => Real.log (τ / (2 * π)) / (2 * π)) (uIcc T (2 * T)) :=
    ((continuousOn_id.div_const _).log fun τ hτ => by
      rw [uIcc_of_le (by linarith)] at hτ; exact div_ne_zero (show 0 < τ by linarith [hτ.1]).ne' (by positivity)).div_const _
  have hmu2_int : IntervalIntegrable (fun τ : ℝ => mu τ ^ 2) volume T (2 * T) :=
    (continuous_mu.pow 2).intervalIntegrable _ _
  have hg2_int : IntervalIntegrable (fun τ : ℝ => (Real.log (τ / (2 * π)) / (2 * π)) ^ 2) volume T (2 * T) :=
    (hcont_g.pow 2).intervalIntegrable
  have hdiff_int : |(∫ τ in T..(2 * T), mu τ ^ 2) - ∫ τ in T..(2 * T), (Real.log (τ / (2 * π)) / (2 * π)) ^ 2| ≤
      3 * (ℓ + 2) / π ^ 2 := by
    rw [← intervalIntegral.integral_sub hmu2_int hg2_int]
    calc |∫ τ in T..(2 * T), (mu τ ^ 2 - (Real.log (τ / (2 * π)) / (2 * π)) ^ 2)|
        ≤ ∫ τ in T..(2 * T), |mu τ ^ 2 - (Real.log (τ / (2 * π)) / (2 * π)) ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ τ in T..(2 * T), (3 * (ℓ + 2) / (π ^ 2 * T) : ℝ) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (((continuous_mu.pow 2).continuousOn.sub (hcont_g.pow 2)).abs.intervalIntegrable)
            intervalIntegrable_const fun τ hτ => ?_
          have hτp : 0 < τ := by linarith [hτ.1]
          have hτ2 : 2 ≤ |τ| := by rw [abs_of_pos hτp]; linarith [hτ.1]
          have hbd := abs_mu_sub_log_le hτ2
          rw [abs_of_pos hτp] at hbd
          have hbdT : |mu τ - Real.log (τ / (2 * π)) / (2 * π)| ≤ 3 / (π * T) :=
            hbd.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hτ.1 pi_pos.le))
          have hg_bd : |Real.log (τ / (2 * π)) / (2 * π)| ≤ (ℓ + 1) / (2 * π) := by
            have h1 : ℓ ≤ Real.log (τ / (2 * π)) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hτ.1 (by positivity))
            have h2 : Real.log (τ / (2 * π)) ≤ ℓ + 1 := by
              calc Real.log (τ / (2 * π)) ≤ Real.log (2 * T / (2 * π)) :=
                    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hτ.2 (by positivity))
                _ = ℓ + Real.log 2 := by
                    rw [show 2 * T / (2 * π) = (T / (2 * π)) * 2 by ring, Real.log_mul (by positivity) (by norm_num)]
                _ ≤ ℓ + 1 := by linarith
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_nonneg (by linarith)]
            exact div_le_div_of_nonneg_right h2 (by positivity)
          have hsum_bd : |mu τ + Real.log (τ / (2 * π)) / (2 * π)| ≤ (ℓ + 2) / π := by
            have hs : mu τ + Real.log (τ / (2 * π)) / (2 * π) =
                2 * (Real.log (τ / (2 * π)) / (2 * π)) + (mu τ - Real.log (τ / (2 * π)) / (2 * π)) := by ring
            rw [hs]
            have h3T : 3 / (π * T) ≤ 1 / π := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pi_pos]
            calc |2 * (Real.log (τ / (2 * π)) / (2 * π)) + (mu τ - Real.log (τ / (2 * π)) / (2 * π))|
                ≤ 2 * |Real.log (τ / (2 * π)) / (2 * π)| + |mu τ - Real.log (τ / (2 * π)) / (2 * π)| := by
                  simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using abs_add_le (2 * (Real.log (τ / (2 * π)) / (2 * π))) (mu τ - Real.log (τ / (2 * π)) / (2 * π))
              _ ≤ 2 * ((ℓ + 1) / (2 * π)) + 3 / (π * T) := add_le_add (by linarith) hbdT
              _ ≤ (ℓ + 1) / π + 1 / π := by linarith [show 2 * ((ℓ + 1) / (2 * π)) = (ℓ + 1) / π by field_simp [pi_ne_zero]]
              _ = (ℓ + 2) / π := by ring
          rw [show mu τ ^ 2 - (Real.log (τ / (2 * π)) / (2 * π)) ^ 2 =
              (mu τ + Real.log (τ / (2 * π)) / (2 * π)) * (mu τ - Real.log (τ / (2 * π)) / (2 * π)) by ring, abs_mul]
          calc |mu τ + Real.log (τ / (2 * π)) / (2 * π)| * |mu τ - Real.log (τ / (2 * π)) / (2 * π)|
              ≤ ((ℓ + 2) / π) * (3 / (π * T)) := mul_le_mul hsum_bd hbdT (abs_nonneg _) (by positivity)
            _ = 3 * (ℓ + 2) / (π ^ 2 * T) := by ring
      _ = 3 * (ℓ + 2) / π ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * T - T = T by ring]
          field_simp [pi_ne_zero, hT_pos.ne']
  have h12 : |1 - 2 * Real.log 2 ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hT_gt_ell : ℓ + 2 ≤ T := by
    have hexp : ℓ + 1 ≤ T / (2 * π) := by
      have := Real.add_one_le_exp ℓ
      rwa [Real.exp_log (by positivity)] at this
    have hmul : (ℓ + 1) * (2 * π) ≤ T := (le_div_iff₀ (by positivity)).mp hexp
    nlinarith [pi_gt_three]
  have hsq_rat : 1 / 2 ≤ (ℓ + 2 * Real.log 2 - 1) ^ 2 / ℓ ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have htot : |(∫ τ in T..(2 * T), mu τ ^ 2) - T * (ℓ + 2 * Real.log 2 - 1) ^ 2 / (4 * π ^ 2)| ≤
      13 * T / (4 * π ^ 2) := by
    have heq : (∫ τ in T..(2 * T), mu τ ^ 2) - T * (ℓ + 2 * Real.log 2 - 1) ^ 2 / (4 * π ^ 2) =
        ((∫ τ in T..(2 * T), mu τ ^ 2) - ∫ τ in T..(2 * T), (Real.log (τ / (2 * π)) / (2 * π)) ^ 2) +
          T * (1 - 2 * Real.log 2 ^ 2) / (4 * π ^ 2) := by rw [hmain]; ring
    rw [heq]
    have hrem : |T * (1 - 2 * Real.log 2 ^ 2) / (4 * π ^ 2)| ≤ T / (4 * π ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos hT_pos, abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hT_pos.le h12) (by positivity)
    have h3 : 3 * (ℓ + 2) / π ^ 2 ≤ 12 * T / (4 * π ^ 2) := by
      rw [show 12 * T / (4 * π ^ 2) = 3 * T / π ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ 12 * T / (4 * π ^ 2) + T / (4 * π ^ 2) := add_le_add (hdiff_int.trans h3) hrem
      _ = 13 * T / (4 * π ^ 2) := by ring
  calc |(∫ τ in T..(2 * T), mu τ ^ 2) - T * (ℓ + 2 * Real.log 2 - 1) ^ 2 / (4 * π ^ 2)|
      ≤ 13 * T / (4 * π ^ 2) := htot
    _ ≤ 100 * (T / (4 * π ^ 2) * (1 / 2)) := by
        have : 0 ≤ T / (4 * π ^ 2) := by positivity
        linarith [show 13 * T / (4 * π ^ 2) = 13 * (T / (4 * π ^ 2)) by ring]
    _ ≤ 100 * (T / (4 * π ^ 2) * ((ℓ + 2 * Real.log 2 - 1) ^ 2 / ℓ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_rat (by positivity)) (by norm_num)
    _ = 100 * (T * (ℓ + 2 * Real.log 2 - 1) ^ 2 / (4 * π ^ 2) / ℓ ^ 2) := by ring

/- Section 2: Chebyshev, Mertens First Theorem, and `PX`, `PiX`, `nuX` Bounds -/

lemma sum_vonMangoldt_floor (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log k = ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  have h1 : ∑ k ∈ Finset.Icc 1 n, Real.log k = ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, Λ d :=
    Finset.sum_congr rfl fun k _ => (ArithmeticFunction.vonMangoldt_sum).symm
  rw [h1]
  have h2 : ∀ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, Λ d =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ k then Λ d else 0 := fun k hk => by
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hk0), (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd).trans hkn⟩, hd⟩,
      fun ⟨_, hd⟩ => ⟨hd, hk0⟩⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have hcard : (Finset.Icc 1 n).filter (fun k => d ∣ k) = (Finset.Icc 1 (n / d)).image (fun q => d * q) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, q, rfl⟩
      exact ⟨q, ⟨by nlinarith, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, rfl⟩
    · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
      exact ⟨⟨by nlinarith, by have := (Nat.le_div_iff_mul_le hd_pos).mp hqn; linarith⟩, dvd_mul_right d q⟩
  rw [hcard, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ hd_pos.ne' h), Nat.card_Icc]
  simp

lemma chebyshev_psi_le (n : ℕ) : ∑ d ∈ Finset.Icc 1 n, Λ d ≤ 4 * Real.log 2 * n := by
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : ∀ m : ℕ, ∑ d ∈ Finset.Ioc m (2 * m), Λ d ≤ 2 * Real.log 2 * m := fun m => by
    have hlog_cb : Real.log (Nat.centralBinom m : ℝ) ≤ 2 * Real.log 2 * m := by
      have hcb_pos : (0 : ℝ) < Nat.centralBinom m := Nat.cast_pos.mpr (Nat.centralBinom_pos m)
      have hcb_le : (Nat.centralBinom m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast Nat.centralBinom_le_four_pow m
      calc Real.log (Nat.centralBinom m : ℝ) ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log hcb_pos hcb_le
        _ = m * Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
        _ = 2 * Real.log 2 * m := by rw [Real.log_pow]; push_cast; ring
    have hfac : ∀ k : ℕ, Real.log (Nat.factorial k : ℝ) = ∑ j ∈ Finset.Icc 1 k, Real.log j := fun k => by
      induction k with
      | zero => simp
      | succ r ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), ih,
          show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by ext x; simp; omega,
          Finset.sum_insert (by simp)]
    have hcb_id : Real.log (Nat.centralBinom m : ℝ) =
        ∑ k ∈ Finset.Icc 1 (2 * m), Real.log k - 2 * ∑ k ∈ Finset.Icc 1 m, Real.log k := by
      have hmul_nat : Nat.centralBinom m * (Nat.factorial m) ^ 2 = Nat.factorial (2 * m) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [Nat.two_mul, Nat.add_sub_cancel, ← Nat.two_mul] at h
        rw [Nat.centralBinom_eq_two_mul_choose, sq, ← mul_assoc]; exact h
      have hmul : (Nat.centralBinom m : ℝ) * (Nat.factorial m : ℝ) ^ 2 = Nat.factorial (2 * m) := by
        exact_mod_cast hmul_nat
      have h1 : Real.log (Nat.factorial (2 * m) : ℝ) = Real.log (Nat.centralBinom m : ℝ) + 2 * Real.log (Nat.factorial m : ℝ) := by
        rw [← hmul, Real.log_mul (Nat.cast_ne_zero.mpr (Nat.centralBinom_pos m).ne')
          (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))), Real.log_pow]; push_cast; ring
      rw [hfac (2 * m), hfac m] at h1; linarith
    have hdiff_eq : Real.log (Nat.centralBinom m : ℝ) =
        ∑ d ∈ Finset.Icc 1 (2 * m), Λ d * (((2 * m / d : ℕ) : ℝ) - 2 * ((m / d : ℕ) : ℝ)) := by
      rw [hcb_id, sum_vonMangoldt_floor (2 * m), sum_vonMangoldt_floor m]
      have hsub : ∑ d ∈ Finset.Icc 1 m, Λ d * ((m / d : ℕ) : ℝ) =
          ∑ d ∈ Finset.Icc 1 (2 * m), Λ d * ((m / d : ℕ) : ℝ) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun d hd hnd => ?_
        have hdm : m < d := by simp only [Finset.mem_Icc] at hd hnd; omega
        rw [Nat.div_eq_of_lt hdm]; simp
      rw [hsub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    have hge : ∑ d ∈ Finset.Ioc m (2 * m), Λ d ≤ Real.log (Nat.centralBinom m : ℝ) := by
      rw [hdiff_eq]
      have hsub : Finset.Ioc m (2 * m) ⊆ Finset.Icc 1 (2 * m) := fun d hd => by
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢; omega
      calc ∑ d ∈ Finset.Ioc m (2 * m), Λ d
          = ∑ d ∈ Finset.Ioc m (2 * m), Λ d * (((2 * m / d : ℕ) : ℝ) - 2 * ((m / d : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            simp only [Finset.mem_Ioc] at hd
            have h1 : m / d = 0 := Nat.div_eq_of_lt hd.1
            have h2 : 2 * m / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [h1, h2]; simp
        _ ≤ ∑ d ∈ Finset.Icc 1 (2 * m), Λ d * (((2 * m / d : ℕ) : ℝ) - 2 * ((m / d : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => ?_
            refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_
            have hnat : 2 * (m / d) ≤ 2 * m / d := by
              rcases Nat.eq_zero_or_pos d with rfl | hd0
              · simp
              · rw [Nat.le_div_iff_mul_le hd0]; linarith [Nat.div_mul_le_self m d]
            have hreal : (2 : ℝ) * ((m / d : ℕ) : ℝ) ≤ ((2 * m / d : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
    exact hge.trans hlog_cb
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have ihk := ih k (by omega)
        have hsp : Finset.Icc 1 (2 * k) = Finset.Icc 1 k ∪ Finset.Ioc k (2 * k) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdj : Disjoint (Finset.Icc 1 k) (Finset.Ioc k (2 * k)) := by
          rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hsp, Finset.sum_union hdj]
        have h2 := hstep k; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · rcases eq_or_ne k 0 with rfl | hk0
        · simp; linarith
        · have ihk1 := ih (k + 1) (by omega)
          have hsp : Finset.Icc 1 (2 * k + 1) = Finset.Icc 1 (k + 1) ∪ Finset.Ioc (k + 1) (2 * k + 1) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          have hdj : Disjoint (Finset.Icc 1 (k + 1)) (Finset.Ioc (k + 1) (2 * k + 1)) := by
            rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
          have hsub : Finset.Ioc (k + 1) (2 * k + 1) ⊆ Finset.Ioc (k + 1) (2 * (k + 1)) :=
            Finset.Ioc_subset_Ioc_right (by omega)
          have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans (hstep (k + 1))
          rw [hsp, Finset.sum_union hdj]
          have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hk1] at ihk1 h2
          have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
          have : 6 * Real.log 2 * ((k : ℝ) + 1) ≤ 4 * Real.log 2 * (2 * (k : ℝ) + 1) := by nlinarith
          push_cast; linarith

def PX (X τ : ℝ) : ℝ :=
  -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * Real.cos (τ * Real.log n)

def PiX (X τ : ℝ) : ℝ :=
  1 / (2 * π * (1 / 4 + τ ^ 2)) +
    1 / π * (((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re

def nuX (X τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ

lemma sum_vonMangoldt_div_sqrt_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n ≤ 16 * √X := by
  set N := ⌊X⌋₊
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hstep : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, Λ n / √n ≤ 16 * √M := fun M => by
    induction M using Nat.strong_induction_on with
    | h M ih =>
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · let k := M / 2
        have hsp : Finset.Icc 1 M = Finset.Icc 1 k ∪ Finset.Ioc k M := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdj : Disjoint (Finset.Icc 1 k) (Finset.Ioc k M) := by
          rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hsp, Finset.sum_union hdj]
        have hih := ih k (Nat.div_lt_self hM (by norm_num))
        have hk_le : (k : ℝ) ≤ (M : ℝ) / 2 := by
          have : 2 * k ≤ M := Nat.mul_div_le M 2
          have : (2 * k : ℝ) ≤ M := by exact_mod_cast this
          linarith
        have hsqrt_k : √(k : ℝ) ≤ √(M : ℝ) / √2 := by
          rw [← sqrt_div (Nat.cast_nonneg M)]; exact sqrt_le_sqrt hk_le
        have htop : ∑ n ∈ Finset.Ioc k M, Λ n / √n ≤ 4 * √2 * Real.log 2 * √M := by
          have hden : ∀ n ∈ Finset.Ioc k M, √(M : ℝ) / √2 ≤ √(n : ℝ) := fun n hn => by
            rw [← sqrt_div (Nat.cast_nonneg M)]
            refine sqrt_le_sqrt ?_
            have : M < 2 * n := by have := (Finset.mem_Ioc.mp hn).1; omega
            have : (M : ℝ) ≤ 2 * n := by exact_mod_cast this.le
            linarith
          calc ∑ n ∈ Finset.Ioc k M, Λ n / √n
              ≤ ∑ n ∈ Finset.Ioc k M, Λ n / (√(M : ℝ) / √2) :=
                Finset.sum_le_sum fun n hn => div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
                  (by positivity) (hden n hn)
            _ = (∑ n ∈ Finset.Ioc k M, Λ n) / (√(M : ℝ) / √2) := (Finset.sum_div _ _ _).symm
            _ ≤ (∑ n ∈ Finset.Icc 1 M, Λ n) / (√(M : ℝ) / √2) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
                  (fun d hd => by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢; omega)
                  fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
            _ ≤ (4 * Real.log 2 * M) / (√(M : ℝ) / √2) :=
                div_le_div_of_nonneg_right (chebyshev_psi_le M) (by positivity)
            _ = 4 * √2 * Real.log 2 * ((M : ℝ) / √(M : ℝ)) := by rw [div_div_eq_mul_div]; ring
            _ = 4 * √2 * Real.log 2 * √M := by rw [Real.div_sqrt]
        have hs2_gt : (1.4 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
        have hs2_lt : √2 < 1.5 := by rw [sqrt_lt' (by norm_num)]; norm_num
        have hl2 : Real.log 2 ≤ 0.7 := by
          have h2 : (2 : ℝ) ≤ Real.exp 0.7 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7) 4
            norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
          exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2
        have hcoef : 16 / √2 + 4 * √2 * Real.log 2 ≤ 16 := by
          have h1 : 16 / √2 ≤ 16 / 1.4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs2_gt.le
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        have h16k : 16 * √(k : ℝ) ≤ (16 / √2) * √M := by
          calc 16 * √(k : ℝ) ≤ 16 * (√(M : ℝ) / √2) := mul_le_mul_of_nonneg_left hsqrt_k (by norm_num)
            _ = (16 / √2) * √M := by ring
        have hcomb : 16 * √(k : ℝ) + 4 * √2 * Real.log 2 * √M ≤ (16 / √2 + 4 * √2 * Real.log 2) * √M := by
          linarith
        nlinarith [sqrt_nonneg (M : ℝ)]
  have heq : Finset.Ioc 0 N = Finset.Icc 1 N := by ext n; simp; omega
  rw [heq]
  exact (hstep N).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hN_le) (by norm_num))

lemma abs_PX_le {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) : |PX X τ| ≤ 6 * √X := by
  unfold PX
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  calc 1 / π * |∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * Real.cos (τ * Real.log n)|
      ≤ 1 / π * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, |Λ n / √n * Real.cos (τ * Real.log n)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 1 / π * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
        rw [abs_mul, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sqrt_nonneg _))]
        exact mul_le_of_le_one_right (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sqrt_nonneg _)) (abs_cos_le_one _)
    _ ≤ 1 / π * (16 * √X) := mul_le_mul_of_nonneg_left (sum_vonMangoldt_div_sqrt_le hX) (by positivity)
    _ ≤ 6 * √X := by
        rw [one_div_mul_eq_div, div_le_iff₀ pi_pos]; nlinarith [pi_gt_three, sqrt_nonneg X]

lemma abs_PiX_le {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) : |PiX X τ| ≤ 4 * √X / max 1 |τ| := by
  unfold PiX
  have h1X : (1 : ℝ) ≤ √X := by rw [← Real.sqrt_one]; exact sqrt_le_sqrt hX
  have h1 : |1 / (2 * π * (1 / 4 + τ ^ 2))| ≤ 1 / max 1 |τ| := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total 1 |τ| with h | h
    · rw [max_eq_right h]; nlinarith [pi_gt_three, sq_abs τ, sq_nonneg (|τ| - 1)]
    · rw [max_eq_left h]; nlinarith [pi_gt_three, sq_nonneg τ]
  have h2 : |1 / π * (((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re| ≤ 3 * √X / max 1 |τ| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
    have hre : |(((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re| ≤
        ‖((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)‖ := abs_re_le_norm _
    have hnum : ‖(X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1‖ ≤ 2 * √X := by
      have hc : ‖(X : ℂ) ^ ((1 / 2 : ℂ) + I * τ)‖ = √X := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp [sqrt_eq_rpow]
      calc ‖(X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1‖ ≤ ‖(X : ℂ) ^ ((1 / 2 : ℂ) + I * τ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = √X + 1 := by rw [hc, norm_one]
        _ ≤ 2 * √X := by linarith
    have hden : max 1 |τ| / 2 ≤ ‖(1 / 2 : ℂ) + I * τ‖ := by
      rcases le_total 1 |τ| with h | h
      · rw [max_eq_right h]
        have := abs_im_le_norm ((1 / 2 : ℂ) + I * τ); simp at this; linarith
      · rw [max_eq_left h]
        have := re_le_norm ((1 / 2 : ℂ) + I * τ); simp at this; linarith
    have hdiv : ‖((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)‖ ≤ 4 * √X / max 1 |τ| := by
      rw [norm_div]
      calc ‖(X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1‖ / ‖(1 / 2 : ℂ) + I * τ‖
          ≤ (2 * √X) / (max 1 |τ| / 2) := div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 4 * √X / max 1 |τ| := by ring
    calc 1 / π * |(((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re|
        ≤ 1 / π * (4 * √X / max 1 |τ|) := mul_le_mul_of_nonneg_left (hre.trans hdiv) (by positivity)
      _ ≤ 3 * √X / max 1 |τ| := by
          rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hnn : 0 ≤ √X * max 1 |τ| := by positivity
          nlinarith [pi_gt_three]
  have h1' : 1 / max 1 |τ| ≤ √X / max 1 |τ| := div_le_div_of_nonneg_right h1X (by positivity)
  calc |PiX X τ| ≤ |1 / (2 * π * (1 / 4 + τ ^ 2))| +
        |1 / π * (((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re| := abs_add_le _ _
    _ ≤ √X / max 1 |τ| + 3 * √X / max 1 |τ| := add_le_add (h1.trans h1') h2
    _ = 4 * √X / max 1 |τ| := by ring

lemma continuous_PX (X : ℝ) : Continuous (PX X) := by
  unfold PX; fun_prop

lemma continuous_PiX {X : ℝ} (hX : 0 < X) : Continuous (PiX X) := by
  unfold PiX
  have h1 : Continuous (fun τ : ℝ => 1 / (2 * π * (1 / 4 + τ ^ 2))) :=
    continuous_const.div (by fun_prop) fun τ => by positivity
  have h2 : Continuous (fun τ : ℝ => ((X : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)) :=
    ((continuous_const.cpow (by fun_prop) fun _ => Or.inl (by simp [hX])).sub continuous_const).div
      (by fun_prop) fun τ h => by have := congrArg re h; simp at this
  exact h1.add (continuous_const.mul (continuous_re.comp h2))

lemma continuous_nuX {X : ℝ} (hX : 0 < X) : Continuous (nuX X) :=
  (continuous_mu.add (continuous_PiX hX)).add (continuous_PX X)

lemma exists_abs_nuX_le : ∃ C > 0, ∀ {X : ℝ}, 1 ≤ X → ∀ τ : ℝ,
    |nuX X τ| ≤ C * (1 + Real.log (1 + |τ|) + √X) := by
  obtain ⟨Cμ, hCμ, hμ⟩ := exists_abs_mu_le
  refine ⟨Cμ + 10, by positivity, fun {X} hX τ => ?_⟩
  have h1 := hμ τ
  have h2 := (abs_PiX_le hX τ).trans (div_le_self (by positivity) (le_max_left 1 |τ|))
  have h3 := abs_PX_le hX τ
  unfold nuX
  have htri : |mu τ + PiX X τ + PX X τ| ≤ |mu τ| + |PiX X τ| + |PX X τ| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith [Real.log_nonneg (by linarith [abs_nonneg τ] : (1 : ℝ) ≤ 1 + |τ|), sqrt_nonneg X]


/- Section 3: Admissible Windows, Envelope `psiEnv`, Fourier/Plancherel Identities, and Poisson Summation -/

structure Adm (v : ℝ → ℝ) (L c : ℝ) : Prop where
  hL8 : 8 ≤ L
  hc4 : 4 ≤ c
  even : ∀ u, v (-u) = v u
  nonneg : ∀ u, 0 ≤ v u
  le_one : ∀ u, v u ≤ 1
  smooth : ContDiff ℝ 2 v
  supp : ∀ u, L / 2 ≤ |u| → v u = 0
  dv1 : ∫ u, |deriv v u| ≤ 2
  dv2 : ∫ u, |deriv (fun u => v u ^ 2) u| ≤ 2
  ddv1 : ∫ u, |deriv (deriv v) u| ≤ c
  ddv2 : ∫ u, |deriv (deriv (fun u => v u ^ 2)) u| ≤ c

def phi (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ u : ℝ, (v u : ℂ) * cexp (I * r * u)).re

def Phi (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ u : ℝ, ((v u ^ 2 : ℝ) : ℂ) * cexp (I * r * u)).re

def psiEnv (L c r : ℝ) : ℝ :=
  if |r| ≤ 2 / L then L else if |r| ≤ c / 2 then 2 / |r| else c / r ^ 2

lemma psiEnv_even (L c r : ℝ) : psiEnv L c (-r) = psiEnv L c r := by
  simp only [psiEnv, abs_neg, neg_sq]

lemma psiEnv_nonneg {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (r : ℝ) : 0 ≤ psiEnv L c r := by
  unfold psiEnv; split_ifs <;> positivity

lemma psiEnv_le_L {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (r : ℝ) : psiEnv L c r ≤ L := by
  unfold psiEnv
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1
    rw [div_le_iff₀ (by linarith [show (0 : ℝ) < 2 / L by positivity])]
    have h1' : 2 < |r| * L := (div_lt_iff₀ (by linarith : (0 : ℝ) < L)).mp h1
    linarith
  · push Not at h1 h2
    have h2' : 2 ≤ |r| := by linarith
    have hr2 : c ^ 2 / 4 ≤ r ^ 2 := by rw [← sq_abs r]; nlinarith
    calc c / r ^ 2 ≤ c / (c ^ 2 / 4) := div_le_div_of_nonneg_left (by linarith) (by positivity) hr2
      _ = 4 / c := by field_simp [show c ≠ 0 by linarith]
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      _ ≤ L := by linarith

lemma psiEnv_le_two_div {L c : ℝ} (hL : 8 ≤ L) (_hc : 4 ≤ c) {r : ℝ} (hr : r ≠ 0) :
    psiEnv L c r ≤ 2 / |r| := by
  have hab : 0 < |r| := abs_pos.mpr hr
  unfold psiEnv
  split_ifs with h1 h2
  · rw [le_div_iff₀ hab]; have := (le_div_iff₀ (by linarith : (0 : ℝ) < L)).mp h1; linarith
  · exact le_rfl
  · push Not at h2
    rw [div_le_div_iff₀ (by positivity) hab, ← sq_abs r]; nlinarith

lemma psiEnv_le_c_div {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) {r : ℝ} (hr : r ≠ 0) :
    psiEnv L c r ≤ c / r ^ 2 := by
  have hab : 0 < |r| := abs_pos.mpr hr
  unfold psiEnv
  split_ifs with h1 h2
  · rw [le_div_iff₀ (by positivity), ← sq_abs r]
    have h1' : |r| ≤ 2 / L := h1
    have hsq : |r| ^ 2 ≤ (2 / L) ^ 2 := pow_le_pow_left₀ hab.le h1' 2
    have : L * (2 / L) ^ 2 = 4 / L := by field_simp [show L ≠ 0 by linarith]; ring
    have h4L : 4 / L ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  · rw [div_le_div_iff₀ hab (by positivity), ← sq_abs r]; nlinarith
  · exact le_rfl

lemma psiEnv_antitone {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    psiEnv L c b ≤ psiEnv L c a := by
  have hb : 0 ≤ b := ha.trans hab
  by_cases ha1 : a ≤ 2 / L
  · have ha_eq : psiEnv L c a = L := by simp [psiEnv, abs_of_nonneg ha, ha1]
    rw [ha_eq]; exact psiEnv_le_L hL hc b
  · have hap : 0 < a := lt_trans (by positivity) (not_le.mp ha1)
    have hbp : 0 < b := lt_of_lt_of_le hap hab
    by_cases ha2 : a ≤ c / 2
    · have ha_eq : psiEnv L c a = 2 / a := by simp [psiEnv, abs_of_nonneg ha, ha1, ha2]
      rw [ha_eq]
      calc psiEnv L c b ≤ 2 / |b| := psiEnv_le_two_div hL hc hbp.ne'
        _ = 2 / b := by rw [abs_of_pos hbp]
        _ ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) hap hab
    · have ha_eq : psiEnv L c a = c / a ^ 2 := by simp [psiEnv, abs_of_nonneg ha, ha1, ha2]
      rw [ha_eq]
      calc psiEnv L c b ≤ c / b ^ 2 := psiEnv_le_c_div hL hc hbp.ne'
        _ ≤ c / a ^ 2 := div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ ha hab 2)

lemma continuous_psiEnv {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) : Continuous (psiEnv L c) := by
  have hbr : 2 / L ≤ c / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h2L : (0 : ℝ) < 2 / L := by positivity
  have hcl_le : ∀ t : ℝ, closure {r : ℝ | |r| ≤ t} = {r : ℝ | |r| ≤ t} := fun t =>
    (isClosed_le continuous_abs continuous_const).closure_eq
  have hcl_gt : ∀ t : ℝ, closure {r : ℝ | ¬ |r| ≤ t} ⊆ {r : ℝ | t ≤ |r|} := fun t =>
    closure_minimal (fun r hr => le_of_not_ge hr) (isClosed_le continuous_const continuous_abs)
  have hnot_int : ∀ t r : ℝ, r ∉ interior {a : ℝ | |a| ≤ t} → t ≤ |r| := fun t r hr => by
    have hmem : r ∈ closure {a : ℝ | |a| ≤ t}ᶜ := by rwa [closure_compl]
    exact hcl_gt t hmem
  let g2 : ℝ → ℝ := fun r => if |r| ≤ c / 2 then 2 / |r| else c / r ^ 2
  have hg2_cont : ContinuousOn g2 {r : ℝ | 2 / L ≤ |r|} := by
    refine ContinuousOn.if (fun r hr => ?_) ?_ ?_
    · have h1 : |r| ≤ c / 2 := by have := hr.2.1; rwa [hcl_le] at this
      have h2 : c / 2 ≤ |r| := hnot_int (c / 2) r hr.2.2
      have hfr : |r| = c / 2 := le_antisymm h1 h2
      rw [hfr, ← sq_abs r, hfr]; field_simp [show c ≠ 0 by linarith]
    · exact continuousOn_const.div continuous_abs.continuousOn fun r hr => by
        have h' : 2 / L ≤ |r| := hr.1; linarith
    · exact continuousOn_const.div (continuous_pow 2).continuousOn fun r hr => by
        have h' : 2 / L ≤ |r| := hr.1
        exact pow_ne_zero 2 (abs_ne_zero.mp (by linarith))
  refine continuousOn_univ.mp (ContinuousOn.if (fun r hr => ?_) continuousOn_const ?_)
  · have h1 : |r| ≤ 2 / L := by have := hr.2.1; rwa [hcl_le] at this
    have h2 : 2 / L ≤ |r| := hnot_int (2 / L) r hr.2.2
    have hfr : |r| = 2 / L := le_antisymm h1 h2
    rw [if_pos (by linarith), hfr]; field_simp [show L ≠ 0 by linarith]
  · exact hg2_cont.mono fun r hr => hcl_gt (2 / L) hr.2

lemma integrable_psiEnv {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) : Integrable (psiEnv L c) := by
  refine (integrable_inv_one_add_sq.const_mul (2 * (L + c))).mono' (continuous_psiEnv hL hc).aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (psiEnv_nonneg (by linarith) (by linarith) r)]
  by_cases hr : |r| ≤ 1
  · have h1 : (1 / 2 : ℝ) ≤ (1 + r ^ 2)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by positivity), ← sq_abs r]
      nlinarith [abs_nonneg r]
    have h2 : psiEnv L c r ≤ L := psiEnv_le_L hL hc r
    nlinarith
  · push Not at hr
    have hne : r ≠ 0 := abs_ne_zero.mp (by linarith)
    have h1 := psiEnv_le_c_div hL hc hne
    have h2 : 1 + r ^ 2 ≤ 2 * r ^ 2 := by rw [← sq_abs r]; nlinarith
    have h3 : c / r ^ 2 ≤ 2 * c * (1 + r ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, inv_eq_one_div, inv_eq_one_div,
        show 2 * c * (1 / (1 + r ^ 2)) = c * (2 / (1 + r ^ 2)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    nlinarith [show (0 : ℝ) ≤ (1 + r ^ 2)⁻¹ by positivity]

lemma int_psiEnv_Ioi {L c a : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (ha : 0 ≤ a) :
    ∫ r in Ioi a, psiEnv L c r ≤
      if a ≤ 2 / L then 4 + 2 * Real.log (c * L / 4)
      else if a ≤ c / 2 then 2 + 2 * Real.log (c / (2 * a))
      else c / a := by
  have hbr : 2 / L ≤ c / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hi_tail : ∀ b : ℝ, c / 2 ≤ b → ∫ r in Ioi b, psiEnv L c r = c / b := fun b hb => by
    have hbp : 0 < b := by linarith
    have heq : EqOn (psiEnv L c) (fun r : ℝ => c * r ^ (-2 : ℝ)) (Ioi b) := fun r hr => by
      dsimp only
      have hrb : b < r := hr
      have hrp : 0 < r := lt_trans hbp hrb
      have hr1 : ¬ |r| ≤ 2 / L := by rw [abs_of_pos hrp]; linarith
      have hr2 : ¬ |r| ≤ c / 2 := by rw [abs_of_pos hrp]; linarith
      rw [psiEnv, if_neg hr1, if_neg hr2, rpow_neg hrp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        rpow_natCast, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hbp]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]; ring
  have hi_mid : ∀ x y : ℝ, 2 / L ≤ x → x ≤ y → y ≤ c / 2 →
      ∫ r in Ioc x y, psiEnv L c r = 2 * Real.log (y / x) := fun x y hx hxy hy => by
    have hxp : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hyp : 0 < y := lt_of_lt_of_le hxp hxy
    have heq : EqOn (psiEnv L c) (fun r : ℝ => 2 * r⁻¹) (Ioc x y) := fun r hr => by
      dsimp only
      have hrp : 0 < r := lt_trans hxp hr.1
      have hr1 : ¬ |r| ≤ 2 / L := by rw [abs_of_pos hrp]; linarith [hr.1]
      have hr2 : |r| ≤ c / 2 := by rw [abs_of_pos hrp]; exact hr.2.trans hy
      rw [psiEnv, if_neg hr1, if_pos hr2, abs_of_pos hrp, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hxy,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hxp hyp]
  have hi_lo : ∀ x : ℝ, 0 ≤ x → x ≤ 2 / L → ∫ r in Ioc x (2 / L), psiEnv L c r ≤ 2 := fun x hx hx2 => by
    have heq : EqOn (psiEnv L c) (fun _ : ℝ => L) (Ioc x (2 / L)) := fun r hr => by
      dsimp only
      have hrp : 0 < r := lt_of_le_of_lt hx hr.1
      have hr1 : |r| ≤ 2 / L := by rw [abs_of_pos hrp]; exact hr.2
      rw [psiEnv, if_pos hr1]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hx2,
      intervalIntegral.integral_const, smul_eq_mul]
    have : (2 / L - x) * L = 2 - x * L := by field_simp [show L ≠ 0 by linarith]
    nlinarith
  have hint := integrable_psiEnv hL hc
  split_ifs with h1 h2
  · have hsp1 : Ioi a = Ioc a (2 / L) ∪ Ioi (2 / L) := (Ioc_union_Ioi_eq_Ioi h1).symm
    have hsp2 : Ioi (2 / L) = Ioc (2 / L) (c / 2) ∪ Ioi (c / 2) := (Ioc_union_Ioi_eq_Ioi hbr).symm
    rw [hsp1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn,
      hsp2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn,
      hi_mid (2 / L) (c / 2) le_rfl hbr le_rfl, hi_tail (c / 2) le_rfl]
    have hct : c / (c / 2) = 2 := by field_simp [show c ≠ 0 by linarith]
    have hrat : (c / 2) / (2 / L) = c * L / 4 := by field_simp [show L ≠ 0 by linarith]; ring
    rw [hct, hrat]; linarith [hi_lo a ha h1]
  · push Not at h1
    have hsp : Ioi a = Ioc a (c / 2) ∪ Ioi (c / 2) := (Ioc_union_Ioi_eq_Ioi h2).symm
    rw [hsp, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn,
      hi_mid a (c / 2) h1.le h2 le_rfl, hi_tail (c / 2) le_rfl]
    have hct : c / (c / 2) = 2 := by field_simp [show c ≠ 0 by linarith]
    have hrat : (c / 2) / a = c / (2 * a) := by ring
    rw [hct, hrat]; linarith
  · push Not at h2
    rw [hi_tail a h2.le]

lemma int_psiEnv_le {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) :
    ∫ r : ℝ, psiEnv L c r ≤ 8 + 4 * Real.log (c * L) := by
  have hint := integrable_psiEnv hL hc
  have heven : ∫ r in Iic (0 : ℝ), psiEnv L c r = ∫ r in Ioi (0 : ℝ), psiEnv L c r := by
    have h1 := integral_comp_neg_Ioi (f := psiEnv L c) (0 : ℝ)
    simp only [neg_zero, psiEnv_even] at h1
    exact h1.symm
  have hsp : ∫ r : ℝ, psiEnv L c r = (∫ r in Iic (0 : ℝ), psiEnv L c r) + ∫ r in Ioi (0 : ℝ), psiEnv L c r := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn]
  rw [hsp, heven]
  have h0 := int_psiEnv_Ioi hL hc le_rfl
  rw [if_pos (by positivity)] at h0
  have hlog : Real.log (c * L / 4) ≤ Real.log (c * L) :=
    Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) < c * L by positivity])
  linarith

lemma int_psiEnv_sq_Ioi {L c a : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (ha : 0 ≤ a) :
    ∫ r in Ioi a, psiEnv L c r ^ 2 ≤
      if a ≤ 2 / L then 4 * L else if a ≤ c / 2 then 4 / a else c ^ 2 / (3 * a ^ 3) := by
  have hbr : 2 / L ≤ c / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hint_sq : Integrable (fun r => psiEnv L c r ^ 2) := by
    refine ((integrable_psiEnv hL hc).const_mul L).mono' ((continuous_psiEnv hL hc).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (psiEnv_le_L hL hc r) (psiEnv_nonneg (by linarith) (by linarith) r)
  have hi_tail : ∀ b : ℝ, c / 2 ≤ b → ∫ r in Ioi b, psiEnv L c r ^ 2 = c ^ 2 / (3 * b ^ 3) := fun b hb => by
    have hbp : 0 < b := by linarith
    have heq : EqOn (fun r => psiEnv L c r ^ 2) (fun r : ℝ => c ^ 2 * r ^ (-4 : ℝ)) (Ioi b) := fun r hr => by
      dsimp only
      have hrb : b < r := hr
      have hrp : 0 < r := lt_trans hbp hrb
      have hr1 : ¬ |r| ≤ 2 / L := by rw [abs_of_pos hrp]; linarith
      have hr2 : ¬ |r| ≤ c / 2 := by rw [abs_of_pos hrp]; linarith
      rw [psiEnv, if_neg hr1, if_neg hr2, rpow_neg hrp.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        rpow_natCast, div_pow, div_eq_mul_inv]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hbp]
    rw [show (-4 : ℝ) + 1 = -3 by norm_num, rpow_neg hbp.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    field_simp [hbp.ne']
  have hi_ge : ∀ b : ℝ, 0 < b → ∫ r in Ioi b, psiEnv L c r ^ 2 ≤ 4 / b := fun b hb => by
    have hdom : IntegrableOn (fun r : ℝ => 4 * r ^ (-2 : ℝ)) (Ioi b) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hb).const_mul 4
    have hle : ∫ r in Ioi b, psiEnv L c r ^ 2 ≤ ∫ r in Ioi b, 4 * r ^ (-2 : ℝ) := by
      refine setIntegral_mono_on hint_sq.integrableOn hdom measurableSet_Ioi fun r hr => ?_
      have hrp : 0 < r := lt_trans hb hr
      have h1 := psiEnv_le_two_div hL hc hrp.ne'
      rw [abs_of_pos hrp] at h1
      have h2 := pow_le_pow_left₀ (psiEnv_nonneg (by linarith) (by linarith) r) h1 2
      rw [div_pow] at h2
      rw [rpow_neg hrp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, ← div_eq_mul_inv]
      linarith
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hb,
      show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one] at hle
    linarith [show 4 * (-(b⁻¹ / -1)) = 4 / b by ring]
  split_ifs with h1 h2
  · have hsp : Ioi a = Ioc a (2 / L) ∪ Ioi (2 / L) := (Ioc_union_Ioi_eq_Ioi h1).symm
    rw [hsp, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_sq.integrableOn hint_sq.integrableOn]
    have hlo : ∫ r in Ioc a (2 / L), psiEnv L c r ^ 2 ≤ 2 * L := by
      have heq : EqOn (fun r => psiEnv L c r ^ 2) (fun _ : ℝ => L ^ 2) (Ioc a (2 / L)) := fun r hr => by
        dsimp only
        have hrp : 0 < r := lt_of_le_of_lt ha hr.1
        have hr1 : |r| ≤ 2 / L := by rw [abs_of_pos hrp]; exact hr.2
        rw [psiEnv, if_pos hr1]
      rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le h1,
        intervalIntegral.integral_const, smul_eq_mul]
      have : (2 / L - a) * L ^ 2 = 2 * L - a * L ^ 2 := by field_simp [show L ≠ 0 by linarith]
      nlinarith
    have hhi := hi_ge (2 / L) (by positivity)
    rw [show 4 / (2 / L) = 2 * L by field_simp [show L ≠ 0 by linarith]; ring] at hhi
    linarith
  · push Not at h1
    exact hi_ge a (lt_trans (by positivity) h1)
  · push Not at h2
    rw [hi_tail a h2.le]

lemma sum_psiEnv_sq_grid_le {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (T q : ℝ) :
    Summable (fun k : ℤ => psiEnv L c (q - (T + (k : ℝ) * (2 * π / L))) ^ 2) ∧
    L⁻¹ * ∑' k : ℤ, psiEnv L c (q - (T + (k : ℝ) * (2 * π / L))) ^ 2 ≤ 5 * L := by
  let h : ℝ := 2 * π / L
  have hh_pos : 0 < h := by positivity
  let k₀ : ℤ := ⌊(q - T) / h⌋
  have hk0_le : (k₀ : ℝ) * h ≤ q - T := by
    have := Int.floor_le ((q - T) / h); rwa [le_div_iff₀ hh_pos] at this
  have hk0_gt : q - T < ((k₀ : ℝ) + 1) * h := by
    have := Int.lt_floor_add_one ((q - T) / h); rwa [div_lt_iff₀ hh_pos] at this
  have hterm_le_int : ∀ m : ℕ, 1 ≤ m →
      psiEnv L c (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) ^ 2 ≤
        h⁻¹ * ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 := fun m hm => by
    have hdist : (m : ℝ) * h ≤ |q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)| := by
      have hneg : q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h) ≤ -((m : ℝ) * h) := by push_cast; nlinarith
      rw [abs_of_nonpos (by linarith [show (0 : ℝ) ≤ (m : ℝ) * h by positivity])]; linarith
    have hmon : ∀ r ∈ Icc (((m : ℝ) - 1) * h) ((m : ℝ) * h),
        psiEnv L c (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) ^ 2 ≤ psiEnv L c r ^ 2 := fun r hr => by
      have hr0 : 0 ≤ r := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [hr.1]
      have h1 : psiEnv L c |q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)| ≤ psiEnv L c r :=
        psiEnv_antitone hL hc hr0 (hr.2.trans hdist)
      have h2 : psiEnv L c (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) =
          psiEnv L c |q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)| := by
        rcases le_total 0 (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) with h' | h'
        · rw [abs_of_nonneg h']
        · rw [abs_of_nonpos h', psiEnv_even]
      rw [h2]; exact pow_le_pow_left₀ (psiEnv_nonneg (by linarith) (by linarith) _) h1 2
    have hcont2 : Continuous (fun r => psiEnv L c r ^ 2) := (continuous_psiEnv hL hc).pow 2
    have hi := intervalIntegral.integral_mono_on (μ := volume) (by nlinarith) intervalIntegrable_const
      (hcont2.intervalIntegrable _ _) hmon
    simp only [intervalIntegral.integral_const, smul_eq_mul,
      show (m : ℝ) * h - ((m : ℝ) - 1) * h = h by ring] at hi
    rw [← div_eq_inv_mul, le_div_iff₀ hh_pos]; linarith
  have hterm_le_int_neg : ∀ m : ℕ, 1 ≤ m →
      psiEnv L c (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) ^ 2 ≤
        h⁻¹ * ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 := fun m hm => by
    have hdist : (m : ℝ) * h ≤ |q - (T + ((k₀ - m : ℤ) : ℝ) * h)| := by
      have hpos' : (m : ℝ) * h ≤ q - (T + ((k₀ - m : ℤ) : ℝ) * h) := by push_cast; nlinarith
      rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (m : ℝ) * h by positivity])]; linarith
    have hmon : ∀ r ∈ Icc (((m : ℝ) - 1) * h) ((m : ℝ) * h),
        psiEnv L c (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) ^ 2 ≤ psiEnv L c r ^ 2 := fun r hr => by
      have hr0 : 0 ≤ r := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [hr.1]
      have h1 : psiEnv L c |q - (T + ((k₀ - m : ℤ) : ℝ) * h)| ≤ psiEnv L c r :=
        psiEnv_antitone hL hc hr0 (hr.2.trans hdist)
      have h2 : psiEnv L c (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) =
          psiEnv L c |q - (T + ((k₀ - m : ℤ) : ℝ) * h)| := by
        rcases le_total 0 (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) with h' | h'
        · rw [abs_of_nonneg h']
        · rw [abs_of_nonpos h', psiEnv_even]
      rw [h2]; exact pow_le_pow_left₀ (psiEnv_nonneg (by linarith) (by linarith) _) h1 2
    have hcont2 : Continuous (fun r => psiEnv L c r ^ 2) := (continuous_psiEnv hL hc).pow 2
    have hi := intervalIntegral.integral_mono_on (μ := volume) (by nlinarith) intervalIntegrable_const
      (hcont2.intervalIntegrable _ _) hmon
    simp only [intervalIntegral.integral_const, smul_eq_mul,
      show (m : ℝ) * h - ((m : ℝ) - 1) * h = h by ring] at hi
    rw [← div_eq_inv_mul, le_div_iff₀ hh_pos]; linarith
  have hsum_int : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 ≤ 4 * L := fun M => by
    have hcont2 : Continuous (fun r => psiEnv L c r ^ 2) := (continuous_psiEnv hL hc).pow 2
    have htel : ∑ m ∈ Finset.Icc 1 M, ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 =
        ∫ r in (0 : ℝ)..((M : ℝ) * h), psiEnv L c r ^ 2 := by
      induction M with
      | zero => simp
      | succ r ih =>
        rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by ext x; simp; omega,
          Finset.sum_insert (by simp), ih, add_comm]
        have hsub : (((r + 1 : ℕ) : ℝ) - 1) * h = (r : ℝ) * h := by push_cast; ring
        rw [hsub, intervalIntegral.integral_add_adjacent_intervals
          (hcont2.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    rw [htel, intervalIntegral.integral_of_le (by positivity)]
    have hint_sq : Integrable (fun r => psiEnv L c r ^ 2) := by
      refine ((integrable_psiEnv hL hc).const_mul L).mono' hcont2.aestronglyMeasurable
        (Eventually.of_forall fun r => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (psiEnv_le_L hL hc r) (psiEnv_nonneg (by linarith) (by linarith) r)
    have hle := setIntegral_mono_set hint_sq.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun x hx => hx.1 : Ioc (0 : ℝ) ((M : ℝ) * h) ≤ᵐ[volume] Ioi 0)
    have h0 := int_psiEnv_sq_Ioi hL hc le_rfl
    rw [if_pos (by positivity)] at h0
    exact hle.trans h0
  have hfin_bd : ∀ F : Finset ℤ, ∑ k ∈ F, psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2 ≤ 2 * L ^ 2 + 2 * h⁻¹ * (4 * L) := fun F => by
    let M : ℕ := F.sup (fun k => (k - k₀).natAbs) + 1
    let B : Finset ℤ := Finset.Icc (k₀ - (M : ℤ)) (k₀ + 1 + (M : ℤ))
    have hFB : F ⊆ B := fun k hk => by
      have hle : (k - k₀).natAbs ≤ F.sup (fun k => (k - k₀).natAbs) :=
        Finset.le_sup (f := fun k => (k - k₀).natAbs) hk
      simp only [B, Finset.mem_Icc]; omega
    calc ∑ k ∈ F, psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2
        ≤ ∑ k ∈ B, psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hFB fun _ _ _ => sq_nonneg _
      _ = psiEnv L c (q - (T + (k₀ : ℝ) * h)) ^ 2 + psiEnv L c (q - (T + ((k₀ + 1 : ℤ) : ℝ) * h)) ^ 2 +
          (∑ m ∈ Finset.Icc 1 M, psiEnv L c (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) ^ 2) +
          (∑ m ∈ Finset.Icc 1 M, psiEnv L c (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) ^ 2) := by
          let B1 : Finset ℤ := (Finset.Icc 1 M).image (fun m : ℕ => k₀ + 1 + (m : ℤ))
          let B2 : Finset ℤ := (Finset.Icc 1 M).image (fun m : ℕ => k₀ - (m : ℤ))
          have hB_eq : B = {k₀, k₀ + 1} ∪ (B1 ∪ B2) := by
            ext k; simp only [B, B1, B2, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_image]
            constructor
            · intro ⟨hlo, hhi⟩
              by_cases h1 : k = k₀
              · exact Or.inl (Or.inl h1)
              · by_cases h2 : k = k₀ + 1
                · exact Or.inl (Or.inr h2)
                · right
                  by_cases h3 : k₀ + 1 < k
                  · left; exact ⟨(k - (k₀ + 1)).toNat, ⟨by omega, by omega⟩, by omega⟩
                  · right; exact ⟨(k₀ - k).toNat, ⟨by omega, by omega⟩, by omega⟩
            · rintro ((rfl | rfl) | (⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩)) <;> omega
          have hd12 : Disjoint B1 B2 := by
            rw [Finset.disjoint_left]; intro k h1 h2
            simp only [B1, B2, Finset.mem_image, Finset.mem_Icc] at h1 h2
            rcases h1 with ⟨m1, ⟨_, _⟩, rfl⟩; rcases h2 with ⟨m2, ⟨_, _⟩, h⟩; omega
          have hd0 : Disjoint ({k₀, k₀ + 1} : Finset ℤ) (B1 ∪ B2) := by
            rw [Finset.disjoint_left]; intro k h1 h2
            simp only [B1, B2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
              Finset.mem_image, Finset.mem_Icc] at h1 h2
            rcases h2 with ⟨m, ⟨_, _⟩, rfl⟩ | ⟨m, ⟨_, _⟩, rfl⟩ <;> omega
          rw [hB_eq, Finset.sum_union hd0, Finset.sum_union hd12,
            Finset.sum_pair (by omega : k₀ ≠ k₀ + 1),
            Finset.sum_image (fun a _ b _ h => by omega),
            Finset.sum_image (fun a _ b _ h => by omega)]
          ring
      _ ≤ L ^ 2 + L ^ 2 + h⁻¹ * (4 * L) + h⁻¹ * (4 * L) := by
          have ha : psiEnv L c (q - (T + (k₀ : ℝ) * h)) ^ 2 ≤ L ^ 2 :=
            pow_le_pow_left₀ (psiEnv_nonneg (by linarith) (by linarith) _) (psiEnv_le_L hL hc _) 2
          have hb : psiEnv L c (q - (T + ((k₀ + 1 : ℤ) : ℝ) * h)) ^ 2 ≤ L ^ 2 :=
            pow_le_pow_left₀ (psiEnv_nonneg (by linarith) (by linarith) _) (psiEnv_le_L hL hc _) 2
          have hc1 : ∑ m ∈ Finset.Icc 1 M, psiEnv L c (q - (T + ((k₀ + 1 + m : ℤ) : ℝ) * h)) ^ 2 ≤ h⁻¹ * (4 * L) := by
            calc _ ≤ ∑ m ∈ Finset.Icc 1 M, h⁻¹ * ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 :=
                  Finset.sum_le_sum fun m hm => hterm_le_int m (Finset.mem_Icc.mp hm).1
              _ = h⁻¹ * ∑ m ∈ Finset.Icc 1 M, ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ h⁻¹ * (4 * L) := mul_le_mul_of_nonneg_left (hsum_int M) (by positivity)
          have hc2 : ∑ m ∈ Finset.Icc 1 M, psiEnv L c (q - (T + ((k₀ - m : ℤ) : ℝ) * h)) ^ 2 ≤ h⁻¹ * (4 * L) := by
            calc _ ≤ ∑ m ∈ Finset.Icc 1 M, h⁻¹ * ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 :=
                  Finset.sum_le_sum fun m hm => hterm_le_int_neg m (Finset.mem_Icc.mp hm).1
              _ = h⁻¹ * ∑ m ∈ Finset.Icc 1 M, ∫ r in (((m : ℝ) - 1) * h)..((m : ℝ) * h), psiEnv L c r ^ 2 :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ h⁻¹ * (4 * L) := mul_le_mul_of_nonneg_left (hsum_int M) (by positivity)
          linarith
      _ = 2 * L ^ 2 + 2 * h⁻¹ * (4 * L) := by ring
  have hsum : Summable (fun k : ℤ => psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin_bd
  refine ⟨hsum, ?_⟩
  have htsum_le : ∑' k : ℤ, psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2 ≤ 2 * L ^ 2 + 2 * h⁻¹ * (4 * L) :=
    hsum.tsum_le_of_sum_le hfin_bd
  have hinv_h : h⁻¹ = L / (2 * π) := by dsimp [h]; rw [inv_div]
  calc L⁻¹ * ∑' k : ℤ, psiEnv L c (q - (T + (k : ℝ) * h)) ^ 2
      ≤ L⁻¹ * (2 * L ^ 2 + 2 * (L / (2 * π)) * (4 * L)) := by
        rw [← hinv_h]; exact mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (2 + 4 / π) * L := by field_simp [show L ≠ 0 by linarith, pi_ne_zero]
    _ ≤ 5 * L := by
        have h4pi : 4 / π ≤ 3 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_three]
        nlinarith

lemma wHat_im_zero {w : ℝ → ℝ} (heven : ∀ u, w (-u) = w u) (r : ℝ) :
    (∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).im = 0 := by
  have hconj : conj (∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)) = ∫ u : ℝ, (w u : ℂ) * cexp (I * r * u) := by
    rw [← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [heven, map_mul, conj_ofReal, ← exp_conj, map_neg, conj_I, ofReal_neg]
    congr 2; ring
  exact conj_eq_iff_im.mp hconj

lemma wHat_eq_complex {w : ℝ → ℝ} (heven : ∀ u, w (-u) = w u) (r : ℝ) :
    (((∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re : ℝ) : ℂ) =
      ∫ u : ℝ, (w u : ℂ) * cexp (I * r * u) := by
  apply Complex.ext
  · simp
  · simp [wHat_im_zero heven r]

lemma wHat_decay_le {w : ℝ → ℝ} {L c : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c)
    (heven : ∀ u, w (-u) = w u) (hnn : ∀ u, 0 ≤ w u) (hle : ∀ u, w u ≤ 1)
    (hsm : ContDiff ℝ 2 w) (hsupp : ∀ u, L / 2 ≤ |u| → w u = 0)
    (hd1 : ∫ u, |deriv w u| ≤ 2) (hd2 : ∫ u, |deriv (deriv w) u| ≤ c) (r : ℝ) :
    |(∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re| ≤ psiEnv L c r := by
  have hcs : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(L / 2)) (b := L / 2)) fun u hu => ?_
    apply hsupp u
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · linarith [neg_le_abs u]
    · linarith [le_abs_self u]
  have hw_eq : |(∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re| = ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ := by
    calc |(∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re|
        = ‖(((∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)).re : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ := by rw [wHat_eq_complex heven r]
  rw [hw_eq]
  have hibp : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      I * (r : ℂ) * ∫ u : ℝ, (g u : ℂ) * cexp (I * r * u) = -∫ u : ℝ, ((deriv g u : ℝ) : ℂ) * cexp (I * r * u) := fun g hg hgs => by
    obtain ⟨R, hR⟩ := hgs.isCompact.isBounded.subset_closedBall (0 : ℝ)
    have hF : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (g x : ℂ) * cexp (I * r * x))
        (((deriv g u : ℝ) : ℂ) * cexp (I * r * u) + I * r * ((g u : ℂ) * cexp (I * r * u))) u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => (g x : ℂ)) ((deriv g u : ℝ) : ℂ) u :=
        ((hg.differentiable (by decide) u).hasDerivAt).ofReal_comp
      have h2 : HasDerivAt (fun x : ℝ => cexp (I * r * x)) (cexp (I * r * u) * (I * r)) u := by
        have ha : HasDerivAt (fun x : ℝ => I * (r : ℂ) * (x : ℂ)) (I * r) u := by
          simpa using (ofRealCLM.hasDerivAt (x := u)).const_mul (I * (r : ℂ))
        exact ha.cexp
      exact (h1.mul h2).congr_deriv (by ring)
    have hi1 : Integrable (fun u : ℝ => ((deriv g u : ℝ) : ℂ) * cexp (I * r * u)) :=
      ((continuous_ofReal.comp (hg.continuous_deriv (by decide))).mul (by fun_prop)).integrable_of_hasCompactSupport
        ((hgs.deriv.comp_left ofReal_zero).mul_right)
    have hi2 : Integrable (fun u : ℝ => I * (r : ℂ) * ((g u : ℂ) * cexp (I * r * u))) :=
      (((continuous_ofReal.comp hg.continuous).mul (by fun_prop)).integrable_of_hasCompactSupport
        ((hgs.comp_left ofReal_zero).mul_right)).const_mul _
    have hzero : ∫ u : ℝ, (((deriv g u : ℝ) : ℂ) * cexp (I * r * u) + I * r * ((g u : ℂ) * cexp (I * r * u))) = 0 := by
      have htop : Tendsto (fun x : ℝ => (g x : ℂ) * cexp (I * r * x)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop R] with x hx
          have hgx : g x = 0 := by
            by_contra hne; have hm := hR (subset_tsupport g (Function.mem_support.mpr hne))
            rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm; linarith [le_abs_self x]
          simp [hgx])
      have hbot : Tendsto (fun x : ℝ => (g x : ℂ) * cexp (I * r * x)) atBot (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_lt_atBot (-R)] with x hx
          have hgx : g x = 0 := by
            by_contra hne; have hm := hR (subset_tsupport g (Function.mem_support.mpr hne))
            rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm; linarith [neg_le_abs x]
          simp [hgx])
      simpa using integral_of_hasDerivAt_of_tendsto hF (hi1.add hi2) hbot htop
    rw [integral_add hi1 hi2, integral_const_mul] at hzero
    linear_combination hzero
  have hbd0 : ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ ≤ L := by
    have hind : (fun u : ℝ => ‖(w u : ℂ) * cexp (I * r * u)‖) = fun u => w u := by
      ext u; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn u), Complex.norm_exp]
      simp
    calc ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖
        ≤ ∫ u : ℝ, ‖(w u : ℂ) * cexp (I * r * u)‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, w u := by rw [hind]
      _ = ∫ u in Icc (-(L / 2)) (L / 2), w u := by
          rw [← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ Icc (-(L / 2)) (L / 2)
          · simp [hu]
          · simp only [indicator_of_notMem hu]
            apply hsupp u
            rw [mem_Icc, not_and_or, not_le, not_le] at hu
            rcases hu with h | h
            · linarith [neg_le_abs u]
            · linarith [le_abs_self u]
      _ ≤ ∫ _u in Icc (-(L / 2)) (L / 2), (1 : ℝ) :=
          setIntegral_mono_on (hsm.continuous.integrable_of_hasCompactSupport hcs).integrableOn
            (integrableOn_const (by simp)) measurableSet_Icc fun u _ => hle u
      _ = L := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_const, smul_eq_mul]; ring
  have hbd1 : |r| * ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ ≤ 2 := by
    have h1 := congrArg norm (hibp w (hsm.of_le (by norm_num)) hcs)
    simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg] at h1
    rw [h1]
    calc ‖∫ u : ℝ, ((deriv w u : ℝ) : ℂ) * cexp (I * r * u)‖
        ≤ ∫ u : ℝ, ‖((deriv w u : ℝ) : ℂ) * cexp (I * r * u)‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, |deriv w u| := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]; simp
      _ ≤ 2 := hd1
  have hbd2 : r ^ 2 * ‖∫ u : ℝ, (w u : ℂ) * cexp (I * r * u)‖ ≤ c := by
    have hdw1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞) + 1) w by exact_mod_cast hsm)).2.2
    have h1 := hibp w (hsm.of_le (by norm_num)) hcs
    have h2 := hibp (deriv w) hdw1 hcs.deriv
    have hcomb : (I * (r : ℂ)) ^ 2 * ∫ u : ℝ, (w u : ℂ) * cexp (I * r * u) =
        ∫ u : ℝ, ((deriv (deriv w) u : ℝ) : ℂ) * cexp (I * r * u) := by
      rw [sq, mul_assoc, h1, mul_neg, h2, neg_neg]
    have hn := congrArg norm hcomb
    simp only [norm_mul, norm_pow, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hn
    rw [hn]
    calc ‖∫ u : ℝ, ((deriv (deriv w) u : ℝ) : ℂ) * cexp (I * r * u)‖
        ≤ ∫ u : ℝ, ‖((deriv (deriv w) u : ℝ) : ℂ) * cexp (I * r * u)‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, |deriv (deriv w) u| := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]; simp
      _ ≤ c := hd2
  unfold psiEnv
  split_ifs with h1 h2
  · exact hbd0
  · push Not at h1
    rw [le_div_iff₀ (by linarith [show (0 : ℝ) < 2 / L by positivity]), mul_comm]
    exact hbd1
  · push Not at h1 h2
    have hrp : 0 < |r| := by linarith [show (0 : ℝ) < c / 2 by positivity]
    rw [le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hrp)), mul_comm]
    exact hbd2

lemma Adm.phi_le {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (r : ℝ) : |phi v r| ≤ psiEnv L c r :=
  wHat_decay_le hv.hL8 hv.hc4 hv.even hv.nonneg hv.le_one hv.smooth hv.supp hv.dv1 hv.ddv1 r

lemma Adm.Phi_le {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (r : ℝ) : |Phi v r| ≤ psiEnv L c r :=
  wHat_decay_le hv.hL8 hv.hc4 (fun u => by simp [hv.even u]) (fun u => sq_nonneg _)
    (fun u => by nlinarith [hv.nonneg u, hv.le_one u]) (hv.smooth.pow 2)
    (fun u hu => by simp [hv.supp u hu]) hv.dv2 hv.ddv2 r

lemma Adm.hasCompactSupport {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) : HasCompactSupport v := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(L / 2)) (b := L / 2)) fun u hu => ?_
  apply hv.supp u
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with h | h
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]

lemma Adm.continuous_phi {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) : Continuous (phi v) := by
  have h1 : Continuous (fun r : ℝ => ∫ u : ℝ, (v u : ℂ) * cexp (I * r * u)) := by
    refine continuous_of_dominated (bound := fun u => |v u|) ?_ ?_ ?_ ?_
    · intro r; exact ((continuous_ofReal.comp hv.smooth.continuous).mul (by fun_prop)).aestronglyMeasurable
    · intro r; refine Eventually.of_forall fun u => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]; simp
    · exact hv.smooth.continuous.abs.integrable_of_hasCompactSupport hv.hasCompactSupport.abs
    · exact Eventually.of_forall fun u => by fun_prop
  exact continuous_re.comp h1

lemma Adm.continuous_Phi {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) : Continuous (Phi v) := by
  have hcs2 : HasCompactSupport (fun u => v u ^ 2) :=
    HasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) hv.hasCompactSupport (by norm_num)
  have h1 : Continuous (fun r : ℝ => ∫ u : ℝ, ((v u ^ 2 : ℝ) : ℂ) * cexp (I * r * u)) := by
    refine continuous_of_dominated (bound := fun u => v u ^ 2) ?_ ?_ ?_ ?_
    · intro r; exact ((continuous_ofReal.comp (hv.smooth.continuous.pow 2)).mul (by fun_prop)).aestronglyMeasurable
    · intro r; refine Eventually.of_forall fun u => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_exp]; simp
    · exact (hv.smooth.continuous.pow 2).integrable_of_hasCompactSupport hcs2
    · exact Eventually.of_forall fun u => by fun_prop
  exact continuous_re.comp h1

lemma Adm.poisson_phi {v : ℝ → ℝ} {L c : ℝ} (hv : Adm v L c) (T q₁ q₂ : ℝ) :
    L⁻¹ * ∑' k : ℤ, phi v (q₁ - (T + (k : ℝ) * (2 * π / L))) * phi v (q₂ - (T + (k : ℝ) * (2 * π / L))) =
      Phi v (q₁ - q₂) := by
  have hL : 0 < L := by linarith [hv.hL8]
  have hc0 : 0 < c := by linarith [hv.hc4]
  have hvc : Continuous v := hv.smooth.continuous
  let h : ℝ := 2 * π / L
  have hh : 0 < h := by positivity
  let f : ℝ → ℂ := fun y => ((phi v (q₁ - h * y) * phi v (q₂ - h * y) : ℝ) : ℂ)
  have hfc : Continuous f :=
    continuous_ofReal.comp ((hv.continuous_phi.comp (by fun_prop)).mul (hv.continuous_phi.comp (by fun_prop)))
  have hf_dec : f =O[cocompact ℝ] fun y : ℝ => |y| ^ (-2 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(4 * c / h ^ 2) ^ 2, ?_⟩
    let R : ℝ := max 1 (2 * (|q₁| + |q₂|) / h + 1)
    have hmem : (closedBall (0 : ℝ) R)ᶜ ∈ cocompact ℝ :=
      Filter.mem_cocompact.mpr ⟨closedBall 0 R, isCompact_closedBall 0 R, Subset.rfl⟩
    filter_upwards [hmem] with y hy
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hy
    have hyR : R < |y| := hy
    have hy1 : 1 < |y| := lt_of_le_of_lt (le_max_left _ _) hyR
    have hyq : 2 * (|q₁| + |q₂|) < h * |y| := by
      have h1 := lt_of_le_of_lt (le_max_right _ _) hyR
      have h2 : 2 * (|q₁| + |q₂|) / h < |y| := by linarith
      have h3 := (div_lt_iff₀ hh).mp h2
      linarith
    have hq1 : h * |y| / 2 ≤ |q₁ - h * y| := by
      have := abs_sub_abs_le_abs_sub (h * y) q₁
      rw [abs_sub_comm, abs_mul, abs_of_pos hh] at this; linarith [abs_nonneg q₂]
    have hq2 : h * |y| / 2 ≤ |q₂ - h * y| := by
      have := abs_sub_abs_le_abs_sub (h * y) q₂
      rw [abs_sub_comm, abs_mul, abs_of_pos hh] at this; linarith [abs_nonneg q₁]
    have h1 : |phi v (q₁ - h * y)| ≤ 4 * c / (h ^ 2 * |y| ^ 2) := by
      calc |phi v (q₁ - h * y)| ≤ psiEnv L c (q₁ - h * y) := hv.phi_le _
        _ ≤ c / (q₁ - h * y) ^ 2 := psiEnv_le_c_div hv.hL8 hv.hc4 (abs_pos.mp (by linarith [hq1, show (0 : ℝ) < h * |y| / 2 by positivity]))
        _ ≤ c / (h * |y| / 2) ^ 2 := by rw [← sq_abs (q₁ - h * y)]; exact div_le_div_of_nonneg_left hc0.le (by positivity) (pow_le_pow_left₀ (by positivity) hq1 2)
        _ = 4 * c / (h ^ 2 * |y| ^ 2) := by ring
    have h2 : |phi v (q₂ - h * y)| ≤ 4 * c / (h ^ 2 * |y| ^ 2) := by
      calc |phi v (q₂ - h * y)| ≤ psiEnv L c (q₂ - h * y) := hv.phi_le _
        _ ≤ c / (q₂ - h * y) ^ 2 := psiEnv_le_c_div hv.hL8 hv.hc4 (abs_pos.mp (by linarith [hq2, show (0 : ℝ) < h * |y| / 2 by positivity]))
        _ ≤ c / (h * |y| / 2) ^ 2 := by rw [← sq_abs (q₂ - h * y)]; exact div_le_div_of_nonneg_left hc0.le (by positivity) (pow_le_pow_left₀ (by positivity) hq2 2)
        _ = 4 * c / (h ^ 2 * |y| ^ 2) := by ring
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg y) _),
      rpow_neg (abs_nonneg y), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    have hy4 : 1 ≤ |y| ^ 2 := by nlinarith
    calc |phi v (q₁ - h * y)| * |phi v (q₂ - h * y)|
        ≤ (4 * c / (h ^ 2 * |y| ^ 2)) * (4 * c / (h ^ 2 * |y| ^ 2)) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 * c / h ^ 2) ^ 2 * (|y| ^ 2)⁻¹ * (|y| ^ 2)⁻¹ := by ring
      _ ≤ (4 * c / h ^ 2) ^ 2 * (|y| ^ 2)⁻¹ * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ hy4
      _ = (4 * c / h ^ 2) ^ 2 * (|y| ^ 2)⁻¹ := mul_one _
  let g : ℝ → ℂ := fun s => L * ∫ t : ℝ, (v t : ℂ) * (v (L * s - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (L * s - t)))
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun s hs => ?_
    have hs1 : 1 < |s| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h' | h' <;> linarith [neg_le_abs s, le_abs_self s]
    dsimp only [g]
    rw [show ∫ t : ℝ, (v t : ℂ) * (v (L * s - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (L * s - t))) = 0 from
      integral_eq_zero_of_ae (Eventually.of_forall fun t => by
        by_cases ht : |t| < L / 2
        · have h2 : L / 2 ≤ |L * s - t| := by
            have := abs_sub_abs_le_abs_sub (L * s) t
            rw [abs_mul, abs_of_pos hL] at this; nlinarith
          simp [hv.supp _ h2]
        · simp [hv.supp _ (not_lt.mp ht)]), mul_zero]
  have hgc : Continuous g := by
    have h1 : Continuous (fun s : ℝ => ∫ t : ℝ, (v t : ℂ) * (v (L * s - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (L * s - t)))) := by
      refine continuous_of_dominated (bound := fun t => |v t|)
        (fun s => (((continuous_ofReal.comp hvc).mul
          (continuous_ofReal.comp (hvc.comp (by fun_prop)))).mul (by fun_prop)).aestronglyMeasurable)
        (fun s => Eventually.of_forall fun t => by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            show I * (q₁ * t + q₂ * (L * s - t)) = ((q₁ * t + q₂ * (L * s - t) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg (hv.nonneg _)]; exact hv.le_one _))
        (hvc.abs.integrable_of_hasCompactSupport hv.hasCompactSupport.abs)
        (Eventually.of_forall fun t => by fun_prop)
    exact continuous_const.mul h1
  have hFg_eq : 𝓕 g = f := by
    ext y
    rw [Real.fourier_eq']
    have hsub : ∫ s : ℝ, cexp ((-2 * π * inner ℝ s y : ℝ) * I) • g s =
        ∫ u : ℝ, (∫ t : ℝ, (v t : ℂ) * (v (u - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (u - t)))) * cexp (-I * h * y * u) := by
      have hch := Measure.integral_comp_mul_left (fun u : ℝ =>
        (∫ t : ℝ, (v t : ℂ) * (v (u - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (u - t)))) * cexp (-I * h * y * u)) L
      rw [abs_inv, abs_of_pos hL] at hch
      have hch' := congrArg ((L : ℂ) * ·) hch
      rw [Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hL.ne', ofReal_one, one_mul] at hch'
      rw [← hch', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only [g]
      rw [smul_eq_mul, RCLike.inner_apply]; simp only [conj_trivial]
      have hexp : cexp ((-2 * π * (y * s) : ℝ) * I) = cexp (-I * h * y * (L * s)) := by
        congr 1; dsimp [h]; push_cast; field_simp [ofReal_ne_zero.mpr hL.ne']
      rw [hexp]; push_cast; ring
    rw [hsub]
    let K : ℝ × ℝ → ℂ := fun p => (v p.2 : ℂ) * (v (p.1 - p.2) : ℂ) * cexp (I * (q₁ * p.2 + q₂ * (p.1 - p.2))) * cexp (-I * h * y * p.1)
    have hKc : Continuous K := by
      change Continuous fun p : ℝ × ℝ => (v p.2 : ℂ) * (v (p.1 - p.2) : ℂ) * cexp (I * (q₁ * p.2 + q₂ * (p.1 - p.2))) * cexp (-I * h * y * p.1)
      fun_prop
    have hKs : HasCompactSupport K := by
      refine HasCompactSupport.intro ((hv.hasCompactSupport.isCompact.add hv.hasCompactSupport.isCompact).prod hv.hasCompactSupport.isCompact) ?_
      rintro ⟨u, t⟩ hut
      by_cases ht : t ∈ tsupport v
      · have hut' : u - t ∉ tsupport v := fun h' => hut ⟨by simpa using Set.add_mem_add h' ht, ht⟩
        simp [K, image_eq_zero_of_notMem_tsupport hut']
      · simp [K, image_eq_zero_of_notMem_tsupport ht]
    have hKint : Integrable K (volume.prod volume) := hKc.integrable_of_hasCompactSupport hKs
    have hstep1 : ∫ u : ℝ, (∫ t : ℝ, (v t : ℂ) * (v (u - t) : ℂ) * cexp (I * (q₁ * t + q₂ * (u - t)))) * cexp (-I * h * y * u) =
        ∫ u : ℝ, ∫ t : ℝ, K (u, t) := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_); dsimp only; rw [← integral_mul_const]
    rw [hstep1, integral_integral_swap hKint]
    have hinner : ∀ t : ℝ, ∫ u : ℝ, K (u, t) =
        ((v t : ℂ) * cexp (I * (q₁ - h * y) * t)) * (∫ s : ℝ, (v s : ℂ) * cexp (I * (q₂ - h * y) * s)) := fun t => by
      rw [← integral_add_right_eq_self (fun u => K (u, t)) t, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [K, add_sub_cancel_right]
      rw [show (v t : ℂ) * cexp (I * (q₁ - h * y) * t) * ((v s : ℂ) * cexp (I * (q₂ - h * y) * s)) =
        (v t : ℂ) * (v s : ℂ) * (cexp (I * (q₁ - h * y) * t) * cexp (I * (q₂ - h * y) * s)) by ring,
        ← Complex.exp_add, mul_assoc ((v t : ℂ) * (v s : ℂ)), ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hinner, integral_mul_const]
    dsimp only [f, phi]
    rw [ofReal_mul, wHat_eq_complex hv.even, wHat_eq_complex hv.even]
    push_cast; rfl
  have hf_int : Integrable f := by
    have h1 : Integrable (fun y : ℝ => psiEnv L c (q₁ - h * y)) := by
      have ha := (integrable_psiEnv hv.hL8 hv.hc4).comp_sub_left q₁
      exact (ha.comp_mul_left' hh.ne')
    refine (h1.mul_const L).mono' hfc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hv.phi_le _) ((hv.phi_le _).trans (psiEnv_le_L hv.hL8 hv.hc4 _)) (abs_nonneg _)
      (psiEnv_nonneg hL (by linarith [hv.hc4]) _)
  have hFf_eq : ∀ ξ : ℝ, 𝓕 f ξ = g (-ξ) := fun ξ => by
    rw [← hFg_eq]
    have hinv := congrFun (hgc.fourierInv_fourier_eq (hgc.integrable_of_hasCompactSupport hgs) (hFg_eq.symm ▸ hf_int)) (-ξ)
    rw [← hinv, Real.fourier_eq', Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; congr 2; rw [RCLike.inner_apply, RCLike.inner_apply]; simp only [conj_trivial]; push_cast; ring
  have hFf_van : ∀ n : ℤ, n ≠ 0 → 𝓕 f (n : ℝ) = 0 := fun n hn => by
    rw [hFf_eq]
    have h1 : 1 ≤ |(-(n : ℝ))| := by
      rw [abs_neg]; exact_mod_cast Int.one_le_abs hn
    dsimp only [g]
    have hint0 : ∫ t : ℝ, (v t : ℂ) * (v (L * -(n : ℝ) - t) : ℂ) * cexp (I * (q₁ * t + q₂ * ((L : ℂ) * ((-(n : ℝ) : ℝ) : ℂ) - t))) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun t => by
        dsimp only
        by_cases ht : |t| < L / 2
        · have h2 : L / 2 ≤ |L * -(n : ℝ) - t| := by
            have := abs_sub_abs_le_abs_sub (L * -(n : ℝ)) t
            rw [abs_mul, abs_of_pos hL] at this; nlinarith
          rw [hv.supp _ h2]; simp
        · rw [hv.supp _ (not_lt.mp ht)]; simp)
    rw [hint0, mul_zero]
  have hFf_sum : Summable (fun n : ℤ => 𝓕 f (n : ℝ)) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => hFf_van n (by simpa using hn)
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hfc one_lt_two hf_dec hFf_sum (T / h)
  have hrhs : ∑' n : ℤ, 𝓕 f (n : ℝ) * fourier n ((T / h : ℝ) : UnitAddCircle) = g 0 := by
    rw [tsum_eq_single (0 : ℤ) (fun n hn => by rw [hFf_van n hn, zero_mul])]
    simp [hFf_eq]
  rw [hrhs] at hpois
  have hg0 : g 0 = (L : ℂ) * (Phi v (q₁ - q₂) : ℂ) := by
    dsimp only [g, Phi]
    rw [wHat_eq_complex (fun u => by simp [hv.even u])]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [mul_zero, zero_sub, hv.even]
    push_cast; ring_nf
  have hlhs : (∑' k : ℤ, f (T / h + k)) =
      ((∑' k : ℤ, phi v (q₁ - (T + (k : ℝ) * h)) * phi v (q₂ - (T + (k : ℝ) * h)) : ℝ) : ℂ) := by
    rw [ofReal_tsum]
    refine tsum_congr fun k => ?_
    dsimp only [f]
    congr 1
    rw [show h * (T / h + (k : ℝ)) = T + (k : ℝ) * h by field_simp [hh.ne']]
  rw [hlhs, hg0] at hpois
  have hre := congrArg Complex.re hpois
  simp only [ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] at hre
  rw [hre, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]


-- =========================================================================
-- Section 4: Ends Estimate and Target 1 (H1)
-- =========================================================================

lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / m ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext x; simp; omega,
      Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / (k + 1 : ℕ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      rw [← Real.log_div (by positivity) hkpos.ne']
      have hsub : (1 : ℝ) - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hkpos.ne' (by positivity)] at hlog
      rw [Real.log_div (by positivity) hkpos.ne']
      linarith
    linarith [ih hk1]

lemma int_Ioi_log_div_sq {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun r : ℝ => Real.log r / r ^ 2) (Ioi a) ∧
    ∫ r in Ioi a, Real.log r / r ^ 2 = (Real.log a + 1) / a := by
  have ha0 : 0 < a := by linarith
  have hint : IntegrableOn (fun r : ℝ => Real.log r / r ^ 2) (Ioi a) := by
    have hdom : IntegrableOn (fun r : ℝ => 2 * r ^ (-(3 / 2 : ℝ))) (Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) ha0).const_mul 2
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    · exact ((Real.continuousOn_log.mono fun r hr => (lt_trans ha0 hr).ne').div (continuous_pow 2).continuousOn
        fun r hr => pow_ne_zero 2 (lt_trans ha0 hr).ne').aestronglyMeasurable measurableSet_Ioi
    · have hrp : 0 < r := lt_trans ha0 hr
      have hr1 : 1 ≤ r := ha.trans (le_of_lt hr)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hr1) (sq_nonneg r))]
      have hlog : Real.log r ≤ 2 * r ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < √r by positivity)
        have h2 : Real.log (√r) = Real.log r / 2 := by rw [Real.log_sqrt hrp.le]
        rw [sqrt_eq_rpow] at h1 h2; linarith
      have hsq : r ^ (-(3 / 2 : ℝ)) = r ^ (1 / 2 : ℝ) / r ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hrp.ne'), ← show (r : ℝ) ^ (2 : ℝ) = r ^ 2 from rpow_two r,
          ← rpow_add hrp]; norm_num
      rw [hsq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog (sq_nonneg r)
  refine ⟨hint, ?_⟩
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun r : ℝ => -(Real.log r + 1) / r) (Real.log x / x ^ 2) x := fun x hx => by
    have hxp : 0 < x := lt_of_lt_of_le ha0 hx
    exact ((((Real.hasDerivAt_log hxp.ne').add_const 1).neg).div (hasDerivAt_id x) hxp.ne').congr_deriv (by
      dsimp only [id, Pi.neg_apply]; field_simp [hxp.ne']; ring)
  have htend : Tendsto (fun r : ℝ => -(Real.log r + 1) / r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => Real.log r / r) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun r : ℝ => (1 : ℝ) / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun r : ℝ => -(Real.log r / r) - 1 / r) atTop (𝓝 (-(0 : ℝ) - 0)) := h1.neg.sub h2
    simp only [neg_zero, sub_zero] at h3
    refine h3.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; ring)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

lemma psiEnv_mul_nuX_bounds {L c X Cν T τ : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (hX : 1 ≤ X)
    (hCν : 0 < Cν) (hν : ∀ q : ℝ, |nuX X q| ≤ Cν * (1 + Real.log (1 + |q|) + √X))
    (hT : max (2 * π * Real.exp 2) c ≤ T) (hτ : τ ∈ Icc T (2 * T)) :
    Integrable (fun q : ℝ => psiEnv L c (q - τ) * |nuX X q|) ∧
    ∫ q in (Icc (-2 * T) (3 * T))ᶜ, psiEnv L c (q - τ) * |nuX X q| ≤
      Cν * (2 * c * (4 + Real.log T + √X) / T) ∧
    ∫ q : ℝ, psiEnv L c (q - τ) * |nuX X q| ≤
      Cν * ((8 + 4 * Real.log (c * L)) * (1 + Real.log (1 + 3 * T) + √X) +
        2 * c * (4 + Real.log T + √X) / T) := by
  have hT_c : c ≤ T := le_trans (le_max_right _ _) hT
  have hT_1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hcont_f : Continuous (fun q : ℝ => psiEnv L c (q - τ) * |nuX X q|) :=
    ((continuous_psiEnv hL hc).comp (continuous_id.sub continuous_const)).mul
      (continuous_nuX (by linarith)).abs
  let g_tail : ℝ → ℝ := fun r => Cν * (c * ((3 + √X) * r ^ (-2 : ℝ) + Real.log r / r ^ 2))
  have hg_int : IntegrableOn g_tail (Ioi T) := by
    have h1 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT0).const_mul (3 + √X)
    exact ((h1.add (int_Ioi_log_div_sq hT_1).1).const_mul c).const_mul Cν
  have hg_val : ∫ r in Ioi T, g_tail r = Cν * (c * (4 + Real.log T + √X) / T) := by
    dsimp only [g_tail]
    rw [integral_const_mul, integral_const_mul, integral_add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT0).const_mul (3 + √X))
      (int_Ioi_log_div_sq hT_1).1, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT0, (int_Ioi_log_div_sq hT_1).2,
      show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
    field_simp [hT0.ne']; ring
  have hdom_far : ∀ q : ℝ, q ∉ Icc (-2 * T) (3 * T) →
      T ≤ |q - τ| ∧ psiEnv L c (q - τ) * |nuX X q| ≤ g_tail |q - τ| := fun q hq => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hq
    have hdist : T ≤ |q - τ| ∧ |q| ≤ 3 * |q - τ| := by
      rcases hq with hlt | hgt
      · have hneg : q - τ ≤ -3 * T := by linarith [hτ.1]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        exact ⟨by linarith, by linarith [hτ.1]⟩
      · have hpos' : T ≤ q - τ := by linarith [hτ.2]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        exact ⟨hpos', by linarith [hτ.2]⟩
    refine ⟨hdist.1, ?_⟩
    have hrp : 0 < |q - τ| := lt_of_lt_of_le hT0 hdist.1
    have h1q : 1 + |q| ≤ 4 * |q - τ| := by linarith
    have hlog : Real.log (1 + |q|) ≤ 2 + Real.log |q - τ| := by
      have h4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
      calc Real.log (1 + |q|) ≤ Real.log (4 * |q - τ|) := Real.log_le_log (by positivity) h1q
        _ = Real.log 4 + Real.log |q - τ| := Real.log_mul (by norm_num) hrp.ne'
        _ ≤ 2 + Real.log |q - τ| := by linarith
    have hpsi : psiEnv L c (q - τ) ≤ c / |q - τ| ^ 2 := by
      rw [sq_abs]; exact psiEnv_le_c_div hL hc (abs_pos.mp hrp)
    calc psiEnv L c (q - τ) * |nuX X q|
        ≤ (c / |q - τ| ^ 2) * (Cν * (1 + (2 + Real.log |q - τ|) + √X)) :=
          mul_le_mul hpsi ((hν q).trans (mul_le_mul_of_nonneg_left (by linarith) hCν.le))
            (abs_nonneg _) (by positivity)
      _ = g_tail |q - τ| := by
          dsimp only [g_tail]
          rw [rpow_neg hrp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
          field_simp [hrp.ne']; ring
  have hfar_int_pos : IntegrableOn (fun q : ℝ => psiEnv L c (q - τ) * |nuX X q|) (Ioi (3 * T)) ∧
      ∫ q in Ioi (3 * T), psiEnv L c (q - τ) * |nuX X q| ≤ Cν * (c * (4 + Real.log T + √X) / T) := by
    have hind_eq : (Ioi (3 * T)).indicator (fun q => g_tail (q - τ)) =
        fun q => ((Ioi (3 * T - τ)).indicator g_tail) (q - τ) := by
      ext q; simp only [indicator, mem_Ioi]; split_ifs <;> first | rfl | linarith
    have hsub : IntegrableOn (fun q : ℝ => g_tail (q - τ)) (Ioi (3 * T)) := by
      rw [← integrable_indicator_iff measurableSet_Ioi, hind_eq]
      exact ((integrable_indicator_iff measurableSet_Ioi).mpr (hg_int.mono_set (Ioi_subset_Ioi (by linarith [hτ.2])))).comp_sub_right τ
    have hi : IntegrableOn (fun q : ℝ => psiEnv L c (q - τ) * |nuX X q|) (Ioi (3 * T)) := by
      refine hsub.mono' hcont_f.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun q hq => ?_)
      have hnot : q ∉ Icc (-2 * T) (3 * T) := fun h => not_lt_of_ge h.2 hq
      have hd := (hdom_far q hnot).2
      rw [abs_of_pos (show 0 < q - τ by linarith [hτ.2, mem_Ioi.mp hq])] at hd
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (psiEnv_nonneg (by linarith) (by linarith) _) (abs_nonneg _))]
      exact hd
    refine ⟨hi, ?_⟩
    have hmono : ∫ q in Ioi (3 * T), psiEnv L c (q - τ) * |nuX X q| ≤ ∫ q in Ioi (3 * T), g_tail (q - τ) := by
      refine setIntegral_mono_on hi hsub measurableSet_Ioi fun q hq => ?_
      have hnot : q ∉ Icc (-2 * T) (3 * T) := fun h => not_lt_of_ge h.2 hq
      have hd := (hdom_far q hnot).2
      rwa [abs_of_pos (show 0 < q - τ by linarith [hτ.2, mem_Ioi.mp hq])] at hd
    have hshift : ∫ q in Ioi (3 * T), g_tail (q - τ) = ∫ r in Ioi (3 * T - τ), g_tail r := by
      rw [← integral_indicator measurableSet_Ioi, hind_eq, integral_sub_right_eq_self, integral_indicator measurableSet_Ioi]
    have hsub2 : ∫ r in Ioi (3 * T - τ), g_tail r ≤ ∫ r in Ioi T, g_tail r := by
      refine setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
        (Eventually.of_forall (Ioi_subset_Ioi (by linarith [hτ.2]) : Ioi (3 * T - τ) ⊆ Ioi T))
      have hr1 : 1 ≤ r := hT_1.trans (le_of_lt hr)
      dsimp only [g_tail]
      exact mul_nonneg hCν.le (mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by positivity) (rpow_nonneg (by linarith) _))
        (div_nonneg (Real.log_nonneg hr1) (sq_nonneg r))))
    linarith [hmono, hshift, hsub2, hg_val]
  have hfar_int_neg : IntegrableOn (fun q : ℝ => psiEnv L c (q - τ) * |nuX X q|) (Iio (-2 * T)) ∧
      ∫ q in Iio (-2 * T), psiEnv L c (q - τ) * |nuX X q| ≤ Cν * (c * (4 + Real.log T + √X) / T) := by
    have hind_eq : (Iio (-2 * T)).indicator (fun q => g_tail (τ - q)) =
        fun q => ((Ioi (τ - (-2 * T))).indicator g_tail) (τ - q) := by
      ext q; simp only [indicator, mem_Iio, mem_Ioi]; split_ifs <;> first | rfl | linarith
    have hsub : IntegrableOn (fun q : ℝ => g_tail (τ - q)) (Iio (-2 * T)) := by
      rw [← integrable_indicator_iff measurableSet_Iio, hind_eq]
      exact ((integrable_indicator_iff measurableSet_Ioi).mpr (hg_int.mono_set (Ioi_subset_Ioi (by linarith [hτ.1])))).comp_sub_left τ
    have hi : IntegrableOn (fun q : ℝ => psiEnv L c (q - τ) * |nuX X q|) (Iio (-2 * T)) := by
      refine hsub.mono' hcont_f.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Iio fun q hq => ?_)
      have hnot : q ∉ Icc (-2 * T) (3 * T) := fun h => not_lt_of_ge h.1 hq
      have hd := (hdom_far q hnot).2
      rw [abs_of_neg (show q - τ < 0 by linarith [hτ.1, mem_Iio.mp hq]), neg_sub] at hd
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (psiEnv_nonneg (by linarith) (by linarith) _) (abs_nonneg _))]
      exact hd
    refine ⟨hi, ?_⟩
    have hmono : ∫ q in Iio (-2 * T), psiEnv L c (q - τ) * |nuX X q| ≤ ∫ q in Iio (-2 * T), g_tail (τ - q) := by
      refine setIntegral_mono_on hi hsub measurableSet_Iio fun q hq => ?_
      have hnot : q ∉ Icc (-2 * T) (3 * T) := fun h => not_lt_of_ge h.1 hq
      have hd := (hdom_far q hnot).2
      rwa [abs_of_neg (show q - τ < 0 by linarith [hτ.1, mem_Iio.mp hq]), neg_sub] at hd
    have hshift : ∫ q in Iio (-2 * T), g_tail (τ - q) = ∫ r in Ioi (τ - (-2 * T)), g_tail r := by
      rw [← integral_indicator measurableSet_Iio, hind_eq, integral_sub_left_eq_self, integral_indicator measurableSet_Ioi]
    have hsub2 : ∫ r in Ioi (τ - (-2 * T)), g_tail r ≤ ∫ r in Ioi T, g_tail r := by
      refine setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
        (Eventually.of_forall (Ioi_subset_Ioi (by linarith [hτ.1]) : Ioi (τ - (-2 * T)) ⊆ Ioi T))
      have hr1 : 1 ≤ r := hT_1.trans (le_of_lt hr)
      dsimp only [g_tail]
      exact mul_nonneg hCν.le (mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by positivity) (rpow_nonneg (by linarith) _))
        (div_nonneg (Real.log_nonneg hr1) (sq_nonneg r))))
    linarith [hmono, hshift, hsub2, hg_val]
  have hcompl_eq : (Icc (-2 * T) (3 * T))ᶜ = Iio (-2 * T) ∪ Ioi (3 * T) := by
    ext q; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hmid_int : IntegrableOn (fun q : ℝ => psiEnv L c (q - τ) * |nuX X q|) (Icc (-2 * T) (3 * T)) :=
    hcont_f.continuousOn.integrableOn_compact isCompact_Icc
  have hcompl_int : IntegrableOn (fun q : ℝ => psiEnv L c (q - τ) * |nuX X q|) (Icc (-2 * T) (3 * T))ᶜ := by
    rw [hcompl_eq]; exact hfar_int_neg.1.union hfar_int_pos.1
  have hint_all : Integrable (fun q : ℝ => psiEnv L c (q - τ) * |nuX X q|) := by
    rw [← integrableOn_univ, ← union_compl_self (Icc (-2 * T) (3 * T))]
    exact hmid_int.union hcompl_int
  have hcompl_bd : ∫ q in (Icc (-2 * T) (3 * T))ᶜ, psiEnv L c (q - τ) * |nuX X q| ≤
      Cν * (2 * c * (4 + Real.log T + √X) / T) := by
    rw [hcompl_eq, setIntegral_union (disjoint_left.mpr fun q h1 h2 => by linarith [mem_Iio.mp h1, mem_Ioi.mp h2])
      measurableSet_Ioi hfar_int_neg.1 hfar_int_pos.1]
    have hsum := add_le_add hfar_int_neg.2 hfar_int_pos.2
    have heq : Cν * (c * (4 + Real.log T + √X) / T) + Cν * (c * (4 + Real.log T + √X) / T) =
        Cν * (2 * c * (4 + Real.log T + √X) / T) := by ring
    linarith
  have hmid_bd : ∫ q in Icc (-2 * T) (3 * T), psiEnv L c (q - τ) * |nuX X q| ≤
      Cν * ((8 + 4 * Real.log (c * L)) * (1 + Real.log (1 + 3 * T) + √X)) := by
    let M : ℝ := Cν * (1 + Real.log (1 + 3 * T) + √X)
    have hM0 : 0 ≤ M := mul_nonneg hCν.le (by positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + 3 * T)])
    have h1 : ∫ q in Icc (-2 * T) (3 * T), psiEnv L c (q - τ) * |nuX X q| ≤
        ∫ q in Icc (-2 * T) (3 * T), psiEnv L c (q - τ) * M := by
      refine setIntegral_mono_on hmid_int (((integrable_psiEnv hL hc).comp_sub_right τ).mul_const M).integrableOn
        measurableSet_Icc fun q hq => mul_le_mul_of_nonneg_left ?_ (psiEnv_nonneg (by linarith) (by linarith) _)
      refine (hν q).trans (mul_le_mul_of_nonneg_left ?_ hCν.le)
      have hab : |q| ≤ 3 * T := abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
      linarith [Real.log_le_log (by positivity) (by linarith : 1 + |q| ≤ 1 + 3 * T)]
    have h2 : ∫ q in Icc (-2 * T) (3 * T), psiEnv L c (q - τ) * M ≤ (∫ r : ℝ, psiEnv L c r) * M := by
      rw [integral_mul_const]
      refine mul_le_mul_of_nonneg_right ?_ hM0
      have h3 := setIntegral_le_integral (s := Icc (-2 * T) (3 * T)) ((integrable_psiEnv hL hc).comp_sub_right τ)
        (Eventually.of_forall fun _ => psiEnv_nonneg (by linarith) (by linarith) _)
      exact h3.trans_eq (integral_sub_right_eq_self (psiEnv L c) τ)
    calc ∫ q in Icc (-2 * T) (3 * T), psiEnv L c (q - τ) * |nuX X q|
        ≤ (∫ r : ℝ, psiEnv L c r) * M := h1.trans h2
      _ ≤ (8 + 4 * Real.log (c * L)) * M := mul_le_mul_of_nonneg_right (int_psiEnv_le hL hc) hM0
      _ = Cν * ((8 + 4 * Real.log (c * L)) * (1 + Real.log (1 + 3 * T) + √X)) := by dsimp only [M]; ring
  refine ⟨hint_all, hcompl_bd, ?_⟩
  rw [← integral_add_compl measurableSet_Icc hint_all]
  linarith

lemma int_Ioc_psiEnv_le {L c a W : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (ha : 0 ≤ a) (hW : 0 < W) :
    ∫ r in Ioc a (a + W), psiEnv L c r ≤
      if a ≤ c / 2 then 4 + 2 * Real.log (c * L) else c * W / (a * (a + W)) := by
  split_ifs with h1
  · have hle := setIntegral_mono_set (integrable_psiEnv hL hc).integrableOn
      (Eventually.of_forall fun _ => psiEnv_nonneg (by linarith) (by linarith) _)
      (Eventually.of_forall fun r hr => lt_of_le_of_lt ha hr.1 : Ioc a (a + W) ≤ᵐ[volume] Ioi 0)
    have h0 := int_psiEnv_Ioi hL hc le_rfl
    rw [if_pos (by positivity)] at h0
    have hlog : Real.log (c * L / 4) ≤ Real.log (c * L) :=
      Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) < c * L by positivity])
    linarith
  · push Not at h1
    have hap : 0 < a := by linarith
    have heq : EqOn (psiEnv L c) (fun r : ℝ => c * (r ^ 2)⁻¹) (Ioc a (a + W)) := fun r hr => by
      dsimp only
      have hrp : 0 < r := lt_trans hap hr.1
      have hbr : 2 / L ≤ c / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      have hr1 : ¬ |r| ≤ 2 / L := by rw [abs_of_pos hrp]; linarith [hr.1]
      have hr2 : ¬ |r| ≤ c / 2 := by rw [abs_of_pos hrp]; linarith [hr.1]
      rw [psiEnv, if_neg hr1, if_neg hr2, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul]
    have hderiv : ∀ x ∈ uIcc a (a + W), HasDerivAt (fun r : ℝ => -r⁻¹) ((x ^ 2)⁻¹) x := fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      have hxp : 0 < x := lt_of_lt_of_le hap hx.1
      exact (hasDerivAt_inv hxp.ne').neg.congr_deriv (by ring)
    have hint_inv : IntervalIntegrable (fun r : ℝ => (r ^ 2)⁻¹) volume a (a + W) :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le (by linarith)]
        exact (continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (lt_of_lt_of_le hap hx.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
    have heq2 : c * (-(a + W)⁻¹ - -a⁻¹) = c * W / (a * (a + W)) := by
      field_simp [hap.ne', (show a + W ≠ 0 by linarith)]; ring
    linarith

lemma sum_psiEnv_Ioc_grid_le {L c W : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (hW : 1 ≤ W) :
    let h := 2 * π / L
    Summable (fun m : ℕ => ∫ r in Ioc ((m : ℝ) * h) ((m : ℝ) * h + W), psiEnv L c r) ∧
    L⁻¹ * ∑' m : ℕ, ∫ r in Ioc ((m : ℝ) * h) ((m : ℝ) * h + W), psiEnv L c r ≤
      8 * c * (1 + Real.log (c * L) + Real.log (L * W)) := by
  intro h
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hW0 : 0 < W := by linarith
  have hh : 0 < h := by positivity
  let f : ℕ → ℝ := fun m => ∫ r in Ioc ((m : ℝ) * h) ((m : ℝ) * h + W), psiEnv L c r
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := fun m =>
    setIntegral_nonneg measurableSet_Ioc fun _ _ => psiEnv_nonneg hL0 hc0 _
  let M₁ : ℕ := ⌊c / (2 * h)⌋₊
  let M₂ : ℕ := max (M₁ + 1) (⌊W / h⌋₊ + 1)
  have hM2_pos : 1 ≤ M₂ := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
  have hM2_c : ∀ m : ℕ, M₂ < m → c / 2 < (m : ℝ) * h := fun m hm => by
    have h1 : M₁ < m := lt_of_le_of_lt (le_trans (Nat.le_succ _) (le_max_left _ _)) hm
    have h2 : c / (2 * h) < m := (Nat.lt_of_floor_lt h1)
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp h2
    linarith
  have hM2_W : W < (M₂ : ℝ) * h := by
    have h1 : (⌊W / h⌋₊ + 1 : ℕ) ≤ M₂ := le_max_right _ _
    have h2 : W / h < (M₂ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast h1)
    rwa [div_lt_iff₀ hh] at h2
  have htail_le : ∀ m : ℕ, M₂ < m → f m ≤ (c * W / h ^ 2) * ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) := fun m hm => by
    have hmc : c / 2 < (m : ℝ) * h := hM2_c m hm
    have hm1_nat : 1 ≤ m := by omega
    have h1 := int_Ioc_psiEnv_le hL hc (by positivity : (0 : ℝ) ≤ (m : ℝ) * h) hW0
    rw [if_neg (not_le.mpr hmc)] at h1
    have h2 : c * W / ((m : ℝ) * h * ((m : ℝ) * h + W)) ≤ c * W / ((m : ℝ) * h) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h3 : (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1 : ℝ) / (m - 1 : ℕ) - 1 / m := by
      have hm1 : (1 : ℝ) ≤ (m - 1 : ℕ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1_nat, Nat.cast_one]
      have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      rw [hcast, div_sub_div _ _ hm_sub_pos.ne' hm_pos.ne', div_le_div_iff₀ (by positivity) (mul_pos hm_sub_pos hm_pos)]
      nlinarith
    calc f m ≤ c * W / ((m : ℝ) * h) ^ 2 := h1.trans h2
      _ = (c * W / h ^ 2) * ((1 : ℝ) / (m : ℝ) ^ 2) := by ring
      _ ≤ (c * W / h ^ 2) * ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have htail_sum : ∀ N : ℕ, ∑ m ∈ Finset.Ioc M₂ (M₂ + N), ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) ≤ 1 / M₂ := fun N => by
    induction N with
    | zero => simp
    | succ k _ =>
      rw [show Finset.Ioc M₂ (M₂ + (k + 1)) = insert (M₂ + k + 1) (Finset.Ioc M₂ (M₂ + k)) by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
      have htel : ∀ n : ℕ, ∑ m ∈ Finset.Ioc M₂ (M₂ + n), ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) =
          (1 : ℝ) / M₂ - 1 / (M₂ + n : ℕ) := fun n => by
        induction n with
        | zero => simp
        | succ r ihr =>
          rw [show Finset.Ioc M₂ (M₂ + (r + 1)) = insert (M₂ + r + 1) (Finset.Ioc M₂ (M₂ + r)) by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ihr]
          have hsub : M₂ + r + 1 - 1 = M₂ + r := by omega
          rw [hsub]; ring
      rw [htel k]
      have hsub : M₂ + k + 1 - 1 = M₂ + k := by omega
      rw [hsub]; linarith [show (0 : ℝ) ≤ 1 / ((M₂ + k + 1 : ℕ) : ℝ) by positivity]
  have hhead_bd : ∑ m ∈ Finset.range (M₂ + 1), f m ≤
      (M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L)) + (c / h) * (1 + Real.log M₂) := by
    have hsp : Finset.range (M₂ + 1) = Finset.range (M₁ + 1) ∪ Finset.Icc (M₁ + 1) M₂ := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      have : M₁ + 1 ≤ M₂ := le_max_left _ _
      omega
    have hdisj : Disjoint (Finset.range (M₁ + 1)) (Finset.Icc (M₁ + 1) M₂) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hsp, Finset.sum_union hdisj]
    have hA : ∑ m ∈ Finset.range (M₁ + 1), f m ≤ (M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L)) := by
      calc ∑ m ∈ Finset.range (M₁ + 1), f m
          ≤ ∑ _m ∈ Finset.range (M₁ + 1), (4 + 2 * Real.log (c * L)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hle := setIntegral_mono_set (integrable_psiEnv hL hc).integrableOn
              (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _)
              (Eventually.of_forall fun r hr => lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (m : ℝ) * h) hr.1 :
                Ioc ((m : ℝ) * h) ((m : ℝ) * h + W) ≤ᵐ[volume] Ioi 0)
            have h0 := int_psiEnv_Ioi hL hc le_rfl
            rw [if_pos (by positivity)] at h0
            have hlog : Real.log (c * L / 4) ≤ Real.log (c * L) :=
              Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) < c * L by positivity])
            linarith
        _ = (M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L)) := by simp; ring
    have hB : ∑ m ∈ Finset.Icc (M₁ + 1) M₂, f m ≤ (c / h) * (1 + Real.log M₂) := by
      calc ∑ m ∈ Finset.Icc (M₁ + 1) M₂, f m
          ≤ ∑ m ∈ Finset.Icc (M₁ + 1) M₂, (c / h) * ((1 : ℝ) / m) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : M₁ < m := by have := (Finset.mem_Icc.mp hm).1; omega
            have hmc : c / 2 < (m : ℝ) * h := by
              have h2 : c / (2 * h) < m := Nat.lt_of_floor_lt hm1
              linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp h2]
            have hmh : 0 < (m : ℝ) * h := by linarith
            have h1 := int_Ioc_psiEnv_le hL hc hmh.le hW0
            rw [if_neg (not_le.mpr hmc)] at h1
            have h2 : c * W / ((m : ℝ) * h * ((m : ℝ) * h + W)) ≤ c / ((m : ℝ) * h) := by
              rw [div_le_div_iff₀ (by positivity) hmh]
              nlinarith [mul_pos hc0 (mul_pos hmh hmh)]
            calc f m ≤ c / ((m : ℝ) * h) := h1.trans h2
              _ = (c / h) * ((1 : ℝ) / m) := by ring
        _ = (c / h) * ∑ m ∈ Finset.Icc (M₁ + 1) M₂, (1 : ℝ) / m := (Finset.mul_sum _ _ _).symm
        _ ≤ (c / h) * ∑ m ∈ Finset.Icc 1 M₂, (1 : ℝ) / m :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega) fun _ _ _ => by positivity) (by positivity)
        _ ≤ (c / h) * (1 + Real.log M₂) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le M₂ hM2_pos) (by positivity)
    linarith
  have hfin_bd : ∀ F : Finset ℕ, ∑ m ∈ F, f m ≤
      (M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L)) + (c / h) * (1 + Real.log M₂) + c * W / (h ^ 2 * M₂) := fun F => by
    let N : ℕ := F.sup id
    let B : Finset ℕ := Finset.range (M₂ + 1) ∪ Finset.Ioc M₂ (M₂ + N)
    have hFB : F ⊆ B := fun m hm => by
      have hle : m ≤ N := Finset.le_sup (f := id) hm
      simp only [B, Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (M₂ + 1)) (Finset.Ioc M₂ (M₂ + N)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    calc ∑ m ∈ F, f m ≤ ∑ m ∈ B, f m := Finset.sum_le_sum_of_subset_of_nonneg hFB fun _ _ _ => hf_nn _
      _ = (∑ m ∈ Finset.range (M₂ + 1), f m) + ∑ m ∈ Finset.Ioc M₂ (M₂ + N), f m := Finset.sum_union hdisj
      _ ≤ (M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L)) + (c / h) * (1 + Real.log M₂) +
          (c * W / h ^ 2) * (1 / M₂) := by
            have ht : ∑ m ∈ Finset.Ioc M₂ (M₂ + N), f m ≤ (c * W / h ^ 2) * (1 / M₂) := by
              calc ∑ m ∈ Finset.Ioc M₂ (M₂ + N), f m
                  ≤ ∑ m ∈ Finset.Ioc M₂ (M₂ + N), (c * W / h ^ 2) * ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) :=
                    Finset.sum_le_sum fun m hm => htail_le m (Finset.mem_Ioc.mp hm).1
                _ = (c * W / h ^ 2) * ∑ m ∈ Finset.Ioc M₂ (M₂ + N), ((1 : ℝ) / (m - 1 : ℕ) - 1 / m) :=
                    (Finset.mul_sum _ _ _).symm
                _ ≤ (c * W / h ^ 2) * (1 / M₂) := mul_le_mul_of_nonneg_left (htail_sum N) (by positivity)
            linarith [hhead_bd]
      _ = (M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L)) + (c / h) * (1 + Real.log M₂) + c * W / (h ^ 2 * M₂) := by ring
  have hsum : Summable f := summable_of_sum_le hf_nn hfin_bd
  refine ⟨hsum, ?_⟩
  have hts := hsum.tsum_le_of_sum_le hfin_bd
  have hM1_le : (M₁ : ℝ) ≤ c * L / (4 * π) := by
    have h1 : (M₁ : ℝ) ≤ c / (2 * h) := Nat.floor_le (by positivity)
    have h2 : c / (2 * h) = c * L / (4 * π) := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]; ring
    linarith
  have hM1_1 : (M₁ + 1 : ℝ) ≤ c * L / 2 := by
    have : c * L / (4 * π) ≤ c * L / 12 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three])
    nlinarith
  have hM2_le : (M₂ : ℝ) ≤ (c * L) * (L * W) := by
    have h1 : (M₁ + 1 : ℝ) ≤ c * L := by nlinarith
    have h2 : ((⌊W / h⌋₊ + 1 : ℕ) : ℝ) ≤ L * W := by
      have ha : (⌊W / h⌋₊ : ℝ) ≤ W / h := Nat.floor_le (by positivity)
      have hb : W / h = L * W / (2 * π) := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]
      have hc' : L * W / (2 * π) ≤ L * W / 6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three])
      push_cast; nlinarith
    have hmax : (M₂ : ℝ) = max (M₁ + 1 : ℝ) ((⌊W / h⌋₊ + 1 : ℕ) : ℝ) := by dsimp [M₂]; push_cast; rfl
    rw [hmax, max_le_iff]
    exact ⟨by nlinarith [show (1 : ℝ) ≤ L * W by nlinarith], by nlinarith [show (1 : ℝ) ≤ c * L by nlinarith]⟩
  have hlogM2 : Real.log M₂ ≤ Real.log (c * L) + Real.log (L * W) := by
    calc Real.log M₂ ≤ Real.log ((c * L) * (L * W)) :=
          Real.log_le_log (by exact_mod_cast hM2_pos) hM2_le
      _ = Real.log (c * L) + Real.log (L * W) := Real.log_mul (by positivity) (by positivity)
  have hch : L⁻¹ * (c / h) ≤ c / 2 := by
    have : L⁻¹ * (c / h) = c / (2 * π) := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]
    rw [this]; exact div_le_div_of_nonneg_left hc0.le (by norm_num) (by linarith [pi_gt_three])
  have htail_bd : L⁻¹ * (c * W / (h ^ 2 * M₂)) ≤ c / 2 := by
    have h1 : c * W / (h ^ 2 * M₂) ≤ c / h := by
      rw [div_le_div_iff₀ (by positivity) hh]
      nlinarith [mul_lt_mul_of_pos_left hM2_W (show 0 < c * h by positivity)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hch
  have hlogcL_nn : 0 ≤ Real.log (c * L) := Real.log_nonneg (by nlinarith)
  have hlogLW_nn : 0 ≤ Real.log (L * W) := Real.log_nonneg (by nlinarith)
  calc L⁻¹ * ∑' m : ℕ, f m
      ≤ L⁻¹ * ((M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L))) +
        L⁻¹ * (c / h) * (1 + Real.log M₂) + L⁻¹ * (c * W / (h ^ 2 * M₂)) := by
          have := mul_le_mul_of_nonneg_left hts (by positivity : (0 : ℝ) ≤ L⁻¹)
          linarith
    _ ≤ (c / 2) * (4 + 2 * Real.log (c * L)) +
        (c / 2) * (1 + Real.log (c * L) + Real.log (L * W)) + c / 2 := by
          have ha : L⁻¹ * ((M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L))) ≤ (c / 2) * (4 + 2 * Real.log (c * L)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            rw [← div_eq_inv_mul, div_le_iff₀ hL0]; linarith
          have hb : L⁻¹ * (c / h) * (1 + Real.log M₂) ≤ (c / 2) * (1 + Real.log (c * L) + Real.log (L * W)) := by
            exact mul_le_mul hch (by linarith) (by linarith [Real.log_nonneg (by exact_mod_cast hM2_pos : (1 : ℝ) ≤ M₂)]) (by positivity)
          linarith
    _ ≤ 8 * c * (1 + Real.log (c * L) + Real.log (L * W)) := by nlinarith

lemma sum_psiEnv_Ioi_fin_le {L c T : ℝ} (hL : 8 ≤ L) (hc : 4 ≤ c) (hT : 1 ≤ T) :
    let h := 2 * π / L
    let d := ⌊L * T / (2 * π)⌋₊
    L⁻¹ * ∑ m ∈ Finset.range (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r ≤
      8 * c * (1 + Real.log (c * L) + Real.log (L * T)) := by
  intro h d
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hh : 0 < h := by positivity
  let M₁ : ℕ := ⌊c / (2 * h)⌋₊
  let M₂ : ℕ := max (M₁ + 1) (d + 1)
  have hM2_pos : 1 ≤ M₂ := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
  have hsub : Finset.range (d + 1) ⊆ Finset.range (M₁ + 1) ∪ Finset.Icc (M₁ + 1) M₂ := fun m hm => by
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc] at hm ⊢
    have : d + 1 ≤ M₂ := le_max_right _ _
    omega
  have hdisj : Disjoint (Finset.range (M₁ + 1)) (Finset.Icc (M₁ + 1) M₂) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have h1 : ∑ m ∈ Finset.range (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r ≤
      (∑ m ∈ Finset.range (M₁ + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r) +
      ∑ m ∈ Finset.Icc (M₁ + 1) M₂, ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ _ => psiEnv_nonneg hL0 hc0 _
  have hA : ∑ m ∈ Finset.range (M₁ + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r ≤
      (M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L)) := by
    calc _ ≤ ∑ _m ∈ Finset.range (M₁ + 1), (4 + 2 * Real.log (c * L)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hle := setIntegral_mono_set (integrable_psiEnv hL hc).integrableOn
            (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _)
            (Eventually.of_forall (Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ (m : ℝ) * h)) :
              Ioi ((m : ℝ) * h) ≤ᵐ[volume] Ioi 0)
          have h0 := int_psiEnv_Ioi hL hc le_rfl
          rw [if_pos (by positivity)] at h0
          have hlog : Real.log (c * L / 4) ≤ Real.log (c * L) :=
            Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) < c * L by positivity])
          linarith
      _ = (M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L)) := by simp; ring
  have hB : ∑ m ∈ Finset.Icc (M₁ + 1) M₂, ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r ≤
      (c / h) * (1 + Real.log M₂) := by
    calc _ ≤ ∑ m ∈ Finset.Icc (M₁ + 1) M₂, (c / h) * ((1 : ℝ) / m) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : M₁ < m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hmc : c / 2 < (m : ℝ) * h := by
            have h2 : c / (2 * h) < m := Nat.lt_of_floor_lt hm1
            linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp h2]
          have hbr : 2 / L ≤ c / 2 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; nlinarith
          have hi := int_psiEnv_Ioi hL hc (by positivity : (0 : ℝ) ≤ (m : ℝ) * h)
          rw [if_neg (by linarith), if_neg (not_le.mpr hmc)] at hi
          exact hi.trans_eq (by ring)
      _ = (c / h) * ∑ m ∈ Finset.Icc (M₁ + 1) M₂, (1 : ℝ) / m := (Finset.mul_sum _ _ _).symm
      _ ≤ (c / h) * ∑ m ∈ Finset.Icc 1 M₂, (1 : ℝ) / m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega) fun _ _ _ => by positivity) (by positivity)
      _ ≤ (c / h) * (1 + Real.log M₂) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le M₂ hM2_pos) (by positivity)
  have hM1_le : (M₁ : ℝ) ≤ c * L / (4 * π) := by
    have h1' : (M₁ : ℝ) ≤ c / (2 * h) := Nat.floor_le (by positivity)
    have h2 : c / (2 * h) = c * L / (4 * π) := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]; ring
    linarith
  have hM1_1 : (M₁ + 1 : ℝ) ≤ c * L / 2 := by
    have : c * L / (4 * π) ≤ c * L / 12 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three])
    nlinarith
  have hd_le : ((d + 1 : ℕ) : ℝ) ≤ L * T := by
    have ha : (d : ℝ) ≤ L * T / (2 * π) := Nat.floor_le (by positivity)
    have hb : L * T / (2 * π) ≤ L * T / 6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three])
    push_cast; nlinarith
  have hM2_le : (M₂ : ℝ) ≤ (c * L) * (L * T) := by
    have hmax : (M₂ : ℝ) = max (M₁ + 1 : ℝ) ((d + 1 : ℕ) : ℝ) := by dsimp [M₂]; push_cast; rfl
    rw [hmax, max_le_iff]
    exact ⟨by nlinarith [show (1 : ℝ) ≤ L * T by nlinarith], by nlinarith [show (1 : ℝ) ≤ c * L by nlinarith]⟩
  have hlogM2 : Real.log M₂ ≤ Real.log (c * L) + Real.log (L * T) := by
    calc Real.log M₂ ≤ Real.log ((c * L) * (L * T)) :=
          Real.log_le_log (by exact_mod_cast hM2_pos) hM2_le
      _ = Real.log (c * L) + Real.log (L * T) := Real.log_mul (by positivity) (by positivity)
  have hch : L⁻¹ * (c / h) ≤ c / 2 := by
    have : L⁻¹ * (c / h) = c / (2 * π) := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]
    rw [this]; exact div_le_div_of_nonneg_left hc0.le (by norm_num) (by linarith [pi_gt_three])
  have hlogcL_nn : 0 ≤ Real.log (c * L) := Real.log_nonneg (by nlinarith)
  have hlogLT_nn : 0 ≤ Real.log (L * T) := Real.log_nonneg (by nlinarith)
  calc L⁻¹ * ∑ m ∈ Finset.range (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r
      ≤ L⁻¹ * ((M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L))) + L⁻¹ * (c / h) * (1 + Real.log M₂) := by
          have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add hA hB)) (by positivity : (0 : ℝ) ≤ L⁻¹)
          linarith
    _ ≤ (c / 2) * (4 + 2 * Real.log (c * L)) + (c / 2) * (1 + Real.log (c * L) + Real.log (L * T)) := by
          have ha : L⁻¹ * ((M₁ + 1 : ℝ) * (4 + 2 * Real.log (c * L))) ≤ (c / 2) * (4 + 2 * Real.log (c * L)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            rw [← div_eq_inv_mul, div_le_iff₀ hL0]; linarith
          have hb : L⁻¹ * (c / h) * (1 + Real.log M₂) ≤ (c / 2) * (1 + Real.log (c * L) + Real.log (L * T)) :=
            mul_le_mul hch (by linarith) (by linarith [Real.log_nonneg (by exact_mod_cast hM2_pos : (1 : ℝ) ≤ M₂)]) (by positivity)
          linarith
    _ ≤ 8 * c * (1 + Real.log (c * L) + Real.log (L * T)) := by nlinarith

lemma lem_ends_u1D_bd {L c T : ℝ} (hL8 : 8 ≤ L) (hc4 : 4 ≤ c) (hT1 : 1 ≤ T) :
    let h := 2 * π / L
    let d := ⌊L * T / (2 * π)⌋₊
    let u1D : ℤ → ℝ := fun k =>
      if 0 ≤ k ∧ k < (d : ℤ) then 0 else ∫ q₁ in Icc T (2 * T), psiEnv L c (q₁ - (T + (k : ℝ) * h))
    Summable u1D ∧ L⁻¹ * ∑' k : ℤ, u1D k ≤ 18 * c * (1 + Real.log (c * L) + Real.log (L * T)) := by
  intro h d u1D
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hh : 0 < h := by positivity
  let τ : ℤ → ℝ := fun k => T + (k : ℝ) * h
  let g_neg : ℕ → ℝ := fun m => ∫ r in Ioc ((m : ℝ) * h) ((m : ℝ) * h + T), psiEnv L c r
  have hgn := sum_psiEnv_Ioc_grid_le hL8 hc4 hT1
  have hq1_neg : ∀ m : ℕ, ∫ q₁ in Icc T (2 * T), psiEnv L c (q₁ - τ (-(m + 1 : ℕ) : ℤ)) ≤ g_neg m := fun m => by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (psiEnv L c)]
    have heq1 : T - τ (-(m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℝ) * h := by dsimp [τ]; push_cast; ring
    have heq2 : 2 * T - τ (-(m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℝ) * h + T := by dsimp [τ]; push_cast; ring
    rw [heq1, heq2, show ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h by push_cast; ring,
      show (m : ℝ) * h + h + T = ((m : ℝ) * h + T) + h by ring,
      ← intervalIntegral.integral_comp_add_right (psiEnv L c) h,
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_mono_on (((integrable_psiEnv hL8 hc4).comp_add_right h).integrableOn)
      (integrable_psiEnv hL8 hc4).integrableOn measurableSet_Ioc fun r hr => ?_
    exact psiEnv_antitone hL8 hc4 (by linarith [hr.1, show (0 : ℝ) ≤ (m : ℝ) * h by positivity]) (by linarith)
  have hq1_pos : ∀ m : ℕ, ∫ q₁ in Icc T (2 * T), psiEnv L c (q₁ - τ ((d + m : ℕ) : ℤ)) ≤
      if m = 0 then 8 + 4 * Real.log (c * L) else g_neg (m - 1) := fun m => by
    split_ifs with hm
    · have h1 := (setIntegral_le_integral (s := Icc T (2 * T)) ((integrable_psiEnv hL8 hc4).comp_sub_right (τ ((d + m : ℕ) : ℤ)))
        (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _)).trans_eq (integral_sub_right_eq_self (psiEnv L c) _)
      exact h1.trans (int_psiEnv_le hL8 hc4)
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [integral_Icc_eq_integral_Ioc,
        setIntegral_congr_fun measurableSet_Ioc (fun q₁ _ => by rw [← psiEnv_even, neg_sub]),
        ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_sub_left (psiEnv L c)]
      have hd_gt : T < ((d + 1 : ℕ) : ℝ) * h := by
        have := Nat.lt_floor_add_one (L * T / (2 * π))
        calc T = (L * T / (2 * π)) * h := by dsimp [h]; field_simp [hL0.ne', pi_ne_zero]
          _ < ((d : ℝ) + 1) * h := mul_lt_mul_of_pos_right this hh
          _ = ((d + 1 : ℕ) : ℝ) * h := by push_cast; ring
      have hlo : ((m - 1 : ℕ) : ℝ) * h ≤ τ ((d + m : ℕ) : ℤ) - 2 * T := by
        dsimp [τ]; push_cast
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
        rw [hcast]; nlinarith [show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; ring]
      let δ : ℝ := τ ((d + m : ℕ) : ℤ) - 2 * T - ((m - 1 : ℕ) : ℝ) * h
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr hlo
      rw [show τ ((d + m : ℕ) : ℤ) - 2 * T = ((m - 1 : ℕ) : ℝ) * h + δ by dsimp [δ]; ring,
        show τ ((d + m : ℕ) : ℤ) - T = (((m - 1 : ℕ) : ℝ) * h + T) + δ by dsimp [δ]; ring,
        ← intervalIntegral.integral_comp_add_right (psiEnv L c) δ,
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_on (((integrable_psiEnv hL8 hc4).comp_add_right δ).integrableOn)
        (integrable_psiEnv hL8 hc4).integrableOn measurableSet_Ioc fun r hr => ?_
      exact psiEnv_antitone hL8 hc4 (by linarith [hr.1, show (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * h by positivity]) (by linarith)
  have hu1D_nn : ∀ k : ℤ, 0 ≤ u1D k := fun k => by
    dsimp [u1D]; split_ifs; exact le_rfl; exact setIntegral_nonneg measurableSet_Icc fun _ _ => psiEnv_nonneg hL0 hc0 _
  have hu1D_fin : ∀ F : Finset ℤ, ∑ k ∈ F, u1D k ≤
      (8 + 4 * Real.log (c * L)) + 2 * ∑' m : ℕ, g_neg m := fun F => by
    let Fneg : Finset ℕ := (F.filter (fun k : ℤ => k < 0)).image (fun k : ℤ => (-k - 1).toNat)
    let Fpos : Finset ℕ := (F.filter (fun k : ℤ => (d : ℤ) ≤ k)).image (fun k : ℤ => (k - d).toNat)
    have hsp : ∑ k ∈ F, u1D k =
        (∑ k ∈ F.filter (fun k : ℤ => k < 0), u1D k) +
        ∑ k ∈ F.filter (fun k : ℤ => (d : ℤ) ≤ k), u1D k := by
      have h1 : ∀ k ∈ F, u1D k = (if k < 0 then u1D k else 0) + (if (d : ℤ) ≤ k then u1D k else 0) := fun k _ => by
        dsimp only [u1D]; split_ifs <;> first | (exfalso; omega) | ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [hsp]
    have hneg_bd : ∑ k ∈ F.filter (fun k : ℤ => k < 0), u1D k ≤ ∑' m : ℕ, g_neg m := by
      calc _ ≤ ∑ k ∈ F.filter (fun k : ℤ => k < 0), g_neg (-k - 1).toNat := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkl : k < 0 := (Finset.mem_filter.mp hk).2
            dsimp only [u1D]; rw [if_neg (by omega)]
            have hk_eq : k = -(((-k - 1).toNat + 1 : ℕ) : ℤ) := by omega
            conv_lhs => rw [hk_eq]
            exact hq1_neg _
        _ = ∑ m ∈ Fneg, g_neg m := by
            rw [Finset.sum_image (fun a ha b hb h' => by
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega)]
        _ ≤ ∑' m : ℕ, g_neg m := hgn.1.sum_le_tsum Fneg fun _ _ =>
            setIntegral_nonneg measurableSet_Ioc fun _ _ => psiEnv_nonneg hL0 hc0 _
    have hpos_bd : ∑ k ∈ F.filter (fun k : ℤ => (d : ℤ) ≤ k), u1D k ≤
        (8 + 4 * Real.log (c * L)) + ∑' m : ℕ, g_neg m := by
      calc _ ≤ ∑ k ∈ F.filter (fun k : ℤ => (d : ℤ) ≤ k),
              (if (k - d).toNat = 0 then 8 + 4 * Real.log (c * L) else g_neg ((k - d).toNat - 1)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkg : (d : ℤ) ≤ k := (Finset.mem_filter.mp hk).2
            dsimp only [u1D]; rw [if_neg (by omega)]
            have hk_eq : k = ((d + (k - d).toNat : ℕ) : ℤ) := by omega
            conv_lhs => rw [hk_eq]
            exact hq1_pos _
        _ = ∑ m ∈ Fpos, (if m = 0 then 8 + 4 * Real.log (c * L) else g_neg (m - 1)) := by
            rw [Finset.sum_image (fun a ha b hb h' => by
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega)]
        _ ≤ (8 + 4 * Real.log (c * L)) + ∑ m ∈ Fpos.erase 0, g_neg (m - 1) := by
            by_cases h0 : 0 ∈ Fpos
            · rw [← Finset.add_sum_erase _ _ h0, if_pos rfl]
              have heq : ∑ m ∈ Fpos.erase 0, (if m = 0 then 8 + 4 * Real.log (c * L) else g_neg (m - 1)) =
                  ∑ m ∈ Fpos.erase 0, g_neg (m - 1) :=
                Finset.sum_congr rfl fun m hm => if_neg (Finset.ne_of_mem_erase hm)
              rw [heq]
            · have heq : ∑ m ∈ Fpos, (if m = 0 then 8 + 4 * Real.log (c * L) else g_neg (m - 1)) =
                  ∑ m ∈ Fpos.erase 0, g_neg (m - 1) := by
                rw [Finset.erase_eq_of_notMem h0]
                exact Finset.sum_congr rfl fun m hm => if_neg (fun (h' : m = 0) => h0 (h' ▸ hm))
              rw [heq]; linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ c * L)]
        _ ≤ (8 + 4 * Real.log (c * L)) + ∑' m : ℕ, g_neg m := by
            gcongr
            rw [← Finset.sum_image (f := g_neg) (g := fun m : ℕ => m - 1) (fun a ha b hb h' => by
              dsimp only at h'
              have ha' := Finset.ne_of_mem_erase ha; have hb' := Finset.ne_of_mem_erase hb; omega)]
            exact hgn.1.sum_le_tsum _ fun _ _ => setIntegral_nonneg measurableSet_Ioc fun _ _ => psiEnv_nonneg hL0 hc0 _
    linarith
  have hu1D_sum : Summable u1D := summable_of_sum_le hu1D_nn hu1D_fin
  refine ⟨hu1D_sum, ?_⟩
  have hts := hu1D_sum.tsum_le_of_sum_le hu1D_fin
  have hlg1 : 0 ≤ Real.log (c * L) := Real.log_nonneg (by nlinarith)
  have hlg2 : 0 ≤ Real.log (L * T) := Real.log_nonneg (by nlinarith)
  have h1 : L⁻¹ * (8 + 4 * Real.log (c * L)) ≤ 2 * c * (1 + Real.log (c * L) + Real.log (L * T)) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hL0]
    have hcL : 32 ≤ c * L := by nlinarith
    have hprod : 32 * (1 + Real.log (c * L) + Real.log (L * T)) ≤ (c * L) * (1 + Real.log (c * L) + Real.log (L * T)) :=
      mul_le_mul_of_nonneg_right hcL (by linarith)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hts (by positivity : (0 : ℝ) ≤ L⁻¹)
  linarith [hgn.2]

lemma lem_ends_grid {v : ℝ → ℝ} {L c T : ℝ} (hv : Adm v L c) (d : ℕ) (q : ℝ × ℝ) :
    let h := 2 * π / L
    let τ : ℤ → ℝ := fun k => T + (k : ℝ) * h
    let S : ℝ × ℝ → ℝ := fun p => L⁻¹ * ∑ k ∈ Finset.range d, phi v (p.1 - τ (k : ℤ)) * phi v (p.2 - τ (k : ℤ))
    let tail_term : ℤ → ℝ × ℝ → ℝ := fun k p =>
      if 0 ≤ k ∧ k < (d : ℤ) then 0 else psiEnv L c (p.1 - τ k) * psiEnv L c (p.2 - τ k)
    Summable (fun k : ℤ => psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k)) ∧
    L⁻¹ * ∑' k : ℤ, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) ≤ 5 * L ∧
    |S q| ≤ 5 * L ∧
    |S q - Phi v (q.1 - q.2)| ≤ L⁻¹ * ∑' k : ℤ, tail_term k q := by
  intro h τ S tail_term
  have hL0 : 0 < L := by linarith [hv.hL8]
  have hc0 : 0 < c := by linarith [hv.hc4]
  have h1 := sum_psiEnv_sq_grid_le hv.hL8 hv.hc4 T q.1
  have h2 := sum_psiEnv_sq_grid_le hv.hL8 hv.hc4 T q.2
  have hpt : ∀ k : ℤ, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) ≤
      (psiEnv L c (q.1 - τ k) ^ 2 + psiEnv L c (q.2 - τ k) ^ 2) / 2 := fun k => by
    nlinarith [sq_nonneg (psiEnv L c (q.1 - τ k) - psiEnv L c (q.2 - τ k))]
  have hsum_add : Summable (fun k : ℤ => (psiEnv L c (q.1 - τ k) ^ 2 + psiEnv L c (q.2 - τ k) ^ 2) / 2) :=
    (h1.1.add h2.1).div_const 2
  have hsum : Summable (fun k : ℤ => psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k)) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _)) hpt hsum_add
  have hAinf : L⁻¹ * ∑' k : ℤ, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) ≤ 5 * L := by
    have hle : ∑' k : ℤ, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) ≤
        ((∑' k : ℤ, psiEnv L c (q.1 - τ k) ^ 2) + ∑' k : ℤ, psiEnv L c (q.2 - τ k) ^ 2) / 2 := by
      calc _ ≤ ∑' k : ℤ, (psiEnv L c (q.1 - τ k) ^ 2 + psiEnv L c (q.2 - τ k) ^ 2) / 2 :=
            hsum.tsum_le_tsum hpt hsum_add
        _ = (∑' k : ℤ, (psiEnv L c (q.1 - τ k) ^ 2 + psiEnv L c (q.2 - τ k) ^ 2)) / 2 := tsum_div_const
        _ = ((∑' k : ℤ, psiEnv L c (q.1 - τ k) ^ 2) + ∑' k : ℤ, psiEnv L c (q.2 - τ k) ^ 2) / 2 := by
            rw [h1.1.tsum_add h2.1]
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ L⁻¹)
    linarith [h1.2, h2.2]
  let F : Finset ℤ := (Finset.range d).image (fun k : ℕ => (k : ℤ))
  have hS_le : |S q| ≤ 5 * L := by
    dsimp only [S]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hL0)]
    have ha : |∑ k ∈ Finset.range d, phi v (q.1 - τ (k : ℤ)) * phi v (q.2 - τ (k : ℤ))| ≤
        ∑ k ∈ Finset.range d, psiEnv L c (q.1 - τ (k : ℤ)) * psiEnv L c (q.2 - τ (k : ℤ)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hv.phi_le _) (hv.phi_le _) (abs_nonneg _) (psiEnv_nonneg hL0 hc0 _))
    have hb : ∑ k ∈ Finset.range d, psiEnv L c (q.1 - τ (k : ℤ)) * psiEnv L c (q.2 - τ (k : ℤ)) ≤
        ∑' k : ℤ, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) := by
      calc _ = ∑ k ∈ F, psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) := by
            rw [Finset.sum_image (fun a _ b _ h' => by exact_mod_cast h')]
        _ ≤ _ := hsum.sum_le_tsum F (fun k _ => mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _))
    exact (mul_le_mul_of_nonneg_left (ha.trans hb) (by positivity)).trans hAinf
  have hS_sub : |S q - Phi v (q.1 - q.2)| ≤ L⁻¹ * ∑' k : ℤ, tail_term k q := by
    have hpois := hv.poisson_phi T q.1 q.2
    have hsum_phi : Summable (fun k : ℤ => phi v (q.1 - τ k) * phi v (q.2 - τ k)) :=
      Summable.of_norm_bounded hsum fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hv.phi_le _) (hv.phi_le _) (abs_nonneg _) (psiEnv_nonneg hL0 hc0 _)
    have hS_eq : S q = L⁻¹ * ∑ k ∈ F, phi v (q.1 - τ k) * phi v (q.2 - τ k) := by
      dsimp only [S, F]; rw [Finset.sum_image (fun a _ b _ h' => by exact_mod_cast h')]
    have htsum_split : (∑' k : ℤ, phi v (q.1 - τ k) * phi v (q.2 - τ k)) -
        ∑ k ∈ F, phi v (q.1 - τ k) * phi v (q.2 - τ k) =
        ∑' k : ℤ, if k ∈ F then 0 else phi v (q.1 - τ k) * phi v (q.2 - τ k) := by
      have hF_sum : ∑ k ∈ F, phi v (q.1 - τ k) * phi v (q.2 - τ k) =
          ∑' k : ℤ, if k ∈ F then phi v (q.1 - τ k) * phi v (q.2 - τ k) else 0 := by
        rw [tsum_eq_sum (s := F) fun k hk => if_neg hk]
        exact Finset.sum_congr rfl fun k hk => (if_pos hk).symm
      rw [hF_sum, ← hsum_phi.tsum_sub (summable_of_ne_finset_zero (s := F) fun k hk => by simp [hk])]
      refine tsum_congr fun k => by split_ifs <;> ring
    have hF_iff : ∀ k : ℤ, k ∈ F ↔ 0 ≤ k ∧ k < (d : ℤ) := fun k => by
      simp only [F, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨n, hn, rfl⟩; exact ⟨Int.natCast_nonneg n, by exact_mod_cast hn⟩
      · rintro ⟨h0, hlt⟩; exact ⟨k.toNat, by omega, by omega⟩
    have hsum_t : Summable (fun k : ℤ => tail_term k q) :=
      Summable.of_nonneg_of_le (fun k => by dsimp [tail_term]; split_ifs; exact le_rfl; exact mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _))
        (fun k => by dsimp [tail_term]; split_ifs; exact mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _); exact le_rfl)
        hsum
    have hpt_tail : ∀ k : ℤ, |if k ∈ F then 0 else phi v (q.1 - τ k) * phi v (q.2 - τ k)| ≤ tail_term k q := fun k => by
      dsimp only [tail_term]
      by_cases hk : k ∈ F
      · rw [if_pos hk, if_pos ((hF_iff k).mp hk), abs_zero]
      · rw [if_neg hk, if_neg (mt (hF_iff k).mpr hk), abs_mul]
        exact mul_le_mul (hv.phi_le _) (hv.phi_le _) (abs_nonneg _) (psiEnv_nonneg hL0 hc0 _)
    rw [← hpois, hS_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL0), abs_sub_comm, htsum_split]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_abs : Summable (fun k : ℤ => |if k ∈ F then 0 else phi v (q.1 - τ k) * phi v (q.2 - τ k)|) :=
      hsum_t.of_nonneg_of_le (fun _ => abs_nonneg _) hpt_tail
    have hsum_norm : Summable (fun k : ℤ => ‖if k ∈ F then 0 else phi v (q.1 - τ k) * phi v (q.2 - τ k)‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    have hnorm_le := norm_tsum_le_tsum_norm hsum_norm
    simp only [Real.norm_eq_abs] at hnorm_le
    exact hnorm_le.trans (hsum_abs.tsum_le_tsum hpt_tail hsum_t)
  exact ⟨hsum, hAinf, hS_le, hS_sub⟩

lemma lem_ends_interior {v : ℝ → ℝ} {L c T ℓ Cν : ℝ} (hv : Adm v L c) (hCν : 0 < Cν)
    (hν : ∀ q : ℝ, |nuX (Real.exp L) q| ≤ Cν * (1 + Real.log (1 + |q|) + √(Real.exp L)))
    (hℓ4 : 4 ≤ ℓ) (hlogℓ : 1 ≤ Real.log ℓ) (hT1 : 1 ≤ T)
    (hlog3T : Real.log (1 + 3 * T) ≤ 3 * ℓ) (hlogLT : Real.log (L * T) ≤ 4 * ℓ)
    (hlogcL : Real.log (c * L) ≤ 2 * Real.log ℓ) :
    let d := ⌊L * T / (2 * π)⌋₊
    let S : ℝ × ℝ → ℝ := fun q => L⁻¹ * ∑ k ∈ Finset.range d,
      phi v (q.1 - (T + (k : ℝ) * (2 * π / L))) * phi v (q.2 - (T + (k : ℝ) * (2 * π / L)))
    |∫ q : ℝ × ℝ in Icc T (2 * T) ×ˢ Icc T (2 * T),
        (S q ^ 2 - Phi v (q.1 - q.2) ^ 2) * nuX (Real.exp L) q.1 * nuX (Real.exp L) q.2| ≤
      1100000 * Cν ^ 2 * c ^ 2 * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + Real.exp L)) := by
  intro d S
  have hL8 : 8 ≤ L := hv.hL8
  have hc4 : 4 ≤ c := hv.hc4
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hT0 : 0 < T := by linarith
  let X : ℝ := Real.exp L
  have hX1 : 1 ≤ X := Real.one_le_exp hL0.le
  let h : ℝ := 2 * π / L
  let τ : ℤ → ℝ := fun k => T + (k : ℝ) * h
  let I : Set (ℝ × ℝ) := Icc T (2 * T) ×ˢ Icc T (2 * T)
  have hI_meas : MeasurableSet I := measurableSet_Icc.prod measurableSet_Icc
  have hI_comp : IsCompact I := isCompact_Icc.prod isCompact_Icc
  let tail_term : ℤ → ℝ × ℝ → ℝ := fun k q =>
    if 0 ≤ k ∧ k < (d : ℤ) then 0 else psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k)
  let B : ℝ × ℝ → ℝ := fun q => L⁻¹ * ∑' k : ℤ, tail_term k q
  have htail_nn : ∀ k q, 0 ≤ tail_term k q := fun k q => by
    dsimp [tail_term]; split_ifs; exact le_rfl; exact mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _)
  have hB_nn : ∀ q, 0 ≤ B q := fun q => mul_nonneg (by positivity) (tsum_nonneg fun k => htail_nn k q)
  have hnu_I : ∀ q ∈ I, |nuX X q.1 * nuX X q.2| ≤ 50 * Cν ^ 2 * (ℓ ^ 2 + X) := fun q hq => by
    have h1 : ∀ x ∈ Icc T (2 * T), |nuX X x| ≤ Cν * (4 * ℓ + √X) := fun x hx => by
      have hx1 : 1 + |x| ≤ 1 + 3 * T := by rw [abs_of_pos (lt_of_lt_of_le hT0 hx.1)]; linarith [hx.2]
      have hlg : Real.log (1 + |x|) ≤ 3 * ℓ := (Real.log_le_log (by positivity) hx1).trans hlog3T
      exact (hν x).trans (mul_le_mul_of_nonneg_left (by linarith) hCν.le)
    rw [abs_mul]
    calc |nuX X q.1| * |nuX X q.2| ≤ (Cν * (4 * ℓ + √X)) * (Cν * (4 * ℓ + √X)) :=
          mul_le_mul (h1 q.1 hq.1) (h1 q.2 hq.2) (abs_nonneg _) (by positivity)
      _ = Cν ^ 2 * (4 * ℓ + √X) ^ 2 := by ring
      _ ≤ Cν ^ 2 * (2 * ((4 * ℓ) ^ 2 + (√X) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (4 * ℓ - √X)]) (sq_nonneg Cν)
      _ = Cν ^ 2 * (32 * ℓ ^ 2 + 2 * X) := by rw [sq_sqrt (by linarith)]; ring
      _ ≤ 50 * Cν ^ 2 * (ℓ ^ 2 + X) := by nlinarith [sq_nonneg Cν, sq_nonneg ℓ, hX1]
  have hterm_int : ∀ k : ℤ, IntegrableOn (tail_term k) I := fun k => by
    dsimp only [tail_term]; split_ifs
    · exact integrableOn_zero
    · exact (((continuous_psiEnv hL8 hc4).comp (continuous_fst.sub continuous_const)).mul
        ((continuous_psiEnv hL8 hc4).comp (continuous_snd.sub continuous_const))).continuousOn.integrableOn_compact hI_comp
  let u1D : ℤ → ℝ := fun k => if 0 ≤ k ∧ k < (d : ℤ) then 0 else ∫ q₁ in Icc T (2 * T), psiEnv L c (q₁ - τ k)
  have hterm_val : ∀ k : ℤ, ∫ q in I, ‖tail_term k q‖ ≤ (8 + 4 * Real.log (c * L)) * u1D k := fun k => by
    dsimp only [tail_term, u1D]
    split_ifs with hk
    · simp
    · have hnn : ∀ q : ℝ × ℝ, ‖psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k)‖ =
          psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) := fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _))]
      simp_rw [hnn]
      dsimp only [I]
      rw [Measure.volume_eq_prod, setIntegral_prod_mul (f := fun q₁ => psiEnv L c (q₁ - τ k))
        (g := fun q₂ => psiEnv L c (q₂ - τ k)) (s := Icc T (2 * T)) (t := Icc T (2 * T)), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg measurableSet_Icc fun _ _ => psiEnv_nonneg hL0 hc0 _)
      have hq2 := (setIntegral_le_integral (s := Icc T (2 * T)) ((integrable_psiEnv hL8 hc4).comp_sub_right (τ k))
        (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _)).trans_eq (integral_sub_right_eq_self (psiEnv L c) (τ k))
      exact hq2.trans (int_psiEnv_le hL8 hc4)
  have hu1D := lem_ends_u1D_bd hL8 hc4 hT1
  have hnorm_sum : Summable (fun k : ℤ => ∫ q in I, ‖tail_term k q‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hterm_val (hu1D.1.mul_left _)
  have hB_int : IntegrableOn B I := by
    refine (integrableOn_const (hs := hI_comp.measure_lt_top.ne) (C := 5 * L)).mono' ?_ (ae_restrict_of_forall_mem hI_meas fun q _ => ?_)
    · exact ((AEMeasurable.tsum fun k => (hterm_int k).aestronglyMeasurable.aemeasurable).aestronglyMeasurable).const_mul L⁻¹
    · rw [Real.norm_eq_abs, abs_of_nonneg (hB_nn q)]
      have hg := lem_ends_grid hv (T := T) d q
      have hle : ∀ k : ℤ, tail_term k q ≤ psiEnv L c (q.1 - τ k) * psiEnv L c (q.2 - τ k) := fun k => by
        dsimp [tail_term]; split_ifs; exact mul_nonneg (psiEnv_nonneg hL0 hc0 _) (psiEnv_nonneg hL0 hc0 _); exact le_rfl
      have hst : Summable (fun k : ℤ => tail_term k q) := Summable.of_nonneg_of_le (fun k => htail_nn k q) hle hg.1
      exact (mul_le_mul_of_nonneg_left (hst.tsum_le_tsum hle hg.1) (by positivity)).trans hg.2.1
  have hB_int_val : ∫ q in I, B q ≤ (8 + 4 * Real.log (c * L)) * (18 * c * (1 + Real.log (c * L) + Real.log (L * T))) := by
    dsimp only [B]
    rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hterm_int hnorm_sum]
    have hpt_le : ∀ k : ℤ, ∫ q in I, tail_term k q ≤ (8 + 4 * Real.log (c * L)) * u1D k := fun k =>
      (integral_mono_of_nonneg (Eventually.of_forall fun q => htail_nn k q)
        (hterm_int k).norm (Eventually.of_forall fun q => le_abs_self _)).trans (hterm_val k)
    have hts_le : ∑' k : ℤ, ∫ q in I, tail_term k q ≤ (8 + 4 * Real.log (c * L)) * ∑' k : ℤ, u1D k := by
      rw [← tsum_mul_left]
      exact (Summable.of_nonneg_of_le (fun k => setIntegral_nonneg hI_meas fun q _ => htail_nn k q) hpt_le
        (hu1D.1.mul_left _)).tsum_le_tsum hpt_le (hu1D.1.mul_left _)
    have hlg1 : 0 ≤ Real.log (c * L) := Real.log_nonneg (by nlinarith)
    calc L⁻¹ * ∑' k : ℤ, ∫ q in I, tail_term k q
        ≤ L⁻¹ * ((8 + 4 * Real.log (c * L)) * ∑' k : ℤ, u1D k) := mul_le_mul_of_nonneg_left hts_le (by positivity)
      _ = (8 + 4 * Real.log (c * L)) * (L⁻¹ * ∑' k : ℤ, u1D k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu1D.2 (by linarith)
  have hdiff_int : IntegrableOn (fun q : ℝ × ℝ => (S q ^ 2 - Phi v (q.1 - q.2) ^ 2) * nuX X q.1 * nuX X q.2) I := by
    have hSc : Continuous S := continuous_const.mul (continuous_finsetSum _ fun k _ =>
      (hv.continuous_phi.comp (continuous_fst.sub continuous_const)).mul
      (hv.continuous_phi.comp (continuous_snd.sub continuous_const)))
    exact ((((hSc.pow 2).sub ((hv.continuous_Phi.comp (continuous_fst.sub continuous_snd)).pow 2)).mul
      ((continuous_nuX (by linarith)).comp continuous_fst)).mul
      ((continuous_nuX (by linarith)).comp continuous_snd)).continuousOn.integrableOn_compact hI_comp
  calc |∫ q in I, (S q ^ 2 - Phi v (q.1 - q.2) ^ 2) * nuX X q.1 * nuX X q.2|
      ≤ ∫ q in I, |(S q ^ 2 - Phi v (q.1 - q.2) ^ 2) * nuX X q.1 * nuX X q.2| := abs_integral_le_integral_abs
    _ ≤ ∫ q in I, (10 * L * (50 * Cν ^ 2 * (ℓ ^ 2 + X))) * B q := by
        refine setIntegral_mono_on hdiff_int.abs (hB_int.const_mul _) hI_meas fun q hq => ?_
        have hg := lem_ends_grid hv (T := T) d q
        have hS_le : |S q| ≤ 5 * L := hg.2.2.1
        have hPhi_le : |Phi v (q.1 - q.2)| ≤ 5 * L := (hv.Phi_le _).trans ((psiEnv_le_L hL8 hc4 _).trans (by linarith))
        have hsum_le : |S q + Phi v (q.1 - q.2)| ≤ 10 * L := (abs_add_le _ _).trans (by linarith)
        rw [mul_assoc, abs_mul, show S q ^ 2 - Phi v (q.1 - q.2) ^ 2 =
          (S q - Phi v (q.1 - q.2)) * (S q + Phi v (q.1 - q.2)) by ring, abs_mul]
        have h1 : |S q - Phi v (q.1 - q.2)| * |S q + Phi v (q.1 - q.2)| ≤ 10 * L * B q := by
          rw [mul_comm (10 * L)]; exact mul_le_mul hg.2.2.2 hsum_le (abs_nonneg _) (hB_nn q)
        calc |S q - Phi v (q.1 - q.2)| * |S q + Phi v (q.1 - q.2)| * |nuX X q.1 * nuX X q.2|
            ≤ (10 * L * B q) * (50 * Cν ^ 2 * (ℓ ^ 2 + X)) :=
              mul_le_mul h1 (hnu_I q hq) (abs_nonneg _) (mul_nonneg (by positivity) (hB_nn q))
          _ = (10 * L * (50 * Cν ^ 2 * (ℓ ^ 2 + X))) * B q := by ring
    _ = (10 * L * (50 * Cν ^ 2 * (ℓ ^ 2 + X))) * ∫ q in I, B q := integral_const_mul _ _
    _ ≤ (10 * L * (50 * Cν ^ 2 * (ℓ ^ 2 + X))) *
        ((8 + 4 * Real.log (c * L)) * (18 * c * (1 + Real.log (c * L) + Real.log (L * T)))) :=
        mul_le_mul_of_nonneg_left hB_int_val (by positivity)
    _ ≤ 1100000 * Cν ^ 2 * c ^ 2 * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + X)) := by
        have ha : 8 + 4 * Real.log (c * L) ≤ 16 * Real.log ℓ := by linarith
        have hb : 1 + Real.log (c * L) + Real.log (L * T) ≤ 7 * ℓ := by
          have : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          linarith
        have hlg1 : 0 ≤ Real.log (c * L) := Real.log_nonneg (by nlinarith)
        have hlg2 : 0 ≤ Real.log (L * T) := Real.log_nonneg (by nlinarith)
        have hprod : (8 + 4 * Real.log (c * L)) * (18 * c * (1 + Real.log (c * L) + Real.log (L * T))) ≤
            16 * Real.log ℓ * (18 * c * (7 * ℓ)) :=
          mul_le_mul ha (mul_le_mul_of_nonneg_left hb (by positivity)) (mul_nonneg (by positivity) (by linarith)) (by positivity)
        have hstep := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 10 * L * (50 * Cν ^ 2 * (ℓ ^ 2 + X)) by positivity)
        have hcoef : (10 * L * (50 * Cν ^ 2 * (ℓ ^ 2 + X))) * (16 * Real.log ℓ * (18 * c * (7 * ℓ))) =
            1008000 * Cν ^ 2 * c * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + X)) := by ring
        have hc1 : c ≤ c ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ Cν ^ 2 * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + X)) by positivity]

lemma lem_ends_exterior {v : ℝ → ℝ} {L c T ℓ Cν : ℝ} (hv : Adm v L c) (hCν : 0 < Cν)
    (hν : ∀ q : ℝ, |nuX (Real.exp L) q| ≤ Cν * (1 + Real.log (1 + |q|) + √(Real.exp L)))
    (hT_c : max (2 * π * Real.exp 2) c ≤ T) (hℓ4 : 4 ≤ ℓ) (hlogℓ : 1 ≤ Real.log ℓ)
    (hlog3T : Real.log (1 + 3 * T) ≤ 3 * ℓ) (hlogLT : Real.log (L * T) ≤ 4 * ℓ)
    (hlogcL : Real.log (c * L) ≤ 2 * Real.log ℓ)
    (hS_int : Integrable (fun q : ℝ × ℝ =>
      (L⁻¹ * ∑ k ∈ Finset.range ⌊L * T / (2 * π)⌋₊,
        phi v (q.1 - (T + (k : ℝ) * (2 * π / L))) * phi v (q.2 - (T + (k : ℝ) * (2 * π / L)))) ^ 2 *
      nuX (Real.exp L) q.1 * nuX (Real.exp L) q.2)) :
    let d := ⌊L * T / (2 * π)⌋₊
    let S : ℝ × ℝ → ℝ := fun q => L⁻¹ * ∑ k ∈ Finset.range d,
      phi v (q.1 - (T + (k : ℝ) * (2 * π / L))) * phi v (q.2 - (T + (k : ℝ) * (2 * π / L)))
    |∫ q : ℝ × ℝ in (Icc T (2 * T) ×ˢ Icc T (2 * T))ᶜ,
        S q ^ 2 * nuX (Real.exp L) q.1 * nuX (Real.exp L) q.2| ≤
      3000000 * Cν ^ 2 * c ^ 2 * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + Real.exp L)) := by
  intro d S
  have hL8 : 8 ≤ L := hv.hL8
  have hc4 : 4 ≤ c := hv.hc4
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hT1 : 1 ≤ T := by linarith [le_trans (le_max_right _ _) hT_c]
  have hT0 : 0 < T := by linarith
  let X : ℝ := Real.exp L
  have hX1 : 1 ≤ X := Real.one_le_exp hL0.le
  let h : ℝ := 2 * π / L
  have hh : 0 < h := by positivity
  let τ : ℤ → ℝ := fun k => T + (k : ℝ) * h
  have hlogT : Real.log T ≤ 3 * ℓ := (Real.log_le_log hT0 (by linarith)).trans hlog3T
  have hd_le : (d : ℝ) * h ≤ T := by
    have h1 : (d : ℝ) ≤ L * T / (2 * π) := Nat.floor_le (by positivity)
    calc (d : ℝ) * h ≤ (L * T / (2 * π)) * (2 * π / L) := mul_le_mul_of_nonneg_right h1 hh.le
      _ = T := by field_simp [hL0.ne', pi_ne_zero]
  have hτ_in : ∀ k ∈ Finset.range d, τ (k : ℤ) ∈ Icc T (2 * T) := fun k hk => by
    have hkh : (k : ℝ) * h ≤ (d : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le) hh.le
    exact ⟨by dsimp [τ]; push_cast; linarith [show (0 : ℝ) ≤ (k : ℝ) * h by positivity],
      by dsimp [τ]; push_cast; linarith⟩
  let I₁ : Set ℝ := Icc T (2 * T)
  let I : Set (ℝ × ℝ) := I₁ ×ˢ I₁
  let J₁ : Set (ℝ × ℝ) := I₁ᶜ ×ˢ univ
  let J₂ : Set (ℝ × ℝ) := univ ×ˢ I₁ᶜ
  have hIc_sub : Iᶜ ⊆ J₁ ∪ J₂ := fun q hq => by
    simp only [I, J₁, J₂, I₁, mem_compl_iff, mem_prod, mem_union, mem_univ, and_true, true_and, not_and_or] at hq ⊢
    exact hq
  have hnn_S : ∀ q : ℝ × ℝ, 0 ≤ |S q ^ 2 * nuX X q.1 * nuX X q.2| := fun _ => abs_nonneg _
  have hsymm : ∫ q in J₂, |S q ^ 2 * nuX X q.1 * nuX X q.2| = ∫ q in J₁, |S q ^ 2 * nuX X q.1 * nuX X q.2| := by
    have hsw := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hpre : Prod.swap ⁻¹' J₁ = J₂ := by ext ⟨a, b⟩; simp [J₁, J₂]
    rw [← hpre, Measure.volume_eq_prod, ← hsw.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding]
    refine setIntegral_congr_fun (measurableSet_Icc.compl.prod MeasurableSet.univ) fun q _ => ?_
    dsimp only [Prod.swap, S]
    have heq : (∑ k ∈ Finset.range d, phi v (q.2 - (T + (k : ℝ) * (2 * π / L))) * phi v (q.1 - (T + (k : ℝ) * (2 * π / L)))) =
        ∑ k ∈ Finset.range d, phi v (q.1 - (T + (k : ℝ) * (2 * π / L))) * phi v (q.2 - (T + (k : ℝ) * (2 * π / L))) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [heq]; congr 1; ring
  have hsplit_Ic : |∫ q in Iᶜ, S q ^ 2 * nuX X q.1 * nuX X q.2| ≤
      2 * ∫ q in J₁, |S q ^ 2 * nuX X q.1 * nuX X q.2| := by
    have hun : J₁ ∪ J₂ = J₁ ∪ (J₂ \ J₁) := (union_sdiff_self).symm
    have hJ1m : MeasurableSet J₁ := measurableSet_Icc.compl.prod MeasurableSet.univ
    have hJ2m : MeasurableSet J₂ := MeasurableSet.univ.prod measurableSet_Icc.compl
    calc |∫ q in Iᶜ, S q ^ 2 * nuX X q.1 * nuX X q.2|
        ≤ ∫ q in Iᶜ, |S q ^ 2 * nuX X q.1 * nuX X q.2| := abs_integral_le_integral_abs
      _ ≤ ∫ q in J₁ ∪ J₂, |S q ^ 2 * nuX X q.1 * nuX X q.2| :=
          setIntegral_mono_set hS_int.abs.integrableOn (Eventually.of_forall hnn_S) (Eventually.of_forall hIc_sub)
      _ = (∫ q in J₁, |S q ^ 2 * nuX X q.1 * nuX X q.2|) + ∫ q in J₂ \ J₁, |S q ^ 2 * nuX X q.1 * nuX X q.2| := by
          rw [hun, setIntegral_union disjoint_sdiff_self_right (hJ2m.diff hJ1m)
            hS_int.abs.integrableOn hS_int.abs.integrableOn]
      _ ≤ (∫ q in J₁, |S q ^ 2 * nuX X q.1 * nuX X q.2|) + ∫ q in J₂, |S q ^ 2 * nuX X q.1 * nuX X q.2| :=
          add_le_add le_rfl (setIntegral_mono_set hS_int.abs.integrableOn (Eventually.of_forall hnn_S)
            (Eventually.of_forall sdiff_subset))
      _ = 2 * ∫ q in J₁, |S q ^ 2 * nuX X q.1 * nuX X q.2| := by rw [hsymm]; ring
  have hpt_J1 : ∀ q : ℝ × ℝ, |S q ^ 2 * nuX X q.1 * nuX X q.2| ≤
      5 * ∑ k ∈ Finset.range d, (psiEnv L c (q.1 - τ (k : ℤ)) * |nuX X q.1|) *
        (psiEnv L c (q.2 - τ (k : ℤ)) * |nuX X q.2|) := fun q => by
    have hS1 : |S q| ≤ L⁻¹ * ∑ k ∈ Finset.range d, psiEnv L c (q.1 - τ (k : ℤ)) * psiEnv L c (q.2 - τ (k : ℤ)) := by
      dsimp only [S]; rw [abs_mul, abs_of_pos (inv_pos.mpr hL0)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)) (by positivity)
      rw [abs_mul]; exact mul_le_mul (hv.phi_le _) (hv.phi_le _) (abs_nonneg _) (psiEnv_nonneg hL0 hc0 _)
    have hS2 : |S q| ^ 2 ≤ 5 * ∑ k ∈ Finset.range d, psiEnv L c (q.1 - τ (k : ℤ)) * psiEnv L c (q.2 - τ (k : ℤ)) := by
      calc |S q| ^ 2 = |S q| * |S q| := sq _
        _ ≤ (5 * L) * (L⁻¹ * ∑ k ∈ Finset.range d, psiEnv L c (q.1 - τ (k : ℤ)) * psiEnv L c (q.2 - τ (k : ℤ))) :=
            mul_le_mul (lem_ends_grid hv (T := T) d q).2.2.1 hS1 (abs_nonneg _) (by positivity)
        _ = 5 * ∑ k ∈ Finset.range d, psiEnv L c (q.1 - τ (k : ℤ)) * psiEnv L c (q.2 - τ (k : ℤ)) := by
            rw [← mul_assoc, mul_assoc 5, mul_inv_cancel₀ hL0.ne', mul_one]
    rw [abs_mul, abs_mul, abs_pow, mul_assoc (|S q| ^ 2)]
    calc |S q| ^ 2 * (|nuX X q.1| * |nuX X q.2|)
        ≤ (5 * ∑ k ∈ Finset.range d, psiEnv L c (q.1 - τ (k : ℤ)) * psiEnv L c (q.2 - τ (k : ℤ))) *
            (|nuX X q.1| * |nuX X q.2|) :=
          mul_le_mul_of_nonneg_right hS2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = 5 * ∑ k ∈ Finset.range d, (psiEnv L c (q.1 - τ (k : ℤ)) * |nuX X q.1|) *
            (psiEnv L c (q.2 - τ (k : ℤ)) * |nuX X q.2|) := by
          rw [mul_assoc, Finset.sum_mul]; congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
  have hterm_J1_int : ∀ k ∈ Finset.range d, IntegrableOn (fun q : ℝ × ℝ =>
      (psiEnv L c (q.1 - τ (k : ℤ)) * |nuX X q.1|) * (psiEnv L c (q.2 - τ (k : ℤ)) * |nuX X q.2|)) J₁ := fun k hk =>
    ((psiEnv_mul_nuX_bounds hL8 hc4 hX1 hCν hν hT_c (hτ_in k hk)).1.mul_prod
      (psiEnv_mul_nuX_bounds hL8 hc4 hX1 hCν hν hT_c (hτ_in k hk)).1).integrableOn
  have hJ1_bd : ∫ q in J₁, |S q ^ 2 * nuX X q.1 * nuX X q.2| ≤
      5 * ∑ k ∈ Finset.range d,
        (∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) * |nuX X q₁|) *
        (∫ q₂ : ℝ, psiEnv L c (q₂ - τ (k : ℤ)) * |nuX X q₂|) := by
    calc ∫ q in J₁, |S q ^ 2 * nuX X q.1 * nuX X q.2|
        ≤ ∫ q in J₁, 5 * ∑ k ∈ Finset.range d, (psiEnv L c (q.1 - τ (k : ℤ)) * |nuX X q.1|) *
            (psiEnv L c (q.2 - τ (k : ℤ)) * |nuX X q.2|) :=
          setIntegral_mono_on hS_int.abs.integrableOn ((integrable_finsetSum _ hterm_J1_int).const_mul 5)
            (measurableSet_Icc.compl.prod MeasurableSet.univ) fun q _ => hpt_J1 q
      _ = 5 * ∑ k ∈ Finset.range d, ∫ q in J₁, (psiEnv L c (q.1 - τ (k : ℤ)) * |nuX X q.1|) *
            (psiEnv L c (q.2 - τ (k : ℤ)) * |nuX X q.2|) := by
          rw [integral_const_mul, integral_finsetSum _ hterm_J1_int]
      _ = 5 * ∑ k ∈ Finset.range d,
            (∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) * |nuX X q₁|) *
            (∫ q₂ : ℝ, psiEnv L c (q₂ - τ (k : ℤ)) * |nuX X q₂|) := by
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [J₁]; rw [Measure.volume_eq_prod]
          exact (setIntegral_prod_mul (f := fun q₁ => psiEnv L c (q₁ - τ (k : ℤ)) * |nuX X q₁|)
            (g := fun q₂ => psiEnv L c (q₂ - τ (k : ℤ)) * |nuX X q₂|) I₁ᶜ univ).trans (by rw [setIntegral_univ])
  have hq2_unif : ∀ k ∈ Finset.range d,
      ∫ q₂ : ℝ, psiEnv L c (q₂ - τ (k : ℤ)) * |nuX X q₂| ≤ 100 * Cν * Real.log ℓ * (ℓ + √X) := fun k hk => by
    have hbd := (psiEnv_mul_nuX_bounds hL8 hc4 hX1 hCν hν hT_c (hτ_in k hk)).2.2
    have h1 : 8 + 4 * Real.log (c * L) ≤ 16 * Real.log ℓ := by linarith
    have h2 : 1 + Real.log (1 + 3 * T) + √X ≤ 4 * (ℓ + √X) := by linarith [sqrt_nonneg X]
    have h3 : 2 * c * (4 + Real.log T + √X) / T ≤ 2 * (4 * ℓ + √X) := by
      have hcT : c / T ≤ 1 := by rw [div_le_one hT0]; exact le_trans (le_max_right _ _) hT_c
      have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1
      calc 2 * c * (4 + Real.log T + √X) / T = 2 * ((c / T) * (4 + Real.log T + √X)) := by ring
        _ ≤ 2 * (1 * (4 * ℓ + √X)) := mul_le_mul_of_nonneg_left
            (mul_le_mul hcT (by linarith) (by linarith [sqrt_nonneg X]) (by norm_num)) (by norm_num)
        _ = 2 * (4 * ℓ + √X) := by ring
    have h4 : (8 + 4 * Real.log (c * L)) * (1 + Real.log (1 + 3 * T) + √X) ≤
        (16 * Real.log ℓ) * (4 * (ℓ + √X)) :=
      mul_le_mul h1 h2 (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + 3 * T), sqrt_nonneg X]) (by positivity)
    have h5 : 2 * (4 * ℓ + √X) ≤ 8 * Real.log ℓ * (ℓ + √X) := by nlinarith [sqrt_nonneg X]
    calc ∫ q₂ : ℝ, psiEnv L c (q₂ - τ (k : ℤ)) * |nuX X q₂|
        ≤ Cν * ((8 + 4 * Real.log (c * L)) * (1 + Real.log (1 + 3 * T) + √X) +
            2 * c * (4 + Real.log T + √X) / T) := hbd
      _ ≤ Cν * ((16 * Real.log ℓ) * (4 * (ℓ + √X)) + 8 * Real.log ℓ * (ℓ + √X)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCν.le
      _ ≤ 100 * Cν * Real.log ℓ * (ℓ + √X) := by nlinarith [sqrt_nonneg X]
  have hq1_sum : ∑ k ∈ Finset.range d, ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) * |nuX X q₁| ≤
      1500 * Cν * c * L * ℓ * (ℓ + √X) := by
    have hsplit_q1 : ∀ k ∈ Finset.range d,
        ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) * |nuX X q₁| ≤
          Cν * (4 * ℓ + √X) * (∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ))) +
          Cν * (2 * c * (4 + Real.log T + √X) / T) := fun k hk => by
      have hint_k := (psiEnv_mul_nuX_bounds hL8 hc4 hX1 hCν hν hT_c (hτ_in k hk)).1
      have hfar_k := (psiEnv_mul_nuX_bounds hL8 hc4 hX1 hCν hν hT_c (hτ_in k hk)).2.1
      have hsp : I₁ᶜ = (I₁ᶜ ∩ Icc (-2 * T) (3 * T)) ∪ (I₁ᶜ ∩ (Icc (-2 * T) (3 * T))ᶜ) := by
        ext x; simp
      have hdisj : Disjoint (I₁ᶜ ∩ Icc (-2 * T) (3 * T)) (I₁ᶜ ∩ (Icc (-2 * T) (3 * T))ᶜ) :=
        disjoint_left.mpr fun x h1 h2 => h2.2 h1.2
      have hpart1 : ∫ q₁ in I₁ᶜ ∩ Icc (-2 * T) (3 * T), psiEnv L c (q₁ - τ (k : ℤ)) * |nuX X q₁| ≤
          Cν * (4 * ℓ + √X) * ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) := by
        calc _ ≤ ∫ q₁ in I₁ᶜ ∩ Icc (-2 * T) (3 * T), Cν * (4 * ℓ + √X) * psiEnv L c (q₁ - τ (k : ℤ)) := by
              refine setIntegral_mono_on hint_k.integrableOn
                (((integrable_psiEnv hL8 hc4).comp_sub_right _).const_mul _).integrableOn
                (measurableSet_Icc.compl.inter measurableSet_Icc) fun q₁ hq₁ => ?_
              rw [mul_comm _ (psiEnv L c _)]
              refine mul_le_mul_of_nonneg_left ?_ (psiEnv_nonneg hL0 hc0 _)
              have hab : |q₁| ≤ 3 * T := abs_le.mpr ⟨by linarith [hq₁.2.1], hq₁.2.2⟩
              have hlg : Real.log (1 + |q₁|) ≤ 3 * ℓ := (Real.log_le_log (by positivity) (by linarith)).trans hlog3T
              exact (hν q₁).trans (mul_le_mul_of_nonneg_left (by linarith) hCν.le)
          _ = Cν * (4 * ℓ + √X) * ∫ q₁ in I₁ᶜ ∩ Icc (-2 * T) (3 * T), psiEnv L c (q₁ - τ (k : ℤ)) :=
              integral_const_mul _ _
          _ ≤ Cν * (4 * ℓ + √X) * ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set ((integrable_psiEnv hL8 hc4).comp_sub_right _).integrableOn
                (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _) (Eventually.of_forall inter_subset_left)) (by positivity)
      have hpart2 : ∫ q₁ in I₁ᶜ ∩ (Icc (-2 * T) (3 * T))ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) * |nuX X q₁| ≤
          Cν * (2 * c * (4 + Real.log T + √X) / T) :=
        (setIntegral_mono_set hint_k.integrableOn (Eventually.of_forall fun _ => mul_nonneg (psiEnv_nonneg hL0 hc0 _) (abs_nonneg _))
          (Eventually.of_forall inter_subset_right)).trans hfar_k
      conv_lhs => rw [hsp]
      rw [setIntegral_union hdisj (measurableSet_Icc.compl.inter measurableSet_Icc.compl)
        hint_k.integrableOn hint_k.integrableOn]
      linarith
    have hpsi_sum : ∑ k ∈ Finset.range d, ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) ≤
        16 * c * L * (1 + Real.log (c * L) + Real.log (L * T)) := by
      have h1 : ∀ k ∈ Finset.range d, ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) ≤
          (∫ r in Ioi ((k : ℝ) * h), psiEnv L c r) + ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r := fun k hk => by
        have hklt : k < d := Finset.mem_range.mp hk
        have hIc : I₁ᶜ = Iio T ∪ Ioi (2 * T) := by
          ext x; simp only [I₁, mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
        rw [hIc, setIntegral_union (disjoint_left.mpr fun x h1 h2 => by linarith [mem_Iio.mp h1, mem_Ioi.mp h2])
          measurableSet_Ioi ((integrable_psiEnv hL8 hc4).comp_sub_right _).integrableOn
          ((integrable_psiEnv hL8 hc4).comp_sub_right _).integrableOn]
        have hL_part : ∫ q₁ in Iio T, psiEnv L c (q₁ - τ (k : ℤ)) = ∫ r in Ioi ((k : ℝ) * h), psiEnv L c r := by
          have hind : (Iio T).indicator (fun q₁ => psiEnv L c (q₁ - τ (k : ℤ))) =
              fun q₁ => ((Ioi ((k : ℝ) * h)).indicator (psiEnv L c)) (τ (k : ℤ) - q₁) := by
            ext q₁; simp only [indicator, mem_Iio, mem_Ioi, τ]; push_cast
            split_ifs with h1 h2
            · rw [← psiEnv_even, neg_sub]
            · exfalso; linarith
            · exfalso; linarith
            · rfl
          rw [← integral_indicator measurableSet_Iio, hind, integral_sub_left_eq_self, integral_indicator measurableSet_Ioi]
        have hR_part : ∫ q₁ in Ioi (2 * T), psiEnv L c (q₁ - τ (k : ℤ)) ≤
            ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r := by
          have hind : (Ioi (2 * T)).indicator (fun q₁ => psiEnv L c (q₁ - τ (k : ℤ))) =
              fun q₁ => ((Ioi (2 * T - τ (k : ℤ))).indicator (psiEnv L c)) (q₁ - τ (k : ℤ)) := by
            ext q₁; simp only [indicator, mem_Ioi]; split_ifs <;> first | rfl | linarith
          rw [← integral_indicator measurableSet_Ioi, hind, integral_sub_right_eq_self, integral_indicator measurableSet_Ioi]
          have hsub : ((d - k : ℕ) : ℝ) * h ≤ 2 * T - τ (k : ℤ) := by
            rw [Nat.cast_sub hklt.le]; dsimp [τ]; push_cast; nlinarith
          exact setIntegral_mono_set (integrable_psiEnv hL8 hc4).integrableOn
            (Eventually.of_forall fun _ => psiEnv_nonneg hL0 hc0 _)
            (Eventually.of_forall (Ioi_subset_Ioi hsub : Ioi (2 * T - τ (k : ℤ)) ⊆ Ioi (((d - k : ℕ) : ℝ) * h)))
        linarith
      have hfin := sum_psiEnv_Ioi_fin_le hL8 hc4 hT1
      have hfin' : ∑ m ∈ Finset.range (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r ≤
          8 * c * L * (1 + Real.log (c * L) + Real.log (L * T)) := by
        have := mul_le_mul_of_nonneg_left hfin hL0.le
        rw [← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul] at this; linarith
      calc ∑ k ∈ Finset.range d, ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ))
          ≤ (∑ k ∈ Finset.range d, ∫ r in Ioi ((k : ℝ) * h), psiEnv L c r) +
            ∑ k ∈ Finset.range d, ∫ r in Ioi (((d - k : ℕ) : ℝ) * h), psiEnv L c r := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum h1
        _ ≤ (∑ m ∈ Finset.range (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r) +
            ∑ m ∈ Finset.range (d + 1), ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r := by
              refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.le_succ d)) fun _ _ _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => psiEnv_nonneg hL0 hc0 _) ?_
              rw [← Finset.sum_image (f := fun m : ℕ => ∫ r in Ioi ((m : ℝ) * h), psiEnv L c r)
                (g := fun k : ℕ => d - k) (fun a ha b hb h' => by
                dsimp only at h'; have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; omega)]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
                rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
                rw [Finset.mem_range]; omega) fun _ _ _ => setIntegral_nonneg measurableSet_Ioi fun _ _ => psiEnv_nonneg hL0 hc0 _
        _ ≤ 16 * c * L * (1 + Real.log (c * L) + Real.log (L * T)) := by linarith
    have hd_le_LT : (d : ℝ) ≤ L * T / 6 := by
      have ha : (d : ℝ) ≤ L * T / (2 * π) := Nat.floor_le (by positivity)
      exact ha.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three]))
    calc ∑ k ∈ Finset.range d, ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) * |nuX X q₁|
        ≤ Cν * (4 * ℓ + √X) * (∑ k ∈ Finset.range d, ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ))) +
          (d : ℝ) * (Cν * (2 * c * (4 + Real.log T + √X) / T)) := by
            calc _ ≤ ∑ k ∈ Finset.range d, (Cν * (4 * ℓ + √X) * (∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ))) +
                  Cν * (2 * c * (4 + Real.log T + √X) / T)) := Finset.sum_le_sum hsplit_q1
              _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ Cν * (4 * ℓ + √X) * (16 * c * L * (7 * ℓ)) +
          (L * T / 6) * (Cν * (2 * c * (4 * ℓ + √X) / T)) := by
            have h7 : 1 + Real.log (c * L) + Real.log (L * T) ≤ 7 * ℓ := by
              have : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
              linarith
            have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1
            refine add_le_add (mul_le_mul_of_nonneg_left (hpsi_sum.trans (mul_le_mul_of_nonneg_left h7 (by positivity))) (by positivity))
              (mul_le_mul hd_le_LT (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hT0.le) hCν.le)
                (mul_nonneg hCν.le (div_nonneg (mul_nonneg (by positivity) (by linarith [sqrt_nonneg X])) hT0.le)) (by positivity))
      _ = Cν * c * L * (4 * ℓ + √X) * (112 * ℓ + 1 / 3) := by field_simp [hT0.ne']; ring
      _ ≤ 1500 * Cν * c * L * ℓ * (ℓ + √X) := by
          have h1 : 4 * ℓ + √X ≤ 4 * (ℓ + √X) := by linarith [sqrt_nonneg X]
          have h2 : 112 * ℓ + 1 / 3 ≤ 113 * ℓ := by linarith
          have hprod : (4 * ℓ + √X) * (112 * ℓ + 1 / 3) ≤ (4 * (ℓ + √X)) * (113 * ℓ) :=
            mul_le_mul h1 h2 (by linarith) (by positivity)
          calc Cν * c * L * (4 * ℓ + √X) * (112 * ℓ + 1 / 3)
              = (Cν * c * L) * ((4 * ℓ + √X) * (112 * ℓ + 1 / 3)) := by ring
            _ ≤ (Cν * c * L) * ((4 * (ℓ + √X)) * (113 * ℓ)) := mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = 452 * (Cν * c * L * ℓ * (ℓ + √X)) := by ring
            _ ≤ 1500 * Cν * c * L * ℓ * (ℓ + √X) := by
                have : 0 ≤ Cν * c * L * ℓ * (ℓ + √X) := by positivity
                linarith
  calc |∫ q in Iᶜ, S q ^ 2 * nuX X q.1 * nuX X q.2|
      ≤ 2 * (5 * ∑ k ∈ Finset.range d,
          (∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) * |nuX X q₁|) *
          (∫ q₂ : ℝ, psiEnv L c (q₂ - τ (k : ℤ)) * |nuX X q₂|)) :=
        hsplit_Ic.trans (mul_le_mul_of_nonneg_left hJ1_bd (by norm_num))
    _ ≤ 10 * ((∑ k ∈ Finset.range d, ∫ q₁ in I₁ᶜ, psiEnv L c (q₁ - τ (k : ℤ)) * |nuX X q₁|) *
          (100 * Cν * Real.log ℓ * (ℓ + √X))) := by
        rw [← mul_assoc, show (2 : ℝ) * 5 = 10 by norm_num, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hq2_unif k hk)
          (setIntegral_nonneg measurableSet_Icc.compl fun _ _ => mul_nonneg (psiEnv_nonneg hL0 hc0 _) (abs_nonneg _))
    _ ≤ 10 * ((1500 * Cν * c * L * ℓ * (ℓ + √X)) * (100 * Cν * Real.log ℓ * (ℓ + √X))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1_sum (by positivity)) (by norm_num)
    _ = 1500000 * Cν ^ 2 * (L * ℓ * Real.log ℓ) * (c * (ℓ + √X) ^ 2) := by ring
    _ ≤ 3000000 * Cν ^ 2 * c ^ 2 * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + X)) := by
        have hsq : (ℓ + √X) ^ 2 ≤ 2 * (ℓ ^ 2 + X) := by
          have := sq_nonneg (ℓ - √X)
          nlinarith [sq_sqrt (by linarith : (0 : ℝ) ≤ X)]
        have hc1 : c ≤ c ^ 2 := by nlinarith
        have hprod : c * (ℓ + √X) ^ 2 ≤ c ^ 2 * (2 * (ℓ ^ 2 + X)) :=
          mul_le_mul hc1 hsq (sq_nonneg _) (sq_nonneg c)
        calc 1500000 * Cν ^ 2 * (L * ℓ * Real.log ℓ) * (c * (ℓ + √X) ^ 2)
            ≤ 1500000 * Cν ^ 2 * (L * ℓ * Real.log ℓ) * (c ^ 2 * (2 * (ℓ ^ 2 + X))) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = 3000000 * Cν ^ 2 * c ^ 2 * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + X)) := by ring

lemma lem_ends {lam c : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ v : ℝ → ℝ,
      let ℓ := Real.log (T / (2 * π))
      let L := lam * ℓ
      Adm v L c →
      let G : ℕ → ℕ → ℝ := fun k l =>
        ∫ τ : ℝ, phi v (τ - (T + k * (2 * π / L))) * phi v (τ - (T + l * (2 * π / L))) * nuX (Real.exp L) τ
      let d := ⌊L * T / (2 * π)⌋₊
      |L⁻¹ ^ 2 * (∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, G k l ^ 2) -
        ∫ q : ℝ × ℝ in Icc T (2 * T) ×ˢ Icc T (2 * T),
          Phi v (q.1 - q.2) ^ 2 * nuX (Real.exp L) q.1 * nuX (Real.exp L) q.2| ≤
        C * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + Real.exp L)) := by
  obtain ⟨Cν, hCν, hν_bd⟩ := exists_abs_nuX_le
  let c' : ℝ := max c 4
  have hc'4 : 4 ≤ c' := le_max_right c 4
  let T₀ : ℝ := max (2 * π * Real.exp (max (8 / lam) (max 4 c'))) (c' + 1)
  let K : ℝ := 5000000 * Cν ^ 2 * c' ^ 2
  refine ⟨K, by positivity, T₀, ?_⟩
  intro T hT v ℓ L hv G d
  have hc4 : 4 ≤ c := hv.hc4
  have hcc' : c = c' := (max_eq_left hc4).symm
  have hL8 : 8 ≤ L := hv.hL8
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by linarith
  have hT_exp : 2 * π * Real.exp (max (8 / lam) (max 4 c')) ≤ T := le_trans (le_max_left _ _) hT
  have hT_c : max (2 * π * Real.exp 2) c ≤ T := by
    refine max_le ?_ (by linarith [le_trans (le_max_right _ _) hT, le_max_left c 4])
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (le_trans (by norm_num) (le_trans (le_max_left 4 c') (le_max_right _ _)))) (by positivity)) hT_exp
  have hℓ_ge : max (8 / lam) (max 4 c') ≤ ℓ := by
    have h1 : Real.exp (max (8 / lam) (max 4 c')) ≤ T / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
    calc max (8 / lam) (max 4 c') = Real.log (Real.exp (max (8 / lam) (max 4 c'))) := (Real.log_exp _).symm
      _ ≤ Real.log (T / (2 * π)) := Real.log_le_log (Real.exp_pos _) h1
  have hℓ4 : 4 ≤ ℓ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hℓ_ge)
  have hc_le_ℓ : c ≤ ℓ := le_trans (le_max_left c 4) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hℓ_ge))
  have hL_le_ℓ : L ≤ ℓ := by dsimp only [L]; nlinarith
  have hlogℓ : 1 ≤ Real.log ℓ := by
    have : Real.exp 1 ≤ ℓ := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ℓ := Real.log_le_log (Real.exp_pos _) this
  have hT1 : 1 ≤ T := by linarith [le_trans (le_max_right _ _) hT]
  have hT0 : 0 < T := by linarith
  let X : ℝ := Real.exp L
  have hX1 : 1 ≤ X := Real.one_le_exp hL0.le
  let h : ℝ := 2 * π / L
  have hh : 0 < h := by positivity
  let τ : ℤ → ℝ := fun k => T + (k : ℝ) * h
  have hτ_in : ∀ k ∈ Finset.range d, τ (k : ℤ) ∈ Icc T (2 * T) := fun k hk => by
    have hd_le : (d : ℝ) * h ≤ T := by
      have h1 : (d : ℝ) ≤ L * T / (2 * π) := Nat.floor_le (by positivity)
      calc (d : ℝ) * h ≤ (L * T / (2 * π)) * (2 * π / L) := mul_le_mul_of_nonneg_right h1 hh.le
        _ = T := by field_simp [hL0.ne', pi_ne_zero]
    have hkh : (k : ℝ) * h ≤ (d : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le) hh.le
    exact ⟨by dsimp [τ]; push_cast; linarith [show (0 : ℝ) ≤ (k : ℝ) * h by positivity],
      by dsimp [τ]; push_cast; linarith⟩
  have hlog3T : Real.log (1 + 3 * T) ≤ 3 * ℓ := by
    have h1 : 1 + 3 * T ≤ (T / (2 * π)) ^ 3 := by
      have hT_big : 2 * π * 40 ≤ T := by
        have he4 : (40 : ℝ) ≤ Real.exp 4 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 6
          norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
        have := le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_trans (le_max_left 4 c') (le_max_right _ _))) (by positivity)) hT_exp
        nlinarith [pi_pos]
      have hratio : 40 ≤ T / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
      have hT_eq : T = 2 * π * (T / (2 * π)) := by field_simp [pi_ne_zero]
      have h2pi : 2 * π < 7 := by linarith [pi_lt_d2]
      nlinarith [sq_nonneg (T / (2 * π) - 40)]
    calc Real.log (1 + 3 * T) ≤ Real.log ((T / (2 * π)) ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * ℓ := by rw [Real.log_pow]; ring
  have hlogLT : Real.log (L * T) ≤ 4 * ℓ := by
    rw [Real.log_mul hL0.ne' hT0.ne']
    have hlogT : Real.log T ≤ 3 * ℓ := (Real.log_le_log hT0 (by linarith)).trans hlog3T
    have hlogL : Real.log L ≤ ℓ := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
    linarith
  have hlogcL : Real.log (c * L) ≤ 2 * Real.log ℓ := by
    calc Real.log (c * L) ≤ Real.log (ℓ ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log ℓ := by rw [Real.log_pow]; ring
  let S : ℝ × ℝ → ℝ := fun q =>
    L⁻¹ * ∑ k ∈ Finset.range d, phi v (q.1 - τ (k : ℤ)) * phi v (q.2 - τ (k : ℤ))
  have hG_int : ∀ k l : ℕ, k ∈ Finset.range d →
      Integrable (fun q : ℝ => phi v (q - τ (k : ℤ)) * phi v (q - τ (l : ℤ)) * nuX X q) := fun k l hk => by
    have hbase := (psiEnv_mul_nuX_bounds hL8 hc4 hX1 hCν (hν_bd hX1) hT_c (hτ_in k hk)).1
    refine (hbase.const_mul L).mono' ?_ (Eventually.of_forall fun q => ?_)
    · exact (((hv.continuous_phi.comp (continuous_id.sub continuous_const)).mul
        (hv.continuous_phi.comp (continuous_id.sub continuous_const))).mul (continuous_nuX (by linarith))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h3 : |phi v (q - τ (k : ℤ))| * |phi v (q - τ (l : ℤ))| ≤ L * psiEnv L c (q - τ (k : ℤ)) := by
        rw [mul_comm L]; exact mul_le_mul (hv.phi_le _) ((hv.phi_le _).trans (psiEnv_le_L hL8 hc4 _)) (abs_nonneg _) (psiEnv_nonneg hL0 hc0 _)
      rw [← mul_assoc L]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  have hF_int_kl : ∀ k l : ℕ, k ∈ Finset.range d →
      Integrable (fun q : ℝ × ℝ =>
        (phi v (q.1 - τ (k : ℤ)) * phi v (q.1 - τ (l : ℤ)) * nuX X q.1) *
        (phi v (q.2 - τ (k : ℤ)) * phi v (q.2 - τ (l : ℤ)) * nuX X q.2)) := fun k l hk =>
    (hG_int k l hk).mul_prod (hG_int k l hk)
  have hS_int : Integrable (fun q : ℝ × ℝ => S q ^ 2 * nuX X q.1 * nuX X q.2) := by
    have hsum_int : Integrable (fun q : ℝ × ℝ => L⁻¹ ^ 2 * ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d,
        (phi v (q.1 - τ (k : ℤ)) * phi v (q.1 - τ (l : ℤ)) * nuX X q.1) *
        (phi v (q.2 - τ (k : ℤ)) * phi v (q.2 - τ (l : ℤ)) * nuX X q.2)) :=
      (integrable_finsetSum _ fun k hk => integrable_finsetSum _ fun l _ => hF_int_kl k l hk).const_mul _
    refine hsum_int.congr (Eventually.of_forall fun q => ?_)
    dsimp only [S]
    rw [mul_pow, sq (∑ k ∈ Finset.range d, _), Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hfubini : L⁻¹ ^ 2 * (∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, G k l ^ 2) =
      ∫ q : ℝ × ℝ, S q ^ 2 * nuX X q.1 * nuX X q.2 := by
    have hterm : ∀ k l : ℕ, G k l ^ 2 =
        ∫ q : ℝ × ℝ, (phi v (q.1 - τ (k : ℤ)) * phi v (q.1 - τ (l : ℤ)) * nuX X q.1) *
          (phi v (q.2 - τ (k : ℤ)) * phi v (q.2 - τ (l : ℤ)) * nuX X q.2) := fun k l => by
      dsimp only [G, τ, h]; rw [sq, ← integral_prod_mul]; simp only [Int.cast_natCast]; rfl
    simp_rw [hterm]
    have hinner : ∀ k ∈ Finset.range d,
        (∑ l ∈ Finset.range d, ∫ q : ℝ × ℝ,
          (phi v (q.1 - τ (k : ℤ)) * phi v (q.1 - τ (l : ℤ)) * nuX X q.1) *
          (phi v (q.2 - τ (k : ℤ)) * phi v (q.2 - τ (l : ℤ)) * nuX X q.2)) =
        ∫ q : ℝ × ℝ, ∑ l ∈ Finset.range d,
          (phi v (q.1 - τ (k : ℤ)) * phi v (q.1 - τ (l : ℤ)) * nuX X q.1) *
          (phi v (q.2 - τ (k : ℤ)) * phi v (q.2 - τ (l : ℤ)) * nuX X q.2) := fun k hk =>
      (integral_finsetSum _ fun l _ => hF_int_kl k l hk).symm
    have h1 : ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, ∫ q : ℝ × ℝ,
          (phi v (q.1 - τ (k : ℤ)) * phi v (q.1 - τ (l : ℤ)) * nuX X q.1) *
          (phi v (q.2 - τ (k : ℤ)) * phi v (q.2 - τ (l : ℤ)) * nuX X q.2) =
        ∫ q : ℝ × ℝ, ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d,
          (phi v (q.1 - τ (k : ℤ)) * phi v (q.1 - τ (l : ℤ)) * nuX X q.1) *
          (phi v (q.2 - τ (k : ℤ)) * phi v (q.2 - τ (l : ℤ)) * nuX X q.2) := by
      rw [Finset.sum_congr rfl hinner, ← integral_finsetSum _ fun k hk =>
        integrable_finsetSum _ fun l _ => hF_int_kl k l hk]
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [S]
    rw [mul_pow, sq (∑ k ∈ Finset.range d, _), Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  let I : Set (ℝ × ℝ) := Icc T (2 * T) ×ˢ Icc T (2 * T)
  have hI_meas : MeasurableSet I := measurableSet_Icc.prod measurableSet_Icc
  have hPhi_int : IntegrableOn (fun q : ℝ × ℝ => Phi v (q.1 - q.2) ^ 2 * nuX X q.1 * nuX X q.2) I :=
    ((((hv.continuous_Phi.comp (continuous_fst.sub continuous_snd)).pow 2).mul
      ((continuous_nuX (by linarith)).comp continuous_fst)).mul
      ((continuous_nuX (by linarith)).comp continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [hfubini, ← integral_add_compl hI_meas hS_int]
  have hsub : (∫ q in I, S q ^ 2 * nuX X q.1 * nuX X q.2) -
      ∫ q in I, Phi v (q.1 - q.2) ^ 2 * nuX X q.1 * nuX X q.2 =
      ∫ q in I, (S q ^ 2 - Phi v (q.1 - q.2) ^ 2) * nuX X q.1 * nuX X q.2 := by
    rw [← integral_sub hS_int.integrableOn hPhi_int]
    exact setIntegral_congr_fun hI_meas fun q _ => by ring
  have htri : |(∫ q in I, S q ^ 2 * nuX X q.1 * nuX X q.2) + (∫ q in Iᶜ, S q ^ 2 * nuX X q.1 * nuX X q.2) -
      ∫ q in I, Phi v (q.1 - q.2) ^ 2 * nuX X q.1 * nuX X q.2| ≤
      |∫ q in I, (S q ^ 2 - Phi v (q.1 - q.2) ^ 2) * nuX X q.1 * nuX X q.2| +
      |∫ q in Iᶜ, S q ^ 2 * nuX X q.1 * nuX X q.2| := by
    rw [show (∫ q in I, S q ^ 2 * nuX X q.1 * nuX X q.2) + (∫ q in Iᶜ, S q ^ 2 * nuX X q.1 * nuX X q.2) -
        ∫ q in I, Phi v (q.1 - q.2) ^ 2 * nuX X q.1 * nuX X q.2 =
        ((∫ q in I, S q ^ 2 * nuX X q.1 * nuX X q.2) - ∫ q in I, Phi v (q.1 - q.2) ^ 2 * nuX X q.1 * nuX X q.2) +
        ∫ q in Iᶜ, S q ^ 2 * nuX X q.1 * nuX X q.2 by ring, hsub]
    exact abs_add_le _ _
  have hbd_I := lem_ends_interior hv hCν (hν_bd hX1) hℓ4 hlogℓ hT1 hlog3T hlogLT hlogcL
  have hbd_Ic := lem_ends_exterior hv hCν (hν_bd hX1) hT_c hℓ4 hlogℓ hlog3T hlogLT hlogcL hS_int
  calc |(∫ q in I, S q ^ 2 * nuX X q.1 * nuX X q.2) + (∫ q in Iᶜ, S q ^ 2 * nuX X q.1 * nuX X q.2) -
        ∫ q in Icc T (2 * T) ×ˢ Icc T (2 * T), Phi v (q.1 - q.2) ^ 2 * nuX (rexp L) q.1 * nuX (rexp L) q.2|
      ≤ |∫ q in I, (S q ^ 2 - Phi v (q.1 - q.2) ^ 2) * nuX X q.1 * nuX X q.2| +
        |∫ q in Iᶜ, S q ^ 2 * nuX X q.1 * nuX X q.2| := htri
    _ ≤ 1100000 * Cν ^ 2 * c ^ 2 * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + rexp L)) +
        3000000 * Cν ^ 2 * c ^ 2 * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + rexp L)) := add_le_add hbd_I hbd_Ic
    _ ≤ K * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + rexp L)) := by
        dsimp only [K]; rw [← hcc']
        nlinarith [show (0 : ℝ) ≤ Cν ^ 2 * c ^ 2 * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + rexp L)) by positivity]

theorem h1 :
    let μ : ℝ → ℝ := fun τ => 1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re - Real.log π / (2 * π)
    let ν : ℝ → ℝ → ℝ := fun X τ => μ τ + (1 / (2 * π * (1 / 4 + τ ^ 2)) + 1 / π * (((X : ℂ) ^ (1 / 2 + Complex.I * τ) - 1) / (1 / 2 + Complex.I * τ)).re) + -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n / √n * Real.cos (τ * Real.log n)
    (∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |(∫ τ in T..(2 * T), μ τ ^ 2) - T * (Real.log (T / (2 * π)) + 2 * Real.log 2 - 1) ^ 2 / (4 * π ^ 2)| ≤ C * (T * (Real.log (T / (2 * π)) + 2 * Real.log 2 - 1) ^ 2 / (4 * π ^ 2) / Real.log (T / (2 * π)) ^ 2)) ∧
    ∀ lam c : ℝ, 0 < lam → lam ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ v : ℝ → ℝ,
      let ℓ := Real.log (T / (2 * π))
      let L := lam * ℓ
      (8 ≤ L ∧ 4 ≤ c ∧ (∀ u, v (-u) = v u) ∧ (∀ u, 0 ≤ v u) ∧ (∀ u, v u ≤ 1) ∧ ContDiff ℝ 2 v ∧ (∀ u, L / 2 ≤ |u| → v u = 0) ∧ ∫ u, |deriv v u| ≤ 2 ∧ ∫ u, |deriv (fun u => v u ^ 2) u| ≤ 2 ∧ ∫ u, |deriv (deriv v) u| ≤ c ∧ ∫ u, |deriv (deriv (fun u => v u ^ 2)) u| ≤ c) → 1 / 2 ≤ L⁻¹ * ∫ u : ℝ, v u ^ 4 →
      let φ : ℝ → ℝ := fun r => (∫ u : ℝ, (v u : ℂ) * Complex.exp (Complex.I * r * u)).re
      let Φ : ℝ → ℝ := fun r => (∫ u : ℝ, ((v u ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * r * u)).re
      let G : ℕ → ℕ → ℝ := fun k l => ∫ τ : ℝ, φ (τ - (T + k * (2 * π / L))) * φ (τ - (T + l * (2 * π / L))) * ν (Real.exp L) τ
      let d := ⌊L * T / (2 * π)⌋₊
      |L⁻¹ ^ 2 * (∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, G k l ^ 2) - ∫ q : ℝ × ℝ in Set.Icc T (2 * T) ×ˢ Set.Icc T (2 * T), Φ (q.1 - q.2) ^ 2 * ν (Real.exp L) q.1 * ν (Real.exp L) q.2| ≤ C * (L * ℓ * Real.log ℓ * (ℓ ^ 2 + Real.exp L)) := by
  refine ⟨int_mu_sq_asymp, fun lam c hlam0 hlam1 => ?_⟩
  obtain ⟨C, hC, T₀, hle⟩ := lem_ends hlam0 hlam1 (c := c)
  refine ⟨C, hC, T₀, fun T hT v hv _ => ?_⟩
  exact hle T hT v ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2⟩


-- ============================================================================
-- Section 5: Trace asymptotic and bilinear form splitting (H2)
-- ============================================================================


end
end OMA_RZMeanSq

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R2_H2_R1_H3_R1.H1 :=
  OMA_RZMeanSq.h1
