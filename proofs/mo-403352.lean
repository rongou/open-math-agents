import OMAStatements.S_mo_403352
import Mathlib
open OMA.S_mo_403352
open MeasureTheory Filter Topology Set

namespace MO403352

noncomputable def A (d : ℕ) : ℝ := ((d : ℝ)-2)/(2*Real.pi*(d : ℝ))

noncomputable def R (a x : ℝ) : ℝ := (max 0 x)^a

lemma R_cont (a : ℝ) (ha : 0 ≤ a) : Continuous (R a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((continuous_const.max continuous_id).continuousAt).rpow_const (Or.inr ha)

lemma R_deriv (a x : ℝ) (ha : 1 < a) :
    HasDerivAt (R a) (a * R (a-1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [R, max_eq_left hx.le, Real.zero_rpow (by linarith : a-1 ≠ 0), mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [R, max_eq_left (le_of_lt (show y < 0 from hy)), Real.zero_rpow (by linarith : a ≠ 0)]
  · have ha' : 0 < a-1 := by linarith
    have hz : R (a-1) 0 = 0 := by simp [R, Real.zero_rpow ha'.ne']
    rw [hz, mul_zero, hasDerivAt_iff_tendsto_slope]
    have he : slope (R a) 0 = R (a-1) := by
      funext y
      simp only [slope_def_field, sub_zero, R, max_self, Real.zero_rpow (by linarith : a ≠ 0)]
      by_cases hy : 0 < y
      · rw [max_eq_right hy.le, Real.rpow_sub hy, Real.rpow_one]
      · simp [max_eq_left (le_of_not_gt hy), Real.zero_rpow (by linarith : a ≠ 0),
          Real.zero_rpow ha'.ne']
    rw [he]
    have ht := ((R_cont _ ha'.le).continuousAt : ContinuousAt (R (a-1)) 0).tendsto
    rw [hz] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · have hd := Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inl hx.ne')
    rw [R, max_eq_right hx.le]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact congrArg (fun t : ℝ => t^a) (max_eq_right (le_of_lt (show 0 < y from hy)))

lemma weight_eq (d : ℕ) (c u : ℝ) (hd : c < (d : ℝ)) (hd' : 0 < (d : ℝ)) :
    weight d c u = R (((d : ℝ)-c)/2) (1-u/d) := by
  by_cases hu : u < (d : ℝ)
  · rw [weight, if_pos hu, R, max_eq_right]
    exact sub_nonneg.mpr (by (apply (div_le_iff₀ hd').2); linarith)
  · rw [weight, if_neg hu, R, max_eq_left, Real.zero_rpow (by linarith : ((d : ℝ)-c)/2 ≠ 0)]
    exact sub_nonpos.mpr (by (apply (le_div_iff₀ hd').2); linarith)

lemma weight_bound (d : ℕ) (c u : ℝ) (hc : 0 ≤ c) (_hu : 0 ≤ u)
    (hd : c < (d : ℝ)) :
    0 ≤ weight d c u ∧ weight d c u ≤ Real.exp (c/2) * Real.exp (-u/2) := by
  have hd' : 0 < (d : ℝ) := hc.trans_lt hd
  unfold weight
  split_ifs with h
  · have hb : 0 ≤ 1-u/(d : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hd').2 (by linarith))
    refine ⟨Real.rpow_nonneg hb _, ?_⟩
    calc
      _ ≤ (Real.exp (-u/(d : ℝ))) ^ (((d : ℝ)-c)/2) :=
        Real.rpow_le_rpow hb (by simpa only [sub_eq_add_neg, neg_div, add_comm] using
          (Real.add_one_le_exp (-u/(d : ℝ)))) (by linarith)
      _ = Real.exp ((-u/(d : ℝ))*(((d : ℝ)-c)/2)) := by rw [Real.exp_mul]
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have huc : u*c ≤ (d : ℝ)*c := mul_le_mul_of_nonneg_right (le_of_lt h) hc
        apply (le_of_eq (show (-u/(d : ℝ))*(((d : ℝ)-c)/2) =
          (-u*(d : ℝ)+u*c)/(2*(d : ℝ)) by field_simp; ring)).trans
        apply (div_le_iff₀ (by positivity : 0 < 2*(d : ℝ))).2
        nlinarith
  · exact ⟨le_rfl, by positivity⟩

lemma cast_limit : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

lemma eventually_cast_gt (c : ℝ) : ∀ᶠ n : ℕ in atTop, c < (n : ℝ) :=
  cast_limit.eventually (eventually_gt_atTop c)

lemma weight_limit (c u : ℝ) :
    Tendsto (fun d : ℕ => weight d c u) atTop (𝓝 (Real.exp (-u/2))) := by
  have hinv := tendsto_inv_atTop_zero.comp cast_limit
  have hdiv : ∀ v : ℝ, Tendsto (fun d : ℕ => v/(d : ℝ)) atTop (𝓝 0) := by
    intro v
    simpa [div_eq_mul_inv] using hinv.const_mul v
  have he : Tendsto (fun d : ℕ => (1-c/(d : ℝ))/2) atTop (𝓝 ((1:ℝ)/2)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (hdiv c)).div_const 2
  have ht := (Real.tendsto_one_add_div_pow_exp (-u)).rpow he
    (Or.inl (Real.exp_ne_zero _))
  rw [← Real.exp_mul] at ht
  rw [show -u * (1/2 : ℝ) = -u/2 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_cast_gt u, eventually_cast_gt 0] with d hu hd
  rw [weight, if_pos hu]
  have hb : 0 ≤ 1 + -u/(d : ℝ) := by
    rw [neg_div, ← sub_eq_add_neg]
    exact sub_nonneg.mpr ((div_le_iff₀ hd).2 (by linarith))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb, neg_div, ← sub_eq_add_neg]
  congr 1
  field_simp

lemma gauss_pos (x : ℝ) : 0 < gaussianDensity x := by
  unfold gaussianDensity
  positivity

lemma gauss_prod (x y : ℝ) :
    gaussianDensity x * gaussianDensity y = Real.exp (-(x^2+y^2)/2)/(2*Real.pi) := by
  rw [gaussianDensity, gaussianDensity, div_mul_div_comm, ← Real.exp_add,
    ← sq, Real.sq_sqrt (by positivity)]
  congr 2
  ring

lemma gauss_moment (n : ℕ) : Integrable (fun x : ℝ => x^n * gaussianDensity x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
    (s := (n : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))
  have he := h.div_const (Real.sqrt (2*Real.pi))
  convert he using 1
  funext x
  rw [gaussianDensity, mul_div_assoc, Real.rpow_natCast]
  congr 3
  ring

lemma gauss_meas : Measurable gaussianDensity := by unfold gaussianDensity; fun_prop

lemma gauss_integrable : Integrable gaussianDensity := by
  simpa using gauss_moment 0

lemma h_gauss {h : ℝ → ℝ} (hm : Measurable h)
    (hi : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Integrable (fun x => h x * gaussianDensity x) := by
  apply (hi.add gauss_integrable).mono' (hm.mul gauss_meas).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖h x * gaussianDensity x‖ ≤ h x^2 * gaussianDensity x + gaussianDensity x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos x)]
  calc
    _ ≤ (h x^2+1) * gaussianDensity x := by
      apply mul_le_mul_of_nonneg_right _ (gauss_pos x).le
      nlinarith [sq_abs (h x), sq_nonneg (|h x|-1)]
    _ = _ := by ring

lemma xh_gauss {h : ℝ → ℝ} (hm : Measurable h)
    (hi : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Integrable (fun x => x * h x * gaussianDensity x) := by
  apply (hi.add (gauss_moment 2)).mono'
    ((measurable_id.mul hm).mul gauss_meas).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖x*h x*gaussianDensity x‖ ≤ h x^2 * gaussianDensity x + x^2 * gaussianDensity x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos x)]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (gauss_pos x).le
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|h x|), sq_abs x, sq_abs (h x), abs_nonneg x, abs_nonneg (h x)]

lemma ratio_limit (c : ℝ) :
    Tendsto (fun d : ℕ => ((d : ℝ)-c)/(d : ℝ)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_inv_atTop_zero.comp cast_limit).const_mul c)
  simp only [mul_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_cast_gt 0] with d hd
  change 1-c*(d : ℝ)⁻¹ = ((d : ℝ)-c)/d
  field_simp

lemma ratio_bounds (d : ℕ) (c : ℝ) (hc : 0 ≤ c) (hd : c < (d : ℝ)) :
    0 ≤ ((d : ℝ)-c)/d ∧ ((d : ℝ)-c)/d ≤ 1 := by
  have hp := hc.trans_lt hd
  exact ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).2 (by linarith)⟩

lemma kernel_zero (d : ℕ) (hd : 4 < (d : ℝ)) (x y : ℝ) :
    kernel d 0 x y = (((d : ℝ)-2)/d)/(2*Real.pi) * weight d 4 (x^2+y^2) := by
  rw [weight_eq _ _ _ hd (by linarith)]
  simp [kernel, R, div_div, mul_comm, mul_left_comm]

lemma limit_integral (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun x => f x * gaussianDensity x))
    (hgi : Integrable (fun x => g x * gaussianDensity x))
    (c : ℝ) (hc : 0 ≤ c) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 1))
    (hb' : ∀ᶠ d in atTop, 0 ≤ b d ∧ b d ≤ 1) :
    Tendsto (fun d : ℕ => ∫ p : ℝ×ℝ,
      f p.1 * g p.2 * (b d / (2*Real.pi) * weight d c (p.1^2+p.2^2))) atTop
      (𝓝 ((∫ x, f x * gaussianDensity x) * ∫ x, g x * gaussianDensity x)) := by
  rw [← integral_prod_mul]
  change Tendsto _ _ (𝓝 (∫ p : ℝ×ℝ,
    (f p.1 * gaussianDensity p.1) * (g p.2 * gaussianDensity p.2)))
  have hp : 0 < 2*Real.pi := by positivity
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ×ℝ => Real.exp (c/2) *
      ‖(f p.1 * gaussianDensity p.1) * (g p.2 * gaussianDensity p.2)‖)
  · filter_upwards [eventually_cast_gt c] with d hd
    have hm : Measurable (fun p : ℝ×ℝ => weight d c (p.1^2+p.2^2)) := by
      simp only [weight_eq _ _ _ hd (hc.trans_lt hd)]
      exact (R_cont _ (by linarith)).measurable.comp (by fun_prop)
    exact (((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul
      (measurable_const.mul hm)).aestronglyMeasurable
  · filter_upwards [eventually_cast_gt c, hb'] with d hd hbd
    apply Eventually.of_forall
    intro p
    have hw := weight_bound d c (p.1^2+p.2^2) hc (by positivity) hd
    rw [mul_mul_mul_comm (f p.1) (gaussianDensity p.1), gauss_prod]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1,
      abs_of_nonneg (div_nonneg hbd.1 hp.le),
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le hp.le)]
    calc
      _ ≤ |f p.1| * |g p.2| * (1 / (2*Real.pi) *
          (Real.exp (c/2) * Real.exp (-(p.1^2+p.2^2)/2))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul ((div_le_div_iff_of_pos_right hp).2 hbd.2) hw.2 hw.1 (by positivity))
          (by positivity)
      _ = _ := by ring
  · exact (hfi.mul_prod hgi).norm.const_mul _
  · apply Eventually.of_forall
    intro p
    have ht := ((hb.div_const (2*Real.pi)).mul
      (weight_limit c (p.1^2+p.2^2))).const_mul (f p.1*g p.2)
    rw [mul_mul_mul_comm (f p.1) (gaussianDensity p.1), gauss_prod]
    convert ht using 2
    ring

noncomputable def den (q : ℝ) := 1-q^2
noncomputable def num (q : ℝ) (p : ℝ×ℝ) := p.1^2-2*q*p.1*p.2+p.2^2
noncomputable def Z (d : ℕ) (q : ℝ) (p : ℝ×ℝ) :=
  1 - num q p / ((d : ℝ)*den q)
noncomputable def Z' (d : ℕ) (q : ℝ) (p : ℝ×ℝ) :=
  -((-2*p.1*p.2*((d : ℝ)*den q) - num q p*((d : ℝ)*(-2*q))) /
    ((d : ℝ)*den q)^2)
noncomputable def K' (d : ℕ) (q : ℝ) (p : ℝ×ℝ) :=
  A d * (((-1/2 : ℝ) * den q ^ (-1/2-1 : ℝ) * (-2*q)) *
    R (((d : ℝ)-4)/2) (Z d q p) +
    den q ^ (-1/2 : ℝ) *
      ((((d : ℝ)-4)/2) * R (((d : ℝ)-4)/2-1) (Z d q p) * Z' d q p))

lemma den_pos {q : ℝ} (hq : |q| ≤ 1/2) : 0 < den q := by
  obtain ⟨h1,h2⟩ := abs_le.mp hq
  unfold den
  nlinarith [mul_nonneg (show 0 ≤ 1/2-q by linarith) (show 0 ≤ 1/2+q by linarith)]

lemma kernel_form (d : ℕ) (q : ℝ) (p : ℝ×ℝ) (hq : 0 ≤ den q) :
    kernel d q p.1 p.2 = A d * den q ^ (-1/2 : ℝ) * R (((d : ℝ)-4)/2) (Z d q p) := by
  unfold kernel A R Z num den at *
  rw [Real.sqrt_eq_rpow, show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma kernel_deriv (d : ℕ) (hd : 8 ≤ (d : ℝ)) (q : ℝ) (p : ℝ×ℝ)
    (hq : |q| < 1/2) :
    HasDerivAt (fun t => kernel d t p.1 p.2) (K' d q p) q := by
  have hp := den_pos hq.le
  have hden : HasDerivAt den (-2*q) q := by
    unfold den
    convert (hasDerivAt_const q (1:ℝ)).sub ((hasDerivAt_id q).pow 2) using 1 <;> first | rfl | norm_num
  have hnum : HasDerivAt (fun t => num t p) (-2*p.1*p.2) q := by
    unfold num
    convert (((hasDerivAt_const q (p.1^2)).sub
      ((((hasDerivAt_id q).const_mul (2:ℝ)).mul_const p.1).mul_const p.2)).add
      (hasDerivAt_const q (p.2^2))) using 1 <;> first | rfl | ring
  have hz : HasDerivAt (fun t => Z d t p) (Z' d q p) q := by
    unfold Z Z'
    convert (hasDerivAt_const q (1:ℝ)).sub
      (hnum.div (hden.const_mul (d : ℝ)) (by positivity)) using 1 <;>
      first | rfl | ring
  have hr := (R_deriv (((d : ℝ)-4)/2) (Z d q p) (by linarith)).comp q hz
  have hdenr := (Real.hasDerivAt_rpow_const (p := (-1/2 : ℝ))
    (Or.inl hp.ne')).comp q hden
  have hh := (hdenr.mul hr).const_mul (A d)
  apply (show HasDerivAt (fun t => A d * den t ^ (-1/2 : ℝ) *
      R (((d : ℝ)-4)/2) (Z d t p)) (K' d q p) q by
    convert hh using 1 <;> first | rfl | (simp [Function.comp_def]; ring)).congr_of_eventuallyEq
  have hn : ∀ᶠ t : ℝ in 𝓝 q, |t| < 1/2 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hq
  filter_upwards [hn] with t ht
  exact kernel_form d t p (den_pos ht.le).le

lemma K'_zero (d : ℕ) (hd : 8 ≤ (d : ℝ)) (p : ℝ×ℝ) :
    K' d 0 p = A d * (((d : ℝ)-4)/d) * p.1*p.2 * weight d 6 (p.1^2+p.2^2) := by
  rw [weight_eq _ _ _ (by linarith : 6 < (d : ℝ)) (by linarith)]
  unfold K' Z' Z num den
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, mul_zero, zero_mul,
    Real.one_rpow, mul_one, one_mul, zero_add]
  rw [show ((d : ℝ)-4)/2-1 = ((d : ℝ)-6)/2 by ring]
  field_simp

lemma support_Z (d : ℕ) (hd : 8 ≤ (d : ℝ)) (q : ℝ) (p : ℝ×ℝ)
    (hq : |q| ≤ 1/2) (hr : 2*(d : ℝ) < p.1^2+p.2^2) : Z d q p ≤ 0 := by
  have hp := den_pos hq
  have hxy : 2*q*p.1*p.2 ≤ (p.1^2+p.2^2)/2 := by
    calc
      _ ≤ |2*q*p.1*p.2| := le_abs_self _
      _ ≤ |p.1| * |p.2| := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        have hh : 2*|q| ≤ 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh (abs_nonneg p.1)) (abs_nonneg p.2)]
      _ ≤ _ := by nlinarith [sq_nonneg (|p.1|-|p.2|), sq_abs p.1, sq_abs p.2]
  have hden : (d : ℝ)*den q ≤ (d : ℝ) := by
    unfold den
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) by linarith) (sq_nonneg q)]
  unfold Z
  apply sub_nonpos.mpr
  apply (le_div_iff₀ (by positivity : 0 < (d : ℝ)*den q)).2
  unfold num
  linarith

lemma continuous_K' (d : ℕ) (hd : 8 ≤ (d : ℝ)) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => ‖K' d z.1 z.2‖)
      (Icc (-(1/2) : ℝ) (1/2) ×ˢ (Icc (-(d : ℝ)) d ×ˢ Icc (-(d : ℝ)) d)) := by
  intro z hz
  have hp : 0 < den z.1 := den_pos (abs_le.mpr hz.1)
  have hc : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => den z.1) z := by unfold den; fun_prop
  have hn : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => num z.1 z.2) z := by unfold num; fun_prop
  have hdc : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => (d : ℝ)*den z.1) z :=
    continuousAt_const.mul hc
  have hz0 : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => Z d z.1 z.2) z :=
    continuousAt_const.sub (hn.div hdc (by positivity))
  have hz1 : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => Z' d z.1 z.2) z := by
    unfold Z'
    exact ContinuousAt.neg ((by fun_prop : ContinuousAt
      (fun z : ℝ × (ℝ × ℝ) => -2*z.2.1*z.2.2*((d : ℝ)*den z.1) -
        num z.1 z.2*((d : ℝ)*(-2*z.1))) z).div (hdc.pow 2) (by positivity))
  have h1 := hc.rpow_const (p := (-1/2-1 : ℝ)) (Or.inl hp.ne')
  have h2 := hc.rpow_const (p := (-1/2 : ℝ)) (Or.inl hp.ne')
  have h3 := ((R_cont (((d : ℝ)-4)/2) (by linarith)).continuousAt).comp hz0
  have h4 := ((R_cont (((d : ℝ)-4)/2-1) (by linarith)).continuousAt).comp hz0
  apply ContinuousAt.continuousWithinAt
  unfold K'
  exact (continuousAt_const.mul ((((continuousAt_const.mul h1).mul (by fun_prop)).mul h3).add
    (h2.mul ((continuousAt_const.mul h4).mul hz1)))).norm

lemma K'_bound (d : ℕ) (hd : 8 ≤ (d : ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ, |q| ≤ 1/2 → ∀ p : ℝ×ℝ,
      ‖K' d q p‖ ≤ M * (gaussianDensity p.1 * gaussianDensity p.2) := by
  have hc : IsCompact
      (Icc (-(1/2) : ℝ) (1/2) ×ˢ (Icc (-(d : ℝ)) d ×ˢ Icc (-(d : ℝ)) d)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨m, hm⟩ := hc.bddAbove_image (continuous_K' d hd)
  let M := max 0 m * (2*Real.pi) * Real.exp (d : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro q hq p
  by_cases hr : p.1^2+p.2^2 ≤ 2*(d : ℝ)
  · have hs (x : ℝ) (hx : x^2 ≤ 2*(d : ℝ)) : x ∈ Icc (-(d : ℝ)) d := by
      apply abs_le.mp
      by_contra hn
      have hh : (d : ℝ) < |x| := lt_of_not_ge hn
      nlinarith [sq_abs x, sq_nonneg ((d : ℝ)-2),
        mul_pos (sub_pos.mpr hh) (show 0 < |x|+(d : ℝ) by linarith)]
    have hk : ‖K' d q p‖ ≤ max 0 m := by
      apply le_trans (hm _) (le_max_right _ _)
      refine ⟨(q,p), ⟨abs_le.mp hq, hs _ ?_, hs _ ?_⟩, rfl⟩
      · nlinarith [sq_nonneg p.2]
      · nlinarith [sq_nonneg p.1]
    refine hk.trans ?_
    have he : 1 ≤ Real.exp ((d : ℝ) + (-(p.1^2+p.2^2)/2)) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      linarith
    have H := mul_le_mul_of_nonneg_left he (le_max_left (0:ℝ) m)
    rw [Real.exp_add, mul_one] at H
    rw [gauss_prod]
    dsimp [M]
    calc
      _ ≤ max 0 m * (Real.exp (d : ℝ) * Real.exp (-(p.1^2+p.2^2)/2)) := H
      _ = _ := by field_simp
  · have hz := support_Z d hd q p hq (lt_of_not_ge hr)
    simp [K', R, max_eq_left hz, Real.zero_rpow (by linarith : ((d : ℝ)-4)/2 ≠ 0),
      Real.zero_rpow (by linarith : ((d : ℝ)-4)/2-1 ≠ 0)]
    exact mul_nonneg hM (mul_nonneg (gauss_pos _).le (gauss_pos _).le)

lemma kernel_meas (d : ℕ) (hd : 8 ≤ (d : ℝ)) (q : ℝ) :
    Measurable (fun p : ℝ×ℝ => kernel d q p.1 p.2) := by
  change Measurable (fun p : ℝ×ℝ =>
    (((d : ℝ)-2)/(2*Real.pi*(d : ℝ)*Real.sqrt (1-q^2))) *
      R (((d : ℝ)-4)/2) (Z d q p))
  exact measurable_const.mul ((R_cont _ (by linarith)).measurable.comp
    (by unfold Z num den; fun_prop))

lemma correlation_deriv (h : ℝ → ℝ) (hm : Measurable h)
    (hi : Integrable (fun x => h x * gaussianDensity x))
    (d : ℕ) (hd : 8 ≤ d) :
    HasDerivAt (correlation d h)
      (∫ p : ℝ×ℝ, h p.1 * h p.2 * (A d * (((d : ℝ)-4)/d) *
        p.1*p.2 * weight d 6 (p.1^2+p.2^2))) 0 := by
  have hd' : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := ratio_bounds d 2 (by norm_num) (by linarith)
  have hK := kernel_zero d (by linarith)
  have hp : 0 < 2*Real.pi := by positivity
  let G := fun p : ℝ×ℝ => (h p.1 * gaussianDensity p.1) * (h p.2 * gaussianDensity p.2)
  have hG : Integrable G := hi.mul_prod hi
  let F := fun q (p : ℝ×ℝ) => h p.1 * h p.2 * kernel d q p.1 p.2
  have hF (q : ℝ) : Measurable (F q) :=
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).mul (kernel_meas d hd' q)
  have hi0 : Integrable (F 0) := by
    apply (hG.norm.const_mul (Real.exp 2)).mono' (hF 0).aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    have hw := weight_bound d 4 (p.1^2+p.2^2) (by norm_num) (by positivity) (by linarith)
    dsimp [F, G]
    rw [hK, mul_mul_mul_comm (h p.1) (gaussianDensity p.1), gauss_prod]
    simp only [abs_mul, abs_of_nonneg hw.1,
      abs_of_nonneg (div_nonneg hr.1 hp.le),
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le hp.le)]
    calc
      _ ≤ |h p.1| * |h p.2| * (1 / (2*Real.pi) *
          (Real.exp (4/2) * Real.exp (-(p.1^2+p.2^2)/2))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul ((div_le_div_iff_of_pos_right hp).2 hr.2) hw.2 hw.1 (by positivity))
          (by positivity)
      _ = _ := by norm_num <;> ring
  obtain ⟨M, hM, hb⟩ := K'_bound d hd'
  have hn : {q : ℝ | |q| < 1/2} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  let F' := fun q (p : ℝ×ℝ) => h p.1 * h p.2 * K' d q p
  have hm' : AEStronglyMeasurable (F' 0) := by
    apply Measurable.aestronglyMeasurable
    have hw : Measurable (fun p : ℝ×ℝ => weight d 6 (p.1^2+p.2^2)) := by
      simp only [weight_eq _ _ _ (by linarith : 6 < (d : ℝ)) (by linarith : 0 < (d : ℝ))]
      exact (R_cont _ (by linarith)).measurable.comp (by fun_prop)
    dsimp only [F']
    simp only [K'_zero d hd']
    exact ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).mul
      (((measurable_const.mul measurable_fst).mul measurable_snd).mul hw)
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun p => M * ‖G p‖) hn (Eventually.of_forall fun q => (hF q).aestronglyMeasurable)
    hi0 (F' := F') hm'
    (Eventually.of_forall fun p q hq => by
      have hbq := hb q (le_of_lt (show |q| < 1/2 from hq)) p
      dsimp [F', G]
      change ‖h p.1*h p.2*K' d q p‖ ≤
        M * ‖(h p.1*gaussianDensity p.1)*(h p.2*gaussianDensity p.2)‖
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (gauss_pos p.1),
        abs_of_pos (gauss_pos p.2)]
      rw [Real.norm_eq_abs] at hbq
      calc
        _ ≤ (|h p.1| * |h p.2|) * (M*(gaussianDensity p.1*gaussianDensity p.2)) :=
          mul_le_mul_of_nonneg_left hbq (by positivity)
        _ = _ := by ring)
    (hG.norm.const_mul M)
    (Eventually.of_forall fun p q hq => (kernel_deriv d hd' q p hq).const_mul
      (h p.1*h p.2))).2
  simp only [F', K'_zero d hd'] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [hn] with q hq
  obtain ⟨h1,h2⟩ := abs_lt.mp (show |q| < 1/2 from hq)
  have hq1 : q ≠ 1 := by linarith
  have hq2 : q ≠ -1 := by linarith
  simp [correlation, hq1, hq2, spherical, F]

end MO403352

open MO403352

theorem OMA.solution : type_of% @OMA.S_mo_403352.main := by
  intro h hm hi
  have hh := h_gauss hm hi
  have hxh := xh_gauss hm hi
  have hder := correlation_deriv h hm hh
  have hratio (c : ℝ) (hc : 0 ≤ c) :
      ∀ᶠ d : ℕ in atTop, 0 ≤ ((d : ℝ)-c)/d ∧ ((d : ℝ)-c)/d ≤ 1 :=
    (eventually_cast_gt c).mono fun d hd => ratio_bounds d c hc hd
  refine ⟨hder, ?_, ?_, ?_⟩
  · have H := limit_integral h h hm hm hh hh 4 (by norm_num) _
      (ratio_limit 2) (hratio 2 (by norm_num))
    rw [pow_two]
    apply H.congr'
    filter_upwards [eventually_cast_gt 4] with d hd
    simp [correlation, spherical, kernel_zero d hd]
  · have hb := (ratio_limit 2).mul (ratio_limit 4)
    simp only [one_mul] at hb
    have hc : ∀ᶠ d : ℕ in atTop,
        0 ≤ ((d : ℝ)-2)/d * (((d : ℝ)-4)/d) ∧
        ((d : ℝ)-2)/d * (((d : ℝ)-4)/d) ≤ 1 := by
      filter_upwards [hratio 2 (by norm_num), hratio 4 (by norm_num)] with d h2 h4
      exact ⟨mul_nonneg h2.1 h4.1, mul_le_one₀ h2.2 h4.1 h4.2⟩
    have hm' : Measurable (fun x : ℝ => x * h x) := measurable_id.mul hm
    have H := limit_integral _ _ hm' hm' hxh hxh 6 (by norm_num) _ hb hc
    rw [pow_two]
    apply H.congr'
    filter_upwards [eventually_ge_atTop (8:ℕ)] with d hd
    rw [(hder d hd).deriv]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    simp only [A, div_eq_mul_inv, mul_inv_rev]
    ring
  · have H := limit_integral (fun x => h x ^ 2) (fun _ => 1) (hm.pow_const 2)
      measurable_const hi (by simpa using gauss_integrable) 4 (by norm_num) _
      (ratio_limit 2) (hratio 2 (by norm_num))
    have hg : (∫ x, gaussianDensity x) = 1 := by
      unfold gaussianDensity
      rw [integral_div]
      have he : (fun x : ℝ => Real.exp (-x^2/2)) =
          fun x => Real.exp (-(1/2)*x^2) := by
        funext x
        congr 1
        ring
      rw [he, integral_gaussian]
      have hp : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
      rw [show Real.pi / (1/2 : ℝ) = 2*Real.pi by ring, div_self hp]
    simp only [one_mul, hg, mul_one] at H
    apply H.congr'
    filter_upwards [eventually_cast_gt 4] with d hd
    simp [correlation, sphericalDiagonal, kernel_zero d hd]
