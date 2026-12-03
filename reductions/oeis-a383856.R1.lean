import OMAStatements.S_oeis_a383856

/-!
Source: https://oeis.org/A383856

The six maximizing-dimension questions reduce to the dimensions below 64.
On passing to polar coordinates, the integrand is a function of direction.
It is bounded by the exponential of the negative scaled one-norm. A tangent
bound in the radial coordinate compares this exponential to a separable
Gaussian integral. This gives an explicit uniform upper bound in the tail.
-/

open scoped BigOperators
open MeasureTheory Set Metric

namespace OMA.R_oeis_a383856_R1

/-- A polar change of variables with an integrand depending on both coordinates. -/
theorem radial_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (H : E → ℝ → ℝ) :
    (∫ x, H (‖x‖⁻¹ • x) ‖x‖ ∂μ) =
      ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), H p.1 p.2 ∂μ.toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
  calc
    _ = ∫ x : ({(0 : E)}ᶜ : Set E), H (‖x.1‖⁻¹ • x.1) ‖x.1‖ ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl
        (fun x => H (‖x‖⁻¹ • x) ‖x‖), restrict_compl_singleton]
    _ = _ := by
      simpa only [Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe] using
        μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _)
          (fun x : sphere (0 : E) 1 × Ioi (0 : ℝ) => H x.1 x.2)

private theorem radial_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (F : E → ℝ) (g : ℝ → ℝ) :
    (∫ x, F (‖x‖⁻¹ • x) * g ‖x‖ ∂μ) =
      (∫ y : sphere (0 : E) 1, F y ∂μ.toSphere) *
      (∫ t : Ioi (0 : ℝ), g t ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
  rw [radial_product μ (fun y t => F y * g t)]
  exact integral_prod_mul (fun x : sphere (0 : E) 1 => F x) (fun t : Ioi (0 : ℝ) => g t)

/-- A direction-only function has the same normalized ball average as its
normalized spherical average, for any finite-dimensional normed real space. -/
theorem normalized_ball_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (F : E → ℝ) :
    (∫ x in ball (0 : E) 1, F (‖x‖⁻¹ • x) ∂μ) / (μ (ball 0 1)).toReal =
      (∫ y : sphere (0 : E) 1, F y ∂μ.toSphere) / (μ.toSphere univ).toReal := by
  let g : ℝ → ℝ := (Iio 1).indicator fun _ => 1
  have heq : (ball (0 : E) 1).indicator (fun x => F (‖x‖⁻¹ • x)) =
      fun x => F (‖x‖⁻¹ • x) * g ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ < 1 <;> simp [g, hx]
  have hν : (∫ t : Ioi (0 : ℝ), g t ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) =
      1 / Module.finrank ℝ E := by
    have heqg : (fun t : Ioi (0 : ℝ) => g t) =
        (Iio (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ))).indicator (fun _ => (1 : ℝ)) := by
      funext t
      have ht' : t < (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ)) ↔ (t : ℝ) < 1 := Iff.rfl
      by_cases ht : (t : ℝ) < 1 <;> simp [g, ht, ht']
    rw [heqg, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.volumeIoiPow_apply_Iio, ENNReal.toReal_ofReal (by positivity)]
    rw [one_pow]
    congr 1
    exact_mod_cast Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E))
  rw [← integral_indicator measurableSet_ball, heq, radial_factor μ F g, hν,
    ← measureReal_def, ← measureReal_def, Measure.toSphere_real_apply_univ]
  ring

theorem product_le_exp {ι : Type*} [Fintype ι] (u : ι → ℝ) (L : ℝ) :
    (∏ i, max 0 (1 - L * |u i|)) ≤ Real.exp (-L * ∑ i, |u i|) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => le_max_left ..) (fun i _ => ?_)
  apply max_le (Real.exp_pos _).le
  simpa only [neg_mul, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(L * |u i|))

/-- A tangent bound in the radial coordinate whose correction integrates to
zero for any law with second moment d. -/
theorem radial_exp_bound {d t r : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    Real.exp (-t * r) ≥
      Real.exp (-t * Real.sqrt d) * (1 + (t / (2 * Real.sqrt d)) * (d-r^2)) := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hs2 := Real.sq_sqrt hd.le
  have he : (t / (2 * Real.sqrt d)) * (d-r^2) ≤ t * (Real.sqrt d-r) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt d)]
    nlinarith [mul_nonneg ht (sq_nonneg (Real.sqrt d-r))]
  calc
    _ = Real.exp (-t * Real.sqrt d) * Real.exp (t * (Real.sqrt d-r)) := by
      rw [← Real.exp_add]
      ring_nf
    _ ≥ Real.exp (-t * Real.sqrt d) * (1 + (t / (2 * Real.sqrt d)) * (d-r^2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have h := Real.add_one_le_exp (t * (Real.sqrt d - r))
      linarith

theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x^2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t^2 / 2 - Real.exp (-t)
  have hD (t : ℝ) : HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    have hid := hasDerivAt_id t
    have hc := hasDerivAt_const t (1 : ℝ)
    have he := hid.neg.exp
    have h := ((hc.sub hid).add ((hid.pow 2).div_const 2)).sub he
    have h' : HasDerivAt f (0 - 1 + 2 * t ^ (2 - 1 : ℕ) * 1 / 2 -
        Real.exp (-t) * (-1)) t := h
    convert h' using 1
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (show Continuous f by unfold f; fun_prop).continuousOn
    · exact fun t _ => (hD t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hD t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have he := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simpa [f] using he

theorem radial_measure_integral (n : ℕ) (g : ℝ → ℝ) :
    (∫ t : Ioi (0 : ℝ), g t ∂Measure.volumeIoiPow n) =
      ∫ t in Ioi (0 : ℝ), t^n * g t := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
      integral_subtype_comap measurableSet_Ioi (fun t => Real.toNNReal (t^n) • g t)]
  · refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem radial_second_moment (n : ℕ) :
    (∫ t : Ioi (0 : ℝ), (t : ℝ)^2 * Real.exp (-(1/2) * (t : ℝ)^2) ∂Measure.volumeIoiPow n) =
      ((n : ℝ) + 1) * (∫ t : Ioi (0 : ℝ), Real.exp (-(1/2) * (t : ℝ)^2) ∂Measure.volumeIoiPow n) := by
  rw [radial_measure_integral n (fun t => t^2 * Real.exp (-(1/2) * t^2)),
    radial_measure_integral n (fun t => Real.exp (-(1/2) * t^2))]
  simp_rw [← mul_assoc, ← pow_add,
    ← Real.rpow_natCast _ (n+2), ← Real.rpow_natCast _ n, ← Real.rpow_natCast _ 2]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by exact neg_one_lt_zero.trans_le (Nat.cast_nonneg _) : -1 < ((n+2 : ℕ) : ℝ))
      (by norm_num : 0 < (1/2 : ℝ)),
      integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by exact neg_one_lt_zero.trans_le (Nat.cast_nonneg _) : -1 < (n : ℝ))
      (by norm_num : 0 < (1/2 : ℝ))]
  push_cast
  rw [show -((n : ℝ) + 2 + 1)/2 = -((n : ℝ)+1)/2 + (-1) by ring,
      Real.rpow_add (by norm_num : 0 < (1/2 : ℝ)), Real.rpow_neg_one,
      show ((n : ℝ)+2+1)/2 = ((n : ℝ)+1)/2 + 1 by ring,
      Real.Gamma_add_one (by positivity : ((n : ℝ)+1)/2 ≠ 0)]
  norm_num
  ring

theorem radial_weight_integrable (n k : ℕ) :
    Integrable (fun t : Ioi (0 : ℝ) => (t : ℝ)^k * Real.exp (-(1/2) * (t : ℝ)^2))
      (Measure.volumeIoiPow n) := by
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul']
  · change Integrable ((fun t : ℝ => (ENNReal.ofReal (t^n)).toReal •
        (t^k * Real.exp (-(1/2)*t^2))) ∘ (Subtype.val : Ioi (0 : ℝ) → ℝ))
        (Measure.comap Subtype.val volume)
    rw [← integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    apply (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2 : ℝ))
      (neg_one_lt_zero.trans_le (Nat.cast_nonneg (n+k)))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [ENNReal.toReal_ofReal (pow_nonneg ht.out.le _), smul_eq_mul, Real.rpow_natCast, pow_add, mul_assoc]
  · exact (measurable_subtype_coe.pow_const _).ennreal_ofReal
  · simp

theorem radial_average_bound (n : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    Real.exp (-k * Real.sqrt ((n : ℝ)+1)) *
        (∫ r : Ioi (0 : ℝ), Real.exp (-(1/2) * (r : ℝ)^2) ∂Measure.volumeIoiPow n) ≤
      ∫ r : Ioi (0 : ℝ), Real.exp (-k * r) * Real.exp (-(1/2) * (r : ℝ)^2)
        ∂Measure.volumeIoiPow n := by
  let μ := Measure.volumeIoiPow n
  let g := fun r : Ioi (0 : ℝ) => Real.exp (-(1/2) * (r : ℝ)^2)
  let a := Real.exp (-k * Real.sqrt ((n : ℝ)+1))
  let b := k / (2 * Real.sqrt ((n : ℝ)+1))
  have ig : Integrable g μ := by simpa [μ, g] using radial_weight_integrable n 0
  have ig₂ : Integrable (fun r : Ioi (0 : ℝ) => (r : ℝ)^2 * g r) μ :=
    radial_weight_integrable n 2
  have hsplit :
      (∫ r : Ioi (0 : ℝ), a * (1 + b * (((n : ℝ)+1)-(r : ℝ)^2)) * g r ∂μ) = a * ∫ r, g r ∂μ := by
    have he : (fun r : Ioi (0 : ℝ) => a * (1 + b * (((n : ℝ)+1)-(r : ℝ)^2)) * g r) =
        fun r => (a*(1+b*((n : ℝ)+1)))*g r - (a*b)*((r : ℝ)^2*g r) := by
      funext r
      ring
    rw [he, integral_sub (ig.const_mul _) (ig₂.const_mul _), integral_const_mul,
      integral_const_mul, show (∫ r : Ioi (0 : ℝ), (r : ℝ)^2 * g r ∂μ) =
        ((n : ℝ)+1) * ∫ r, g r ∂μ from radial_second_moment n]
    ring
  change a * (∫ r, g r ∂μ) ≤ ∫ r : Ioi (0 : ℝ), Real.exp (-k * r) * g r ∂μ
  rw [← hsplit]
  apply integral_mono
  · apply ((ig.const_mul (a*(1+b*((n : ℝ)+1)))).sub (ig₂.const_mul (a*b))).congr
    filter_upwards with r
    simp only [Pi.sub_apply]
    ring
  · apply ig.mono'
    · exact (show Continuous (fun r : Ioi (0 : ℝ) => Real.exp (-k*r)*g r) by
        unfold g; fun_prop).aestronglyMeasurable
    · filter_upwards with r
      have he := Real.exp_le_one_iff.mpr (show -k * (r : ℝ) ≤ 0 by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) r.2.out.le)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) he
  · intro r
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact radial_exp_bound (by positivity) hk

private theorem abs_gaussian_moment (k : ℕ) :
    (∫ x : ℝ, |x|^k * Real.exp (-(1/2) * x^2)) =
      (1/2 : ℝ)^(-((k : ℝ)+1)/2) * Real.Gamma (((k : ℝ)+1)/2) := by
  have h := integral_comp_abs (f := fun x => x^k * Real.exp (-(1/2) * x^2))
  simp only [sq_abs] at h
  rw [h]
  simp_rw [← Real.rpow_natCast _ k, ← Real.rpow_natCast _ 2]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (neg_one_lt_zero.trans_le (Nat.cast_nonneg k))
    (by norm_num : 0 < (1/2 : ℝ))]
  ring

private theorem integrable_abs_gaussian_moment (k : ℕ) :
    Integrable (fun x : ℝ => |x|^k * Real.exp (-(1/2) * x^2)) := by
  have h : Integrable (fun x : ℝ => x^k * Real.exp (-(1/2) * x^2)) := by
    simpa [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2 : ℝ))
        (neg_one_lt_zero.trans_le (Nat.cast_nonneg k))
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_pos _).le] using h.norm

private theorem gaussian_zero_moment : (∫ x : ℝ, Real.exp (-(1/2) * x^2)) = Real.sqrt (2*Real.pi) := by
  rw [integral_gaussian]
  congr 1
  ring

private theorem gaussian_first_abs : (∫ x : ℝ, |x| * Real.exp (-(1/2) * x^2)) = 2 := by
  have h := abs_gaussian_moment 1
  norm_num [Real.rpow_neg_one] at h
  simpa [neg_mul] using h

private theorem gaussian_second_abs :
    (∫ x : ℝ, |x|^2 * Real.exp (-(1/2) * x^2)) = (∫ x : ℝ, Real.exp (-(1/2) * x^2)) := by
  have h0 : (∫ x : ℝ, Real.exp (-(1/2) * x^2)) =
        (1/2 : ℝ)^(-(1:ℝ)/2)*Real.Gamma (1/2) := by simpa using abs_gaussian_moment 0
  rw [abs_gaussian_moment 2, h0]
  norm_num only [Nat.cast_ofNat]
  rw [show -(3/2:ℝ) = -(1/2:ℝ) + (-1) by norm_num,
    Real.rpow_add (by norm_num : 0 < (1/2 : ℝ)), Real.rpow_neg_one,
    show (3/2:ℝ) = (1/2:ℝ)+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  ring

theorem gaussian_laplace_bound (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : ℝ, Real.exp (-t * |x|) * Real.exp (-(1/2) * x^2)) ≤
      Real.sqrt (2*Real.pi) * Real.exp (-(3/4)*t + t^2/2) := by
  let W := fun x : ℝ => Real.exp (-(1/2) * x^2)
  have i0 : Integrable W := integrable_exp_neg_mul_sq (by norm_num)
  have i1 : Integrable (fun x : ℝ => |x| * W x) := by
    simpa [W] using integrable_abs_gaussian_moment 1
  have i2 : Integrable (fun x : ℝ => |x|^2 * W x) := integrable_abs_gaussian_moment 2
  have hi : Integrable (fun x : ℝ => Real.exp (-t * |x|) * W x) := by
    apply i0.mono'
    · exact (show Continuous fun x : ℝ => Real.exp (-t * |x|) * W x by unfold W; fun_prop).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity)]
      apply mul_le_of_le_one_left (by positivity)
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (abs_nonneg _))
  have hpoint (x : ℝ) : Real.exp (-t * |x|) * W x ≤
      W x - t*(|x| * W x)+(t^2/2)*(|x|^2*W x) := by
    have h := mul_le_mul_of_nonneg_right (exp_neg_le_quadratic (mul_nonneg ht (abs_nonneg x)))
      (show 0 ≤ W x by positivity)
    calc
      _ ≤ (1 - t* |x| + (t* |x|)^2/2)*W x := by simpa only [neg_mul] using h
      _ = _ := by ring
  calc
    _ ≤ ∫ x : ℝ, W x - t*(|x| * W x)+(t^2/2)*(|x|^2*W x) :=
      integral_mono hi ((i0.sub (i1.const_mul _)).add (i2.const_mul _)) hpoint
    _ = Real.sqrt (2*Real.pi) - t*2 + (t^2/2)*Real.sqrt (2*Real.pi) := by
      change (∫ x : ℝ, (W - fun y => t*(|y| * W y)) x + (t^2/2)*(|x|^2*W x)) = _
      rw [integral_add (i0.sub (i1.const_mul _)) (i2.const_mul _)]
      simp only [Pi.sub_apply]
      rw [integral_sub i0 (i1.const_mul _), integral_const_mul, integral_const_mul]
      change (∫ x : ℝ, Real.exp (-(1/2)*x^2)) - t*(∫ x : ℝ, |x| *Real.exp (-(1/2)*x^2)) +
        (t^2/2)*(∫ x : ℝ, |x|^2*Real.exp (-(1/2)*x^2)) = _
      rw [gaussian_second_abs, gaussian_zero_moment, gaussian_first_abs]
    _ ≤ _ := by
      let a := Real.sqrt (2*Real.pi)
      have ah : a ≤ 8/3 := by
        have h := Real.pi_lt_d2
        have hs := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
        change Real.sqrt (2*Real.pi) ≤ _
        nlinarith [Real.sqrt_nonneg (2*Real.pi)]
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(3/4)*t+t^2/2))
        (show 0 ≤ a by positivity)
      change a - t * 2 + t^2/2*a ≤ _
      change _ ≤ a * _
      nlinarith [mul_nonneg ht (show 0 ≤ 8/3-a by linarith)]

theorem gaussian_product_integral (d : ℕ) (t : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-t * (∑ i, |x i|)) *
        Real.exp (-(1/2) * ‖x‖^2)) =
      (∫ x : ℝ, Real.exp (-t * |x|) * Real.exp (-(1/2) * x^2))^d := by
  let F := fun x : EuclideanSpace ℝ (Fin d) =>
    Real.exp (-t * (∑ i, |x i|)) * Real.exp (-(1/2) * ‖x‖^2)
  change (∫ x, F x) = _
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (g := F)]
  unfold F
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.mul_sum,
    Real.exp_sum, ← Finset.prod_mul_distrib]
  simpa only [Fintype.card_fin] using
    integral_fintype_prod_volume_eq_pow (ι := Fin d) (fun x : ℝ =>
      Real.exp (-t * |x|) * Real.exp (-(1/2)*x^2))

theorem angular_comparison (d : ℕ) (hd : 0 < d) (L : ℝ) (hL : 0 ≤ L) :
    let E := EuclideanSpace ℝ (Fin d)
    let F : E → ℝ := fun u => ∏ i, max 0 (1-L* |u i|)
    (∫ x in ball (0 : E) 1, F (‖x‖⁻¹ • x)) / (volume (ball (0 : E) 1)).toReal ≤
      Real.exp (-(3/4)*L*Real.sqrt d + L^2/2) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let μ : Measure E := volume
  let σ := μ.toSphere
  let n := d - 1
  let ν := Measure.volumeIoiPow n
  let g := fun r : ℝ => Real.exp (-(1/2)*r^2)
  let sq := Real.sqrt (d : ℝ)
  let t := L/sq
  let S := fun u : E => ∑ i, |u i|
  let H := fun u : E => ∏ i, max 0 (1 - L * |u i|)
  have hdim : Module.finrank ℝ E = d := by simp [E]
  have hd' : (n : ℝ)+1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
  have hsq : 0 < sq := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hsq₂ : sq^2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have ht : 0 ≤ t := div_nonneg hL hsq.le
  change (∫ x in ball (0 : E) 1, H (‖x‖⁻¹ • x) ∂μ) / (μ (ball 0 1)).toReal ≤ _
  rw [normalized_ball_direction μ H]
  change (∫ u : sphere (0 : E) 1, H u ∂σ) / (σ univ).toReal ≤ _
  have ig : Integrable (fun r : Ioi (0 : ℝ) => g r) ν := by
    simpa [ν, g] using radial_weight_integrable n 0
  have ip : Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
      Real.exp (-(t * S p.1) * p.2) * g p.2) (σ.prod ν) := by
    apply (ig.comp_snd σ).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp [S, g, E]
      fun_prop
    · filter_upwards with p
      rw [Real.norm_of_nonneg (by positivity)]
      apply mul_le_of_le_one_left (by positivity)
      apply Real.exp_le_one_iff.2
      have hS : 0 ≤ S p.1 := by unfold S; positivity
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg ht hS)) p.2.2.out.le
  have hrad (x : E) : ‖x‖ * S (‖x‖⁻¹ • x) = S x := by
    by_cases hz : x = 0
    · simp [hz, S]
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hz
    unfold S
    have hs (i : Fin d) : (‖x‖⁻¹ • x : E) i = ‖x‖⁻¹ * x i := rfl
    simp only [hs, abs_mul, abs_of_pos (inv_pos.2 hn), ← Finset.mul_sum,
      ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have hint :
      (∫ x : E, Real.exp (-t * S x) * g ‖x‖ ∂μ) =
        ∫ u : sphere (0 : E) 1, ∫ r : Ioi (0 : ℝ),
          Real.exp (-(t*S u) * r) * g r ∂ν ∂σ := by
    have he : (fun x : E => Real.exp (-t * S x) * g ‖x‖) =
        fun x => Real.exp (-(t*S (‖x‖⁻¹ • x)) * ‖x‖) * g ‖x‖ := by
      funext x
      congr 2
      calc
        -t * S x = -t * (‖x‖ * S (‖x‖⁻¹ • x)) := by rw [hrad]
        _ = _ := by ring
    rw [he, radial_product μ (fun u r => Real.exp (-(t*S u)*r)*g r), hdim]
    exact integral_prod _ ip
  have hh0 : 0 ≤ ∫ r : Ioi (0 : ℝ), g r ∂ν := integral_nonneg (by intro; positivity)
  have hmono :
      (∫ u : sphere (0 : E) 1, H u ∂σ) * (∫ r : Ioi (0 : ℝ), g r ∂ν) ≤
        ∫ x : E, Real.exp (-t*S x)*g ‖x‖ ∂μ := by
    rw [hint, ← integral_mul_const]
    apply integral_mono
    · apply Integrable.mul_const
      apply Continuous.integrable_of_hasCompactSupport
      · dsimp [H, E]
        fun_prop
      · exact HasCompactSupport.of_compactSpace _
    · exact ip.integral_prod_left
    · intro u
      have hS : 0 ≤ S u := by unfold S; positivity
      have hh := radial_average_bound n (mul_nonneg ht hS)
      rw [hd'] at hh
      have he : -(t * S u) * Real.sqrt (d : ℝ) = -L * S u := by
        change -(L / sq * S u) * sq = _
        field_simp
      rw [he] at hh
      exact (mul_le_mul_of_nonneg_right (product_le_exp (fun i => (u : E) i) L) hh0).trans hh
  have hden :
      (σ univ).toReal * (∫ r : Ioi (0 : ℝ), g r ∂ν) = (Real.sqrt (2*Real.pi))^d := by
    have hp := radial_factor μ (fun _ => (1 : ℝ)) g
    rw [hdim] at hp
    simp only [one_mul, integral_const, smul_eq_mul, mul_one, measureReal_def] at hp
    rw [← hp]
    change (∫ x : E, Real.exp (-(1/2) * ‖x‖^2)) = _
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul, gaussian_zero_moment] using
      gaussian_product_integral d 0
  have hσ : 0 < (σ univ).toReal := by
    have hp : 0 < (σ univ).toReal * (∫ r : Ioi (0 : ℝ), g r ∂ν) := by rw [hden]; positivity
    exact pos_of_mul_pos_left hp hh0
  have hnum :
      (∫ x : E, Real.exp (-t*S x)*g ‖x‖ ∂μ) ≤
        (Real.sqrt (2*Real.pi))^d * Real.exp (-(3/4)*L*sq+L^2/2) := by
    rw [show (∫ x : E, Real.exp (-t*S x)*g ‖x‖ ∂μ) = _ from gaussian_product_integral d t]
    calc
      _ ≤ (Real.sqrt (2*Real.pi) * Real.exp (-(3/4)*t+t^2/2))^d :=
        pow_le_pow_left₀ (integral_nonneg (by intro; positivity)) (gaussian_laplace_bound t ht) d
      _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        change (d : ℝ) * (-(3/4)*(L/sq)+(L/sq)^2/2) = _
        rw [← hsq₂]
        field_simp
  have hr : 0 < ∫ r : Ioi (0 : ℝ), g r ∂ν := by
    have hp : 0 < (σ univ).toReal * (∫ r : Ioi (0 : ℝ), g r ∂ν) := by rw [hden]; positivity
    exact pos_of_mul_pos_right hp hσ.le
  apply (div_le_iff₀ hσ).2
  apply le_of_mul_le_mul_right _ hr
  rw [mul_assoc, hden]
  exact hmono.trans (by simpa only [mul_comm] using hnum)

open OMA.S_oeis_a383856

theorem fitProbability_upper (l d : ℕ) (hd : 0 < d) :
    fitProbability l d ≤ Real.exp (-(3/4)*((l : ℝ)/10)*Real.sqrt d + ((l : ℝ)/10)^2/2) := by
  have h := angular_comparison d hd ((l : ℝ)/10) (by positivity)
  unfold fitProbability
  dsimp only at h ⊢
  convert h using 1
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro x _
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  have he : (‖x‖⁻¹ • x : EuclideanSpace ℝ (Fin d)) i = ‖x‖⁻¹ * x i := rfl
  rw [he, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg x)]
  rw [mul_div_assoc]
  ring

private theorem tail_compare (l d : ℕ) (hl₁ : 11 ≤ l) (hl₂ : l ≤ 16) (hd : 64 ≤ d) :
    fitProbability l d ≤ (match l with
      | 11 => 1/100 | 12 => 1/100 | 13 => 1/200 | 14 => 1/500 | 15 => 1/1000 | _ => 1/2500 : ℝ) := by
  have h := fitProbability_upper l d (by omega)
  have hs : (8 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have hd' : (64 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simpa only [show Real.sqrt (64 : ℝ) = 8 by norm_num] using Real.sqrt_le_sqrt hd'
  let L : ℝ := (l : ℝ)/10
  let x : ℝ := 6*L - L^2/2
  have htail : fitProbability l d ≤ Real.exp (-x) := by
    apply h.trans
    apply Real.exp_le_exp.mpr
    change -(3/4)*L*Real.sqrt (d : ℝ) + L^2/2 ≤ -(6*L-L^2/2)
    have hprod := mul_le_mul_of_nonneg_left hs (show 0 ≤ L by positivity)
    linarith
  have hx : 0 ≤ x := by
    dsimp [x,L]
    interval_cases l <;> norm_num
  have hbase : 1 + x/128 ≤ Real.exp (x/128) := by
    simpa [add_comm] using Real.add_one_le_exp (x/128)
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1+x/128 by positivity) hbase 128
  rw [← Real.exp_nat_mul, show (128 : ℕ)*(x/128) = x by push_cast; ring] at hpow
  have hbound : Real.exp (-x) ≤ ((1+x/128)^128)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hpow
  apply htail.trans (hbound.trans _)
  dsimp [x,L]
  interval_cases l <;> norm_num

/-- Lower probabilities at the six proposed winning dimensions. These
benchmarks suffice to dominate every dimension at least 64. -/
def H1 : Prop :=
  1/100 ≤ fitProbability 11 5 ∧
  1/100 ≤ fitProbability 12 6 ∧
  1/200 ≤ fitProbability 13 8 ∧
  1/500 ≤ fitProbability 14 9 ∧
  1/1000 ≤ fitProbability 15 11 ∧
  1/2500 ≤ fitProbability 16 12

/-- Only the finitely many remaining positive dimensions need comparison. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → d < 64 →
    fitProbability 11 d ≤ fitProbability 11 5 ∧
    fitProbability 12 d ≤ fitProbability 12 6 ∧
    fitProbability 13 d ≤ fitProbability 13 8 ∧
    fitProbability 14 d ≤ fitProbability 14 9 ∧
    fitProbability 15 d ≤ fitProbability 15 11 ∧
    fitProbability 16 d ≤ fitProbability 16 12

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383856.main := by
  rintro ⟨h11,h12,h13,h14,h15,h16⟩ h
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩,
    ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · intro d hd
    by_cases he : d < 64
    · exact (h d hd he).1
    · exact (tail_compare 11 d (by decide) (by decide) (by omega)).trans h11
  · intro d hd
    by_cases he : d < 64
    · exact (h d hd he).2.1
    · exact (tail_compare 12 d (by decide) (by decide) (by omega)).trans h12
  · intro d hd
    by_cases he : d < 64
    · exact (h d hd he).2.2.1
    · exact (tail_compare 13 d (by decide) (by decide) (by omega)).trans h13
  · intro d hd
    by_cases he : d < 64
    · exact (h d hd he).2.2.2.1
    · exact (tail_compare 14 d (by decide) (by decide) (by omega)).trans h14
  · intro d hd
    by_cases he : d < 64
    · exact (h d hd he).2.2.2.2.1
    · exact (tail_compare 15 d (by decide) (by decide) (by omega)).trans h15
  · intro d hd
    by_cases he : d < 64
    · exact (h d hd he).2.2.2.2.2
    · exact (tail_compare 16 d (by decide) (by decide) (by omega)).trans h16

end OMA.R_oeis_a383856_R1
