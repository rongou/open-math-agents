import OMAStatements.S_mo_492299

open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

open Filter Set Polynomial

namespace OMA.P492299

private abbrev Hilbert := lp (fun _ : ℤ => ℂ) 2
private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Op (n : ℕ) := Vec n →L[ℂ] Vec n

private instance (n : ℕ) : ContinuousStar (Op n) where
  continuous_star := ContinuousLinearMap.adjoint.continuous

set_option maxHeartbeats 1200000 in
private def translate (e : ℤ ≃ ℤ) (v : Hilbert) : Hilbert :=
  ⟨fun i => v (e i), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    (e.summable_iff.2 ((lp.memℓp v).summable (by norm_num)))⟩

set_option maxHeartbeats 1200000 in
private def translateEquiv (e : ℤ ≃ ℤ) : Hilbert ≃ₗᵢ[ℂ] Hilbert where
  toEquiv :=
    { toFun := translate e
      invFun := translate e.symm
      left_inv := fun v => lp.ext (funext fun i => by change v (e (e.symm i)) = v i; simp)
      right_inv := fun v => lp.ext (funext fun i => by change v (e.symm (e i)) = v i; simp) }
  map_add' v w := lp.ext (funext fun i => by rfl)
  map_smul' c v := lp.ext (funext fun i => by rfl)
  norm_map' v := by
    change ‖translate e v‖ = ‖v‖
    rw [lp.norm_eq_tsum_rpow (by norm_num) (translate e v), lp.norm_eq_tsum_rpow (by norm_num) v]
    congr 1
    exact e.tsum_eq (fun j : ℤ => ‖v j‖ ^ (2 : ℝ≥0∞).toReal)

private def bilateral : Hilbert →L[ℂ] Hilbert :=
  translateEquiv (Equiv.addRight (1 : ℤ))

private theorem bilateral_unitary : bilateral ∈ unitary (Hilbert →L[ℂ] Hilbert) := by
  dsimp only [bilateral]
  rw [Unitary.mem_iff, LinearIsometryEquiv.star_eq_symm]
  constructor <;> ext1 v
  · change (translateEquiv _).symm ((translateEquiv _) v) = v
    simp
  · change (translateEquiv _) ((translateEquiv _).symm v) = v
    simp

private theorem bilateral_apply (v : Hilbert) (i : ℤ) : (bilateral v) i = v (i + 1) := rfl

private theorem bilateral_pow (k : ℕ) (v : Hilbert) (i : ℤ) :
    ((bilateral ^ k) v) i = v (i + (k : ℤ)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
      rw [pow_succ']
      change (bilateral ((bilateral ^ k) v)) i = _
      rw [bilateral_apply, ih]
      push_cast
      ring_nf

private def truncShift (n : ℕ) : Op n := LinearMap.toContinuousLinearMap
  { toFun := fun v => WithLp.toLp 2 fun i => if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0
    map_add' v w := by ext i; by_cases h : i.val + 1 < n <;> simp [h]
    map_smul' c v := by ext i; by_cases h : i.val + 1 < n <;> simp [h] }

private theorem truncShift_apply (n : ℕ) (v : Vec n) (i : Fin n) :
    truncShift n v i = if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0 := rfl

private theorem truncShift_pow (n k : ℕ) (v : Vec n) (i : Fin n) :
    (truncShift n ^ k) v i = if h : i.val + k < n then v ⟨i.val + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp [i.isLt]
  | succ k ih =>
      rw [pow_succ']
      change truncShift n ((truncShift n ^ k) v) i = _
      rw [truncShift_apply]
      by_cases h : i.val + 1 < n
      · rw [dif_pos h, ih]
        have heq : i.val + 1 + k = i.val + (k + 1) := by omega
        simp only [heq]
      · rw [dif_neg h, dif_neg (by omega)]

private theorem truncShift_nilpotent (n : ℕ) : truncShift n ^ n = 0 := by
  ext1 v
  ext i
  rw [truncShift_pow, dif_neg (by omega)]
  rfl

private def includeVec (n : ℕ) : Vec n →L[ℂ] Hilbert :=
  ∑ i : Fin n, (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 (i.val : ℤ)).comp
    (EuclideanSpace.proj i)

private theorem includeVec_apply (n : ℕ) (v : Vec n) (j : ℕ) :
    includeVec n v (j : ℤ) = if h : j < n then v ⟨j, h⟩ else 0 := by
  classical
  simp only [includeVec, sum_apply, ContinuousLinearMap.comp_apply,
    lp.coeFn_sum, Finset.sum_apply]
  change (∑ i : Fin n, lp.single (E := fun _ : ℤ => ℂ) 2 (i.val : ℤ) (v i) (j : ℤ)) = _
  by_cases h : j < n
  · rw [dif_pos h, Finset.sum_eq_single (⟨j, h⟩ : Fin n)]
    · simp
    · intro i _ hi
      apply lp.single_apply_ne
      exact fun he => hi (Fin.ext (Int.natCast_inj.mp he).symm)
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro i _
    apply lp.single_apply_ne
    exact_mod_cast (show j ≠ i.val by omega)

private theorem finInt_injective (n : ℕ) : Function.Injective (fun i : Fin n => (i.val : ℤ)) :=
  fun _ _ h => Fin.ext (Int.natCast_inj.mp h)

set_option maxHeartbeats 1200000 in
private theorem norm_includeVec (n : ℕ) : ‖includeVec n‖ ≤ 1 := by
  classical
  refine (includeVec n).opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  let f : ℤ → ℂ := fun j => if h : j.toNat < n then v ⟨j.toNat, h⟩ else 0
  have hf (i : Fin n) : f (i.val : ℤ) = v i := by simp [f, i.isLt]
  have ht := lp.norm_sum_single (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    (Finset.univ.image (fun i : Fin n => (i.val : ℤ)))
  rw [Finset.sum_image (finInt_injective n).injOn, Finset.sum_image (finInt_injective n).injOn] at ht
  simp only [includeVec, sum_apply, ContinuousLinearMap.comp_apply]
  change ‖∑ i : Fin n, lp.single (E := fun _ : ℤ => ℂ) 2 (i.val : ℤ) (v i)‖ ^ 2 ≤ _
  simpa only [hf, ENNReal.toReal_ofNat, Real.rpow_two] using ht.le

private def restrictVec (n : ℕ) : Hilbert →L[ℂ] Vec n :=
  ({ toFun := fun v => WithLp.toLp 2 fun i => v (i.val : ℤ)
     map_add' _ _ := rfl
     map_smul' _ _ := rfl } : Hilbert →ₗ[ℂ] Vec n).mkContinuous 1 fun v => by
    classical
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    have ht := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
      (Finset.univ.image (fun i : Fin n => (i.val : ℤ)))
    rw [Finset.sum_image (finInt_injective n).injOn] at ht
    change (∑ i : Fin n, ‖v (i.val : ℤ)‖ ^ 2) ≤ ‖v‖ ^ 2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ht

private theorem norm_restrictVec (n : ℕ) : ‖restrictVec n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

-- The compression of every nonnegative power of the bilateral shift is
-- the corresponding power of the finite nilpotent shift.
private def compress (n : ℕ) : (Hilbert →L[ℂ] Hilbert) →ₗ[ℂ] Op n where
  toFun T := (restrictVec n).comp (T.comp (includeVec n))
  map_add' _ _ := by ext1 v; simp
  map_smul' _ _ := by ext1 v; simp

private theorem compress_pow (n k : ℕ) : compress n (bilateral ^ k) = truncShift n ^ k := by
  ext1 v
  ext i
  change ((bilateral ^ k) (includeVec n v)) (i.val : ℤ) = (truncShift n ^ k) v i
  rw [bilateral_pow, truncShift_pow, ← Nat.cast_add, includeVec_apply]

private theorem compress_aeval (n : ℕ) (p : ℂ[X]) :
    compress n (aeval bilateral p) = aeval (truncShift n) p := by
  simp only [Polynomial.aeval_eq_sum_range, map_sum, map_smul, compress_pow]

set_option maxHeartbeats 1200000 in
private theorem norm_aeval_truncShift (n : ℕ) (p : ℂ[X]) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ C) : ‖aeval (truncShift n) p‖ ≤ C := by
  have hnormal : IsStarNormal bilateral :=
    ⟨(Unitary.star_mul_self_of_mem bilateral_unitary).trans
      (Unitary.mul_star_self_of_mem bilateral_unitary).symm⟩
  have hU : ‖aeval bilateral p‖ ≤ C := by
    rw [← cfc_polynomial p bilateral hnormal]
    exact norm_cfc_le hC fun z hz => hp z (spectrum.norm_eq_one_of_unitary bilateral_unitary hz).le
  rw [← compress_aeval]
  change ‖(restrictVec n).comp ((aeval bilateral p).comp (includeVec n))‖ ≤ C
  calc
    _ ≤ ‖restrictVec n‖ * (‖aeval bilateral p‖ * ‖includeVec n‖) :=
      (ContinuousLinearMap.opNorm_comp_le ..).trans <|
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _)
    _ ≤ 1 * (C * 1) := by gcongr; exacts [norm_restrictVec n, norm_includeVec n]
    _ = C := by simp

-- The oscillating graph accumulates on the imaginary axis.
private def sineSet : Set ℂ :=
  {z | 0 ≤ z.re ∧ (0 < z.re → z.im = Real.sin (2 * Real.pi / z.re))}

private theorem isClosed_sineSet : IsClosed sineSet := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have h := hz
  change ¬ (0 ≤ z.re ∧ (0 < z.re → z.im = Real.sin (2 * Real.pi / z.re))) at h
  by_cases hr : z.re < 0
  · filter_upwards [Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds hr)] with w hw
    exact fun hw' => (not_lt_of_ge hw'.1) hw
  · have hzpos : 0 < z.re := by
      by_contra! hzpos
      exact h ⟨le_of_not_gt hr, fun h' => (hzpos.not_gt h').elim⟩
    have hzneq : z.im ≠ Real.sin (2 * Real.pi / z.re) := fun he => h ⟨hzpos.le, fun _ => he⟩
    have hc : ContinuousAt (fun w : ℂ => Real.sin (2 * Real.pi / w.re)) z :=
      Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div Complex.continuous_re.continuousAt hzpos.ne')
    filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds hzpos),
      (Complex.continuous_im.continuousAt.sub hc).eventually_ne (sub_ne_zero.mpr hzneq)] with w hw hne
    exact fun hw' => hne (sub_eq_zero.mpr (hw'.2 hw))

private theorem polyApprox {f : ℂ → ℂ} {R : ℝ≥0} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (R : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z - f z‖ < ε := by
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hpower := hf.hasFPowerSeriesOnBall (zero_lt_one.trans hR)
  have hconv := hpower.tendstoUniformlyOn (r' := r) (by exact_mod_cast hrR)
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hconv ε hε).exists
  let P := cauchyPowerSeries f 0 (R : ℝ)
  refine ⟨∑ k ∈ Finset.range j, Polynomial.monomial k (P.coeff k), fun z hz => ?_⟩
  have hzr : z ∈ Metric.ball (0 : ℂ) (r : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt (by exact_mod_cast hr)
  have H := hj z hzr
  rw [dist_comm, dist_eq_norm] at H
  simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul, mul_comm, zero_add] using H

set_option maxHeartbeats 1200000 in
-- A scaled logarithm sends the closed disk into a thin neighborhood
-- of the real interval and fixes its endpoints.
private theorem diskToInterval {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℂ → ℂ) (R : ℝ≥0), 1 < R ∧
      DifferentiableOn ℂ q (Metric.closedBall 0 (R : ℝ)) ∧ q 0 = 0 ∧ q 1 = 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ (R : ℝ) → -δ < (q z).re) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ∃ t ∈ Icc (0 : ℝ) 1, ‖q z - (t : ℂ)‖ < δ) := by
  obtain ⟨M, hM⟩ := exists_gt (max (0 : ℝ) ((Real.log 2 + Real.pi) / δ))
  have hM0 : 0 < M := (le_max_left _ _).trans_lt hM
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsmall : (Real.log 2 + Real.pi) / M < δ := by
    apply (div_lt_iff₀ hM0).2
    have := (div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hM)
    nlinarith
  let r : ℝ := 1 - Real.exp (-M)
  have hr0 : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hM0))
  have hr1 : r < 1 := sub_lt_self _ (Real.exp_pos _)
  obtain ⟨R, hR, hRr⟩ := exists_between ((lt_div_iff₀ hr0).2 (by simpa using hr1) : (1 : ℝ) < 1 / r)
  have hR0 : 0 ≤ R := zero_le_one.trans hR.le
  let q z := -Complex.log (1 - (r : ℂ) * z) * ((M⁻¹ : ℝ) : ℂ)
  have harg (z : ℂ) (hz : ‖z‖ ≤ R) : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr0.le]
    linarith [mul_le_mul_of_nonneg_left hz hr0.le, (lt_div_iff₀ hr0).1 hRr]
  have hlog (z : ℂ) (hz : ‖z‖ ≤ R) : (1 - (r : ℂ) * z) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one (z := -((r : ℂ) * z))
    simpa using harg z hz
  have hqre (z : ℂ) : (q z).re = -Real.log ‖1 - (r : ℂ) * z‖ / M := by
    rw [div_eq_mul_inv]
    simp only [q, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re]
  have hqim (z : ℂ) : (q z).im = -(1 - (r : ℂ) * z).arg / M := by
    rw [div_eq_mul_inv]
    simp only [q, Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add, Complex.log_im]
  have hre (z : ℂ) (hz : ‖z‖ ≤ R) : -Real.log 2 / M ≤ (q z).re := by
    rw [hqre]
    gcongr
    · exact norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hlog z hz))
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith [harg z hz]
  have him (z : ℂ) : |(q z).im| ≤ Real.pi / M := by
    rw [hqim, abs_div, abs_neg, abs_of_pos hM0]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) hM0.le
  refine ⟨q, ⟨R, hR0⟩, hR, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hz' : ‖z‖ ≤ R := by
      change z ∈ Metric.closedBall (0 : ℂ) R at hz
      rwa [Metric.mem_closedBall, dist_zero_right] at hz
    exact ((((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).clog
      (hlog z hz')).neg.mul_const _)
  · simp [q]
  · have hq : 1 - (r : ℂ) = ((Real.exp (-M) : ℝ) : ℂ) := by
      simp [r]
    simp only [q, mul_one, hq, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_neg,
      neg_neg, ← Complex.ofReal_mul, mul_inv_cancel₀ hM0.ne', Complex.ofReal_one]
  · intro z hz
    have hsl : Real.log 2 / M < δ := by
      apply lt_of_le_of_lt _ hsmall
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right Real.pi_pos.le) hM0.le
    exact (by rw [neg_div]; linarith : -δ < -Real.log 2 / M).trans_le (hre z hz)
  · intro z hz
    have hzR := hz.trans hR.le
    have hone : (q z).re ≤ 1 := by
      have hlow : Real.exp (-M) ≤ ‖1 - (r : ℂ) * z‖ := by
        have hv : ‖(r : ℂ) * z‖ ≤ r := by
          rw [norm_mul, Complex.norm_of_nonneg hr0.le]
          simpa using mul_le_mul_of_nonneg_left hz hr0.le
        have := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z)
        rw [norm_one] at this
        linarith [show r = 1 - Real.exp (-M) from rfl]
      have := (Real.log_le_log (Real.exp_pos (-M)) hlow)
      rw [Real.log_exp] at this
      rw [hqre, div_le_iff₀ hM0]
      linarith
    let t := max 0 (q z).re
    refine ⟨t, ⟨le_max_left _ _, max_le zero_le_one hone⟩, ?_⟩
    have htre : |(q z).re - t| ≤ Real.log 2 / M := by
      by_cases hp : 0 ≤ (q z).re
      · rw [show t = (q z).re from max_eq_right hp, sub_self, abs_zero]
        positivity
      · rw [show t = 0 from max_eq_left (le_of_not_ge hp), sub_zero, abs_of_neg (lt_of_not_ge hp)]
        have hh := hre z hzR
        rw [neg_div] at hh
        linarith
    calc
      ‖q z - (t : ℂ)‖ ≤ |(q z).re - t| + |(q z).im| := by
        simpa using Complex.norm_le_abs_re_add_abs_im (q z - (t : ℂ))
      _ ≤ Real.log 2 / M + Real.pi / M := add_le_add htre (him z)
      _ < δ := by rwa [← add_div]

private def sineGraph (z : ℂ) : ℂ := z + Complex.I * Complex.sin (((2 * Real.pi : ℝ) : ℂ) / z)

private theorem sineGraph_ofReal (t : ℝ) :
    sineGraph (t : ℂ) = (t : ℂ) + Complex.I * (Real.sin (2 * Real.pi / t) : ℂ) := by
  simp only [sineGraph, ← Complex.ofReal_sin, ← Complex.ofReal_div]

private theorem sineGraph_mem (t : ℝ) (ht : 0 < t) : sineGraph (t : ℂ) ∈ sineSet := by
  rw [sineGraph_ofReal]
  simp only [sineSet, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
    sub_zero, add_zero, zero_add]
  exact ⟨ht.le, fun _ => trivial⟩

private theorem differentiableAt_sineGraph {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ sineGraph z :=
  differentiableAt_id.add ((differentiableAt_const _).mul
    (((differentiableAt_const _).div differentiableAt_id hz).csin))

set_option maxHeartbeats 1200000 in
private theorem poly_near_sineSet {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], p.eval 0 = 0 ∧ ‖p.eval 1 - 1‖ < ε ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ w ∈ sineSet, ‖w‖ ≤ 2 ∧ ‖p.eval z - w‖ < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 : ℝ) (4 / ε))
  let a : ℝ := (k : ℝ)⁻¹
  have hk1 : 1 < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hk0 : 0 < (k : ℝ) := zero_lt_one.trans hk1
  have ha0 : 0 < a := inv_pos.mpr hk0
  have ha1 : a < 1 := inv_lt_one_of_one_lt₀ hk1
  have haε : a < ε / 4 := by
    have hh := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hk)
    change (k : ℝ)⁻¹ < ε / 4
    rw [← one_div, div_lt_iff₀ hk0]
    linarith
  have hga : sineGraph (a : ℂ) = (a : ℂ) := by
    rw [sineGraph_ofReal, show 2 * Real.pi / a = (k : ℝ) * (2 * Real.pi) by simp [a, div_inv_eq_mul, mul_comm]]
    have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 k
    rw [hs]
    simp
  have hg1 : sineGraph (1 : ℂ) = 1 := by
    simpa [Real.sin_two_pi] using sineGraph_ofReal 1
  let T : Set ℂ := Metric.closedBall 0 2 ∩ {z | a / 2 ≤ z.re}
  have hT : IsCompact T := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hgc : ContinuousOn sineGraph T := fun z hz =>
    (differentiableAt_sineGraph (by
      have hh : a / 2 ≤ z.re := hz.2
      intro he
      rw [he, Complex.zero_re] at hh
      linarith)).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp (hT.uniformContinuousOn_of_continuous hgc)
    (ε / 4) (by positivity)
  let d := min δ (a / 2)
  have hd : 0 < d := lt_min hδ (by positivity)
  obtain ⟨q, R, hR, hq, hq0, hq1, hlow, hclose⟩ := diskToInterval hd
  let b (z : ℂ) := (a : ℂ) + ((1 - a : ℝ) : ℂ) * q z
  let f (z : ℂ) := sineGraph (b z) - (a : ℂ)
  have hb (z : ℂ) (hz : ‖z‖ ≤ (R : ℝ)) : a / 2 ≤ (b z).re := by
    have hqz := hlow z hz
    have hd' : d ≤ a / 2 := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left (show -(a / 2) ≤ (q z).re by linarith) (sub_nonneg.mpr ha1.le)
    simp [b, Complex.add_re, Complex.mul_re]
    nlinarith
  have hF : DifferentiableOn ℂ f (Metric.closedBall 0 (R : ℝ)) := by
    intro z hz
    have hnez : b z ≠ 0 := by
      have hp := hb z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
      intro he
      rw [he, Complex.zero_re] at hp
      linarith
    have hbz : DifferentiableWithinAt ℂ b (Metric.closedBall 0 (R : ℝ)) z := by
      dsimp only [b]
      exact ((differentiableAt_const (a : ℂ)).differentiableWithinAt).add ((hq z hz).const_mul _)
    exact ((differentiableAt_sineGraph hnez).comp_differentiableWithinAt z hbz).sub_const _
  have hf0 : f 0 = 0 := by simp [f, b, hq0, hga]
  have hf1 : f 1 = 1 - (a : ℂ) := by
    have : b 1 = 1 := by simp [b, hq1, Complex.ofReal_sub]
    simp [f, this, hg1]
  obtain ⟨P, hP⟩ := polyApprox hR hF (show 0 < ε / 8 by positivity)
  let p := P - C (P.eval 0)
  have hP0 : ‖P.eval 0‖ < ε / 8 := by simpa [hf0] using hP 0 (by simp)
  have hp (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖p.eval z - f z‖ < ε / 4 := by
    simp only [p, eval_sub, eval_C]
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans_lt (by linarith [hP z hz])
  refine ⟨p, by simp [p], ?_, ?_⟩
  · have hF1 : ‖f 1 - 1‖ = a := by
      rw [hf1, sub_right_comm, sub_self, zero_sub, norm_neg, Complex.norm_of_nonneg ha0.le]
    calc
      ‖p.eval 1 - 1‖ = ‖(p.eval 1 - f 1) + (f 1 - 1)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖p.eval 1 - f 1‖ + ‖f 1 - 1‖ := norm_add_le _ _
      _ < ε := by rw [hF1]; linarith [hp 1 (by simp)]
  · intro z hz
    obtain ⟨t, ht, hqt⟩ := hclose z hz
    let u := a + (1 - a) * t
    have hu0 : a ≤ u := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha1.le) ht.1)
    have hu1 : u ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr ha1.le)]
    have hdist : dist (b z) (u : ℂ) < d := by
      rw [dist_eq_norm, show b z - (u : ℂ) = ((1 - a : ℝ) : ℂ) * (q z - (t : ℂ)) by
        dsimp only [b, u]; push_cast; ring]
      rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ha1.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans_lt hqt
    have huT : (u : ℂ) ∈ T := by
      constructor
      · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_of_nonneg (ha0.le.trans hu0)]
        linarith
      · simpa using (show a / 2 ≤ u by linarith)
    have hbT : b z ∈ T := by
      constructor
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hd1 : d ≤ 1 := (min_le_right _ _).trans (by linarith)
        have hh := norm_sub_le (b z - (u : ℂ)) (-(u : ℂ))
        rw [sub_neg_eq_add, sub_add_cancel, norm_neg, Complex.norm_of_nonneg (ha0.le.trans hu0)] at hh
        rw [dist_eq_norm] at hdist
        linarith
      · exact hb z (hz.trans (by exact_mod_cast hR.le))
    have hw := hcont (b z) hbT (u : ℂ) huT (hdist.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hw
    refine ⟨sineGraph (u : ℂ), sineGraph_mem u (ha0.trans_le hu0), ?_, ?_⟩
    · rw [sineGraph_ofReal]
      calc
        _ ≤ ‖(u : ℂ)‖ + ‖Complex.I * (Real.sin (2 * Real.pi / u) : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by
          rw [Complex.norm_of_nonneg (ha0.le.trans hu0), norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
          rw [Real.norm_eq_abs]
          linarith [Real.abs_sin_le_one (2 * Real.pi / u)]
    · have hfa : ‖f z - sineGraph (u : ℂ)‖ ≤ ‖sineGraph (b z) - sineGraph (u : ℂ)‖ + a := by
        dsimp only [f]
        rw [sub_right_comm]
        have h := norm_sub_le (sineGraph (b z) - sineGraph (u : ℂ)) (a : ℂ)
        rwa [Complex.norm_of_nonneg ha0.le] at h
      calc
        ‖p.eval z - sineGraph (u : ℂ)‖ = ‖(p.eval z - f z) + (f z - sineGraph (u : ℂ))‖ := by
          rw [sub_add_sub_cancel]
        _ ≤ ‖p.eval z - f z‖ + ‖f z - sineGraph (u : ℂ)‖ := norm_add_le _ _
        _ < ε := by linarith [hp z hz]

private theorem norm_aeval_scaled (n : ℕ) (p : ℂ[X]) {t : ℂ} (ht : ‖t‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ B) :
    ‖aeval (t • truncShift n) p‖ ≤ B := by
  have hcomp : aeval (truncShift n) (p.comp (C t * X)) = aeval (t • truncShift n) p := by
    rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]
  rw [← hcomp]
  apply norm_aeval_truncShift n _ hB
  intro z hz
  rw [eval_comp, eval_mul, eval_C, eval_X]
  exact hp _ (by rw [norm_mul]; exact mul_le_one₀ ht (norm_nonneg _) hz)

private theorem isUnit_sub_aeval_scaled {n : ℕ} (p : ℂ[X]) (hp : p.eval 0 = 0)
    (t : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    IsUnit (algebraMap ℂ (Op (n + 1)) ζ - aeval (t • truncShift (n + 1)) p) := by
  apply spectrum.notMem_iff.mp
  rw [spectrum.map_polynomial_aeval]
  rintro ⟨z, hz, rfl⟩
  have hzpow := spectrum.pow_mem_pow _ (n + 1) hz
  have hpow : (t • truncShift (n + 1)) ^ (n + 1) = 0 := by
    rw [_root_.smul_pow, truncShift_nilpotent]
    ext1 v
    change t ^ (n + 1) • (0 : Vec (n + 1)) = 0
    exact smul_zero (t ^ (n + 1))
  rw [hpow, spectrum.zero_eq, mem_singleton_iff] at hzpow
  exact hζ ((congrArg (fun z => p.eval z) (eq_zero_of_pow_eq_zero hzpow)).trans hp)

set_option maxHeartbeats 1200000 in
-- Approximate the scalar reciprocal on the disk to bound the resolvents
-- independently of the size of the nilpotent shift.
private theorem norm_inverse_aeval_scaled {n : ℕ} (p : ℂ[X]) (hp : p.eval 0 = 0)
    {t ζ : ℂ} (ht : ‖t‖ ≤ 1) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ z : ℂ, ‖z‖ ≤ 1 → d ≤ ‖ζ - p.eval z‖) :
    ‖Ring.inverse (algebraMap ℂ (Op (n + 1)) ζ - aeval (t • truncShift (n + 1)) p)‖ ≤ 4 / d := by
  let g (z : ℂ) := ζ - p.eval z
  have hg : Continuous g := continuous_const.sub p.continuous
  have hU : IsOpen {z : ℂ | g z ≠ 0} := (isClosed_eq hg continuous_const).isOpen_compl
  have hS : Metric.closedBall (0 : ℂ) 1 ⊆ {z : ℂ | g z ≠ 0} := by
    intro z hz he
    have h := hsep z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    change d ≤ ‖g z‖ at h
    rw [he, norm_zero] at h
    exact hd.not_ge h
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU hS
  rw [cthickening_closedBall hδ.le zero_le_one] at hδU
  let R : ℝ≥0 := ⟨δ + 1, by positivity⟩
  have hR : 1 < R := by exact_mod_cast (show (1 : ℝ) < δ + 1 by linarith)
  have hginv : DifferentiableOn ℂ (fun z => (g z)⁻¹) (Metric.closedBall 0 (R : ℝ)) := by
    refine DifferentiableOn.inv ?_ fun z hz => hδU hz
    exact ((differentiable_const ζ).sub p.differentiable).differentiableOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 (by simp))
  let ε := min d⁻¹ (1 / (2 * (M + 1)))
  have hε : 0 < ε := lt_min (inv_pos.mpr hd) (by positivity)
  obtain ⟨q, hq⟩ := polyApprox hR hginv hε
  let b := aeval (t • truncShift (n + 1)) q
  let w := algebraMap ℂ (Op (n + 1)) ζ - aeval (t • truncShift (n + 1)) p
  have hζ : ζ ≠ 0 := by
    have h := hsep 0 (by simp)
    rw [hp, sub_zero] at h
    exact norm_pos_iff.mp (hd.trans_le h)
  have hw : IsUnit w := isUnit_sub_aeval_scaled p hp t hζ
  have hb : ‖b‖ ≤ 2 / d := by
    apply norm_aeval_scaled _ _ ht (by positivity)
    intro z hz
    have h₁ : ‖(g z)⁻¹‖ ≤ d⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hd (hsep z hz)
    have h₂ := (hq z hz).le.trans (min_le_left _ _)
    have h₃ := norm_add_le (q.eval z - (g z)⁻¹) ((g z)⁻¹)
    rw [sub_add_cancel] at h₃
    rw [div_eq_mul_inv]
    linarith
  have herr : ‖1 - w * b‖ ≤ 1 / 2 := by
    let Q : ℂ[X] := 1 - (C ζ - p) * q
    have hQ : aeval (t • truncShift (n + 1)) Q = 1 - w * b := by simp [Q, w, b]
    rw [← hQ]
    apply norm_aeval_scaled _ _ ht (by positivity)
    intro z hz
    have hzM : ‖g z‖ ≤ M := hM z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    have hzne : g z ≠ 0 := norm_pos_iff.mp (hd.trans_le (hsep z hz))
    simp only [Q, eval_sub, eval_one, eval_mul, eval_C]
    change ‖1 - g z * q.eval z‖ ≤ _
    rw [show 1 - g z * q.eval z = g z * ((g z)⁻¹ - q.eval z) by
      rw [mul_sub, mul_inv_cancel₀ hzne]]
    rw [norm_mul, norm_sub_rev ((g z)⁻¹) (q.eval z)]
    calc
      _ ≤ M * (1 / (2 * (M + 1))) := mul_le_mul hzM
        ((hq z hz).le.trans (min_le_right _ _)) (norm_nonneg _) hM0
      _ ≤ 1 / 2 := by
        have hMp : 0 < M + 1 := by positivity
        field_simp [hMp.ne']
        linarith
  let u := Ring.inverse w
  have hu : u * w = 1 := Ring.inverse_mul_cancel w hw
  have heq : u * (1 - w * b) + b = u := by rw [mul_sub, ← mul_assoc, hu, mul_one, one_mul, sub_add_cancel]
  have hineq : ‖u‖ ≤ ‖u‖ * (1 / 2) + 2 / d := by
    calc
      ‖u‖ = ‖u * (1 - w * b) + b‖ := by rw [heq]
      _ ≤ ‖u * (1 - w * b)‖ + ‖b‖ := norm_add_le _ _
      _ ≤ ‖u‖ * (1 / 2) + 2 / d := add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _))) hb
  change ‖u‖ ≤ 4 / d
  simp only [div_eq_mul_inv] at hineq ⊢
  linarith

private def ones (n : ℕ) : Vec n := WithLp.toLp 2 fun _ => 1

private theorem norm_sq_ones (n : ℕ) : ‖ones n‖ ^ 2 = n := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [ones]

private theorem shift_ones_error (n : ℕ) :
    ‖(truncShift (n + 1) - 1) (ones (n + 1))‖ = 1 := by
  have h : (truncShift (n + 1) - 1) (ones (n + 1)) = -EuclideanSpace.single (Fin.last n) (1 : ℂ) := by
    ext i
    change truncShift (n + 1) (ones (n + 1)) i - 1 = -(EuclideanSpace.single (Fin.last n) (1 : ℂ)) i
    rw [truncShift_apply, PiLp.single_apply]
    by_cases hi : i.val + 1 < n + 1
    · have hine : i ≠ Fin.last n := fun h => by subst i; simp at hi
      simp [hi, hine, ones]
    · have hie : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      simp [hie]
  rw [h, norm_neg, PiLp.norm_single, norm_one]

set_option maxHeartbeats 1200000 in
-- Constant vectors have a unit error under the shift and norm of order √n.
private theorem approx_one (p : ℂ[X]) {ε : ℝ} (hε : 0 < ε) (hp : ‖p.eval 1 - 1‖ < ε) :
    ∃ (n : ℕ) (v : Vec (n + 1)), 0 < ‖v‖ ∧
      ‖((1 : Op (n + 1)) - aeval (truncShift (n + 1)) p) v‖ < 2 * ε * ‖v‖ := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := 1) (p := p)
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn q.continuous.continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg (q.eval 0)).trans (hD 0 (by simp))
  obtain ⟨n, hn⟩ := exists_nat_gt ((D / ε) ^ 2)
  let v := ones (n + 1)
  have hnorm : 0 < ‖v‖ := by
    have h := norm_sq_ones (n + 1)
    change ‖v‖ ^ 2 = _ at h
    by_contra! hz
    have : ‖v‖ = 0 := le_antisymm hz (norm_nonneg _)
    rw [this, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)).ne' h.symm
  have hDv : D < ε * ‖v‖ := by
    have hv := norm_sq_ones (n + 1)
    change ‖v‖ ^ 2 = _ at hv
    have hlt : (D / ε) ^ 2 < ‖v‖ ^ 2 := by rw [hv, Nat.cast_add, Nat.cast_one]; linarith
    have := (sq_lt_sq₀ (div_nonneg hD0 hε.le) hnorm.le).1 hlt
    exact (div_lt_iff₀ hε).1 this |>.trans_eq (mul_comm _ _)
  let S := truncShift (n + 1)
  have hqn : ‖aeval S q‖ ≤ D := norm_aeval_truncShift _ _ hD0 (fun z hz =>
    hD z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  have hfac : aeval S p - algebraMap ℂ (Op (n + 1)) (p.eval 1) = aeval S q * (S - 1) := by
    rw [mul_comm] at hq
    simpa using congrArg (aeval S) hq
  have herror : ‖(aeval S p - algebraMap ℂ (Op (n + 1)) (p.eval 1)) v‖ ≤ D := by
    rw [hfac]
    change ‖(aeval S q) ((S - 1) v)‖ ≤ D
    exact ((aeval S q).le_opNorm _).trans (by rw [shift_ones_error, mul_one]; exact hqn)
  refine ⟨n, v, hnorm, ?_⟩
  have hid : (1 : Op (n + 1)) - aeval S p = algebraMap ℂ (Op (n + 1)) (1 - p.eval 1) -
      (aeval S p - algebraMap ℂ (Op (n + 1)) (p.eval 1)) := by
    rw [map_sub, map_one]
    abel
  change ‖((1 : Op (n + 1)) - aeval S p) v‖ < _
  rw [hid, sub_apply]
  apply (norm_sub_le _ _).trans_lt
  have hsc : ‖(algebraMap ℂ (Op (n + 1)) (1 - p.eval 1)) v‖ < ε * ‖v‖ := by
    rw [Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, norm_smul, norm_sub_rev]
    exact mul_lt_mul_of_pos_right hp hnorm
  linarith

private theorem finite_spectrum_op {n : ℕ} (a : Op n) : (spectrum ℂ a).Finite := by
  let E := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  rw [← E.apply_symm_apply a, AlgEquiv.spectrum_eq E]
  exact Matrix.finite_spectrum _

private theorem missing_phase {S : Set ℂ} (hS : S.Finite) :
    ∃ α : ℝ, Complex.I * (Real.sin α : ℂ) ∉ S := by
  let f (x : ℝ) := Complex.I * (Real.sin x : ℂ)
  have hinj : InjOn f (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro x hx y hy hxy
    apply Real.strictMonoOn_sin.injOn hx hy
    have h := congrArg Complex.im hxy
    simpa only [f, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add] using h
  have hInf : (Icc (-(Real.pi / 2)) (Real.pi / 2)).Infinite := Icc_infinite (by linarith [Real.pi_pos])
  obtain ⟨z, ⟨α, _, rfl⟩, hz⟩ := (Set.Infinite.image hinj hInf).exists_notMem_finite hS
  exact ⟨α, hz⟩

private theorem phase_near_zero (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 ε, Real.sin (2 * Real.pi / r) = Real.sin α := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * Real.pi / ε - α) / (2 * Real.pi))
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  have hd : 2 * Real.pi / ε < α + (n : ℝ) * (2 * Real.pi) := by
    linarith [(div_lt_iff₀ hπ).mp hn]
  have hd0 : 0 < α + (n : ℝ) * (2 * Real.pi) := (div_pos hπ hε).trans hd
  refine ⟨2 * Real.pi / (α + (n : ℝ) * (2 * Real.pi)), ⟨div_pos hπ hd0, ?_⟩, ?_⟩
  · exact (div_lt_iff₀ hd0).mpr (by nlinarith [(div_lt_iff₀ hε).mp hd])
  · rw [div_div_cancel₀ hπ.ne']
    exact Real.sin_add_nat_mul_two_pi α n

private theorem realPart_norm_attained {A : Type} [CStarAlgebra A] [Nontrivial A]
    {a : A} (ha : IsStarNormal a) (hs : spectrum ℂ a ⊆ sineSet) :
    ∃ z ∈ spectrum ℂ a, z.re = ‖(ℜ a : A)‖ := by
  have h := (IsGreatest.norm_cfc (fun z : ℂ => (z.re : ℂ)) a
    (Complex.continuous_ofReal.comp Complex.continuous_re).continuousOn ha).1
  rw [cfc_re_id a ha] at h
  obtain ⟨z, hz, he⟩ := h
  exact ⟨z, hz, (Complex.norm_of_nonneg (hs hz).1).symm.trans he⟩

set_option maxHeartbeats 1200000 in
-- The maximum real part of the spectrum varies continuously along a normal path.
-- Any departure from the axis forces spectral values to accumulate at an omitted phase.
private theorem realPart_zero_of_normal_path {A : Type} [CStarAlgebra A] [Nontrivial A]
    (finite_spec : ∀ a : A, (spectrum ℂ a).Finite) {f : ℝ → A}
    (hf : Continuous f) (hf0 : f 0 = 0) (hn : ∀ t, IsStarNormal (f t))
    (hs : ∀ t, spectrum ℂ (f t) ⊆ sineSet) (t : ℝ) : (ℜ (f t) : A) = 0 := by
  let m (t : ℝ) := ‖(ℜ (f t) : A)‖
  have hmc : Continuous m := by
    simp only [m, realPart_apply_coe]
    exact (continuous_const.smul (hf.add (star_isometry.continuous.comp hf))).norm
  have hm0 : m 0 = 0 := by simp [m, hf0, realPart_apply_coe]
  have hclosed : IsClosed {s | m s = 0} := isClosed_eq hmc continuous_const
  have hopen : IsOpen {s | m s = 0} := by
    rw [Metric.isOpen_iff]
    intro s hs0
    change m s = 0 at hs0
    obtain ⟨α, hα⟩ := missing_phase (finite_spec (f s))
    let c := Complex.I * (Real.sin α : ℂ)
    let U : Set (ℝ × ℂ) := {v | IsUnit (algebraMap ℂ (A) v.2 - f v.1)}
    have hU : IsOpen U := Units.isOpen.preimage <|
      ((continuous_algebraMap ℂ (A)).comp continuous_snd).sub (hf.comp continuous_fst)
    have hsc : (s, c) ∈ U := by simpa [U, c, spectrum.mem_iff] using hα
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU (s, c) hsc
    refine ⟨δ, hδ, ?_⟩
    intro u hu
    change m u = 0
    by_contra hne
    have hmu : 0 < m u := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨r, hr, hsin⟩ := phase_near_zero α (lt_min hδ hmu)
    have hrδ : r < δ := hr.2.trans_le (min_le_left _ _)
    have hru : r < m u := hr.2.trans_le (min_le_right _ _)
    have hrmem : r ∈ Icc (m s) (m u) := ⟨by rw [hs0]; exact hr.1.le, hru.le⟩
    obtain ⟨v, hv, hmv⟩ := isPreconnected_uIcc.intermediate_value
      (left_mem_uIcc (a := s) (b := u)) right_mem_uIcc hmc.continuousOn hrmem
    obtain ⟨z, hz, hzre⟩ := realPart_norm_attained (hn v) (hs v)
    have hzre' : z.re = r := hzre.trans hmv
    have hzim : z.im = Real.sin α := ((hs v hz).2 (hzre' ▸ hr.1)).trans (by rw [hzre', hsin])
    have hdist : dist z c < δ := by
      rw [dist_eq_norm, show z - c = (r : ℂ) by
        apply Complex.ext <;> simp only [c, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
          sub_zero, zero_add, hzre', hzim, sub_self]]
      rw [Complex.norm_of_nonneg hr.1.le]
      exact hrδ
    have hvb : v ∈ Metric.ball s δ := by
      have ho : (Metric.ball s δ).OrdConnected := by rw [Real.ball_eq_Ioo]; infer_instance
      exact ho.uIcc_subset (Metric.mem_ball_self hδ) hu hv
    have hzb : (v, z) ∈ Metric.ball (s, c) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hvb, hdist⟩
    exact (spectrum.mem_iff.mp hz) (hball hzb)
  have huniv := (show IsClopen {s | m s = 0} from ⟨hclosed, hopen⟩).eq_univ ⟨0, hm0⟩
  exact norm_eq_zero.mp (show t ∈ {s | m s = 0} by rw [huniv]; trivial)

private def pathEval (R : Type) [CStarAlgebra R] (t : unitInterval) : C(unitInterval, R) →ₐ[ℂ] R where
  toFun f := f t
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

section Families

variable (E : ℕ → Type) [∀ j, CStarAlgebra (E j)] [∀ j, Nontrivial (E j)]

private abbrev Family := lp (fun j => C(unitInterval, E j)) ∞

set_option synthInstance.maxHeartbeats 25000 in
private instance familyCStarAlgebra : CStarAlgebra (Family E) where
  toNormedRing := lp.inftyNormedRing (B := fun j => C(unitInterval, E j))
  toCompleteSpace := lp.completeSpace
  toStarRing := lp.inftyStarRing (B := fun j => C(unitInterval, E j))
  toCStarRing := lp.inftyCStarRing (B := fun j => C(unitInterval, E j))
  toNormedAlgebra := lp.inftyNormedAlgebra (B := fun j => C(unitInterval, E j))
  toStarModule := ⟨fun r f => lp.ext (funext fun j => star_smul r (f j))⟩

set_option synthInstance.maxHeartbeats 25000 in
private def vanishing : NonUnitalStarSubalgebra ℂ (Family E) where
  carrier := {f | ∀ j, f j 0 = 0}
  zero_mem' := fun _ => rfl
  add_mem' {f g} hf hg := fun j => by
    change f j 0 + g j 0 = 0
    rw [hf j, hg j, add_zero]
  mul_mem' {f g} hf hg := fun j => by
    change f j 0 * g j 0 = 0
    rw [hf j, hg j, mul_zero]
  smul_mem' z f hf := fun j => by
    change z • (f j 0) = 0
    rw [hf j, smul_zero]
  star_mem' {f} hf := fun j => by
    change star (f j 0) = 0
    rw [hf j, star_zero]

private theorem mem_vanishing (x : Family E) : x ∈ vanishing E ↔ ∀ j, x j 0 = 0 := Iff.rfl

set_option synthInstance.maxHeartbeats 25000 in
private theorem isClosed_vanishing : IsClosed (vanishing E : Set (Family E)) := by
  have heq : (vanishing E : Set (Family E)) = ⋂ j : ℕ, {f : Family E | f j 0 = 0} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    exact mem_vanishing E f
  rw [heq]
  refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
  exact (ContinuousMap.evalCLM ℂ (0 : unitInterval)).continuous.comp
    (lp.evalCLM ℂ (fun j => C(unitInterval, E j)) ∞ j).continuous

private def Vanishing : Type := vanishing E

set_option synthInstance.maxHeartbeats 25000 in
private instance vanishingCStarAlgebra : NonUnitalCStarAlgebra (Vanishing E) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (vanishing E) (h_closed := isClosed_vanishing E)

private instance : Coe (Vanishing E) (Family E) where
  coe x := (show ↥(vanishing E) from x).val

private theorem familyVal_mem (x : Vanishing E) : (x : Family E) ∈ vanishing E :=
  (show ↥(vanishing E) from x).property

private theorem familyVal_injective : Function.Injective (fun x : Vanishing E => (x : Family E)) :=
  fun _ _ h => Subtype.ext h

set_option synthInstance.maxHeartbeats 25000 in
private def coordHom (j : ℕ) : Family E →ₐ[ℂ] C(unitInterval, E j) where
  toFun f := f j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

set_option synthInstance.maxHeartbeats 25000 in
private theorem quasispectrum_vanishing (x : Vanishing E) :
    quasispectrum ℂ x = spectrum ℂ (x : Family E) ∪ {0} := by
  rw [← quasispectrum_eq_spectrum_union_zero ℂ (x : Family E)]
  have hQR (a : Vanishing E) : IsQuasiregular a ↔ IsQuasiregular (a : Family E) := by
    rw [isQuasiregular_iff, isQuasiregular_iff]
    constructor
    · rintro ⟨b, hb, hb'⟩
      exact ⟨b, congrArg (fun x : Vanishing E => (x : Family E)) hb,
        congrArg (fun x : Vanishing E => (x : Family E)) hb'⟩
    · rintro ⟨b, hb, hb'⟩
      have hb0 : b ∈ vanishing E := by
        apply (mem_vanishing E b).2
        intro j
        have h := congrArg (fun f : Family E => f j 0) hb
        change b j 0 + (a : Family E) j 0 + (a : Family E) j 0 * b j 0 = 0 at h
        rw [(mem_vanishing E _).1 (familyVal_mem E a) j, add_zero, zero_mul, add_zero] at h
        exact h
      exact ⟨(show Vanishing E from (⟨b, hb0⟩ : vanishing E)),
        familyVal_injective E hb, familyVal_injective E hb'⟩
  ext z
  simp only [quasispectrum, mem_ofPred_eq]
  refine forall_congr' fun _ => not_congr ?_
  exact hQR _

private theorem inverse_map_of_unit {R S : Type*} [MonoidWithZero R] [MonoidWithZero S]
    (F : R →*₀ S) {a : R} (ha : IsUnit a) : F (Ring.inverse a) = Ring.inverse (F a) := by
  obtain ⟨u, rfl⟩ := ha
  change F (Ring.inverse (u : R)) = Ring.inverse (↑(Units.map F.toMonoidHom u) : S)
  simp only [Ring.inverse_unit]
  rfl

private theorem inverse_pathEval (R : Type) [CStarAlgebra R] (f : C(unitInterval, R))
    (hf : IsUnit f) (t : unitInterval) : (Ring.inverse f) t = Ring.inverse (f t) :=
  inverse_map_of_unit (pathEval R t).toRingHom.toMonoidWithZeroHom hf

set_option synthInstance.maxHeartbeats 25000 in
private theorem isUnit_of_uniform_inverses (f : Family E)
    (hu : ∀ j, IsUnit (f j)) {M : ℝ} (hM : ∀ j, ‖Ring.inverse (f j)‖ ≤ M) : IsUnit f := by
  let g : Family E := ⟨fun j => Ring.inverse (f j), memℓp_infty ⟨M, by
    rintro _ ⟨j, rfl⟩
    exact hM j⟩⟩
  refine ⟨⟨f, g, lp.ext (funext fun j => Ring.mul_inverse_cancel (f j) (hu j)),
    lp.ext (funext fun j => Ring.inverse_mul_cancel (f j) (hu j))⟩, rfl⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 25000 in
private theorem one_not_mem_of_normal_quasispectrum_subset (finite_spec : ∀ j, ∀ a : E j, (spectrum ℂ a).Finite)
    (y : Vanishing E) (hy : IsStarNormal y) (hs : quasispectrum ℂ y ⊆ sineSet) :
    (1 : ℂ) ∉ quasispectrum ℂ y := by
  intro h1
  have hyK (j : ℕ) (t : unitInterval) : spectrum ℂ ((y : Family E) j t) ⊆ sineSet := by
    let ev := (pathEval (E j) t).comp (coordHom E j)
    intro z hz
    have h := AlgHom.spectrum_apply_subset ev (y : Family E) hz
    have h' : z ∈ quasispectrum ℂ y := by rw [quasispectrum_vanishing E]; exact Or.inl h
    exact hs h'
  have hyn (j : ℕ) (t : unitInterval) : IsStarNormal ((y : Family E) j t) := by
    have hh := congrArg (fun a : Vanishing E => (a : Family E) j t) (hy.star_comm_self.eq)
    exact ⟨hh⟩
  have hyre : (ℜ y : Vanishing E) = 0 := by
    apply familyVal_injective E
    apply lp.ext
    funext j
    apply ContinuousMap.ext
    intro t
    let π := projIcc (0 : ℝ) 1 zero_le_one
    let f (s : ℝ) := (y : Family E) j (π s)
    have hf : Continuous f := ((y : Family E) j).continuous.comp continuous_projIcc
    have hf0 : f 0 = 0 := by
      change (y : Family E) j (π 0) = 0
      rw [show π 0 = (0 : unitInterval) from projIcc_of_mem _ (by constructor <;> norm_num)]
      exact (mem_vanishing E _).1 (familyVal_mem E y) j
    have hr := realPart_zero_of_normal_path (finite_spec j) hf hf0 (fun s => hyn j (π s)) (fun s => hyK j (π s)) t.val
    have hv : f t.val = (y : Family E) j t := by simp [f, π]
    rw [hv, realPart_apply_coe] at hr
    rw [realPart_apply_coe]
    exact hr
  have h1' : (1 : ℂ) ∈ quasispectrum ℂ (ℜ y : Vanishing E) := by
    rw [quasispectrum_realPart y hy]
    exact ⟨1, h1, by simp⟩
  simp [hyre, CFC.quasispectrum_zero_eq] at h1'

end Families

private abbrev PathAlg (n : ℕ) := C(unitInterval, Op (n + 1))
private abbrev Ops (N : ℕ → ℕ) := fun j => Op (N j + 1)
private abbrev OperatorFamily (N : ℕ → ℕ) := Family (Ops N)

private def polyPath (n : ℕ) (p : ℂ[X]) : PathAlg n :=
  ⟨fun t => aeval (((t.val : ℝ) : ℂ) • truncShift (n + 1)) p,
    p.continuous_aeval.comp ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)⟩

private theorem norm_interval_coe (t : unitInterval) : ‖((t.val : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_of_nonneg t.property.1]
  exact t.property.2

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 25000 in
private theorem spectrum_subset_sine_of_polynomials {N : ℕ → ℕ} (x : OperatorFamily N) (p : ℕ → ℂ[X])
    (e : ℕ → ℝ) (helim : Tendsto e atTop (𝓝 0)) (hp0 : ∀ j, (p j).eval 0 = 0)
    (hpnear : ∀ j z, ‖z‖ ≤ 1 → ∃ w ∈ sineSet, ‖w‖ ≤ 2 ∧ ‖(p j).eval z - w‖ < e j)
    (hx : ∀ j, x j = polyPath (N j) (p j)) : spectrum ℂ x ⊆ sineSet := by
  intro ζ hζ
  by_contra hK
  have hz0 : (0 : ℂ) ∈ sineSet := by simp [sineSet]
  have hζ0 : ζ ≠ 0 := fun h => hK (h.symm ▸ hz0)
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.mp isClosed_sineSet.isOpen_compl ζ hK
  let d := r / 2
  have hd0 : 0 < d := by change 0 < r / 2; positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (helim.eventually (Iio_mem_nhds hd0))
  let F : OperatorFamily N := algebraMap ℂ (OperatorFamily N) ζ - x
  have hF (j : ℕ) (t : unitInterval) :
      F j t = algebraMap ℂ (Op (N j + 1)) ζ -
        aeval (((t.val : ℝ) : ℂ) • truncShift (N j + 1)) (p j) := by
    change (algebraMap ℂ (Op (N j + 1)) ζ) - x j t = _
    rw [hx j]
    rfl
  have hunit (j : ℕ) : IsUnit (F j) := (ContinuousMap.isUnit_iff_forall_isUnit _).2 fun t => by
    rw [hF]
    exact isUnit_sub_aeval_scaled _ (hp0 j) _ hζ0
  have hnorm (j : ℕ) (hj : J ≤ j) : ‖Ring.inverse (F j)‖ ≤ 4 / d := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    rw [inverse_pathEval (Op (N j + 1)) (F j) (hunit j) t]
    rw [hF]
    apply norm_inverse_aeval_scaled _ (hp0 j) (norm_interval_coe t) hd0
    intro z hz
    obtain ⟨w, hwK, _, hpw⟩ := hpnear j z hz
    have hδ : r ≤ dist w ζ := le_of_not_gt fun hh => hrK hh hwK
    have htri : dist w ζ ≤ ‖(p j).eval z - w‖ + ‖ζ - (p j).eval z‖ := by
      calc
        _ ≤ dist w ((p j).eval z) + dist ((p j).eval z) ζ := dist_triangle _ _ _
        _ = _ := by rw [dist_comm w, dist_comm ((p j).eval z) ζ, dist_eq_norm, dist_eq_norm]
    have he := hJ j hj
    change e j < d at he
    dsimp only [d] at he ⊢
    linarith
  let M := max (4 / d) (∑ j ∈ Finset.range J, ‖Ring.inverse (F j)‖)
  apply (spectrum.mem_iff.mp hζ) (isUnit_of_uniform_inverses (Ops N) F hunit (M := M) fun j => ?_)
  by_cases hj : J ≤ j
  · exact (hnorm j hj).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    exact Finset.single_le_sum (f := fun j => ‖Ring.inverse (F j)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (lt_of_not_ge hj))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 25000 in
private theorem one_mem_spectrum_of_polynomials {N : ℕ → ℕ} (x : OperatorFamily N) (p : ℕ → ℂ[X])
    (e : ℕ → ℝ) (helim : Tendsto e atTop (𝓝 0)) (v : ∀ j, Vec (N j + 1))
    (hv0 : ∀ j, 0 < ‖v j‖)
    (hverr : ∀ j, ‖((1 : Op (N j + 1)) - aeval (truncShift (N j + 1)) (p j)) (v j)‖ < 2 * e j * ‖v j‖)
    (hx : ∀ j, x j = polyPath (N j) (p j)) : (1 : ℂ) ∈ spectrum ℂ x := by
  rw [spectrum.mem_iff, map_one]
  intro hu
  obtain ⟨g, hg⟩ := hu.exists_left_inv
  have ht : Tendsto (fun j => 2 * e j * ‖g‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul helim).mul
      (tendsto_const_nhds (x := ‖g‖))
  obtain ⟨j, hj⟩ := (ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  change 2 * e j * ‖g‖ < 1 at hj
  have heq := congrArg (fun f : OperatorFamily N => f j (1 : unitInterval)) hg
  have hleft : g j 1 * (1 - aeval (truncShift (N j + 1)) (p j)) = 1 := by
    change g j 1 * (1 - x j 1) = 1 at heq
    rw [hx j] at heq
    change g j 1 * (1 - aeval (((1 : ℝ) : ℂ) • truncShift (N j + 1)) (p j)) = 1 at heq
    simpa only [Complex.ofReal_one, one_smul] using heq
  have hgn : ‖g j 1‖ ≤ ‖g‖ :=
    (ContinuousMap.norm_coe_le_norm _ _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
  let w : Op (N j + 1) := 1 - aeval (truncShift (N j + 1)) (p j)
  have hv : (g j 1) (w (v j)) = v j := by
    change (g j 1 * w) (v j) = v j
    rw [show g j 1 * w = 1 from hleft, one_apply_eq_self]
  have hlt : ‖v j‖ < ‖v j‖ := calc
    ‖v j‖ = ‖(g j 1) (w (v j))‖ := congrArg norm hv.symm
    _ ≤ ‖g j 1‖ * ‖w (v j)‖ := (g j 1).le_opNorm _
    _ ≤ ‖g‖ * (2 * e j * ‖v j‖) := mul_le_mul hgn (hverr j).le (norm_nonneg _) (norm_nonneg _)
    _ = (2 * e j * ‖g‖) * ‖v j‖ := by ring
    _ < ‖v j‖ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hj (hv0 j)
  exact (lt_irrefl _ hlt)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 25000 in
-- The polynomial paths have pointwise spectrum {0}, while their bounded family
-- has 1 in its spectrum by the approximate eigenvectors at the right endpoint.
private theorem no_normal_match
    (hyp : ∀ (A : Type) [NonUnitalCStarAlgebra A] (x : A),
      ∃ y : A, IsStarNormal y ∧ quasispectrum ℂ y = quasispectrum ℂ x) : False := by
  classical
  let e (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have he0 (j : ℕ) : 0 < e j := by change 0 < ((j : ℝ) + 1)⁻¹; positivity
  have he1 (j : ℕ) : e j ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1 : ℝ) ≤ (j : ℝ) + 1)
  have helim : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  choose p hp0 hp1 hpnear using fun j => poly_near_sineSet (he0 j)
  choose N v hv0 hverr using fun j => approx_one (p j) (he0 j) (hp1 j)
  let x : OperatorFamily N := ⟨fun j => polyPath (N j) (p j), memℓp_infty ⟨3, by
    rintro _ ⟨j, rfl⟩
    apply (ContinuousMap.norm_le _ (by norm_num)).2
    intro t
    apply norm_aeval_scaled _ _ (norm_interval_coe t) (by norm_num)
    intro z hz
    obtain ⟨w, _, hw, hpw⟩ := hpnear j z hz
    have h := norm_add_le ((p j).eval z - w) w
    rw [sub_add_cancel] at h
    linarith [he1 j]⟩⟩
  have hx0 : x ∈ vanishing (Ops N) := by
    apply (mem_vanishing (Ops N) x).2
    intro j
    have hcoeff : (p j).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hp0 j
    change aeval ((0 : ℂ) • truncShift (N j + 1)) (p j) = 0
    have hz : (0 : ℂ) • truncShift (N j + 1) = 0 := by
      ext1 u
      change (0 : ℂ) • (truncShift (N j + 1)) u = 0
      exact zero_smul ℂ _
    rw [hz, ← Polynomial.coeff_zero_eq_aeval_zero', hcoeff, map_zero]
  let a : Vanishing (Ops N) := (⟨x, hx0⟩ : vanishing (Ops N))
  have hsx := spectrum_subset_sine_of_polynomials x p e helim hp0 hpnear (fun _ => rfl)
  have h1x := one_mem_spectrum_of_polynomials x p e helim v hv0 hverr (fun _ => rfl)
  obtain ⟨y, hy, hys⟩ := hyp (Vanishing (Ops N)) a
  have hyK : quasispectrum ℂ y ⊆ sineSet := by
    rw [hys, quasispectrum_vanishing (Ops N)]
    refine union_subset hsx ?_
    simp [sineSet]
  apply one_not_mem_of_normal_quasispectrum_subset (Ops N) (fun _ z => finite_spectrum_op z) y hy hyK
  rw [hys, quasispectrum_vanishing (Ops N)]
  exact Or.inl h1x

end OMA.P492299

open OMA.P492299 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492299.main) := by
  intro h
  exact no_normal_match h.2
