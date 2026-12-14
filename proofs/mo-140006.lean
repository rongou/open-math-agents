import OMAStatements.S_mo_140006
/- References:
A. B. Olde Daalhuis, NIST Digital Library of Mathematical Functions, Euler integral and transformation (2010), https://dlmf.nist.gov/15.6.E1 and https://dlmf.nist.gov/15.8.E1
Carlo Beenakker and Ira Gessel, MathOverflow 140006 answer and comments (2013), https://mathoverflow.net/a/140017
Repository adaptations: proofs/mse-2306090.lean, proofs/Transcendental.transcendental_gamma_one_div_three.R1.H2.lean, proofs/Erdos230.erdos_230.variants.ultraflat.R1.H1.lean
-/

open MeasureTheory Filter Topology Set
open OMA.S_mo_140006
open scoped BigOperators

namespace OMA.P_mo_140006.Euler

private lemma beta_real (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hc := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hB : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    obtain ⟨h0, h1⟩ := ht
    have e1 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow h0, Complex.ofReal_sub, Complex.ofReal_one]
    have e2 : (1 - (t : ℂ)) ^ ((b : ℂ) - 1) = (((1 - t) ^ (b - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (sub_nonneg.mpr h1), Complex.ofReal_sub, Complex.ofReal_sub,
        Complex.ofReal_one]
    simp only
    rw [e1, e2, Complex.ofReal_mul]
  have hsum : (a : ℂ) + (b : ℂ) = ((a + b : ℝ) : ℂ) := by push_cast; ring
  rw [hB, hsum, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hc
  have hpos : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [eq_div_iff hpos]
  have key : ((∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) *
      ((Real.Gamma (a + b) : ℝ) : ℂ) = ((Real.Gamma a * Real.Gamma b : ℝ) : ℂ) := by
    push_cast
    linear_combination -hc
  exact_mod_cast key

private lemma descPochhammer_smeval_eq_prod (b : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval (b + (n : ℝ) - 1) = ∏ k ∈ Finset.range n, (b + (k : ℝ)) := by
  induction n generalizing b with
  | zero => simp [descPochhammer_zero]
  | succ n ih =>
    rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X]
    have hcomp : ((descPochhammer ℤ n).comp (Polynomial.X - 1)).smeval (b + ((n + 1 : ℕ) : ℝ) - 1) =
        (descPochhammer ℤ n).smeval (b + (n : ℝ) - 1) := by
      rw [Polynomial.smeval_comp]
      simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one]
      congr 1; push_cast; ring
    rw [hcomp, ih b, Finset.prod_range_succ]
    have : b + ((n + 1 : ℕ) : ℝ) - 1 = b + (n : ℝ) := by push_cast; ring
    rw [this, pow_one, mul_comm]

private lemma ring_choose_eq_prod_div_fact (b : ℝ) (n : ℕ) :
    Ring.choose (b + (n : ℝ) - 1) n =
      (∏ k ∈ Finset.range n, (b + (k : ℝ))) / (n.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, descPochhammer_smeval_eq_prod, smul_eq_mul, div_eq_inv_mul]

private lemma hasSum_one_sub_rpow_neg (b y : ℝ) (hy : |y| < 1) :
    HasSum (fun n : ℕ => ((∏ k ∈ Finset.range n, (b + (k : ℝ))) / (n.factorial : ℝ)) * y ^ n)
      ((1 - y) ^ (-b)) := by
  have hfps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero b
  have hy_ball : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr hy
  have hsum := hfps.hasSum hy_ball
  have h1y : 0 < 1 - y := by linarith [(abs_lt.mp hy).2]
  have hrpow : 1 / (1 - y) ^ b = (1 - y) ^ (-b) := by
    rw [Real.rpow_neg (le_of_lt h1y), one_div]
  rw [zero_add, hrpow] at hsum
  refine hsum.congr_fun (fun n => ?_)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ring_choose_eq_prod_div_fact]

private lemma summable_norm_poch_div_fact (b z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => |((∏ k ∈ Finset.range n, (b + (k : ℝ))) / (n.factorial : ℝ)) * z ^ n|) := by
  set r : ℝ := (|z| + 1) / 2
  have hr_pos : 0 < r := by simp only [r]; linarith [abs_nonneg z]
  have hzr : |z| < r := by simp only [r]; linarith
  have hr1 : |r| < 1 := by rw [abs_of_pos hr_pos]; simp only [r]; linarith
  have hs_r := (hasSum_one_sub_rpow_neg b r hr1).summable
  have ht0 : Tendsto (fun n : ℕ => ((∏ k ∈ Finset.range n, (b + (k : ℝ))) / (n.factorial : ℝ)) * r ^ n)
      atTop (nhds 0) := hs_r.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) 1 one_pos
  have hratio_lt : |z| / r < 1 := (div_lt_one hr_pos).mpr hzr
  have hgeom : Summable (fun n : ℕ => (|z| / r) ^ n) :=
    summable_geometric_of_lt_one (div_nonneg (abs_nonneg z) (le_of_lt hr_pos)) hratio_lt
  apply Summable.of_norm_bounded_eventually (g := fun n : ℕ => (|z| / r) ^ n) hgeom
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop N] with n hn
  have hbd : |((∏ k ∈ Finset.range n, (b + (k : ℝ))) / (n.factorial : ℝ)) * r ^ n| < 1 := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero] at h
    exact h
  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_pow]
  rw [abs_mul, abs_pow, abs_of_pos hr_pos] at hbd
  have hrne : r ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hr_pos)
  calc |(∏ k ∈ Finset.range n, (b + (k : ℝ))) / (n.factorial : ℝ)| * |z| ^ n
      = (|(∏ k ∈ Finset.range n, (b + (k : ℝ))) / (n.factorial : ℝ)| * r ^ n) * (|z| / r) ^ n := by
        rw [show (|z| / r) ^ n = |z| ^ n / r ^ n from div_pow |z| r n, mul_assoc,
            mul_div_cancel₀ _ hrne]
    _ ≤ 1 * (|z| / r) ^ n := mul_le_mul_of_nonneg_right (le_of_lt hbd) (by positivity)
    _ = (|z| / r) ^ n := one_mul _

private noncomputable def beta (a d : ℝ) : ℝ :=
  Real.Gamma a * Real.Gamma d / Real.Gamma (a + d)

private noncomputable def weight (a d t : ℝ) : ℝ :=
  t ^ (a - 1) * (1 - t) ^ (d - 1)

private lemma beta_pos {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : 0 < beta a d :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hd))
    (Real.Gamma_pos_of_pos (add_pos ha hd))

private lemma weight_integral {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∫ t in Ioo (0 : ℝ) 1, weight a d t) = beta a d := by
  have h := beta_real a d ha hd
  rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h

private lemma weight_nonneg (a d : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ weight a d t :=
  mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)

private lemma weight_integrable {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    IntegrableOn (weight a d) (Ioo (0 : ℝ) 1) := by
  have h := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (d : ℂ))
    (by simpa using ha) (by simpa using hd)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h.norm
  refine (hi.mono_set Ioo_subset_Ioc_self).congr ?_
  change ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 1), _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with t ht
  have ht' : 0 < 1 - t := sub_pos.mpr ht.2
  change ‖(t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((d : ℂ) - 1)‖ = weight a d t
  rw [norm_mul,
    show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (d : ℂ) - 1 = ((d - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
    Complex.norm_cpow_eq_rpow_re_of_pos ht']
  simp [weight]

private lemma gamma_shift {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = pochhammerReal a n * Real.Gamma a := by
  induction n with
  | zero => simp [pochhammerReal]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by linarith : a + n ≠ 0),
      ih]
    simp only [pochhammerReal, Finset.prod_range_succ]
    ring

private lemma beta_shift {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (n : ℕ) :
    beta (a + n) d = beta a d * (pochhammerReal a n / pochhammerReal (a + d) n) := by
  have hg := Real.Gamma_pos_of_pos (add_pos ha hd)
  have hp : 0 < pochhammerReal (a + d) n :=
    Finset.prod_pos fun k _ => add_pos_of_pos_of_nonneg (add_pos ha hd) (Nat.cast_nonneg k)
  unfold beta
  rw [show a + (n : ℝ) + d = a + d + n by ring, gamma_shift ha, gamma_shift (add_pos ha hd)]
  field_simp [hg.ne', hp.ne']

private lemma euler_integral {a d x : ℝ} (b : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioo (0 : ℝ) 1, weight a d t * (1 - x * t) ^ (-b)) =
      beta a d * hypergeometric2F1 a b (a + d) x := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let k : ℕ → ℝ := fun n => pochhammerReal b n / (n.factorial : ℝ) * x ^ n
  let f : ℕ → ℝ → ℝ := fun n t => (k n * t ^ n) * weight a d t
  have hw : Integrable (weight a d) μ := weight_integrable ha hd
  have hxabs : |x| < 1 := by simpa [abs_of_pos hx.1] using hx.2
  have hk : Summable fun n => ‖k n‖ := by
    simpa only [k, pochhammerReal, Real.norm_eq_abs] using summable_norm_poch_div_fact b x hxabs
  have hmeas (n : ℕ) : AEStronglyMeasurable (f n) μ := by
    exact ((continuous_const.mul (continuous_id.pow n)).aestronglyMeasurable).mul hw.1
  have hbound (n : ℕ) :
      ∀ᵐ t ∂μ, ‖f n t‖ ≤ ‖k n‖ * weight a d t := by
    have ht : ∀ᵐ t ∂μ, t ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [ht] with t ht
    simp only [f, norm_mul, Real.norm_of_nonneg (weight_nonneg a d ht),
      Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
    have hw0 := weight_nonneg a d ht
    have hle := pow_le_one₀ ht.1.le ht.2.le (n := n)
    calc
      _ ≤ ‖k n‖ * 1 * weight a d t := by gcongr
      _ = _ := by rw [mul_one]
  have hf (n : ℕ) : Integrable (f n) μ :=
    (hw.const_mul ‖k n‖).mono' (hmeas n) (hbound n)
  have hsum : Summable (fun n => ∫ t, ‖f n t‖ ∂μ) := by
    refine (hk.mul_right (∫ t, weight a d t ∂μ)).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    rw [← integral_const_mul]
    exact integral_mono_ae (hf n).norm (hw.const_mul _) (hbound n)
  calc
    _ = ∫ t, ∑' n : ℕ, f n t ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hxt : |x * t| < 1 := by
        rw [abs_of_pos (mul_pos hx.1 ht.1)]
        exact (mul_le_of_le_one_right hx.1.le ht.2.le).trans_lt hx.2
      have h := (hasSum_one_sub_rpow_neg b (x * t) hxt).mul_right (weight a d t)
      have hh : HasSum (fun n => f n t) ((1 - x * t) ^ (-b) * weight a d t) := by
        simpa [f, k, pochhammerReal, mul_pow, mul_assoc] using h
      exact (mul_comm _ _).trans hh.tsum_eq.symm
    _ = ∑' n : ℕ, ∫ t, f n t ∂μ :=
      (integral_tsum_of_summable_integral_norm hf hsum).symm
    _ = _ := by
      unfold hypergeometric2F1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      have hh : (∫ t, f n t ∂μ) = k n * (∫ t, weight (a + n) d t ∂μ) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        have hp : t ^ (a + (n : ℝ) - 1) = t ^ (a - 1) * t ^ n := by
          rw [show a + (n : ℝ) - 1 = (a - 1) + (n : ℝ) by ring,
            Real.rpow_add ht.1, Real.rpow_natCast]
        simp only [f, weight, hp]
        ring
      rw [hh, weight_integral (by positivity) hd, beta_shift ha hd]
      simp only [k]
      ring


private lemma euler_change (a d x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioo (0 : ℝ) 1, weight a d t * (1 - x * t) ^ (-(a + d - 1))) =
      (1 - x) ^ (1 - a) * (∫ t in Ioo (0 : ℝ) 1, weight d a t * (1 - x * t) ^ (-(1 : ℝ))) := by
  let g : ℝ → ℝ := fun t => (1 - t) / (1 - x * t)
  have hx' : 0 < 1 - x := sub_pos.mpr hx.2
  have hbase {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < 1 - x * t := by
    have hxt := mul_lt_mul_of_pos_left ht.2 hx.1
    linarith
  have hg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : g t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (sub_pos.mpr ht.2) (hbase ht), (div_lt_one (hbase ht)).2 ?_⟩
    have hm := mul_pos hx' ht.1
    linarith
  have hid {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - x * g t = (1 - x) / (1 - x * t) := by
    dsimp [g]
    field_simp [(hbase ht).ne']
    ring
  have hleft {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - g t = (t * (1 - x)) / (1 - x * t) := by
    apply (eq_div_iff (hbase ht).ne').2
    change (1 - (1 - t) / (1 - x * t)) * (1 - x * t) = _
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (hbase ht).ne']
    ring
  have hinv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : g (g t) = t := by
    change (1 - g t) / (1 - x * g t) = t
    rw [hid ht, hleft ht, mul_div_assoc]
    exact mul_div_cancel_right₀ t (div_pos hx' (hbase ht)).ne'
  have himage : g '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hg hu
    · intro ht
      exact ⟨g t, hg ht, hinv ht⟩
  have hinj : InjOn g (Ioo (0 : ℝ) 1) := by
    intro t ht u hu htu
    rw [← hinv ht, ← hinv hu, htu]
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt g (-(1 - x) / (1 - x * t) ^ 2) (Ioo (0 : ℝ) 1) t := by
    have h₁ : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h₂ : HasDerivAt (fun t : ℝ => 1 - x * t) (-x) t := by
      simpa using ((hasDerivAt_id t).const_mul x).const_sub (1 : ℝ)
    have hh := h₁.div h₂ (hbase ht).ne'
    convert hh.hasDerivWithinAt using 1 <;> first | rfl | ring
  let f : ℝ → ℝ := fun t => weight a d t * (1 - x * t) ^ (-(a + d - 1))
  rw [← integral_const_mul]
  change (∫ t in Ioo (0 : ℝ) 1, f t) =
    ∫ t in Ioo (0 : ℝ) 1, (1 - x) ^ (1 - a) * (weight d a t * (1 - x * t) ^ (-(1 : ℝ)))
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, |-(1 - x) / (1 - x * t) ^ 2| • f (g t) := by
      have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj f
      rwa [himage] at h
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have h1t := sub_pos.mpr ht.2
      have hden := hbase ht
      have hg' : g t = (1 - t) / (1 - x * t) := rfl
      have hnum : (1 - x) * (1 - x) ^ (d - 1) * (1 - x) ^ (-(a + d - 1)) =
          (1 - x) ^ (1 - a) := by
        conv_lhs => enter [1, 1]; rw [← Real.rpow_one (1 - x)]
        rw [← Real.rpow_add hx', ← Real.rpow_add hx']
        congr 1
        ring
      have hdenom : (1 - x * t) ^ 2 * (1 - x * t) ^ (a - 1) *
          (1 - x * t) ^ (d - 1) * (1 - x * t) ^ (-(a + d - 1)) = (1 - x * t) := by
        rw [← Real.rpow_two, ← Real.rpow_add hden, ← Real.rpow_add hden, ← Real.rpow_add hden]
        rw [show (2 : ℝ) + (a - 1) + (d - 1) + -(a + d - 1) = 1 by ring, Real.rpow_one]
      simp only [f, weight, smul_eq_mul, abs_div, abs_neg,
        abs_of_pos hx', abs_of_pos (pow_pos hden _), Real.rpow_neg_one]
      rw [hleft ht, hid ht, hg']
      rw [Real.div_rpow h1t.le hden.le, Real.div_rpow (mul_pos ht.1 hx').le hden.le,
        Real.mul_rpow ht.1.le hx'.le, Real.div_rpow hx'.le hden.le]
      calc
        _ = ((1 - x) * (1 - x) ^ (d - 1) * (1 - x) ^ (-(a + d - 1))) *
            (t ^ (d - 1) * (1 - t) ^ (a - 1)) /
            ((1 - x * t) ^ 2 * (1 - x * t) ^ (a - 1) *
              (1 - x * t) ^ (d - 1) * (1 - x * t) ^ (-(a + d - 1))) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ = _ := by rw [hnum, hdenom]; ring

lemma pointwise_euler (α A x : ℝ) (hα : 1 < α) (hA : A < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x =
      hypergeometric2F1 (α - 1) 1 (α - A) x := by
  let a := 1 - A
  let d := α - 1
  have ha : 0 < a := sub_pos.mpr hA
  have hd : 0 < d := sub_pos.mpr hα
  have hh := euler_change a d x hx
  rw [euler_integral (a + d - 1) ha hd hx, euler_integral 1 hd ha hx] at hh
  have hB : beta d a = beta a d := by simp only [beta, mul_comm, add_comm]
  have hsum : a + d = α - A := by dsimp [a, d]; ring
  have hsum' : d + a = α - A := by rw [add_comm, hsum]
  have hb : a + d - 1 = α - 1 - A := by dsimp [a, d]; ring
  have hexp : 1 - a = A := by dsimp [a]; ring
  rw [hB, hb, hsum, hsum', hexp] at hh
  have hBpos := beta_pos ha hd
  have heq :
      hypergeometric2F1 a (α - 1 - A) (α - A) x =
        (1 - x) ^ A * hypergeometric2F1 d 1 (α - A) x := by
    apply mul_left_cancel₀ hBpos.ne'
    linarith only [hh, show
      beta a d * ((1 - x) ^ A * hypergeometric2F1 d 1 (α - A) x) =
      (1 - x) ^ A * (beta a d * hypergeometric2F1 d 1 (α - A) x) by ring]
  change (1 - x) ^ (-A) * hypergeometric2F1 a (α - 1 - A) (α - A) x = _
  rw [heq, ← mul_assoc, ← Real.rpow_add (sub_pos.mpr hx.2), neg_add_cancel, Real.rpow_zero, one_mul]

end OMA.P_mo_140006.Euler

namespace OMA.P_mo_140006

lemma poch_succ (r : ℝ) (n : ℕ) :
    pochhammerReal r (n + 1) = pochhammerReal r n * (r + n) :=
  Finset.prod_range_succ _ _

lemma poch_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < pochhammerReal r n := by
  exact Finset.prod_pos fun k _ => add_pos_of_pos_of_nonneg hr (Nat.cast_nonneg k)

noncomputable def ratio (d c : ℝ) (n : ℕ) : ℝ :=
  pochhammerReal d n / pochhammerReal c n

lemma ratio_nonneg {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (n : ℕ) :
    0 ≤ ratio d c n :=
  div_nonneg (poch_pos hd n).le (poch_pos hc n).le

lemma ratio_step {d c : ℝ} (hc : 0 < c) (n : ℕ) :
    ratio d c n - ratio d c (n + 1) =
      (c - d) * (ratio d c n / (c + n)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold ratio
  simp only [poch_succ]
  field_simp [(poch_pos hc n).ne', (add_pos_of_pos_of_nonneg hc hn).ne']
  ring

lemma sum_range_diff (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (f n - f (n + 1))) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

lemma summable_ratio_div {α A : ℝ} (hα : 1 < α) (hA : A < 1) :
    Summable (fun n : ℕ => ratio (α - 1) (α - A) n / (α + n)) := by
  have hd : 0 < α - 1 := sub_pos.mpr hα
  have ha : 0 < 1 - A := sub_pos.mpr hA
  have hc : 0 < α - A := by linarith
  let C := (1 + |A|) / (1 - A)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hnonneg := ratio_nonneg hd hc
  have hterm (n : ℕ) : 0 ≤ ratio (α - 1) (α - A) n / (α + n) :=
    div_nonneg (hnonneg n) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  refine summable_of_sum_range_le (c := C) hterm fun N => ?_
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        C * (ratio (α - 1) (α - A) n - ratio (α - 1) (α - A) (n + 1)) := by
      apply Finset.sum_le_sum
      intro n _
      have hn := Nat.cast_nonneg (α := ℝ) n
      have hp : 0 < α + (n : ℝ) := by linarith
      have hq : 0 < α - A + (n : ℝ) := by linarith
      have hb : α - A + (n : ℝ) ≤ (1 + |A|) * (α + n) := by
        have hmul := mul_nonneg (abs_nonneg A) (show 0 ≤ α + (n : ℝ) - 1 by linarith)
        nlinarith [neg_abs_le A]
      rw [ratio_step hc, show α - A - (α - 1) = 1 - A by ring]
      have heq : C * ((1 - A) * (ratio (α - 1) (α - A) n / (α - A + n))) =
          (1 + |A|) * ratio (α - 1) (α - A) n / (α - A + n) := by
        dsimp [C]
        field_simp [ha.ne', hq.ne']
      rw [heq, div_le_div_iff₀ hp hq]
      nlinarith only [mul_le_mul_of_nonneg_right hb (hnonneg n)]
    _ = C * (1 - ratio (α - 1) (α - A) N) := by
      rw [← Finset.mul_sum, sum_range_diff]
      simp [ratio, pochhammerReal]
    _ ≤ C := by nlinarith [mul_nonneg hC (hnonneg N)]

lemma poch_one (n : ℕ) : pochhammerReal 1 n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [pochhammerReal]
  | succ n ih => rw [poch_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring

lemma poch_shift (r : ℝ) (n : ℕ) :
    r * pochhammerReal (r + 1) n = (r + n) * pochhammerReal r n := by
  induction n with
  | zero => simp [pochhammerReal]
  | succ n ih =>
    rw [poch_succ, poch_succ, ← mul_assoc, ih, Nat.cast_succ]
    ring

lemma reciprocal_diff (a : ℝ) (ha : 0 < a) :
    HasSum (fun n : ℕ => 1 / (a + (n : ℝ)) - 1 / (a + ((n + 1 : ℕ) : ℝ))) (1 / a) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [sum_range_diff]
    have ht : Tendsto (fun n : ℕ => 1 / (a + (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub ht
  · intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Nat.cast_succ]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))

lemma hasSum_at_zero {α : ℝ} (hα : 1 < α) :
    HasSum (fun n : ℕ => ratio (α - 1) α n / (α + n)) 1 := by
  have hd : 0 < α - 1 := sub_pos.mpr hα
  have hbase := (reciprocal_diff (α - 1) hd).mul_left (α - 1)
  have hvalue : (α - 1) * (1 / (α - 1)) = 1 := by field_simp [hd.ne']
  rw [hvalue] at hbase
  refine hbase.congr_fun fun n => ?_
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hp : 0 < α + (n : ℝ) := by linarith
  have hq : 0 < α - 1 + (n : ℝ) := by linarith
  have hs := poch_shift (α - 1) n
  rw [show α - 1 + 1 = α by ring] at hs
  have hr : ratio (α - 1) α n = (α - 1) / (α - 1 + n) := by
    unfold ratio
    apply (div_eq_div_iff (poch_pos (show 0 < α by linarith) n).ne' hq.ne').2
    linarith only [hs]
  rw [hr, Nat.cast_add, Nat.cast_one]
  have heq : α - 1 + ((n : ℝ) + 1) = α + n := by ring
  rw [heq]
  field_simp [hp.ne', hq.ne']
  ring

lemma hasSum_square_shift {α : ℝ} (hα : 1 < α) :
    Summable (fun n : ℕ => 1 / (α + (n : ℝ)) ^ 2) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  refine h.summable.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one]
  apply one_div_le_one_div_of_le (by positivity)
  have hn := Nat.cast_nonneg (α := ℝ) n
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

lemma hasSum_at_neg_one {α : ℝ} (hα : 1 < α) :
    HasSum (fun n : ℕ => ratio (α - 1) (α + 1) n / (α + n))
      (α * (1 - (α - 1) * ∑' n : ℕ, 1 / (α + (n : ℝ)) ^ 2)) := by
  have hd : 0 < α - 1 := sub_pos.mpr hα
  have ha : 0 < α := by linarith
  have hbase := ((reciprocal_diff (α - 1) hd).sub (hasSum_square_shift hα).hasSum).mul_left
    (α * (α - 1))
  have hvalue : α * (α - 1) * ((1 / (α - 1)) - ∑' n : ℕ, 1 / (α + (n : ℝ)) ^ 2) =
      α * (1 - (α - 1) * ∑' n : ℕ, 1 / (α + (n : ℝ)) ^ 2) := by
    field_simp [hd.ne']
  rw [hvalue] at hbase
  refine hbase.congr_fun fun n => ?_
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hp : 0 < α + (n : ℝ) := by linarith
  have hq : 0 < α - 1 + (n : ℝ) := by linarith
  have hs₁ := poch_shift (α - 1) n
  rw [show α - 1 + 1 = α by ring] at hs₁
  have hs₂ := poch_shift α n
  have hr : ratio (α - 1) (α + 1) n = (α * (α - 1)) / ((α - 1 + n) * (α + n)) := by
    unfold ratio
    apply (div_eq_div_iff (poch_pos (show 0 < α + 1 by linarith) n).ne'
      (mul_pos hq hp).ne').2
    calc
      _ = (α + n) * ((α - 1 + n) * pochhammerReal (α - 1) n) := by ring
      _ = (α + n) * ((α - 1) * pochhammerReal α n) := by rw [← hs₁]
      _ = (α - 1) * ((α + n) * pochhammerReal α n) := by ring
      _ = _ := by rw [← hs₂]; ring
  rw [hr, Nat.cast_add, Nat.cast_one]
  have heq : α - 1 + ((n : ℝ) + 1) = α + n := by ring
  rw [heq]
  field_simp [hp.ne', hq.ne']
  ring

lemma square_tail_two :
    (∑' n : ℕ, 1 / ((2 : ℝ) + n) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
  have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  norm_num [Finset.sum_range_succ] at h
  exact (h.congr_fun fun n => by ring).tsum_eq


noncomputable def integrand (α A x : ℝ) : ℝ :=
  x ^ (α - 1) * (1 - x) ^ (-A) * hypergeometric2F1 (1 - A) (α - 1 - A) (α - A) x

lemma integral_eq_series {α A : ℝ} (hα : 1 < α) (hA : A < 1) :
    (∫ x in Ioo (0 : ℝ) 1, integrand α A x) =
      ∑' n : ℕ, ratio (α - 1) (α - A) n / (α + n) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let r := ratio (α - 1) (α - A)
  let F : ℕ → ℝ → ℝ := fun n x => r n * x ^ (α + (n : ℝ) - 1)
  have hr := ratio_nonneg (show 0 < α - 1 by linarith) (show 0 < α - A by linarith)
  have hpow (n : ℕ) : IntegrableOn (fun x : ℝ => x ^ (α + (n : ℝ) - 1)) (Ioo 0 1) := by
    have hn := Nat.cast_nonneg (α := ℝ) n
    have h : IntervalIntegrable (fun x : ℝ => x ^ (α + (n : ℝ) - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h).mono_set Ioo_subset_Ioc_self
  have hF (n : ℕ) : Integrable (F n) μ := (hpow n).const_mul (r n)
  have hFi (n : ℕ) : (∫ x, F n x ∂μ) = r n / (α + n) := by
    have hn := Nat.cast_nonneg (α := ℝ) n
    dsimp [F, μ]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < α + (n : ℝ) - 1)), sub_add_cancel,
      Real.one_rpow, Real.zero_rpow (by linarith : α + (n : ℝ) ≠ 0), sub_zero, div_eq_mul_inv, one_mul]
    rw [div_eq_mul_inv]
  have hnorm (n : ℕ) : (∫ x, ‖F n x‖ ∂μ) = r n / (α + n) := by
    rw [← hFi n]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    exact Real.norm_of_nonneg (mul_nonneg (hr n) (Real.rpow_nonneg hx.1.le _))
  have hs : Summable (fun n : ℕ => ∫ x, ‖F n x‖ ∂μ) := by
    simpa only [hnorm] using summable_ratio_div hα hA
  calc
    _ = ∫ x, ∑' n, F n x ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      change integrand α A x = ∑' n, F n x
      unfold integrand
      rw [mul_assoc, OMA.P_mo_140006.Euler.pointwise_euler α A x hα hA hx, hypergeometric2F1, ← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp [F, r, ratio]
      have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
      rw [poch_one, show α + (n : ℝ) - 1 = (α - 1) + (n : ℝ) by ring,
        Real.rpow_add hx.1, Real.rpow_natCast]
      field_simp [hfact]
    _ = ∑' n, ∫ x, F n x ∂μ := (integral_tsum_of_summable_integral_norm hF hs).symm
    _ = _ := tsum_congr hFi

lemma series_eq_three {α A : ℝ} (hα : 1 < α) :
    (∑' n : ℕ, ratio (α - 1) (α - A) n / (α + n)) =
      (1 / α) * hypergeometric3F2 1 (α - 1) α (α - A) (α + 1) 1 := by
  have ha : 0 < α := by linarith
  unfold hypergeometric3F2
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hpos : 0 < α + (n : ℝ) := by linarith
  have hpf := poch_pos (show 0 < α + 1 by linarith) n
  have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
  have h := poch_shift α n
  have heq : pochhammerReal α n / pochhammerReal (α + 1) n = α / (α + n) := by
    apply (div_eq_div_iff hpf.ne' hpos.ne').2
    linarith only [h]
  simp only [poch_one, one_pow, mul_one]
  unfold ratio
  rw [show (n.factorial : ℝ) * pochhammerReal (α - 1) n * pochhammerReal α n /
      (pochhammerReal (α - A) n * pochhammerReal (α + 1) n * (n.factorial : ℝ)) =
      (pochhammerReal (α - 1) n / pochhammerReal (α - A) n) *
      (pochhammerReal α n / pochhammerReal (α + 1) n) by
    field_simp [hfact]]
  rw [heq]
  field_simp [ha.ne', hpos.ne']

end OMA.P_mo_140006

open OMA.P_mo_140006

theorem OMA.solution : type_of% @OMA.S_mo_140006.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α A hα hA
    have h := integral_eq_series hα hA
    refine ⟨?_, ?_, h.trans (series_eq_three hα)⟩
    · simpa [ratio, div_div] using summable_ratio_div hα hA
    · simpa [ratio, div_div, integrand] using h
  · intro α hα
    have h := (integral_eq_series hα (by norm_num : (0 : ℝ) < 1)).trans
      (by simpa using (hasSum_at_zero hα).tsum_eq)
    simpa [integrand, Real.rpow_zero] using h
  · intro α hα
    have h := (integral_eq_series hα (by norm_num : (-1 : ℝ) < 1)).trans
      (by simpa using (hasSum_at_neg_one hα).tsum_eq)
    have hb : α - 1 - (-1) = α := by ring
    norm_num [integrand, hb, sub_neg_eq_add, Real.rpow_one] at h
    simpa only [one_div] using h
  · have h := (integral_eq_series (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 1)).trans
      (by simpa using (hasSum_at_neg_one (by norm_num : (1 : ℝ) < 2)).tsum_eq)
    have htail := square_tail_two
    simp only [one_div] at htail
    rw [htail] at h
    convert h using 1
    · norm_num [integrand, Real.rpow_one]
    · ring
