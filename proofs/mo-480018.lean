import OMAStatements.S_mo_480018

/-!
Azoth's logarithmic sine integral, https://mathoverflow.net/questions/480018 .
The proof uses an exponential cutoff, continues the Mellin identity through
the Gamma poles, and removes the cutoff by Abel's theorem for improper
integrals. The finite answer separates the universal derivatives of Gamma at
one from the elementary terms at each Fourier frequency.
-/

section

open Finset

namespace LogSineMellin

/-- Frequency and signed multiplicity in the exponential expansion of sin(x)^q. -/
def frequency (q k : ℕ) : ℤ := 2 * (k : ℤ) - q
def coefficient (q k : ℕ) : ℤ := (-1 : ℤ) ^ (q-k) * q.choose k

/-- The first q frequency moments vanish. These zeros remove the poles
encountered when the Mellin transform is evaluated at the requested integers. -/
theorem moment_zero {m q : ℕ} (lt : m < q) :
    (∑ k ∈ range (q+1), (coefficient q k : ℂ) * (frequency q k : ℂ)^m) = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℂ) lt) (-(q:ℂ)/2)
  rw [fwdDiff_iter_eq_sum_shift] at h
  change (∑ k ∈ range (q+1), coefficient q k • (-(q:ℂ)/2 + k • (1:ℂ))^m) = 0 at h
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  calc
    _ = ∑ k ∈ range (q+1), (2:ℂ)^m *
        ((coefficient q k : ℂ) * (-(q:ℂ)/2 + k)^m) := by
      apply sum_congr rfl; intro k _
      have eq : (frequency q k : ℂ) = 2 * (-(q:ℂ)/2 + k) := by
        simp [frequency]; ring
      rw [eq, mul_pow]; ring
    _ = 0 := by rw [← mul_sum, h, mul_zero]

/-- Finite Fourier formula before analytic continuation. -/
theorem fourier (q : ℕ) (x : ℂ) :
    (2 * Complex.I * Complex.sin x)^q =
      ∑ k ∈ range (q+1), (coefficient q k : ℂ) *
        Complex.exp ((frequency q k : ℂ) * x * Complex.I) := by
  have sine : 2 * Complex.I * Complex.sin x =
      Complex.exp (x * Complex.I) + (-Complex.exp (-(x * Complex.I))) := by
    rw [Complex.sin]
    ring_nf
    simp [Complex.I_sq]
  rw [sine, add_pow]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ q := by simpa using hk
  have ex : Complex.exp (x * Complex.I)^k * Complex.exp (-(x * Complex.I))^(q-k)
      = Complex.exp ((frequency q k : ℂ) * x * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp [frequency, Nat.cast_sub h]
    ring
  simp only [coefficient, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  rw [← ex, show -Complex.exp (-(x * Complex.I)) =
      (-1 : ℂ) * Complex.exp (-(x * Complex.I)) by ring, mul_pow]
  ring

end LogSineMellin
end

section

open Finset MeasureTheory Set

namespace LogSineMellin

def rate (q k : ℕ) (u : ℝ) : ℂ :=
  -(u:ℂ) + (frequency q k : ℂ) * Complex.I

lemma rate_re (q k : ℕ) (u : ℝ) : (rate q k u).re = -u := by
  simp [rate, Complex.mul_re]

/-- The damped finite sine expansion has an elementary rational Laplace
transform. All its terms are absolutely integrable for a positive rate. -/
theorem laplace (q : ℕ) {u : ℝ} (hu : 0 < u) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-(u:ℂ) * t) *
      (2 * Complex.I * Complex.sin t)^q) =
      ∑ k ∈ range (q+1), (coefficient q k : ℂ) * (-1 / rate q k u) := by
  have rate_neg (k : ℕ) : (rate q k u).re < 0 := by rw [rate_re]; linarith
  have expand (t : ℝ) :
      Complex.exp (-(u:ℂ) * t) * (2 * Complex.I * Complex.sin t)^q =
      ∑ k ∈ range (q+1), (coefficient q k : ℂ) * Complex.exp (rate q k u * t) := by
    rw [fourier, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    unfold rate
    ring
  simp_rw [expand]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (rate_neg k) 0]
    simp
  · intro k _
    exact (integrableOn_exp_mul_complex_Ioi (rate_neg k) 0).const_mul _

end LogSineMellin
end

section

open Real Set MeasureTheory Filter
open scoped Topology

namespace LogSineMellin

noncomputable def integrand (p q r : ℕ) (x : ℝ) : ℝ :=
  log x ^ p * sin x ^ q / x ^ r

def logBound (p : ℕ) : ℝ := 2^p * p.factorial

lemma bound_positive (p : ℕ) : 0 < logBound p := by unfold logBound; positivity

private lemma log_exp_bound (p : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y^p ≤ logBound p * exp (y/2) := by
  have h := (div_le_iff₀ (show (0:ℝ) < p.factorial by positivity)).mp
    (pow_div_factorial_le_exp (y/2) (show 0 ≤ y/2 by positivity) p)
  calc
    y^p = 2^p * (y/2)^p := by rw [← mul_pow]; ring_nf
    _ ≤ 2^p * (exp (y/2) * p.factorial) := by gcongr
    _ = _ := by unfold logBound; ring

lemma log_small (p : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    |log x|^p ≤ logBound p * x^(-(1/2):ℝ) := by
  rw [abs_of_nonpos (Real.log_nonpos hx.le hx'), Real.rpow_def_of_pos hx]
  convert log_exp_bound p (neg_nonneg.mpr (Real.log_nonpos hx.le hx')) using 2 <;> ring_nf

lemma log_large (p : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |log x|^p ≤ logBound p * x^(1/2:ℝ) := by
  rw [abs_of_nonneg (Real.log_nonneg hx), Real.rpow_def_of_pos (by linarith)]
  convert log_exp_bound p (Real.log_nonneg hx) using 2 <;> ring_nf

theorem near_zero (p q r : ℕ) (hr : r ≤ q) :
    IntegrableOn (integrand p q r) (Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have h : IntegrableOn (fun x : ℝ => x^(-(1/2):ℝ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).2 (by norm_num)
  apply (h.const_mul (logBound p)).mono' (by unfold integrand; apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  obtain ⟨hx0,hx1⟩ := hx
  have sb : |sin x| ^ q ≤ x^r := calc
    _ ≤ x^q := by
      gcongr
      simpa [abs_of_pos hx0] using (Real.abs_sin_le_abs (x := x))
    _ ≤ x^r := pow_le_pow_of_le_one hx0.le hx1.le hr
  simp only [integrand, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hx0]
  apply (div_le_iff₀ (pow_pos hx0 r)).2
  exact mul_le_mul (log_small p hx0 hx1.le) sb (by positivity) (by unfold logBound; positivity)

theorem tail_log (p r : ℕ) (hr : 2 ≤ r) :
    IntegrableOn (fun x : ℝ => log x^p / x^r) (Ioi 1) := by
  have h : IntegrableOn (fun x : ℝ => x^(-(3/2):ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  apply (h.const_mul (logBound p)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := le_of_lt hx
  have hx0 : 0 < x := by linarith
  simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hx0]
  apply (div_le_iff₀ (pow_pos hx0 r)).2
  calc
    _ ≤ logBound p * x^(1/2:ℝ) := log_large p hx1
    _ = logBound p * x^(-(3/2):ℝ) * x^2 := by
      rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hx0]; norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hr)
      exact mul_nonneg (bound_positive p).le (Real.rpow_nonneg hx0.le _)

theorem absolute (p q r : ℕ) (lo : 2 ≤ r) (hi : r ≤ q) :
    IntegrableOn (integrand p q r) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  apply (near_zero p q r hi).union
  apply Integrable.mono (tail_log p r lo) (by unfold integrand; apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards with x
  simp only [integrand, Real.norm_eq_abs, abs_div, abs_mul, abs_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x))

end LogSineMellin
end

section

open Real Set MeasureTheory Filter
open scoped Topology

namespace LogSineMellin

noncomputable def oddPrimitive : ℕ → ℝ → ℝ
  | 0, x => -cos x
  | k+1, x => ((2*(k:ℝ)+2) * oddPrimitive k x - cos x * sin x^(2*k+2)) / (2*(k:ℝ)+3)

lemma oddPrimitive_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (oddPrimitive k) (sin x^(2*k+1)) x := by
  induction k with
  | zero => simpa [oddPrimitive, Pi.neg_def] using (Real.hasDerivAt_cos x).neg
  | succ k ih =>
    have h := (((ih.const_mul (2*(k:ℝ)+2)).sub
      ((Real.hasDerivAt_cos x).mul ((Real.hasDerivAt_sin x).pow (2*k+2)))).div_const (2*(k:ℝ)+3))
    apply h.congr_deriv
    symm
    rw [eq_div_iff (by positivity : 2*(k:ℝ)+3 ≠ 0)]
    simp only [Pi.pow_apply]
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,
      show 2*k+2-1 = 2*k+1 by omega, show 2*k+2 = (2*k+1)+1 by omega]
    simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have trig := Real.sin_sq_add_cos_sq x
    linear_combination (2*(k:ℝ)+2) * sin x^(2*k+1) * trig

lemma oddPrimitive_bound (k : ℕ) (x : ℝ) : |oddPrimitive k x| ≤ 1 := by
  induction k with
  | zero => simpa [oddPrimitive] using Real.abs_cos_le_one x
  | succ k ih =>
    have hk : 0 ≤ 2*(k:ℝ)+2 := by positivity
    have hd : 0 < 2*(k:ℝ)+3 := by positivity
    rw [oddPrimitive, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    calc
      _ ≤ |(2*(k:ℝ)+2) * oddPrimitive k x| + |cos x * sin x^(2*k+2)| :=
        abs_sub _ _
      _ ≤ (2*(k:ℝ)+2) * 1 + 1 * 1 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hk]
        gcongr
        · exact Real.abs_cos_le_one _
        · exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
      _ = _ := by ring

noncomputable def weight (p : ℕ) (x : ℝ) := log x ^ p / x
noncomputable def weight' (p : ℕ) (x : ℝ) :=
  (p:ℝ) * (log x ^ (p-1) / x^2) - log x ^ p / x^2

lemma weight_deriv (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (weight p) (weight' p x) x := by
  have h := (((Real.hasDerivAt_log hx).pow p).div (hasDerivAt_id x) hx)
  apply h.congr_deriv
  simp only [weight', id_eq, Pi.pow_apply]
  field_simp

lemma weight_deriv_integrable (p : ℕ) : IntegrableOn (weight' p) (Ioi 1) :=
  ((tail_log (p-1) 2 le_rfl).const_mul (p:ℝ)).sub (tail_log p 2 le_rfl)

lemma weight_zero (p : ℕ) : Tendsto (weight p) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := p)).tendsto_div_nhds_zero

lemma boundary_zero (p k : ℕ) :
    Tendsto (fun x => weight p x * oddPrimitive k x) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun x => ‖weight p x‖)
  · intro x
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (oddPrimitive_bound k x)
  · simpa using (weight_zero p).norm

end LogSineMellin
end

section

open Real Set MeasureTheory Filter
open scoped Topology

namespace LogSineMellin

theorem odd_improper (p k : ℕ) : ∃ value : ℝ,
    Tendsto (fun b => ∫ x in 0..b, integrand p (2*k+1) 1 x) atTop (𝓝 value) := by
  have primcont : Continuous (oddPrimitive k) := continuous_iff_continuousAt.2
    (fun x => (oddPrimitive_deriv k x).continuousAt)
  let rem := fun x => weight' p x * oddPrimitive k x
  have hrem : IntegrableOn rem (Ioi 1) := by
    apply Integrable.mono (weight_deriv_integrable p) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      exact (show Measurable (weight' p) by unfold weight'; fun_prop).mul primcont.measurable
    · filter_upwards with x
      change ‖weight' p x * oddPrimitive k x‖ ≤ ‖weight' p x‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (oddPrimitive_bound k x)
  have h0 : IntervalIntegrable (integrand p (2*k+1) 1) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (near_zero _ _ _ (by omega))
  have hlim := ((boundary_zero p k).sub_const (weight p 1 * oddPrimitive k 1)).sub
    (intervalIntegral_tendsto_integral_Ioi 1 hrem (tendsto_id (α := ℝ)))
  refine ⟨_, (hlim.const_add (∫ x in 0..1, integrand p (2*k+1) 1 x)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
  have hx0 : ∀ x ∈ (uIcc (1:ℝ) b), x ≠ 0 := by
    rw [uIcc_of_le hb]
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
  have hd : ContinuousOn (weight' p) (uIcc (1:ℝ) b) := by
    unfold weight'
    fun_prop (disch := aesop)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => weight_deriv p (hx0 x hx)) (fun x _ => oddPrimitive_deriv k x)
    hd.intervalIntegrable
    ((show Continuous (fun x : ℝ => sin x^(2*k+1)) by fun_prop).intervalIntegrable _ _)
  have ht : IntervalIntegrable (integrand p (2*k+1) 1) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    unfold integrand
    fun_prop (disch := aesop)
  have heq : (fun x => weight p x * sin x^(2*k+1)) = integrand p (2*k+1) 1 := by
    funext x
    simp [weight, integrand, div_mul_eq_mul_div]
  rw [heq] at hparts
  change _ + (weight p b * oddPrimitive k b - weight p 1 * oddPrimitive k 1 -
    ∫ x in 1..b, weight' p x * oddPrimitive k x) = _
  rw [← hparts, intervalIntegral.integral_add_adjacent_intervals h0 ht]

end LogSineMellin
end

section

open Set MeasureTheory Filter Complex
open scoped Topology

namespace LogSineMellin

noncomputable def gammaKernel (s z : ℂ) (t : ℝ) : ℂ :=
  (t:ℂ)^(s-1) * Complex.exp (-z*t)

lemma gammaKernel_meas (s z : ℂ) : Measurable (gammaKernel s z) := by
  unfold gammaKernel
  fun_prop

lemma gammaKernel_norm (s z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖gammaKernel s z t‖ = t^(s.re-1) * Real.exp (-z.re*t) := by
  simp [gammaKernel, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]

lemma gammaKernel_integrable {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    IntegrableOn (gammaKernel s z) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re-1) (by linarith)
    (p := 1) zero_lt_one hz
  simp only [Real.rpow_one] at h
  apply Integrable.mono' h (gammaKernel_meas s z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (gammaKernel_norm s z ht).le

noncomputable def gammaLaplace (s z : ℂ) := ∫ t in Ioi 0, gammaKernel s z t

lemma gammaLaplace_diff {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    DifferentiableAt ℂ (gammaLaplace s) z := by
  let F' := fun (w : ℂ) (t : ℝ) => gammaKernel s w t * (-(t:ℂ))
  let bound := fun t : ℝ => t^s.re * Real.exp (-(z.re/2)*t)
  have hb : IntegrableOn bound (Ioi 0) := by
    simpa [bound] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re) (by linarith)
      (p := 1) zero_lt_one (b := z.re/2) (by positivity)
  have hn : {w : ℂ | z.re/2 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change z.re/2 < z.re; linarith)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := gammaKernel s) (F' := F')
    hn (.of_forall (fun w => (gammaKernel_meas s w).aestronglyMeasurable))
    (gammaKernel_integrable hs hz) ?_ ?_ hb ?_).2.differentiableAt
  · exact ((gammaKernel_meas s z).mul (Complex.continuous_ofReal.neg.measurable)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    intro w hw
    change z.re/2 < w.re at hw
    simp only [F', bound, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      gammaKernel_norm s w ht]
    rw [mul_right_comm, ← Real.rpow_add_one ht.ne', sub_add_cancel]
    gcongr
  · filter_upwards with t
    intro w _
    have h := ((((hasDerivAt_id w).neg.mul_const (t:ℂ)).cexp).const_mul ((t:ℂ) ^ (s-1)))
    apply h.congr_deriv
    simp [F', gammaKernel]
    ring

theorem gammaLaplace_eval {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    gammaLaplace s z = Complex.exp (-s*Complex.log z) * Complex.Gamma s := by
  let U := {w : ℂ | 0 < w.re}
  have Uopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticOnNhd ℂ (gammaLaplace s) U := by
    apply DifferentiableOn.analyticOnNhd _ Uopen
    intro w hw
    exact (gammaLaplace_diff hs hw).differentiableWithinAt
  have hb : AnalyticOnNhd ℂ (fun w => Complex.exp (-s*Complex.log w) * Complex.Gamma s) U := by
    intro w hw
    exact ((analyticAt_const.mul (analyticAt_clog (Or.inl hw))).cexp).mul analyticAt_const
  apply ha.eqOn_of_preconnected_of_frequently_eq hb (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := (1:ℂ)) (by simp [U]) _ hz
  have hreal : ∃ᶠ (y : ℝ) in 𝓝[≠] (1:ℝ),
      gammaLaplace s y = Complex.exp (-s*Complex.log (y:ℂ)) * Complex.Gamma s := by
    apply Filter.Eventually.frequently
    filter_upwards [show ∀ᶠ (y:ℝ) in 𝓝[≠] (1:ℝ), 0 < y from
      (lt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with y hy
    unfold gammaLaplace gammaKernel
    simp_rw [neg_mul]
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hy]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')),
      one_div, Complex.log_inv _ (by simp [Complex.arg_ofReal_of_nonneg hy.le, Real.pi_pos.ne])]
    ring_nf
  rw [frequently_iff_seq_forall] at hreal ⊢
  obtain ⟨ys, hy, hys⟩ := hreal
  refine ⟨fun n => (ys n:ℂ), ?_, hys⟩
  rw [tendsto_nhdsWithin_iff] at hy ⊢
  exact ⟨by simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hy.1),
    by simpa using hy.2⟩

end LogSineMellin
end

section

open Set MeasureTheory Filter Complex Asymptotics Finset
open scoped Topology

namespace LogSineMellin

noncomputable def damped (q : ℕ) (u t : ℝ) : ℂ :=
  (Real.exp (-u*t) : ℂ) * (2*I*(Real.sin t : ℂ))^q

noncomputable def spectral (q : ℕ) (u : ℝ) (s : ℂ) :=
  ∑ k ∈ range (q+1), (coefficient q k : ℂ) * exp (-s*log (-rate q k u))

lemma damped_norm (q : ℕ) (u t : ℝ) :
    ‖damped q u t‖ = Real.exp (-u*t) * (2^q * |Real.sin t|^q) := by
  simp only [damped, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_pow, Complex.norm_I, mul_one, mul_pow, Complex.norm_ofNat, one_pow]

lemma damped_top (q : ℕ) (u : ℝ) :
    damped q u =O[atTop] (fun t => Real.exp (-u*t)) := by
  apply isBigO_iff.2
  refine ⟨2^q, .of_forall fun t => ?_⟩
  rw [damped_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  gcongr
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))

lemma damped_bot (q : ℕ) {u : ℝ} (hu : 0 < u) :
    damped q u =O[𝓝[>] 0] (fun t : ℝ => t^(q:ℝ)) := by
  apply isBigO_iff.2
  refine ⟨2^q, ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
  change 0 < t at ht
  rw [damped_norm, Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos ht _)]
  have small : |Real.sin t| ≤ t := by
    simpa [abs_of_pos ht] using Real.abs_sin_le_abs (x := t)
  calc
    _ ≤ 1 * (2^q * t^q) := by
      gcongr
      exact Real.exp_le_one_iff.2 (by nlinarith)
    _ = _ := one_mul _

lemma damped_diff (q : ℕ) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : -(q:ℝ) < s.re) :
    DifferentiableAt ℂ (mellin (damped q u)) s := by
  apply mellin_differentiableAt_of_isBigO_rpow_exp hu _ (damped_top q u) (by simpa only [neg_neg] using damped_bot q hu) hs
  · apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    apply Continuous.continuousOn
    unfold damped
    fun_prop

lemma formula_positive (q : ℕ) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 0 < s.re) :
    mellin (damped q u) s = spectral q u s * Gamma s := by
  have pos (k : ℕ) : 0 < (-rate q k u).re := by simp [rate_re, hu]
  have h (t : ℝ) : (t:ℂ)^(s-1) • damped q u t =
      ∑ k ∈ range (q+1), (coefficient q k : ℂ) * gammaKernel s (-rate q k u) t := by
    simp only [damped, smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_sin, fourier, mul_sum]
    apply sum_congr rfl
    intro k _
    unfold gammaKernel
    have e : exp (-((u:ℝ):ℂ) * t) * exp ((frequency q k : ℂ) * t * I) = exp (rate q k u * t) := by
      rw [← exp_add]; congr 1; unfold rate; ring
    rw [neg_neg]
    linear_combination ((t:ℂ)^(s-1) * (coefficient q k : ℂ)) * e
  rw [mellin]
  simp_rw [h]
  rw [integral_finsetSum, spectral, Finset.sum_mul]
  · apply sum_congr rfl
    intro k _
    rw [integral_const_mul, ← gammaLaplace, gammaLaplace_eval hs (pos k), mul_assoc]
  · intro k _
    exact (gammaKernel_integrable hs (pos k)).const_mul _

/-- The damped Mellin identity continues through all the integer poles of Gamma.
At each such pole its two sides vanish to at least first order. -/
theorem normalized_mellin (q : ℕ) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : -(q:ℝ) < s.re) :
    mellin (damped q u) s * (Gamma s)⁻¹ = spectral q u s := by
  let U := {w : ℂ | -(q:ℝ) < w.re}
  have Uopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ (fun w => mellin (damped q u) w * (Gamma w)⁻¹) U := by
    apply DifferentiableOn.analyticOnNhd _ Uopen
    intro w hw
    exact ((damped_diff q hu hw).mul (differentiable_one_div_Gamma w)).differentiableWithinAt
  have hB : AnalyticOnNhd ℂ (spectral q u) U := by
    intro w _
    unfold spectral
    fun_prop
  apply hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt _).isPreconnected
    (z₀ := (1:ℂ)) (by change -(q:ℝ) < (1:ℂ).re; rw [Complex.one_re]; linarith [Nat.cast_nonneg (α := ℝ) q]) _ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by norm_num : (0:ℝ) < (1:ℂ).re)] with w hw
  rw [formula_positive q hu hw, mul_inv_cancel_right₀ (Gamma_ne_zero_of_re_pos hw)]

end LogSineMellin
end

section

open Set Filter Complex Finset
open scoped Topology

namespace LogSineMellin

noncomputable def rising (m : ℕ) (s : ℂ) := ∏ j ∈ range m, (s + j)

lemma gamma_shift (m : ℕ) (s : ℂ) : (Gamma s)⁻¹ = rising m s * (Gamma (s+m))⁻¹ := by
  induction m with
  | zero => simp [rising]
  | succ m ih =>
    calc
      _ = rising m s * (Gamma (s+m))⁻¹ := ih
      _ = _ := by
        rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s+m)]
        simp [rising, prod_range_succ, Nat.cast_succ, add_assoc, mul_assoc]

lemma rising_center_ne (m : ℕ) : rising m (-(m:ℂ)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.2
  intro j hj hzero
  have hjm : j < m := mem_range.mp hj
  have he : (j:ℂ) = m := by linear_combination hzero
  exact (Nat.ne_of_lt hjm) (by exact_mod_cast he)

noncomputable def regularPart (m : ℕ) (s : ℂ) := Gamma (s+m+1) / rising m s

lemma pole_identity {m q : ℕ} (hm : m < q) {u : ℝ} (hu : 0 < u) :
    (fun s => regularPart m s * spectral q u s) =ᶠ[𝓝 (-(m:ℂ))]
      (fun s => (s+m) * mellin (damped q u) s) := by
  have hopen : IsOpen {s : ℂ | -(q:ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hgamma : IsOpen {s : ℂ | 0 < (s+(m:ℂ)+1).re} := by
    apply isOpen_lt continuous_const; fun_prop
  have hprod : Continuous (rising m) := by unfold rising; fun_prop
  filter_upwards [hopen.mem_nhds (show -(q:ℝ) < (-(m:ℂ)).re by simp; exact_mod_cast hm),
    hgamma.mem_nhds (show 0 < (-(m:ℂ)+m+1).re by simp),
    hprod.continuousAt.eventually_ne (rising_center_ne m)] with s hs hg hp
  have hn := normalized_mellin q hu hs
  rw [gamma_shift (m+1), rising, prod_range_succ] at hn
  simp only [Nat.cast_succ, ← add_assoc] at hn
  rw [← hn]
  unfold regularPart rising at *
  have hG := Gamma_ne_zero_of_re_pos hg
  field_simp

lemma derivative_times_linear (p : ℕ) (a : ℂ) {f : ℂ → ℂ}
    (hf : ContDiffAt ℂ (p+1:ℕ) f (-a)) :
    iteratedDeriv (p+1) (fun s => (s+a)*f s) (-a) = (p+1:ℂ) * iteratedDeriv p f (-a) := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hf]
  have hlin (j : ℕ) : iteratedDeriv j (fun s : ℂ => s+a) (-a) = if j=1 then 1 else 0 := by
    have h := congrFun (iteratedDeriv_comp_add_const j (fun x : ℂ => x) a) (-a)
    simpa only [neg_add_cancel, iteratedDeriv_fun_id_zero] using h
  simp only [hlin]
  rw [sum_eq_single 1]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- Algebraic formula for the Taylor coefficient of the damped Mellin transform
at a nonpositive integer. Only ordinary Gamma at 1 and elementary functions
occur in the analytic expression being differentiated. -/
theorem damped_derivative_value (p : ℕ) {m q : ℕ} (hm : m < q) {u : ℝ} (hu : 0 < u) :
    iteratedDeriv p (mellin (damped q u)) (-m) =
      iteratedDeriv (p+1) (fun s => regularPart m s * spectral q u s) (-m) / (p+1:ℂ) := by
  have hdiff : AnalyticAt ℂ (mellin (damped q u)) (-(m:ℂ)) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show -(q:ℝ) < (-(m:ℂ)).re by simp; exact_mod_cast hm)] with s hs
    exact damped_diff q hu hs
  rw [Filter.EventuallyEq.iteratedDeriv_eq (p+1) (pole_identity hm hu),
    derivative_times_linear p (m:ℂ) hdiff.contDiffAt]
  have hn : (p:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero p)
  field_simp

end LogSineMellin
end

section

open Set Filter Complex MeasureTheory Asymptotics
open scoped Topology

namespace LogSineMellin

noncomputable def weighted (p q : ℕ) (u t : ℝ) :=
  Real.log t ^ p • damped q u t

lemma log_top (p : ℕ) :
    (fun t : ℝ => Real.log t ^ p) =O[atTop] (fun t : ℝ => t^(1/2:ℝ)) := by
  simpa using (isLittleO_log_rpow_rpow_atTop (p:ℝ) (by norm_num : (0:ℝ) < 1/2)).isBigO

lemma log_bot (p : ℕ) : (fun t : ℝ => Real.log t ^ p) =O[𝓝[>] 0] (fun t : ℝ => t^(-(1/2):ℝ)) := by
  apply isBigO_iff.2
  refine ⟨logBound p, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
  simpa only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)] using
    log_small p ht.1 ht.2

lemma weighted_top (p q : ℕ) {u : ℝ} (hu : 0 < u) (a : ℝ) :
    weighted p q u =O[atTop] (fun t : ℝ => t^(-a)) := by
  have h := (log_top p).smul ((damped_top q u).trans
    (isLittleO_exp_neg_mul_rpow_atTop hu (-a-1/2)).isBigO)
  apply h.congr' .rfl _
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change t^(1/2:ℝ) * t^(-a-1/2) = _
  rw [← Real.rpow_add ht]; congr 1; ring

lemma weighted_bot (p q : ℕ) {u : ℝ} (hu : 0 < u) :
    weighted p q u =O[𝓝[>] 0] (fun t : ℝ => t^(-(-(q:ℝ)+1/2))) := by
  apply ((log_bot p).smul (damped_bot q hu)).congr' .rfl _
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
  change t^(-(1/2):ℝ) * t^(q:ℝ) = _
  rw [← Real.rpow_add ht]; congr 1; ring

lemma weighted_hasDeriv (p q : ℕ) {u : ℝ} (hu : 0 < u) {s : ℂ}
    (hs : -(q:ℝ)+1/2 < s.re) :
    MellinConvergent (weighted p q u) s ∧
      HasDerivAt (mellin (weighted p q u)) (mellin (weighted (p+1) q u) s) s := by
  have loc : LocallyIntegrableOn (weighted p q u) (Ioi 0) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    have hlog : ContinuousOn (fun t : ℝ => Real.log t ^ p) (Ioi 0) :=
      (continuousOn_id.log (fun _ hx => ne_of_gt hx)).pow _
    have hd : Continuous (damped q u) := by unfold damped; fun_prop
    exact hlog.smul hd.continuousOn
  have h := mellin_hasDerivAt_of_isBigO_rpow loc (weighted_top p q hu (s.re+1))
    (lt_add_one _) (weighted_bot p q hu) hs
  refine ⟨mellinConvergent_of_isBigO_rpow loc (weighted_top p q hu (s.re+1))
    (lt_add_one _) (weighted_bot p q hu) hs, ?_⟩
  apply h.2.congr_deriv
  have heq : (fun t => Real.log t • weighted p q u t) = weighted (p+1) q u := by
    funext t
    simp only [weighted, smul_smul, pow_succ']
  rw [heq]

lemma iterated_mellin_weighted (p q : ℕ) {u : ℝ} (hu : 0 < u) {s : ℂ}
    (hs : -(q:ℝ)+1/2 < s.re) :
    iteratedDeriv p (mellin (damped q u)) s = mellin (weighted p q u) s := by
  induction p generalizing s with
  | zero =>
    rw [iteratedDeriv_zero]
    congr 1
    funext t
    simp [weighted]
  | succ p ih =>
    rw [iteratedDeriv_succ]
    have eq : iteratedDeriv p (mellin (damped q u)) =ᶠ[𝓝 s] mellin (weighted p q u) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
      exact ih hw
    rw [eq.deriv_eq, (weighted_hasDeriv p q hu hs).2.deriv]

theorem damped_moment (p : ℕ) {m q : ℕ} (hm : m < q) {u : ℝ} (hu : 0 < u) :
    mellin (weighted p q u) (-m) =
      iteratedDeriv (p+1) (fun s => regularPart m s * spectral q u s) (-m) / (p+1:ℂ) := by
  have hm' : (m:ℝ) + 1 ≤ q := by exact_mod_cast hm
  rw [← iterated_mellin_weighted p q hu (by simp; linarith : -(q:ℝ)+1/2 < (-(m:ℂ)).re),
    damped_derivative_value p hm hu]

end LogSineMellin
end

section

open Set Filter Complex Finset MeasureTheory
open scoped Topology

namespace LogSineMellin

noncomputable def logTerm (m j : ℕ) (z : ℂ) := (-log z)^j * z^m

noncomputable def finiteValue (p m q : ℕ) (u : ℝ) : ℂ :=
  (∑ j ∈ range (p+2), ((p+1).choose j : ℂ) * iteratedDeriv j (regularPart m) (-m) *
    ∑ k ∈ range (q+1), (coefficient q k : ℂ) * logTerm m (p+1-j) (-rate q k u)) / (p+1)

lemma reg_analytic (m : ℕ) : AnalyticAt ℂ (regularPart m) (-(m:ℂ)) := by
  have hG : AnalyticAt ℂ Gamma 1 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (0:ℝ) < (1:ℂ).re)] with z hz
    exact differentiableAt_Gamma _ (fun n h => by simp [h] at hz; exact (Nat.cast_nonneg n).not_gt hz)
  have hG' : AnalyticAt ℂ Gamma ((-(m:ℂ))+m+1) := by simpa using hG
  have ha : AnalyticAt ℂ (fun s : ℂ => s+m+1) (-m) := by fun_prop
  have hp : AnalyticAt ℂ (rising m) (-m) := by unfold rising; fun_prop
  exact (hG'.comp (f := fun s : ℂ => s+m+1) ha).div hp (rising_center_ne m)

lemma spectral_iter (m n q : ℕ) {u : ℝ} (hu : 0 < u) :
    iteratedDeriv n (spectral q u) (-m) =
      ∑ k ∈ range (q+1), (coefficient q k : ℂ) * logTerm m n (-rate q k u) := by
  unfold spectral
  rw [iteratedDeriv_fun_sum (by intros; fun_prop)]
  apply sum_congr rfl
  intro k _
  let z := -rate q k u
  have hz : z ≠ 0 := by
    intro h
    have hr : 0 < z.re := by simp [z, rate_re, hu]
    simp [h] at hr
  change iteratedDeriv n (fun s => (coefficient q k : ℂ) * exp (-s*log z)) (-m) = _
  have eq : (fun s : ℂ => exp (-s*log z)) = (fun s => exp ((-log z)*s)) := by
    funext s; congr 1; ring
  rw [iteratedDeriv_const_mul_field, eq, iteratedDeriv_cexp_const_mul]
  change _ = _ * logTerm m n z
  dsimp only
  rw [neg_mul_neg, mul_comm (log z) (m:ℂ), exp_nat_mul, exp_log hz]
  rfl

theorem damped_finite_value (p : ℕ) {m q : ℕ} (hm : m < q) {u : ℝ} (hu : 0 < u) :
    mellin (weighted p q u) (-m) = finiteValue p m q u := by
  rw [damped_moment p hm hu, iteratedDeriv_fun_mul (reg_analytic m).contDiffAt
    (show ContDiffAt ℂ (p+1:ℕ) (spectral q u) (-m) by unfold spectral; fun_prop)]
  simp only [spectral_iter _ _ _ hu, finiteValue]

end LogSineMellin
end

section

open Set Filter Complex Finset MeasureTheory Asymptotics
open scoped Topology

namespace LogSineMellin

lemma logTerm_zero_limit {m : ℕ} (hm : 0 < m) (j : ℕ) :
    Tendsto (fun u : ℝ => logTerm m j (u:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (j:ℝ)
    (neg_lt_zero.mpr (by exact_mod_cast hm : 0 < (m:ℝ)))).tendsto_div_nhds_zero
  apply squeeze_zero_norm' _ h
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with u hu
  change 0 < u at hu
  simp only [logTerm, norm_mul, norm_pow, norm_neg, ← Complex.ofReal_log hu.le,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, Real.rpow_natCast, Real.rpow_neg hu.le,
    div_inv_eq_mul]
  rfl

lemma logTerm_frequency_limit (m j q k : ℕ) (good : 0 < m ∨ Odd q) :
    Tendsto (fun u => logTerm m j (-rate q k u)) (𝓝[>] 0) (𝓝 (logTerm m j (-rate q k 0))) := by
  by_cases hz : frequency q k = 0
  · have hm : 0 < m := by
      rcases good with hm | ⟨v,hv⟩
      · exact hm
      · unfold frequency at hz
        omega
    simpa only [rate, hz, Int.cast_zero, zero_mul, add_zero, neg_neg,
      Complex.ofReal_zero, logTerm, zero_pow hm.ne', mul_zero] using logTerm_zero_limit hm j
  · have slit : -rate q k 0 ∈ slitPlane := by
      apply Or.inr
      simpa [rate, Complex.mul_im] using hz
    have zcont : Continuous (fun u : ℝ => -rate q k u) := by unfold rate; fun_prop
    have hc : ContinuousAt (logTerm m j) (-rate q k 0) :=
      ((continuousAt_clog slit).neg.pow j).mul (continuousAt_id.pow m)
    exact (hc.comp (f := fun u : ℝ => -rate q k u) zcont.continuousAt).continuousWithinAt

theorem finiteValue_limit (p m q : ℕ) (good : 0 < m ∨ Odd q) :
    Tendsto (finiteValue p m q) (𝓝[>] 0) (𝓝 (finiteValue p m q 0)) := by
  unfold finiteValue
  apply Filter.Tendsto.div_const
  apply tendsto_finsetSum
  intro j _
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro k _
  exact (logTerm_frequency_limit m (p+1-j) q k good).const_mul _

end LogSineMellin
end

section

open Set Filter MeasureTheory Real
open scoped Topology

namespace LogSineMellin

/-- After scaling, the Abel means of a bounded function tending to L also tend to L. -/
lemma abel_means {F : ℝ → ℝ} {L C : ℝ} (hc : ContinuousOn F (Ioi 0))
    (hb : ∀ t > 0, |F t| ≤ C) (hL : Tendsto F atTop (𝓝 L)) :
    Tendsto (fun u => ∫ t in Ioi 0, exp (-t) * F (t/u)) (𝓝[>] 0) (𝓝 L) := by
  have lim' : Tendsto (fun u => ∫ t in Ioi 0, exp (-t) * F (t/u)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0:ℝ), exp (-t) * L)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => exp (-t)*C)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with u hu
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      have hcomp : ContinuousOn (fun t => F (t/u)) (Ioi 0) :=
        hc.comp (continuous_id.div_const u).continuousOn (fun t (ht : 0 < t) => show 0 < t/u from div_pos ht hu)
      exact (continuous_id.neg.rexp.continuousOn).mul hcomp
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      gcongr
      exact hb _ (div_pos ht hu)
    · exact (integrableOn_exp_neg_Ioi 0).mul_const C
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hu : Tendsto (fun u : ℝ => t/u) (𝓝[>] 0) atTop := by
        simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop ht)
      exact (hL.comp hu).const_mul _
  simpa only [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul] using lim'

lemma abel_identity {f F : ℝ → ℝ} {u C L : ℝ} (hu : 0 < u)
    (hF : ∀ x ∈ Ioi 0, HasDerivAt F (f x) x)
    (hc : ContinuousOn F (Ioi 0)) (hb : ∀ x > 0, |F x| ≤ C)
    (hz : Tendsto F (𝓝[>] 0) (𝓝 0)) (ht : Tendsto F atTop (𝓝 L))
    (hint : IntegrableOn (fun x => exp (-u*x)*f x) (Ioi 0)) :
    (∫ t in Ioi 0, exp (-u*t)*f t) = ∫ t in Ioi 0, exp (-t)*F (t/u) := by
  let w (x : ℝ) := exp (-u*x)
  have hw (x : ℝ) : HasDerivAt w (-u*w x) x := by
    apply (((hasDerivAt_id x).const_mul (-u)).exp).congr_deriv
    simp [w, mul_comm]
  have hc' : Continuous w := by unfold w; fun_prop
  have hint' : IntegrableOn (fun x => w x*F x) (Ioi 0) := by
    apply Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).mul_const C)
      ((hc'.continuousOn.mul hc).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change |exp (-u*t)*F t| ≤ exp (-u*t)*C
    rw [abs_mul, abs_of_pos (exp_pos _)]
    gcongr
    exact hb _ ht
  have h0 : Tendsto (w*F) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun t => w t * F t) _ _
    simpa only [mul_zero] using hc'.continuousAt.continuousWithinAt.tendsto.mul hz
  have hinf : Tendsto (w*F) atTop (𝓝 0) := by
    have he : Tendsto w atTop (𝓝 0) := by
      simpa [w, Function.comp_def] using tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hu)
    change Tendsto (fun t => w t * F t) _ _
    simpa only [zero_mul] using he.mul ht
  have hby : IntegrableOn ((fun t => -u*w t)*F) (Ioi 0) := by
    simpa only [IntegrableOn, Pi.mul_def, mul_assoc] using hint'.const_mul (-u)
  have iden := integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ => hw x) hF hint hby h0 hinf
  have scale := integral_comp_mul_left_Ioi' (fun t => exp (-t) * F (t/u)) 0 hu
  simp only [smul_eq_mul, mul_zero, neg_mul, mul_div_cancel_left₀ _ hu.ne'] at scale
  rw [← scale]
  change (∫ x in Ioi 0, w x * f x) = _
  rw [iden]
  simp only [sub_zero, zero_sub]
  simp_rw [mul_assoc, integral_const_mul]
  simp [w]

end LogSineMellin
end

section

open Set Filter Complex MeasureTheory
open scoped Topology

namespace LogSineMellin

lemma transform_kernel (p q m : ℕ) (u t : ℝ) :
    (t:ℂ)^(-(m:ℂ)-1) • weighted p q u t =
      (2*I)^q * ((Real.exp (-u*t) * integrand p q (m+1) t : ℝ):ℂ) := by
  rw [show -(m:ℂ)-1 = -((m+1:ℕ):ℂ) by push_cast; ring,
    Complex.cpow_neg, Complex.cpow_natCast]
  simp only [weighted, damped, integrand, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, mul_pow, div_eq_mul_inv]
  ring

lemma transform_real (p q m : ℕ) (u : ℝ) :
    mellin (weighted p q u) (-m) =
      (2*I)^q * ((∫ t in Ioi 0, Real.exp (-u*t) * integrand p q (m+1) t : ℝ):ℂ) := by
  simp only [mellin, transform_kernel, integral_const_mul, integral_complex_ofReal]

lemma real_damped_integrable (p : ℕ) {m q : ℕ} (hm : m < q) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t => Real.exp (-u*t) * integrand p q (m+1) t) (Ioi 0) := by
  have hm' : (m:ℝ) + 1 ≤ q := by exact_mod_cast hm
  have h := (weighted_hasDeriv p q hu (s := -m) (by simp; linarith)).1
  unfold MellinConvergent at h
  simp only [transform_kernel] at h
  have hc : (2*I)^q ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) I_ne_zero)
  have hr := ((integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc) _).1 h).re
  simpa only [IntegrableOn, RCLike.re_to_complex, Complex.ofReal_re] using hr

lemma finite_interval (p q r : ℕ) (hr : r ≤ q) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (integrand p q r) volume 0 b := by
  have hone : IntervalIntegrable (integrand p q r) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (near_zero _ _ _ hr)
  by_cases h : b ≤ 1
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2
      ((near_zero _ _ _ hr).mono_set (Ioc_subset_Ioc_right h))
  · apply hone.trans
    apply ContinuousOn.intervalIntegrable
    have h' : 1 ≤ b := (le_of_not_ge h)
    have nonzero : ∀ x ∈ uIcc (1:ℝ) b, x ≠ 0 := by
      rw [uIcc_of_le h']; intro x hx; exact ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
    unfold integrand
    fun_prop (disch := aesop)

lemma abel_integrand (p q r : ℕ) (hr : r ≤ q) {L : ℝ}
    (hL : Tendsto (fun b => ∫ x in 0..b, integrand p q r x) atTop (𝓝 L))
    (hd : ∀ u > 0, IntegrableOn (fun t => Real.exp (-u*t) * integrand p q r t) (Ioi 0)) :
    Tendsto (fun u => ∫ t in Ioi 0, Real.exp (-u*t) * integrand p q r t) (𝓝[>] 0) (𝓝 L) := by
  let F (b : ℝ) := ∫ x in 0..b, integrand p q r x
  have df (x : ℝ) (hx : x ∈ Ioi 0) : HasDerivAt F (integrand p q r x) x := by
    apply intervalIntegral.integral_hasDerivAt_right (finite_interval _ _ _ hr hx.le)
    · apply StronglyMeasurable.stronglyMeasurableAtFilter
      apply Measurable.stronglyMeasurable; unfold integrand; fun_prop
    · have hx0 : x ≠ 0 := ne_of_gt hx
      unfold integrand
      fun_prop (disch := aesop)
  have hc : ContinuousOn F (Ioi 0) := fun x hx => (df x hx).continuousAt.continuousWithinAt
  have hI {b : ℝ} (hb : 0 ≤ b) : ContinuousOn F (Icc 0 b) := by
    rw [← uIcc_of_le hb]
    exact intervalIntegral.continuousOn_primitive_interval' (finite_interval _ _ _ hr hb) left_mem_uIcc
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h := hI (b := 1) zero_le_one 0 (show (0:ℝ) ∈ Icc 0 1 by simp)
    have h' := h.tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)))
    simpa only [show F 0 = 0 by simp [F]] using h'
  have ht : ∀ᶠ b in atTop, |F b| < |L|+1 :=
    (hL.abs.eventually_lt_const (lt_add_one _))
  obtain ⟨b,hb⟩ := eventually_atTop.1 ht
  obtain ⟨c,hc'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hI (b := max b 1) (by positivity))
  have bound (t : ℝ) (ht : 0 < t) : |F t| ≤ max c (|L|+1) := by
    by_cases h : t ≤ max b 1
    · exact (hc' t ⟨ht.le,h⟩).trans (le_max_left _ _)
    · exact ((hb t ((le_max_left b 1).trans (le_of_not_ge h))).le).trans (le_max_right _ _)
  apply (abel_means hc bound hL).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with u hu
  exact (abel_identity hu df hc bound h0 hL (hd u hu)).symm

theorem logsine_closed_form (p : ℕ) {m q : ℕ} (hm : m < q) (good : 0 < m ∨ Odd q) :
    Tendsto (fun b => ∫ x in 0..b, integrand p q (m+1) x) atTop
      (𝓝 ((finiteValue p m q 0 / (2*I)^q).re)) := by
  obtain ⟨L,hL⟩ : ∃ L : ℝ, Tendsto (fun b => ∫ x in 0..b, integrand p q (m+1) x) atTop (𝓝 L) := by
    by_cases hm0 : m = 0
    · subst m
      obtain ⟨k,hk⟩ := good.resolve_left (by omega)
      subst q
      exact odd_improper p k
    · exact ⟨_, intervalIntegral_tendsto_integral_Ioi 0 (absolute _ _ _ (by omega) hm) tendsto_id⟩
  have hl := abel_integrand p q (m+1) hm hL (fun _ hu => real_damped_integrable p hm hu)
  have hlim : Tendsto (fun u : ℝ => (2*I)^q *
      ((∫ t in Ioi 0, Real.exp (-u*t) * integrand p q (m+1) t : ℝ):ℂ)) (𝓝[>] 0)
      (𝓝 ((2*I)^q * (L:ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hl).const_mul _
  have hh : (2*I)^q * (L:ℂ) = finiteValue p m q 0 := by
    apply tendsto_nhds_unique hlim
    apply (finiteValue_limit p m q good).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with u hu
    rw [← damped_finite_value p hm hu, transform_real]
  rw [← hh, mul_div_cancel_left₀ _ (pow_ne_zero _ (mul_ne_zero (by norm_num) I_ne_zero))]
  exact hL

end LogSineMellin
end

section

open Set Filter Complex Finset MeasureTheory
open scoped Topology

namespace LogSineMellin

lemma rising_shift (m : ℕ) (s : ℂ) : rising (m+1) s = s * rising m (s+1) := by
  simpa only [rising, Nat.cast_succ, Nat.cast_zero, add_zero, add_assoc, add_comm, add_left_comm, mul_comm]
    using (Finset.prod_range_succ' (fun j : ℕ => s+j) m)

lemma reg_recurrence (m : ℕ) (s : ℂ) :
    regularPart (m+1) s = s⁻¹ * regularPart m (s+1) := by
  simp only [regularPart, rising_shift, Nat.cast_succ, div_eq_mul_inv, mul_inv]
  ring_nf

theorem gammaCoefficient_eq (m n : ℕ) :
    OMA.S_mo_480018.gammaCoefficient m n = iteratedDeriv n (regularPart m) (-m) := by
  induction m generalizing n with
  | zero =>
    have h : regularPart 0 = (fun s : ℂ => Gamma (s+1)) := by
      funext s; simp [regularPart, rising]
    simp [OMA.S_mo_480018.gammaCoefficient, h, iteratedDeriv_comp_add_const]
  | succ m ih =>
    have eq := funext (reg_recurrence m)
    have hx : (-(↑(m+1 : ℕ)):ℂ) ≠ 0 := by exact neg_ne_zero.mpr (by exact_mod_cast (Nat.succ_ne_zero m))
    have hc : ContDiffAt ℂ (n:ℕ) (fun s : ℂ => regularPart m (s+1)) (-(↑(m+1 : ℕ)):ℂ) := by
      have ha : AnalyticAt ℂ (regularPart m) (-(↑(m+1 : ℕ):ℂ)+1) := by
        convert reg_analytic m using 1; push_cast; ring
      exact (ha.comp (f := fun s : ℂ => s+1) (by fun_prop)).contDiffAt
    have hinv : ContDiffAt ℂ (n:ℕ) (fun x : ℂ => x⁻¹) (-↑(m+1:ℕ)) := contDiffAt_id.inv hx
    rw [eq, iteratedDeriv_fun_mul hinv hc]
    unfold OMA.S_mo_480018.gammaCoefficient
    apply sum_congr rfl
    intro i _
    rw [ih, iteratedDeriv_comp_add_const]
    change _ = _ * iteratedDeriv i (Inv.inv : ℂ → ℂ) _ * _
    simp only [iteratedDeriv_eq_iterate, iter_deriv_inv]
    rw [show -(↑(m+1:ℕ):ℂ)+1 = -(m:ℂ) by push_cast; ring]

/-- For q ≥ m+1 the ordinary improper integral is given by two finite sums.
The only special-function constants in the formula are derivatives of Gamma at 1. -/
theorem explicit_formula (p : ℕ) {m q : ℕ} (hm : m < q) (good : 0 < m ∨ Odd q) :
    Tendsto (fun b => ∫ x in 0..b, integrand p q (m+1) x) atTop
      (𝓝 (((∑ j ∈ range (p+2), ((p+1).choose j : ℂ) * OMA.S_mo_480018.gammaCoefficient m j *
        ∑ k ∈ range (q+1), (coefficient q k : ℂ) * logTerm m (p+1-j) (-rate q k 0)) /
        (p+1) / (2*I)^q).re)) := by
  simpa only [finiteValue, gammaCoefficient_eq] using logsine_closed_form p hm good

end LogSineMellin
end

section

open Set Filter MeasureTheory Real
open scoped Topology

namespace LogSineMellin

/-- Local integrability at zero forces the denominator power not to exceed q. -/
lemma zero_requires (p q r : ℕ) (hloc : ∀ b : ℝ, 0 ≤ b →
    IntervalIntegrable (integrand p q r) volume 0 b) : r ≤ q := by
  by_contra! hr
  let a := exp (-1)
  have ha : 0 < a := exp_pos _
  have a1 : a ≤ 1 := exp_le_one_iff.2 (by norm_num)
  let c := (2/π)^q
  have hc : 0 < c := by dsimp [c]; positivity
  have hf := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1 (hloc a ha.le)
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hf
  have hi : IntegrableOn (fun x : ℝ => c / x) (Ioo 0 a) := by
    apply Integrable.mono hf (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x h
    obtain ⟨hx,hxa⟩ := h
    have hx1 := hxa.le.trans a1
    have hsin : 2/π*x ≤ sin x := mul_le_sin hx.le (by linarith [pi_gt_three])
    have hlog : 1 ≤ |log x| := by
      rw [abs_of_nonpos (log_nonpos hx.le hx1)]
      have hh := log_le_log hx hxa.le
      simp only [a, log_exp] at hh
      linarith
    have hlo : x^r ≤ x^(q+1) := pow_le_pow_of_le_one hx.le hx1 hr
    have base : c * x^q ≤ |sin x|^q := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hsin.trans (le_abs_self _)) _
    simp only [integrand, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hx, abs_of_pos hc]
    rw [div_le_div_iff₀ hx (pow_pos hx r)]
    calc
      c*x^r ≤ c*x^(q+1) := mul_le_mul_of_nonneg_left hlo hc.le
      _ = (c*x^q)*x := by ring
      _ ≤ (|log x|^p * |sin x|^q)*x := by
        apply mul_le_mul_of_nonneg_right _ hx.le
        exact base.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hlog))
  have hi' := hi.const_mul c⁻¹
  have hinv : IntegrableOn (fun x : ℝ => x^(-1:ℝ)) (Ioo 0 a) := by
    simpa only [IntegrableOn, Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hi'
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff ha).1 hinv
  linarith

end LogSineMellin
end

section

open Set Filter MeasureTheory Real
open scoped Topology

namespace LogSineMellin

private noncomputable def periodStart (n : ℕ) : ℝ := n * (2*π)

private lemma periodStart_top : Tendsto periodStart atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)

private lemma half_area (q : ℕ) : 0 < ∫ x in 0..π, sin x^q :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_sin.pow _).intervalIntegrable _ _)
    (fun x hx => pow_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2) _) pi_pos

private lemma increments_zero {f : ℝ → ℝ} {L : ℝ} (loc : ∀ b : ℝ, 0 ≤ b →
    IntervalIntegrable f volume 0 b) (hL : Tendsto (fun b => ∫ x in 0..b, f x) atTop (𝓝 L))
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ∫ x in a n..b n, f x) atTop (𝓝 0) := by
  have h := (hL.comp hb).sub (hL.comp ha)
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [ha.eventually_ge_atTop 0, hb.eventually_ge_atTop 0] with n hn kn
  have z := intervalIntegral.integral_add_adjacent_intervals (loc _ hn)
    ((loc _ hn).symm.trans (loc _ kn))
  simp only [Function.comp_def]
  linarith

theorem denominator_positive (p q : ℕ) {L : ℝ}
    (hL : Tendsto (fun b => ∫ x in 0..b, integrand p q 0 x) atTop (𝓝 L)) : False := by
  let g := fun x : ℝ => sin x^q
  let V := ∫ x in 0..π, g x
  have hV : 0 < V := half_area q
  have hlim := increments_zero (f := integrand p q 0)
    (fun _ hb => finite_interval _ _ _ (by omega) hb) hL periodStart_top
      (tendsto_atTop_add_const_left _ π periodStart_top)
  have hbound : ∀ᶠ n in atTop, V ≤ ∫ x in periodStart n..π+periodStart n, integrand p q 0 x := by
    filter_upwards [periodStart_top.eventually_ge_atTop (exp 1)] with n hn
    have ha : 0 ≤ periodStart n := by unfold periodStart; positivity
    have hab : periodStart n ≤ π+periodStart n := by linarith [pi_pos]
    have eq : (∫ x in periodStart n..π+periodStart n, g x) = V := by
      have h := intervalIntegral.integral_comp_add_right (a := 0) (b := π) g (periodStart n)
      simpa [g, V, periodStart, sin_add_nat_mul_two_pi] using h.symm
    rw [← eq]
    apply intervalIntegral.integral_mono_on hab ((continuous_sin.pow q).intervalIntegrable _ _)
      ((finite_interval p q 0 (by omega) ha).symm.trans (finite_interval p q 0 (by omega) (ha.trans hab)))
    intro t ht
    have hlog : 1 ≤ log t := (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos 1) (hn.trans ht.1))).2 (hn.trans ht.1)
    have hs : 0 ≤ sin t := by
      rw [← sin_sub_nat_mul_two_pi t n]
      apply sin_nonneg_of_nonneg_of_le_pi
      · change _ ≤ t - periodStart n; linarith [ht.1]
      · change t - periodStart n ≤ _; linarith [ht.2]
    simp only [integrand, pow_zero, div_one]
    exact le_mul_of_one_le_left (pow_nonneg hs _) (one_le_pow₀ hlog)
  exact hV.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hbound)

theorem denominator_one_odd (p q : ℕ) (hq : 1 ≤ q) {L : ℝ}
    (hL : Tendsto (fun b => ∫ x in 0..b, integrand p q 1 x) atTop (𝓝 L)) : Odd q := by
  by_contra h
  have ev : Even q := Nat.not_odd_iff_even.mp h
  let g := fun x : ℝ => sin x ^ q
  let V := ∫ x in 0..π, g x
  let A := fun n : ℕ => (n:ℝ)*π
  have ha : Tendsto A atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos
  have hv : 0 < V := half_area q
  have hper : Function.Periodic g π := by
    intro x
    simp [g, sin_add_pi, ev.neg_pow]
  have gc (a b : ℝ) : IntervalIntegrable g volume a b := (continuous_sin.pow q).intervalIntegrable _ _
  have lim := increments_zero (fun _ hb => finite_interval p q 1 hq hb) hL ha (ha.atTop_add_atTop ha)
  have bound : ∀ᶠ n in atTop, V / (2*π) ≤ ∫ x in A n..A n+A n, integrand p q 1 x := by
    filter_upwards [ha.eventually_ge_atTop (exp 1)] with n hn
    have hnpos : 0 < A n := (exp_pos _).trans_le hn
    have hab : A n ≤ A n + A n := by linarith
    have hn0 : (n:ℝ) ≠ 0 := by intro h; simp [A, h] at hnpos
    have harea : (∫ x in A n..A n+A n, g x) = (n:ℝ)*V := by
      have h := hper.intervalIntegral_add_zsmul_eq (n:ℤ) (A n) gc
      rw [hper.intervalIntegral_add_eq (A n) 0, zero_add] at h
      simpa [A, V, zsmul_eq_mul] using h
    calc
      V / (2*π) = (∫ x in A n..A n+A n, g x / (2*A n)) := by
        rw [intervalIntegral.integral_div, harea]; dsimp only [A]; field_simp
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hab ((gc _ _).div_const _)
          ((finite_interval p q 1 hq hnpos.le).symm.trans
            (finite_interval p q 1 hq (hnpos.le.trans hab)))
        intro t ht
        have ht0 : 0 < t := hnpos.trans_le ht.1
        have hlog : 1 ≤ log t := (le_log_iff_exp_le ht0).2 (hn.trans ht.1)
        simp only [g, integrand, pow_one]
        calc
          sin t ^ q / (2*A n) ≤ sin t ^ q / t :=
            div_le_div_of_nonneg_left (ev.pow_nonneg _) ht0 (by linarith [ht.2])
          _ ≤ _ := div_le_div_of_nonneg_right
            (le_mul_of_one_le_left (ev.pow_nonneg _) (one_le_pow₀ hlog)) ht0.le
  exact (div_pos hv (by positivity : 0 < 2*π)).not_ge
    (le_of_tendsto_of_tendsto tendsto_const_nhds lim bound)

end LogSineMellin

end

theorem OMA.solution : type_of% @OMA.S_mo_480018.main := by
  intro p q r
  have domain (hc : OMA.S_mo_480018.Converges p q r) :
      1 ≤ r ∧ r ≤ q ∧ (2 ≤ r ∨ Odd q) := by
    obtain ⟨hl, L, ht⟩ := hc
    have hq := LogSineMellin.zero_requires p q r hl
    cases r with
    | zero => exact (LogSineMellin.denominator_positive p q ht).elim
    | succ m =>
      refine ⟨by omega, hq, ?_⟩
      by_cases h : m = 0
      · subst m; exact Or.inr (LogSineMellin.denominator_one_odd p q hq ht)
      · exact Or.inl (by omega)
  have formula (m : ℕ) (hm : m < q) (good : 0 < m ∨ Odd q) :
      Filter.Tendsto (fun b => ∫ t in 0..b, OMA.S_mo_480018.integrand p q (m+1) t)
        Filter.atTop (nhds (OMA.S_mo_480018.value p m q)) := by
    simpa only [OMA.S_mo_480018.value, OMA.S_mo_480018.integrand, LogSineMellin.integrand,
      OMA.S_mo_480018.frequency, OMA.S_mo_480018.coefficient, LogSineMellin.frequency,
      LogSineMellin.coefficient, LogSineMellin.logTerm, LogSineMellin.rate,
      Complex.ofReal_zero, neg_zero, zero_add, neg_mul] using
      LogSineMellin.explicit_formula p hm good
  constructor
  · refine ⟨domain, ?_⟩
    rintro ⟨lo,hi,good⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    refine ⟨fun b hb => LogSineMellin.finite_interval _ _ _ hi hb, _, formula m hi ?_⟩
    exact good.imp (fun h => by omega) id
  · intro hc
    obtain ⟨lo,hi,good⟩ := domain hc
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact formula m hi (good.imp (fun h => by omega) id)
