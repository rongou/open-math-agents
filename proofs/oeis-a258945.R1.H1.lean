import OMAReductions.R_oeis_a258945_R1
import Mathlib

-- Step oeis-a258945.R1.H1: hypothesis H1 of reduction oeis-a258945.R1.
-- The body below is the merged root proof proofs/oeis-a258945.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_oeis_a258945_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H1 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.1.
/-!
# Dickman's constant C_4 = pi^4/1440 (OEIS A258945)

A direct real-variable proof. With Er(s) = int_s^oo e^(-t)/t dt, iterating Er^(k+1) = int (k+1) Er^k e^(-t)/t gives
Er(s)^4 = int_0^oo e^(-v) g(log v - log s) dv, where g(l) = int_0^(1/2) 12 Q(x)/(x(1+x)) (l + log(x/(1+2x)))^+ dx and
Q(x) = log^2 x - pi^2/6 + 2 Li_2(x). As l -> oo, g(l) = l^4 - pi^2 l^2 + c1 l + c0 + o(1), and c0 is the integral of the
statement plus polylogarithm constants. Letting s -> 0 and comparing with Er(s) = -log s + m1 + o(1) expresses c0 through
the moments of log v under e^(-v) dv, which the reflection formula for Gamma evaluates: c0 = pi^4/60.

The value is due to K. Soundararajan (arXiv:1005.3494); the integral formula to D. Broadhurst (arXiv:1004.0519).
-/

noncomputable section
open Real MeasureTheory Set ProbabilityTheory Filter Topology

namespace Dick

def μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun v => ENNReal.ofReal (exp (-v))
def mom (j : ℕ) : ℝ := ∫ v in Ioi (0:ℝ), exp (-v) * log v ^ j

lemma int_mu (g : ℝ → ℝ) : ∫ v, g v ∂μ = ∫ v in Ioi (0:ℝ), exp (-v) * g v := by
  rw [μ, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal (exp_pos _).le]

lemma intble_mu (g : ℝ → ℝ) : Integrable g μ ↔ IntegrableOn (fun v => exp (-v) * g v) (Ioi 0) := by
  rw [μ, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal (exp_pos _).le, IntegrableOn]

lemma expset {t : ℝ} (ht : -1 < t) : t ∈ integrableExpSet log μ := by
  rw [integrableExpSet, mem_ofPred_eq, intble_mu]
  refine (Real.GammaIntegral_convergent (s := t + 1) (by linarith)).congr_fun (fun v hv => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right]
  rw [rpow_def_of_pos hv, mul_comm (log v)]

lemma mgf_eq {t : ℝ} (ht : -1 < t) : mgf log μ t = Gamma (1 + t) := by
  rw [mgf, int_mu, Real.Gamma_eq_integral (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  simp only [add_sub_cancel_left]
  rw [rpow_def_of_pos hv, mul_comm (log v)]

lemma zero_int : (0:ℝ) ∈ interior (integrableExpSet log μ) :=
  mem_interior.2 ⟨Ioi (-1), fun _ h => expset h, isOpen_Ioi, by simp⟩

lemma mom_eq (j : ℕ) : iteratedDeriv j (mgf log μ) 0 = mom j := by
  rw [iteratedDeriv_mgf_zero zero_int, int_mu]; rfl

lemma mom_zero : mom 0 = 1 := by
  simpa [mom] using integral_exp_neg_Ioi_zero

lemma mom_int (j : ℕ) : IntegrableOn (fun v => exp (-v) * log v ^ j) (Ioi 0) :=
  (intble_mu _).1 (integrable_pow_of_mem_interior_integrableExpSet zero_int j)

def h (t : ℝ) : ℝ := mgf log μ t * mgf log μ (-t)

lemma cd (n : ℕ) : ContDiffAt ℝ n (mgf log μ) 0 := (analyticAt_mgf zero_int).contDiffAt

lemma cdn (n : ℕ) : ContDiffAt ℝ n (fun t => mgf log μ (-t)) 0 :=
  ContDiffAt.comp (g := mgf log μ) 0 (by simpa using cd n) contDiffAt_id.neg

lemma h_iter (n : ℕ) : iteratedDeriv n h 0 =
    ∑ i ∈ Finset.range (n + 1), n.choose i * mom i * ((-1) ^ (n - i) * mom (n - i)) := by
  have := iteratedDeriv_mul (n := n) (cd n) (cdn n)
  rw [show h = mgf log μ * fun t => mgf log μ (-t) from rfl, this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mom_eq, iteratedDeriv_comp_neg, neg_zero, mom_eq, smul_eq_mul]

lemma h_sin : (h * fun t => sin (π * t)) =ᶠ[𝓝 0] fun t => π * t := by
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)] with t ht
  simp only [Pi.mul_apply, h]
  rw [mgf_eq ht.1, mgf_eq (by linarith [ht.2])]
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  have hs : sin (π * t) ≠ 0 := by
    intro hs
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
    have hk' : (k : ℝ) = t := by
      have := pi_ne_zero
      field_simp at hk; linarith
    rw [← hk'] at ht h0
    have h1 : -1 < k := by exact_mod_cast ht.1
    have h2 : k < 1 := by exact_mod_cast ht.2
    exact h0 (by exact_mod_cast (by omega : k = 0))
  have := Real.Gamma_mul_Gamma_one_sub t
  rw [add_comm, Real.Gamma_add_one h0, ← sub_eq_add_neg, mul_assoc t, this, mul_assoc, div_mul_cancel₀ _ hs, mul_comm]

lemma sin_iter (n : ℕ) : iteratedDeriv n (fun t => sin (π * t)) 0 = π ^ n * iteratedDeriv n sin 0 := by
  have := iteratedDeriv_comp_const_mul (n := n) (f := sin) (Real.contDiff_sin.of_le le_top) π
  simpa using congrFun this 0

lemma s0 : iteratedDeriv 0 sin 0 = 0 := by simp
lemma s1 : iteratedDeriv 1 sin 0 = 1 := by simp [iteratedDeriv_one]
lemma s2 : iteratedDeriv 2 sin 0 = 0 := by simp [iteratedDeriv_succ, iteratedDeriv_zero]
lemma s3 : iteratedDeriv 3 sin 0 = -1 := by simp [iteratedDeriv_succ, iteratedDeriv_zero]
lemma s4 : iteratedDeriv 4 sin 0 = 0 := by simp [iteratedDeriv_succ, iteratedDeriv_zero]
lemma s5 : iteratedDeriv 5 sin 0 = 1 := by simp [iteratedDeriv_succ, iteratedDeriv_zero]

lemma hcd (n : ℕ) : ContDiffAt ℝ n h 0 := (cd n).mul (cdn n)

lemma prod_iter (n : ℕ) : ∑ i ∈ Finset.range (n + 1), n.choose i * iteratedDeriv i h 0 *
    (π ^ (n - i) * iteratedDeriv (n - i) sin 0) = iteratedDeriv n (fun t => π * t) 0 := by
  rw [← h_sin.iteratedDeriv_eq n, iteratedDeriv_mul (hcd n) (by fun_prop)]
  simp_rw [sin_iter]

lemma lin3 : iteratedDeriv 3 (fun t : ℝ => π * t) 0 = 0 := by
  simp [iteratedDeriv_succ, iteratedDeriv_zero]
lemma lin5 : iteratedDeriv 5 (fun t : ℝ => π * t) 0 = 0 := by
  simp [iteratedDeriv_succ, iteratedDeriv_zero]

lemma var : 2 * mom 2 - 2 * mom 1 ^ 2 = π ^ 2 / 3 := by
  have a := prod_iter 3
  rw [lin3] at a
  simp only [h_iter, Finset.sum_range_succ, Finset.sum_range_zero, s0, s1, s2, s3] at a
  norm_num [Nat.choose] at a
  rw [mom_zero] at a
  refine mul_left_cancel₀ pi_pos.ne' ?_
  linear_combination a / 3

lemma quart : 2 * mom 4 - 8 * mom 1 * mom 3 + 6 * mom 2 ^ 2 = 7 * π ^ 4 / 15 := by
  have a := prod_iter 5
  rw [lin5] at a
  simp only [h_iter, Finset.sum_range_succ, Finset.sum_range_zero, s0, s1, s2, s3, s4, s5] at a
  norm_num [Nat.choose] at a
  rw [mom_zero] at a
  refine mul_left_cancel₀ pi_pos.ne' ?_
  linear_combination a / 5 + 2 * π ^ 3 * var

end Dick
end

noncomputable section
open Real MeasureTheory Set Filter Topology OMA.S_oeis_a258945

namespace Dick

lemma bd (s k : ℕ) (hs : 2 ≤ s) {z : ℝ} (hz : |z| ≤ 1) :
    ‖z ^ (k + 1) / ((k : ℝ) + 1) ^ s‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  have h1 : (1:ℝ) ≤ (k:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [norm_div, norm_pow, norm_eq_abs, norm_pow, norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < k + 1)]
  exact div_le_div₀ zero_le_one (pow_le_one₀ (abs_nonneg _) hz) (by positivity)
    (pow_le_pow_right₀ h1 hs)

lemma sq_sum : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simpa using this

lemma sm (s : ℕ) (hs : 2 ≤ s) {z : ℝ} (hz : |z| ≤ 1) :
    Summable fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) ^ s :=
  .of_norm_bounded sq_sum.summable fun k => bd s k hs hz

lemma pl_cont (s : ℕ) (hs : 2 ≤ s) : ContinuousOn (polylog s) (Icc (-1) 1) :=
  continuousOn_tsum (fun k => by fun_prop) sq_sum.summable fun k _ hx => bd s k hs (abs_le.2 hx)

lemma pl_zero (s : ℕ) : polylog s 0 = 0 := by simp [polylog]

lemma pl_one {z : ℝ} (hz : |z| < 1) : polylog 1 z = -log (1 - z) := by
  simpa [polylog] using (hasSum_pow_div_log_of_abs_lt_one hz).tsum_eq

lemma pl_deriv (s : ℕ) {z : ℝ} (hz : |z| < 1) (h0 : z ≠ 0) :
    HasDerivAt (polylog (s + 1)) (polylog s z / z) z := by
  obtain ⟨r, hr, hr1⟩ := exists_between hz
  have r0 : 0 ≤ r := (abs_nonneg z).trans hr.le
  have := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0:ℝ) r) (y₀ := 0) (y := z)
    (g := fun (k : ℕ) (y : ℝ) => y ^ (k + 1) / ((k : ℝ) + 1) ^ (s + 1))
    (g' := fun (k : ℕ) (y : ℝ) => y ^ k / ((k : ℝ) + 1) ^ s)
    (u := fun k : ℕ => r ^ k) (summable_geometric_of_lt_one r0 hr1) Metric.isOpen_ball
    (convex_ball 0 r).isPreconnected (fun k y _ => by
      refine ((hasDerivAt_pow (k + 1) y).div_const (((k : ℝ) + 1) ^ (s + 1))).congr_deriv ?_
      have : (k:ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [pow_succ _ s]
      field_simp) (fun k y hy => by
      have hy' : |y| ≤ r := by simpa using (Metric.mem_ball.1 hy).le
      have h1 : (1:ℝ) ≤ (k:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [norm_div, norm_pow, norm_eq_abs, norm_pow, norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < k + 1)]
      exact (div_le_self (by positivity) (one_le_pow₀ h1)).trans (pow_le_pow_left₀ (abs_nonneg _) hy' k))
    (Metric.mem_ball_self (by linarith [abs_nonneg z])) (by simp) (by simpa using hr)
  refine HasDerivAt.congr_deriv this ?_
  rw [show polylog s z = ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) ^ s from rfl, ← tsum_div_const]
  refine tsum_congr fun k => ?_
  rw [pow_succ]
  field_simp

lemma pl_bd {x : ℝ} (hx : |x| ≤ 1) : |polylog 2 x| ≤ 2 * |x| := by
  have h : ∀ k : ℕ, ‖x ^ (k + 1) / ((k : ℝ) + 1) ^ 2‖ ≤ |x| * (1 / ((k : ℝ) + 1) ^ 2) := fun k => by
    rw [norm_div, norm_pow, norm_eq_abs, norm_pow, norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < k + 1),
      pow_succ, mul_one_div]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)
  have := tsum_of_norm_bounded (sq_sum.mul_left |x|) h
  rw [norm_eq_abs] at this
  refine this.trans ?_
  rw [mul_comm]
  gcongr
  nlinarith [pi_lt_d2, pi_pos]

lemma dup (s : ℕ) (hs : 2 ≤ s) {z : ℝ} (hz : |z| ≤ 1) :
    polylog s z + polylog s (-z) = 2 / 2 ^ s * polylog s (z ^ 2) := by
  have hz' : |-z| ≤ 1 := by rwa [abs_neg]
  have hz2 : |z ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz
  rw [polylog, polylog, ← (sm s hs hz).tsum_add (sm s hs hz'), polylog, ← tsum_mul_left]
  set u : ℕ → ℝ := fun k => z ^ (k + 1) / ((k : ℝ) + 1) ^ s + (-z) ^ (k + 1) / ((k : ℝ) + 1) ^ s
  have e (m : ℕ) : u (2 * m) = 0 := by
    simp only [u]
    rw [Odd.neg_pow ⟨m, rfl⟩]
    ring
  have o (m : ℕ) : u (2 * m + 1) = 2 / 2 ^ s * ((z ^ 2) ^ (m + 1) / ((m : ℝ) + 1) ^ s) := by
    simp only [u]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, pow_mul, neg_sq]
    push_cast
    rw [show (2 * (m:ℝ) + 1 + 1) = 2 * (m + 1) by ring, mul_pow]
    field_simp
    ring
  have se : Summable fun m => u (2 * m) := by simp only [e]; exact summable_zero
  have so : Summable fun m => u (2 * m + 1) := by simp only [o]; exact (sm s hs hz2).mul_left _
  rw [← tsum_even_add_odd se so]
  simp only [e, o, tsum_zero, zero_add]

lemma pl2_one : polylog 2 1 = π ^ 2 / 6 := by
  simpa [polylog] using sq_sum.tsum_eq

lemma pl2_neg : polylog 2 (-1) = -(π ^ 2 / 12) := by
  have := dup 2 le_rfl (z := 1) (by simp)
  rw [one_pow, pl2_one] at this
  linarith

lemma pl3_neg : polylog 3 (-1) = -(3 / 4) * polylog 3 1 := by
  have := dup 3 (by norm_num) (z := 1) (by simp)
  rw [one_pow] at this
  linarith

lemma const_of {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : f b = f a := by
  obtain ⟨c, hc', h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hc hd
  have := sub_pos.2 hab
  rw [eq_comm, div_eq_zero_iff] at h
  rcases h with h | h <;> linarith

end Dick
end

noncomputable section
open Real MeasureTheory Set Filter Topology OMA.S_oeis_a258945

namespace Dick

/-- `log^n x * x` tends to 0 at 0. -/
lemma lim_log (n : ℕ) : Tendsto (fun x => log x ^ n * x) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / ((n:ℝ) + 1)) (by positivity)).pow (n + 1)
  rw [zero_pow (by omega)] at h
  rw [tendsto_zero_iff_abs_tendsto_zero] at h ⊢
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < exp (-1) by positivity)] with x hx
  have hl : 1 ≤ |log x| := by
    have : log x < -1 := by rw [log_lt_iff_lt_exp hx.1]; exact hx.2
    rw [abs_of_neg (by linarith)]; linarith
  simp only [Function.comp]
  rw [mul_pow, ← rpow_natCast (x ^ _), ← rpow_mul hx.1.le]
  rw [show 1 / ((n:ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp, rpow_one, abs_mul, abs_mul, abs_pow, abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by omega)) (abs_nonneg _)

/-- Products `log^n x * g x` with `g = O(x)` are continuous up to 0. -/
lemma cont_log (n : ℕ) {g : ℝ → ℝ} {c b : ℝ} (hg : ContinuousOn g (Icc 0 b)) (g00 : g 0 = 0)
    (g0 : ∀ x ∈ Ioc 0 b, |g x| ≤ c * x) : ContinuousOn (fun x => log x ^ n * g x) (Icc 0 b) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | h
  · rw [← continuousWithinAt_sdiff_self, Icc_sdiff_left]
    rw [ContinuousWithinAt, g00, mul_zero, tendsto_zero_iff_abs_tendsto_zero]
    have l := ((lim_log n).abs.const_mul c).mono_left
      (nhdsWithin_mono 0 (show Ioc 0 b ⊆ Ioi 0 from fun _ h => h.1))
    rw [abs_zero, mul_zero] at l
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ l
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Function.comp]
    rw [abs_mul, abs_mul, abs_of_pos hx.1]
    nlinarith [g0 x hx, abs_nonneg (log x ^ n)]
  · exact ((continuousAt_log h.ne').pow n).continuousWithinAt.mul (hg x hx)

lemma log_sub_bd {x : ℝ} (h0 : 0 < x) (h : x ≤ 1 / 2) : |log (1 - x)| ≤ 2 * x := by
  have h1 : log (1 - x) ≤ 0 := log_nonpos (by linarith) (by linarith)
  have h2 := one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  rw [abs_of_nonpos h1]
  have : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

lemma cont1m : ContinuousOn (fun x : ℝ => log (1 - x)) (Icc 0 (1 / 2)) :=
  ContinuousOn.log (by fun_prop) fun x hx => by have := hx.2; intro h; linarith

lemma d1m {x : ℝ} (hx : x < 1) : HasDerivAt (fun x => log (1 - x)) (-(1 / (1 - x))) x :=
  (((hasDerivAt_id' x).const_sub 1).log (by intro h; linarith)).congr_deriv (by ring)

lemma plcomp (s : ℕ) (hs : 2 ≤ s) {g : ℝ → ℝ} {S : Set ℝ} (hg : ContinuousOn g S) (h : ∀ x ∈ S, |g x| ≤ 1) :
    ContinuousOn (fun x => polylog s (g x)) S :=
  (pl_cont s hs).comp hg fun x hx => abs_le.1 (h x hx)

lemma plD (s : ℕ) {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) (h : |g x| < 1) (h0 : g x ≠ 0) :
    HasDerivAt (fun x => polylog (s + 1) (g x)) (polylog s (g x) / g x * g') x :=
  (pl_deriv s h h0).comp x hg

lemma plid (s : ℕ) {x : ℝ} (h0 : 0 < x) (h : x < 1) :
    HasDerivAt (polylog (s + 1)) (polylog s x / x) x := pl_deriv s (by rw [abs_of_pos h0]; exact h) h0.ne'

lemma mob {x : ℝ} (h0 : 0 < x) (h : x < 1 / 2) : |x / (x - 1)| < 1 := by
  rw [abs_div, abs_of_pos h0, abs_of_neg (by linarith), div_lt_one (by linarith)]; linarith

lemma mobD {x : ℝ} (h : x < 1) : HasDerivAt (fun x : ℝ => x / (x - 1)) (-(1 / (x - 1) ^ 2)) x :=
  ((hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).sub_const 1) (by intro h2; linarith)).congr_deriv (by ring)

lemma mobC : ContinuousOn (fun x : ℝ => x / (x - 1)) (Icc 0 (1 / 2)) :=
  continuousOn_id.div (by fun_prop) fun x hx => by have := hx.2; intro h; linarith

lemma mobB : ∀ x ∈ Icc (0:ℝ) (1 / 2), |x / (x - 1)| ≤ 1 := fun x hx => by
  rw [abs_div, abs_of_nonneg hx.1, abs_of_neg (by linarith [hx.2]), div_le_one (by linarith [hx.2])]; linarith [hx.2]

lemma pl1_mob {x : ℝ} (h0 : 0 < x) (h : x < 1 / 2) : polylog 1 (x / (x - 1)) = log (1 - x) := by
  rw [pl_one (mob h0 h), show 1 - x / (x - 1) = (1 - x)⁻¹ by
    have : x - 1 ≠ 0 := by intro h2; linarith
    have : 1 - x ≠ 0 := by intro h2; linarith
    field_simp; ring, log_inv, neg_neg]

lemma abs_id_le : ∀ x ∈ Icc (0:ℝ) (1 / 2), |x| ≤ 1 := fun x hx => by
  rw [abs_of_nonneg hx.1]; linarith [hx.2]

lemma abs_sub_le' : ∀ x ∈ Icc (0:ℝ) (1 / 2), |1 - x| ≤ 1 := fun x hx => by
  rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]

lemma landen {x : ℝ} (h0 : 0 < x) (h : x ≤ 1 / 2) :
    polylog 2 x + polylog 2 (x / (x - 1)) = -(1 / 2) * log (1 - x) ^ 2 := by
  have := const_of (f := fun x => polylog 2 x + polylog 2 (x / (x - 1)) + 1 / 2 * log (1 - x) ^ 2) h0
    ((((plcomp 2 le_rfl continuousOn_id abs_id_le).add (plcomp 2 le_rfl mobC mobB)).add
      ((cont1m.pow 2).const_mul _)).mono (Icc_subset_Icc le_rfl h)) (fun y hy => by
      have y1 : y < 1 / 2 := hy.2.trans_le h
      have y0 := hy.1
      refine (((plid 1 y0 (by linarith)).add (plD 1 (mobD (by linarith)) (mob y0 y1) ?_)).add
        (((d1m (show y < 1 by linarith)).pow 2).const_mul _)).congr_deriv ?_
      · exact div_ne_zero y0.ne' (by intro h; linarith)
      · rw [pl1_mob y0 y1, pl_one (by rw [abs_of_pos y0]; linarith)]
        have : y - 1 ≠ 0 := by intro h2; linarith
        have : 1 - y ≠ 0 := by intro h2; linarith
        field_simp
        ring)
  simp only [pl_zero, zero_div, sub_zero, log_one] at this
  linarith

lemma refl {x : ℝ} (h0 : 0 < x) (h : x ≤ 1 / 2) :
    polylog 2 x + polylog 2 (1 - x) = π ^ 2 / 6 - log x * log (1 - x) := by
  have c : ContinuousOn (fun x => log x ^ 1 * log (1 - x)) (Icc 0 (1 / 2)) :=
    cont_log 1 cont1m (by simp) fun x hx => log_sub_bd hx.1 hx.2
  have := const_of (f := fun x => polylog 2 x + polylog 2 (1 - x) + log x ^ 1 * log (1 - x)) h0
    ((((plcomp 2 le_rfl continuousOn_id abs_id_le).add
      (plcomp 2 le_rfl (g := fun x => 1 - x) (by fun_prop) abs_sub_le')).add c).mono (Icc_subset_Icc le_rfl h)) (fun y hy => by
      have y1 : y < 1 / 2 := hy.2.trans_le h
      have y0 := hy.1
      refine (((plid 1 y0 (by linarith)).add (plD 1 ((hasDerivAt_id y).const_sub 1) ?_ ?_)).add
        (((hasDerivAt_log y0.ne').pow 1).mul (d1m (show y < 1 by linarith)))).congr_deriv ?_
      · simp only [id]; rw [abs_of_pos (by linarith)]; linarith
      · simp only [id]; intro h; linarith
      · simp only [id]
        rw [pl_one (by rw [abs_of_pos y0]; linarith), pl_one (by rw [abs_of_pos (by linarith)]; linarith)]
        have : 1 - y ≠ 0 := by intro h2; linarith
        rw [sub_sub_cancel]
        simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, Pi.pow_apply]
        field_simp
        ring)
  simp only [pl_zero, sub_zero, log_one, pl2_one, pow_one] at this
  simp at this
  linarith

lemma pl2_half : polylog 2 (1 / 2) = π ^ 2 / 12 - log 2 ^ 2 / 2 := by
  have := refl (x := 1 / 2) (by norm_num) le_rfl
  rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, show log (1 / 2) = -log 2 by rw [one_div, log_inv]] at this
  linarith [this, show -log 2 * -log 2 = log 2 ^ 2 by ring]

end Dick
end

noncomputable section
open Real MeasureTheory Set Filter Topology OMA.S_oeis_a258945

namespace Dick

lemma trilog_half : polylog 3 (1 / 2) = 7 / 8 * polylog 3 1 + log 2 ^ 3 / 6 - π ^ 2 / 12 * log 2 := by
  have c : ContinuousOn (fun x => log x ^ 1 * log (1 - x) ^ 2) (Icc 0 (1 / 2)) :=
    cont_log 1 (cont1m.pow 2) (by simp) (c := 2) fun x hx => by
      have := log_sub_bd hx.1 hx.2
      rw [abs_pow, pow_two]
      nlinarith [abs_nonneg (log (1 - x)), hx.1, hx.2]
  have := const_of (f := fun x => polylog 3 x + polylog 3 (1 - x) + polylog 3 (x / (x - 1))
      - 1 / 6 * log (1 - x) ^ 3 - π ^ 2 / 6 * log (1 - x) + 1 / 2 * (log x ^ 1 * log (1 - x) ^ 2))
    (show (0:ℝ) < 1 / 2 by norm_num)
    ((((((plcomp 3 (by norm_num) continuousOn_id abs_id_le).add
      (plcomp 3 (by norm_num) (g := fun x => 1 - x) (by fun_prop) abs_sub_le')).add
      (plcomp 3 (by norm_num) mobC mobB)).sub ((cont1m.pow 3).const_mul _)).sub (cont1m.const_mul _)).add
      (c.const_mul _)) (fun y hy => by
      have y1 : y < 1 / 2 := hy.2
      have y0 := hy.1
      have d1 := d1m (show y < 1 by linarith)
      refine (((((((plid 2 y0 (by linarith)).add (plD 2 ((hasDerivAt_id y).const_sub 1) ?_ ?_)).add
        (plD 2 (mobD (by linarith)) (mob y0 y1) ?_)).sub ((d1.pow 3).const_mul _)).sub (d1.const_mul _)).add
        ((((hasDerivAt_log y0.ne').pow 1).mul (d1.pow 2)).const_mul _))).congr_deriv ?_
      · simp only [id]; rw [abs_of_pos (by linarith)]; linarith
      · simp only [id]; intro h; linarith
      · exact div_ne_zero y0.ne' (by intro h; linarith)
      · simp only [id]
        have e1 := landen y0 y1.le
        have e2 := refl y0 y1.le
        rw [show polylog 2 (y / (y - 1)) = -(1 / 2) * log (1 - y) ^ 2 - polylog 2 y by linarith,
          show polylog 2 (1 - y) = π ^ 2 / 6 - log y * log (1 - y) - polylog 2 y by linarith]
        have : y - 1 ≠ 0 := by intro h2; linarith
        have h1 : 1 - y ≠ 0 := by intro h2; linarith
        have e3 : y - 1 = -(1 - y) := by ring
        rw [e3]
        simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, Pi.pow_apply]
        field_simp
        push_cast
        ring)
  rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1:ℝ) / 2 / (1 / 2 - 1) = -1 by norm_num,
    show log (1 / 2) = -log 2 by rw [one_div, log_inv], pl3_neg] at this
  simp only [pl_zero, sub_zero, log_one, zero_div, pow_one] at this
  simp at this
  simp only [one_div]
  linarith [this]

lemma rp {n : ℕ} {x : ℝ} (h0 : 0 < x) (h : x ≤ 1) : |log x ^ n| ≤ (2 * (n + 1)) ^ n * x ^ (-(1 / 2) : ℝ) := by
  have t0 : (0:ℝ) < 1 / (2 * (n + 1)) := by positivity
  have b := (abs_log_mul_self_rpow_lt x _ h0 h t0).le
  have p0 : 0 < x ^ ((1:ℝ) / (2 * (n + 1))) := rpow_pos_of_pos h0 _
  rw [abs_mul, abs_of_pos p0, one_div_one_div, ← le_div_iff₀ p0] at b
  rw [abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) b n).trans ?_
  rw [div_pow, div_eq_mul_inv, ← rpow_natCast (x ^ _), ← rpow_mul h0.le, ← rpow_neg h0.le]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge h0 h ?_) (by positivity)
  rw [neg_le_neg_iff, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma ilog (n : ℕ) : IntegrableOn (fun x => log x ^ n) (Icc 0 (1 / 2)) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2) (r := -(1 / 2)) (by norm_num)).1
  refine Integrable.mono' (hi.const_mul ((2 * ((n:ℝ) + 1)) ^ n)) (measurable_log.pow_const n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact rp hx.1 (by linarith [hx.2])

lemma ilogm (n : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 (1 / 2))) :
    IntegrableOn (fun x => log x ^ n * g x) (Icc 0 (1 / 2)) :=
  (ilog n).mul_continuousOn hg isCompact_Icc

end Dick
end

noncomputable section
open Real MeasureTheory Set Filter Topology OMA.S_oeis_a258945

namespace Dick

lemma pl_bds (s : ℕ) (hs : 2 ≤ s) {x : ℝ} (hx : |x| ≤ 1) : |polylog s x| ≤ 2 * |x| := by
  have h : ∀ k : ℕ, ‖x ^ (k + 1) / ((k : ℝ) + 1) ^ s‖ ≤ |x| * (1 / ((k : ℝ) + 1) ^ 2) := fun k => by
    have := bd s k hs (z := 1) (by simp)
    rw [one_pow, norm_div, norm_one] at this
    rw [div_eq_mul_one_div, norm_mul, norm_div, norm_one, norm_pow, norm_eq_abs, pow_succ]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)) this
      (by positivity) (abs_nonneg _)
  have := tsum_of_norm_bounded (sq_sum.mul_left |x|) h
  rw [norm_eq_abs] at this
  refine this.trans ?_
  rw [mul_comm]
  gcongr
  nlinarith [pi_lt_d2, pi_pos]

lemma log1p_bd {x : ℝ} (h : 0 ≤ x) : |log (1 + x)| ≤ x := by
  rw [abs_of_nonneg (log_nonneg (by linarith))]
  linarith [log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]

lemma c1p : ContinuousOn (fun x : ℝ => log (1 + x)) (Icc 0 (1 / 2)) :=
  ContinuousOn.log (by fun_prop) fun x hx => by have := hx.1; intro h; linarith

lemma c12p : ContinuousOn (fun x : ℝ => log (1 + 2 * x)) (Icc 0 (1 / 2)) :=
  ContinuousOn.log (by fun_prop) fun x hx => by have := hx.1; intro h; linarith

lemma cinv : ContinuousOn (fun x : ℝ => (1 + x)⁻¹) (Icc 0 (1 / 2)) :=
  ContinuousOn.inv₀ (by fun_prop) fun x hx => by have := hx.1; intro h; linarith

lemma nb : ∀ x ∈ Icc (0:ℝ) (1 / 2), |-x| ≤ 1 := fun x hx => by rw [abs_neg]; exact abs_id_le x hx

lemma cpln (s : ℕ) (hs : 2 ≤ s) : ContinuousOn (fun x => polylog s (-x)) (Icc 0 (1 / 2)) :=
  plcomp s hs (by fun_prop) nb

lemma bpln (s : ℕ) (hs : 2 ≤ s) : ∀ x ∈ Ioc (0:ℝ) (1 / 2), |polylog s (-x)| ≤ 2 * x := fun x hx => by
  have := pl_bds s hs (nb x ⟨hx.1.le, hx.2⟩)
  rwa [abs_neg, abs_of_pos hx.1] at this

lemma d1p {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => log (1 + x)) (1 / (1 + x)) x :=
  (((hasDerivAt_id' x).const_add 1).log (by intro h; linarith)).congr_deriv (by ring)

lemma dpln (s : ℕ) {x : ℝ} (h0 : 0 < x) (h : x < 1) :
    HasDerivAt (fun x => polylog (s + 1) (-x)) (polylog s (-x) / x) x :=
  (plD s (hasDerivAt_id' x).fun_neg (by rw [abs_neg, abs_of_pos h0]; exact h) (by simpa using h0.ne')).congr_deriv (by
    field_simp)

lemma pl1n {x : ℝ} (h0 : 0 < x) (h : x < 1) : polylog 1 (-x) = -log (1 + x) := by
  rw [pl_one (by rw [abs_neg, abs_of_pos h0]; exact h), sub_neg_eq_add]

lemma iv {f : ℝ → ℝ} (h : IntegrableOn f (Icc 0 (1 / 2))) : IntervalIntegrable f volume 0 (1 / 2) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2 h

lemma ftc {F f : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 (1 / 2))) (hd : ∀ x ∈ Ioo (0:ℝ) (1 / 2), HasDerivAt F (f x) x)
    (hi : IntegrableOn f (Icc 0 (1 / 2))) : ∫ x in Ioc (0:ℝ) (1 / 2), f x = F (1 / 2) - F 0 := by
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc hd (iv hi)

lemma lh : log (1 / 2) = -log 2 := by rw [one_div, log_inv]
lemma l32 : log (1 + 1 / 2) = log 3 - log 2 := by
  rw [show (1:ℝ) + 1 / 2 = 3 / 2 by norm_num, log_div (by norm_num) (by norm_num)]

lemma d2 : polylog 2 (-(1 / 2)) = 1 / 2 * polylog 2 (1 / 4) - polylog 2 (1 / 2) := by
  have := dup 2 le_rfl (z := 1 / 2) (by rw [abs_of_pos] <;> norm_num)
  norm_num at this ⊢; linarith
lemma d3 : polylog 3 (-(1 / 2)) = 1 / 4 * polylog 3 (1 / 4) - polylog 3 (1 / 2) := by
  have := dup 3 (by norm_num) (z := 1 / 2) (by rw [abs_of_pos] <;> norm_num)
  norm_num at this ⊢; linarith
lemma d4 : polylog 4 (-(1 / 2)) = 1 / 8 * polylog 4 (1 / 4) - polylog 4 (1 / 2) := by
  have := dup 4 (by norm_num) (z := 1 / 2) (by rw [abs_of_pos] <;> norm_num)
  norm_num at this ⊢; linarith

lemma A1 : ∫ x in Ioc (0:ℝ) (1 / 2), log x ^ 3 * (1 + x)⁻¹ =
    -log 2 ^ 3 * (log 3 - log 2) + 3 * log 2 ^ 2 * polylog 2 (-(1 / 2)) + 6 * log 2 * polylog 3 (-(1 / 2))
      + 6 * polylog 4 (-(1 / 2)) := by
  have c1 := cont_log 3 (c := 1) c1p (by simp) (fun x hx => by rw [one_mul]; exact log1p_bd hx.1.le)
  have c2 := cont_log 2 (cpln 2 le_rfl) (by simp [pl_zero]) (bpln 2 le_rfl)
  have c3 := cont_log 1 (cpln 3 (by norm_num)) (by simp [pl_zero]) (bpln 3 (by norm_num))
  rw [ftc (F := fun x => log x ^ 3 * log (1 + x) + 3 * (log x ^ 2 * polylog 2 (-x)) - 6 * (log x ^ 1 * polylog 3 (-x))
      + 6 * polylog 4 (-x)) (((c1.add (c2.const_mul 3)).sub (c3.const_mul 6)).add ((cpln 4 (by norm_num)).const_mul 6))
    (fun x hx => ?_) (ilogm 3 cinv)]
  · simp only [lh, l32, neg_zero, pl_zero, log_zero, add_zero, log_one]
    ring
  · have x0 := hx.1
    have x1 : x < 1 := by linarith [hx.2]
    have dl := hasDerivAt_log x0.ne'
    refine (((((dl.pow 3).mul (d1p x0)).add (((dl.pow 2).mul (dpln 1 x0 x1)).const_mul 3)).sub
      (((dl.pow 1).mul (dpln 2 x0 x1)).const_mul 6)).add ((dpln 3 x0 x1).const_mul 6)).congr_deriv ?_
    rw [pl1n x0 x1]
    have : 1 + x ≠ 0 := by intro h; linarith
    simp only [Pi.pow_apply]
    norm_num
    field_simp
    ring

lemma A2 : ∫ x in Ioc (0:ℝ) (1 / 2), log x ^ 1 * (1 + x)⁻¹ =
    -log 2 * (log 3 - log 2) + polylog 2 (-(1 / 2)) := by
  have c1 := cont_log 1 (c := 1) c1p (by simp) (fun x hx => by rw [one_mul]; exact log1p_bd hx.1.le)
  rw [ftc (F := fun x => log x ^ 1 * log (1 + x) + polylog 2 (-x)) (c1.add (cpln 2 le_rfl))
    (fun x hx => ?_) (ilogm 1 cinv)]
  · simp only [lh, l32, neg_zero, pl_zero, log_zero, add_zero, log_one]
    ring
  · have x0 := hx.1
    have x1 : x < 1 := by linarith [hx.2]
    refine (((hasDerivAt_log x0.ne').pow 1).mul (d1p x0)).add (dpln 1 x0 x1) |>.congr_deriv ?_
    rw [pl1n x0 x1]
    have : 1 + x ≠ 0 := by intro h; linarith
    simp only [Pi.pow_apply]
    norm_num
    field_simp
    ring

lemma i3 : IntegrableOn (fun x : ℝ => log (1 + 2 * x) / x) (Icc 0 (1 / 2)) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine Integrable.mono' (integrable_const (2:ℝ)) (Measurable.div (by fun_prop) measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_eq_abs, abs_div, abs_of_pos hx.1, div_le_iff₀ hx.1]
  exact log1p_bd (by linarith [hx.1])

lemma A3 : ∫ x in Ioc (0:ℝ) (1 / 2), log (1 + 2 * x) / x = π ^ 2 / 12 := by
  have b : ∀ x ∈ Icc (0:ℝ) (1 / 2), |-(2 * x)| ≤ 1 := fun x hx => by
    rw [abs_neg, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  rw [ftc (F := fun x => -polylog 2 (-(2 * x))) (plcomp 2 le_rfl (by fun_prop) b).neg (fun x hx => ?_) i3]
  · simp only [mul_zero, neg_zero, pl_zero]
    rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, pl2_neg]
    ring
  · have x0 := hx.1
    have x1 : 2 * x < 1 := by linarith [hx.2]
    refine (plD 1 (((hasDerivAt_id' x).const_mul 2).fun_neg) (by rw [abs_neg, abs_of_pos (by linarith)]; exact x1)
      (by simpa using x0.ne')).fun_neg.congr_deriv ?_
    rw [pl1n (by linarith) x1]
    field_simp

lemma A4 : ∫ x in Ioc (0:ℝ) (1 / 2), log (1 + 2 * x) * (1 + x)⁻¹ =
    1 / 2 * log 3 ^ 2 - 1 / 2 * log 2 ^ 2 + polylog 2 (1 / 3) - polylog 2 (1 / 2) := by
  have p : ∀ x ∈ Icc (0:ℝ) (1 / 2), (2 * (1 + x)) ≠ 0 := fun x hx => by have := hx.1; intro h; linarith
  have cc : ContinuousOn (fun x : ℝ => 1 / (2 * (1 + x))) (Icc 0 (1 / 2)) :=
    continuousOn_const.div (by fun_prop) p
  rw [ftc (f := fun x => log (1 + 2 * x) * (1 + x)⁻¹) (F := fun x => 1 / 2 * log (2 * (1 + x)) ^ 2 + polylog 2 (1 / (2 * (1 + x))))
    (((ContinuousOn.log (by fun_prop) p).pow 2).const_mul _ |>.add (plcomp 2 le_rfl cc fun x hx => by
      have := hx.1
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith)) (fun x hx => ?_)
    ((c12p.mul cinv).integrableOn_compact isCompact_Icc)]
  · norm_num
    ring
  · have x0 := hx.1
    have q : 2 * (1 + x) ≠ 0 := by positivity
    have dd : HasDerivAt (fun x : ℝ => 2 * (1 + x)) 2 x := by
      simpa using ((hasDerivAt_id' x).const_add 1).const_mul 2
    have lt : |1 / (2 * (1 + x))| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one (by positivity)]; linarith
    refine (((dd.log q).pow 2).const_mul (1 / 2)).add (plD 1 ((hasDerivAt_const x (1:ℝ)).fun_div dd q) lt
      (by positivity)) |>.congr_deriv ?_
    rw [pl_one lt, show 1 - 1 / (2 * (1 + x)) = (1 + 2 * x) / (2 * (1 + x)) by field_simp; ring,
      log_div (by positivity) q]
    have : 1 + x ≠ 0 := by positivity
    norm_num
    field_simp
    ring

lemma third : polylog 2 (1 / 3) = -polylog 2 (-(1 / 2)) - 1 / 2 * (log 3 - log 2) ^ 2 := by
  have := landen (x := 1 / 3) (by norm_num) (by norm_num)
  rw [show (1:ℝ) / 3 / (1 / 3 - 1) = -(1 / 2) by norm_num, show (1:ℝ) - 1 / 3 = 2 / 3 by norm_num,
    log_div (by norm_num) (by norm_num)] at this
  linarith

end Dick
end

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Dick

/-- Exponential integral. -/
def Er (s : ℝ) : ℝ := ∫ t in Ioi s, exp (-t) / t

/-- Iterated integrals (Dickman), `J 0 = 1`. -/
def J : ℕ → ℝ → ℝ≥0∞
  | 0, _ => 1
  | k + 1, u => ∫⁻ w in Ioi (0:ℝ), if w + 1 < u then ENNReal.ofReal ((k + 1) / (w + 1)) * J k w else 0

lemma J_meas (k : ℕ) : Measurable (J k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have : Measurable fun p : ℝ × ℝ => if p.2 + 1 < p.1 then ENNReal.ofReal ((k + 1) / (p.2 + 1)) * J k p.2 else 0 :=
      Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
        ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (((k:ℝ) + 1) / (p.2 + 1))).mul (ih.comp measurable_snd)) measurable_const
    exact this.lintegral_prod_right'

lemma Er_int {s : ℝ} (hs : 0 < s) : IntegrableOn (fun t => exp (-t) / t) (Ioi s) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi s).const_mul (1 / s))
    (Measurable.div (by fun_prop) measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have t0 : 0 < t := hs.trans ht
  rw [norm_eq_abs, abs_of_pos (by positivity), div_eq_mul_one_div, mul_comm]
  gcongr
  exact (mem_Ioi.1 ht).le

lemma Er_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ Er s :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : 0 < t := hs.trans ht
    positivity

lemma Er_sub {s r : ℝ} (hs : 0 < s) (hr : s ≤ r) : Er s - Er r = ∫ t in s..r, exp (-t) / t := by
  rw [Er, Er, intervalIntegral.integral_of_le hr, ← Ioc_union_Ioi_eq_Ioi hr,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((Er_int hs).mono_set Ioc_subset_Ioi_self) (Er_int (hs.trans_le hr))]
  ring

lemma Er_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt Er (-(exp (-s) / s)) s := by
  have h2 : 0 < s / 2 := by linarith
  have e : Er =ᶠ[𝓝 s] fun r => Er (s / 2) - ∫ t in (s / 2)..r, exp (-t) / t := by
    filter_upwards [lt_mem_nhds (show s / 2 < s by linarith)] with r hr
    rw [← Er_sub h2 hr.le]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have c : ∀ r, 0 < r → ContinuousAt (fun t => exp (-t) / t) r := fun r hr =>
    ContinuousAt.div (by fun_prop) continuousAt_id hr.ne'
  refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_ (c s hs)).const_sub _
  · refine ContinuousOn.intervalIntegrable fun t ht => (c t ?_).continuousWithinAt
    rw [uIcc_of_le (by linarith)] at ht
    linarith [ht.1]
  · exact ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun t ht => c t ht) s (mem_Ioi.2 hs)

lemma Er_lim : Tendsto Er atTop (𝓝 0) := by
  have hb : ∀ᶠ s in atTop, Er s ≤ exp (-s) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    rw [← integral_exp_neg_Ioi s]
    refine setIntegral_mono_on (Er_int (by linarith)) (integrableOn_exp_neg_Ioi s) measurableSet_Ioi fun t ht => ?_
    exact div_le_self (exp_pos _).le (hs.trans (mem_Ioi.1 ht).le)
  refine squeeze_zero' ?_ hb (tendsto_exp_neg_atTop_nhds_zero)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs using Er_nonneg hs

lemma Er_pow (k : ℕ) {s : ℝ} (hs : 0 < s) : ENNReal.ofReal (Er s ^ (k + 1)) =
    ∫⁻ σ in Ioi s, ENNReal.ofReal ((k + 1) * (exp (-σ) / σ)) * ENNReal.ofReal (Er σ ^ k) := by
  have hd : ∀ σ ∈ Ici s, HasDerivAt (fun σ => Er σ ^ (k + 1)) (-((k + 1) * (exp (-σ) / σ) * Er σ ^ k)) σ := fun σ hσ => by
    refine ((Er_deriv (hs.trans_le hσ)).fun_pow (k + 1)).congr_deriv ?_
    push_cast
    ring
  have hn : ∀ σ ∈ Ioi s, -((k + 1) * (exp (-σ) / σ) * Er σ ^ k) ≤ 0 := fun σ hσ => by
    have : 0 < σ := hs.trans hσ
    have := Er_nonneg this
    rw [neg_nonpos]; positivity
  have hl : Tendsto (fun σ => Er σ ^ (k + 1)) atTop (𝓝 0) := by simpa using Er_lim.pow (k + 1)
  have i1 := integral_Ioi_of_hasDerivAt_of_nonpos' hd hn hl
  have i2 := integrableOn_Ioi_deriv_of_nonpos' hd hn hl
  have i3 : IntegrableOn (fun σ => (k + 1) * (exp (-σ) / σ) * Er σ ^ k) (Ioi s) := by simpa using i2.neg
  rw [integral_neg] at i1
  rw [show Er s ^ (k + 1) = ∫ σ in Ioi s, (k + 1) * (exp (-σ) / σ) * Er σ ^ k by linarith,
    ofReal_integral_eq_lintegral_ofReal i3 ?_]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    have : 0 < σ := hs.trans hσ
    exact ENNReal.ofReal_mul (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
    simpa using hn σ hσ

lemma lexp {a s : ℝ} (ha : 0 < a) : ∫⁻ σ in Ioi s, ENNReal.ofReal (exp (-a * σ)) = ENNReal.ofReal (exp (-a * s) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) s) (.of_forall fun _ => (exp_pos _).le),
    integral_exp_mul_Ioi (by linarith)]
  congr 1
  field_simp

lemma laplace (k : ℕ) {s : ℝ} (hs : 0 < s) : ENNReal.ofReal (Er s ^ k) =
    ∫⁻ w in Ioi (0:ℝ), J k w * ENNReal.ofReal (s * exp (-s * w)) := by
  induction k generalizing s with
  | zero =>
    simp only [J, pow_zero, one_mul, ENNReal.ofReal_one]
    simp_rw [ENNReal.ofReal_mul hs.le]
    rw [lintegral_const_mul _ (by fun_prop), lexp hs, ← ENNReal.ofReal_mul hs.le]
    simp [hs.ne']
  | succ k ih =>
    have mj := J_meas k
    rw [Er_pow k hs]
    calc _ = ∫⁻ σ in Ioi s, ∫⁻ w in Ioi (0:ℝ), J k w * ENNReal.ofReal ((k + 1) * exp (-(w + 1) * σ)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
          have h0 : 0 < σ := hs.trans hσ
          rw [ih h0, ← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_congr fun w => ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show -(w + 1) * σ = -σ + -σ * w by ring, exp_add]
          field_simp
      _ = ∫⁻ w in Ioi (0:ℝ), ∫⁻ σ in Ioi s, J k w * ENNReal.ofReal ((k + 1) * exp (-(w + 1) * σ)) :=
          lintegral_lintegral_swap (by fun_prop)
      _ = ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal ((k + 1) / (w + 1)) * J k w * ENNReal.ofReal (exp (-s * (w + 1))) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
          have h0 : 0 < w + 1 := by have := mem_Ioi.1 hw; linarith
          rw [lintegral_const_mul _ (by fun_prop)]
          simp_rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ k + 1 by positivity)]
          rw [lintegral_const_mul _ (by fun_prop), lexp h0, ← ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal ((k + 1) / (w + 1))),
            mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show -(w + 1) * s = -s * (w + 1) by ring]
          ring
      _ = ∫⁻ w in Ioi (0:ℝ), ∫⁻ u in Ioi (0:ℝ), (if w + 1 < u then ENNReal.ofReal ((k + 1) / (w + 1)) * J k w else 0) *
            ENNReal.ofReal (s * exp (-s * u)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
          have h0 : 0 < w + 1 := by have := mem_Ioi.1 hw; linarith
          have : ∀ u, (if w + 1 < u then ENNReal.ofReal ((k + 1) / (w + 1)) * J k w else 0) * ENNReal.ofReal (s * exp (-s * u))
              = (Ioi (w + 1)).indicator (fun u => ENNReal.ofReal ((k + 1) / (w + 1)) * J k w * ENNReal.ofReal (s * exp (-s * u))) u := fun u => by
            by_cases h : w + 1 < u <;> simp [indicator, h]
          simp_rw [this]
          rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
            inter_eq_left.2 (Ioi_subset_Ioi h0.le), lintegral_const_mul _ (by fun_prop)]
          simp_rw [ENNReal.ofReal_mul hs.le]
          rw [lintegral_const_mul _ (by fun_prop), lexp hs, ← ENNReal.ofReal_mul hs.le]
          congr 2
          field_simp
      _ = ∫⁻ u in Ioi (0:ℝ), ∫⁻ w in Ioi (0:ℝ), (if w + 1 < u then ENNReal.ofReal ((k + 1) / (w + 1)) * J k w else 0) *
            ENNReal.ofReal (s * exp (-s * u)) := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          exact (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
            ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (((k:ℝ) + 1) / (p.1 + 1))).mul (mj.comp measurable_fst)) measurable_const).mul (by fun_prop)
      _ = _ := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          rfl

end Dick
end

noncomputable section
open Real MeasureTheory Set Filter Topology OMA.S_oeis_a258945
open scoped ENNReal

namespace Dick

lemma lftc {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hf : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (F b - F a) := by
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hf
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hi), intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Ioc_self)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hf x hx

/-- `∫⁻` over `Ioi 0` of a function vanishing outside `Ioo a b`. -/
lemma lind {f : ℝ → ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (h : ∀ x, 0 < x → x ∉ Ioo a b → f x = 0) :
    ∫⁻ x in Ioi (0:ℝ), f x = ∫⁻ x in Ioo a b, f x := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ioo a b
  · rw [indicator_of_mem hx, indicator_of_mem (mem_Ioi.2 (ha.trans_lt hx.1))]
  · rw [indicator_of_notMem hx]
    by_cases h0 : 0 < x
    · rw [indicator_of_mem (mem_Ioi.2 h0), h x h0 hx]
    · rw [indicator_of_notMem (by simpa using h0)]

lemma J1 (u : ℝ) : J 1 u = if 1 < u then ENNReal.ofReal (log u) else 0 := by
  rw [J, lind (a := 0) (b := u - 1) le_rfl (fun x h0 hx => if_neg fun h => hx ⟨h0, by linarith⟩)]
  split_ifs with hu
  · rw [setLIntegral_congr_fun (g := fun w => ENNReal.ofReal (1 / (1 + w))) measurableSet_Ioo (fun w hw => by
      simp only [J, mul_one]
      rw [if_pos (by linarith [hw.2])]
      norm_num [add_comm]),
      lftc (F := fun w => log (1 + w)) (by linarith)
        (ContinuousOn.log (by fun_prop) fun x hx => by have := hx.1; intro h; linarith) (fun x hx => d1p hx.1)
        (fun x hx => by have := hx.1; positivity)]
    congr 1
    simp
  · rw [Ioo_eq_empty (by linarith)]; simp

def Q (x : ℝ) : ℝ := log x ^ 2 - π ^ 2 / 6 + 2 * polylog 2 x

lemma Q_half : Q (1 / 2) = 0 := by rw [Q, pl2_half, lh]; ring

lemma Q_cont : ContinuousOn Q (Ioc 0 (1 / 2)) := by
  refine ContinuousOn.add (ContinuousOn.sub ((ContinuousOn.log continuousOn_id fun x hx => hx.1.ne').pow 2)
    continuousOn_const) (continuousOn_const.mul ((plcomp 2 le_rfl continuousOn_id abs_id_le).mono Ioc_subset_Icc_self))

lemma Q_deriv {x : ℝ} (h0 : 0 < x) (h : x < 1) : HasDerivAt Q (2 * (log x - log (1 - x)) / x) x := by
  refine ((((hasDerivAt_log h0.ne').fun_pow 2).sub_const (π ^ 2 / 6)).add ((plid 1 h0 h).const_mul 2)).congr_deriv ?_
  rw [pl_one (by rw [abs_of_pos h0]; exact h)]
  norm_num
  field_simp
  ring

lemma Q_nonneg {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1 / 2)) : 0 ≤ Q x := by
  rcases eq_or_lt_of_le hx.2 with rfl | h
  · rw [Q_half]
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope Q _ h (Q_cont.mono fun y hy => ⟨hx.1.trans_le hy.1, hy.2⟩)
    (fun y hy => Q_deriv (hx.1.trans hy.1) (by linarith [hy.2]))
  have c0 : 0 < c := hx.1.trans hc.1
  have : log c ≤ log (1 - c) := log_le_log c0 (by linarith [hc.2])
  rw [Q_half, div_eq_div_iff c0.ne' (by intro h; linarith)] at e
  have : 0 ≤ Q x * c := by nlinarith
  exact nonneg_of_mul_nonneg_left this c0

lemma J2 {u : ℝ} (hu : 0 < u) : J 2 u = if 2 < u then ENNReal.ofReal (Q u⁻¹) else 0 := by
  rw [J, lind (a := 1) (b := u - 1) zero_le_one (fun x h0 hx => by
    by_cases h : x + 1 < u
    · have : ¬ 1 < x := fun h1 => hx ⟨h1, by linarith⟩
      rw [if_pos h, J1, if_neg this, mul_zero]
    · exact if_neg h)]
  split_ifs with h2
  · have hm : ∀ w ∈ Icc 1 (u - 1), (w + 1)⁻¹ ∈ Ioc (0:ℝ) (1 / 2) := fun w hw => by
      have := hw.1
      refine ⟨by positivity, ?_⟩
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    rw [setLIntegral_congr_fun (g := fun w => ENNReal.ofReal (2 * log w / (w + 1))) measurableSet_Ioo (fun w hw => by
      have := hw.1
      simp only [J1]
      rw [if_pos (by linarith [hw.2]), if_pos hw.1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      norm_num
      ring),
      lftc (F := fun w => Q (w + 1)⁻¹) (by linarith)
        (Q_cont.comp (ContinuousOn.inv₀ (by fun_prop) fun x hx => by have := hx.1; intro h; linarith) hm) (fun w hw => ?_)
        (fun w hw => by have := hw.1; have := log_nonneg hw.1.le; positivity)]
    · congr 1
      have : Q (1 + 1)⁻¹ = 0 := by rw [← Q_half]; norm_num
      simp [this]
    · have w1 := hw.1
      have m := hm w ⟨hw.1.le, hw.2.le⟩
      have p : w + 1 ≠ 0 := by positivity
      refine ((Q_deriv m.1 (by linarith [m.2])).comp w (((hasDerivAt_id' w).add_const 1).fun_inv p)).congr_deriv ?_
      rw [show 1 - (w + 1)⁻¹ = w / (w + 1) by field_simp; ring, log_inv, log_div (by positivity) p]
      field_simp
      ring
  · rw [Ioo_eq_empty (by linarith)]; simp

lemma J4a {u : ℝ} (hu : 0 < u) : J 4 u = ∫⁻ w in Ioi (2:ℝ), ENNReal.ofReal (12 * Q w⁻¹ / (w + 1)) *
    ENNReal.ofReal (log u - log (w + 2)) := by
  have m2 := J_meas 2
  have step : J 4 u = ∫⁻ w in Ioi (0:ℝ), ∫⁻ t in Ioi (0:ℝ), (if w + 1 < u then ENNReal.ofReal (4 / (w + 1)) else 0) *
      (if t + 1 < w then ENNReal.ofReal (3 / (t + 1)) * J 2 t else 0) := by
    rw [J]
    refine lintegral_congr fun w => ?_
    rw [lintegral_const_mul' _ _ (by split_ifs <;> simp), J]
    norm_num
  rw [step, lintegral_lintegral_swap (Measurable.aemeasurable (by
    refine Measurable.mul ?_ ?_
    · exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
    · exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
        ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (3 / (p.2 + 1))).mul (m2.comp measurable_snd)) measurable_const))]
  have inner : ∀ t ∈ Ioi (0:ℝ), (∫⁻ w in Ioi (0:ℝ), (if w + 1 < u then ENNReal.ofReal (4 / (w + 1)) else 0) *
      (if t + 1 < w then ENNReal.ofReal (3 / (t + 1)) * J 2 t else 0)) =
      (Ioi (2:ℝ)).indicator (fun w => ENNReal.ofReal (12 * Q w⁻¹ / (w + 1)) * ENNReal.ofReal (log u - log (w + 2))) t := by
    intro t ht
    have t0 : 0 < t := ht
    rw [J2 t0]
    by_cases h2 : 2 < t
    · rw [indicator_of_mem (mem_Ioi.2 h2), if_pos h2]
      have qn : 0 ≤ Q t⁻¹ := Q_nonneg ⟨by positivity, by rw [inv_le_comm₀ t0 (by norm_num)]; norm_num; linarith⟩
      rw [lind (a := t + 1) (b := u - 1) (by linarith) (fun x h0 hx => by
        by_cases h : x + 1 < u
        · rw [if_neg (show ¬ t + 1 < x from fun h1 => hx ⟨h1, by linarith⟩), mul_zero]
        · rw [if_neg h, zero_mul])]
      rw [setLIntegral_congr_fun (g := fun w => ENNReal.ofReal (12 * Q t⁻¹ / (t + 1)) * ENNReal.ofReal (1 / (1 + w))) measurableSet_Ioo
        (fun w hw => by
          have w1 := hw.1
          have : 0 < w := by linarith
          simp only
          rw [if_pos (by linarith [hw.2]), if_pos hw.1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [add_comm w 1]
          ring), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      rcases le_or_gt (t + 1) (u - 1) with hle | hgt
      · rw [lftc (F := fun w => log (1 + w)) hle
          (ContinuousOn.log (by fun_prop) fun x hx => by have := hx.1; intro h; linarith)
          (fun x hx => d1p (by linarith [hx.1])) (fun x hx => by have : 0 < x := by linarith [hx.1]
                                                                 positivity)]
        congr 1
        ring_nf
      · rw [Ioo_eq_empty (by linarith)]
        simp only [Measure.restrict_empty, lintegral_zero_measure]
        rw [ENNReal.ofReal_of_nonpos]
        linarith [log_le_log hu (show u ≤ t + 2 by linarith)]
    · rw [indicator_of_notMem (by simpa using h2), if_neg h2]
      simp
  rw [setLIntegral_congr_fun measurableSet_Ioi inner, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi (by norm_num))]

def a (x : ℝ) : ℝ := 12 * Q x / (x * (1 + x))

lemma J4b {u : ℝ} (hu : 0 < u) : J 4 u = ∫⁻ x in Ioo (0:ℝ) (1 / 2), ENNReal.ofReal (a x) *
    ENNReal.ofReal (log u + log x - log (1 + 2 * x)) := by
  have im : (fun x : ℝ => x⁻¹) '' Ioo 0 (1 / 2) = Ioi 2 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := hx.1
      rw [mem_Ioi, lt_inv_comm₀ (by norm_num) hx.1]; norm_num; linarith [hx.2]
    · intro hy
      have y2 : 2 < y := hy
      exact ⟨y⁻¹, ⟨by positivity, by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; exact y2⟩, inv_inv y⟩
  rw [J4a hu, ← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt) inv_injective.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have x0 := hx.1
  have qn := Q_nonneg ⟨hx.1, hx.2.le⟩
  simp only [inv_inv]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_neg, abs_of_pos (by positivity)]
  congr 2
  · rw [a]; field_simp
  · rw [show x⁻¹ + 2 = (1 + 2 * x) / x by field_simp, log_div (by positivity) x0.ne']; ring

end Dick
end

noncomputable section
open Real MeasureTheory Set Filter Topology OMA.S_oeis_a258945
open scoped ENNReal

namespace Dick

abbrev I0 : Set ℝ := Ioc (0:ℝ) (1 / 2)
def S (x : ℝ) : ℝ := (log x ^ 2 - π ^ 2 / 6) / x
def r (x : ℝ) : ℝ := 2 * (polylog 2 x / x) * (1 + x)⁻¹ - (log x ^ 2 - π ^ 2 / 6) * (1 + x)⁻¹
def th (x : ℝ) : ℝ := log x - log (1 + 2 * x)

lemma a_eq {x : ℝ} (hx : x ∈ I0) : a x = 12 * (S x + r x) := by
  have := hx.1
  rw [a, S, r, Q]
  field_simp
  ring

lemma clog : ContinuousOn log I0 := continuousOn_log.mono fun x hx => hx.1.ne'
lemma cS : ContinuousOn S I0 := ((clog.pow 2).sub continuousOn_const).div continuousOn_id fun x hx => hx.1.ne'
lemma cci : ContinuousOn (fun x : ℝ => (1 + x)⁻¹) I0 := cinv.mono Ioc_subset_Icc_self
lemma cq : ContinuousOn (fun x => polylog 2 x / x) I0 :=
  ((plcomp 2 le_rfl continuousOn_id abs_id_le).mono Ioc_subset_Icc_self).div continuousOn_id fun x hx => hx.1.ne'
lemma cr : ContinuousOn r I0 := ((cq.const_smul (2:ℝ)).mul cci).sub (((clog.pow 2).sub continuousOn_const).mul cci)
lemma clg : ContinuousOn (fun x : ℝ => log (1 + 2 * x)) I0 := c12p.mono Ioc_subset_Icc_self
lemma cth : ContinuousOn th I0 := clog.sub clg

lemma lg_bd {x : ℝ} (hx : x ∈ I0) : 0 ≤ log (1 + 2 * x) ∧ log (1 + 2 * x) ≤ 2 * x := by
  have := hx.1
  have h := log1p_bd (x := 2 * x) (by linarith)
  exact ⟨log_nonneg (by linarith), (le_abs_self _).trans h⟩

lemma pi6 : π ^ 2 / 6 ≤ 2 := by nlinarith [pi_lt_d2, pi_pos]

lemma S_bd {x : ℝ} (hx : x ∈ I0) : |S x| * log (1 + 2 * x) ≤ 2 * (log x ^ 2 + 2) := by
  have h0 := hx.1
  have h1 := lg_bd hx
  rw [S, abs_div, abs_of_pos h0, div_mul_eq_mul_div, div_le_iff₀ h0]
  have : |log x ^ 2 - π ^ 2 / 6| ≤ log x ^ 2 + 2 := by
    rw [abs_le]; constructor <;> nlinarith [pi6, sq_nonneg (log x), pi_pos]
  nlinarith [mul_le_mul this h1.2 h1.1 (by positivity)]

lemma r_bd {x : ℝ} (hx : x ∈ I0) : |r x| ≤ log x ^ 2 + 6 := by
  have h0 := hx.1
  have q : |polylog 2 x / x| ≤ 2 := by
    have := pl_bd (abs_id_le x ⟨hx.1.le, hx.2⟩)
    rw [abs_of_pos h0] at this
    rwa [abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have : |log x ^ 2 - π ^ 2 / 6| ≤ log x ^ 2 + 2 := by
    rw [abs_le]; constructor <;> nlinarith [pi6, sq_nonneg (log x), pi_pos]
  have ci : |(1 + x)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by linarith)
  rw [r, ← sub_mul, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ci).trans ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith

lemma th_bd {x : ℝ} (hx : x ∈ I0) : |th x| ≤ log x ^ 2 + 2 := by
  have h1 := lg_bd hx
  have h2 := hx.2
  have : |log x| ≤ log x ^ 2 + 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (log x + 1), sq_nonneg (log x - 1)]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h1.1]
  linarith

lemma th_le {x : ℝ} (hx : x ∈ I0) : th x ≤ -log 4 := by
  have h0 := hx.1
  rw [th, ← log_div h0.ne' (by positivity), ← log_inv]
  refine log_le_log (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [hx.2]

lemma ipoly (c0 c2 c4 : ℝ) : IntegrableOn (fun x => c4 * log x ^ 4 + c2 * log x ^ 2 + c0) I0 := by
  have h (n) := (ilog n).mono_set Ioc_subset_Icc_self
  have := (((h 4).const_mul c4).add ((h 2).const_mul c2)).add ((h 0).const_mul c0)
  exact Integrable.congr this (.of_forall fun x => by simp)

lemma ibd {f : ℝ → ℝ} (hf : ContinuousOn f I0) (c0 c2 c4 : ℝ)
    (h : ∀ x ∈ I0, |f x| ≤ c4 * log x ^ 4 + c2 * log x ^ 2 + c0) : IntegrableOn f I0 := by
  refine Integrable.mono' (ipoly c0 c2 c4) (hf.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using h x hx

lemma cmax (l : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f I0) : ContinuousOn (fun x => max (l + f x) 0) I0 :=
  (continuousOn_const.add hf).sup continuousOn_const

lemma sq4 (x : ℝ) : (log x ^ 2) * (log x ^ 2) = log x ^ 4 := by ring

lemma ir : IntegrableOn r I0 := ibd cr 6 1 0 fun x hx => by linarith [r_bd hx]

lemma irth : IntegrableOn (fun x => r x * th x) I0 := ibd (cr.mul cth) 12 8 1 fun x hx => by
  rw [abs_mul]
  nlinarith [mul_le_mul (r_bd hx) (th_bd hx) (abs_nonneg _) (by positivity), sq4 x]

lemma iSl : IntegrableOn (fun x => S x * log (1 + 2 * x)) I0 := ibd (cS.mul clg) 4 2 0 fun x hx => by
  rw [abs_mul, abs_of_nonneg (lg_bd hx).1]
  linarith [S_bd hx]

lemma mxdiff {l : ℝ} {x : ℝ} (hx : x ∈ I0) :
    |max (l + th x) 0 - max (l + log x) 0| ≤ log (1 + 2 * x) := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [th, show l + (log x - log (1 + 2 * x)) - (l + log x) = -log (1 + 2 * x) by ring, abs_neg, abs_of_nonneg (lg_bd hx).1]

lemma iA (l : ℝ) : IntegrableOn (fun x => S x * max (l + log x) 0) I0 := by
  refine ibd (cS.mul (cmax l clog)) (exp l * (2 * (|l| + 1))) (exp l * (|l| + 3)) (exp l) fun x hx => ?_
  have h0 := hx.1
  rw [abs_mul, abs_of_nonneg (le_max_right (l + log x) 0)]
  rcases le_or_gt (l + log x) 0 with h | h
  · rw [max_eq_right h, mul_zero]; positivity
  · rw [max_eq_left h.le]
    have xi : 1 / x ≤ exp l := by
      rw [div_le_iff₀ h0]
      have : exp (-l) ≤ x := by rw [← le_log_iff_exp_le h0]; linarith
      calc (1:ℝ) = exp l * exp (-l) := by rw [← exp_add]; simp
        _ ≤ _ := by gcongr
    have s1 : |S x| ≤ exp l * (log x ^ 2 + 2) := by
      rw [S, abs_div, abs_of_pos h0, div_eq_mul_one_div, mul_comm]
      refine mul_le_mul xi ?_ (abs_nonneg _) (exp_pos _).le
      rw [abs_le]; constructor <;> nlinarith [pi6, sq_nonneg (log x), pi_pos]
    have s2 : l + log x ≤ |l| + (log x ^ 2 + 1) := by nlinarith [le_abs_self l, sq_nonneg (log x - 1)]
    have e := exp_pos l
    refine (mul_le_mul s1 s2 h.le (by positivity)).trans (le_of_eq ?_)
    rw [← sq4]; ring

lemma iB (l : ℝ) : IntegrableOn (fun x => S x * (max (l + th x) 0 - max (l + log x) 0)) I0 :=
  ibd (cS.mul ((cmax l cth).sub (cmax l clog))) 4 2 0 fun x hx => by
    rw [abs_mul]
    linarith [S_bd hx, mul_le_mul_of_nonneg_left (mxdiff (l := l) hx) (abs_nonneg (S x))]

lemma iC (l : ℝ) : IntegrableOn (fun x => r x * max (l + th x) 0) I0 :=
  ibd (cr.mul (cmax l cth)) (6 * (|l| + 2)) (|l| + 8) 1 fun x hx => by
    rw [abs_mul, abs_of_nonneg (le_max_right (l + th x) 0)]
    have : max (l + th x) 0 ≤ |l| + (log x ^ 2 + 2) :=
      max_le (by linarith [le_abs_self l, le_abs_self (th x), th_bd hx]) (by positivity)
    refine (mul_le_mul (r_bd hx) this (le_max_right _ _) (by positivity)).trans (le_of_eq ?_)
    rw [← sq4]; ring

def g (l : ℝ) : ℝ := ∫ x in I0, a x * max (l + th x) 0

lemma split (l : ℝ) : EqOn (fun x => a x * max (l + th x) 0) (fun x => 12 * ((S x * max (l + log x) 0 +
    S x * (max (l + th x) 0 - max (l + log x) 0)) + r x * max (l + th x) 0)) I0 := fun x hx => by
  simp only [a_eq hx]; ring

lemma ig (l : ℝ) : IntegrableOn (fun x => a x * max (l + th x) 0) I0 := by
  have : IntegrableOn (fun x => 12 * ((S x * max (l + log x) 0 +
    S x * (max (l + th x) 0 - max (l + log x) 0)) + r x * max (l + th x) 0)) I0 :=
    Integrable.const_mul (((iA l).add (iB l)).add (iC l)) 12
  exact this.congr_fun (split l).symm measurableSet_Ioc

lemma g_eq (l : ℝ) : g l = 12 * ((∫ x in I0, S x * max (l + log x) 0) +
    (∫ x in I0, S x * (max (l + th x) 0 - max (l + log x) 0)) + ∫ x in I0, r x * max (l + th x) 0) := by
  rw [g, setIntegral_congr_fun measurableSet_Ioc (split l), integral_const_mul,
    integral_add (f := fun x => S x * max (l + log x) 0 + S x * (max (l + th x) 0 - max (l + log x) 0))
      ((iA l).add (iB l)) (iC l), integral_add (iA l) (iB l)]

lemma a_nonneg {x : ℝ} (hx : x ∈ I0) : 0 ≤ a x := by
  have := hx.1
  have := Q_nonneg hx
  rw [a]; positivity

lemma g_nonneg (l : ℝ) : 0 ≤ g l := setIntegral_nonneg measurableSet_Ioc fun x hx =>
  mul_nonneg (a_nonneg hx) (le_max_right _ _)

lemma g_zero {l : ℝ} (hl : l ≤ log 4) : g l = 0 := by
  rw [g, setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Ioc (fun x hx => by
    simp only
    rw [max_eq_right (by linarith [th_le hx]), mul_zero])]
  simp

lemma J4g {u : ℝ} (hu : 0 < u) : J 4 u = ENNReal.ofReal (g (log u)) := by
  rw [J4b hu, Measure.restrict_congr_set Ioo_ae_eq_Ioc, g, ofReal_integral_eq_lintegral_ofReal (ig _)]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [ENNReal.ofReal_mul (a_nonneg hx), th, ← add_sub_assoc]
    congr 1
    simp [ENNReal.ofReal_max]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using mul_nonneg (a_nonneg hx) (le_max_right _ _)

def sg (l : ℝ) : ℝ := l ^ 4 / 12 - π ^ 2 / 12 * l ^ 2 + l * (π ^ 2 / 6 * log 2 - log 2 ^ 3 / 3)
    + (log 2 ^ 4 / 4 - π ^ 2 / 12 * log 2 ^ 2)

lemma sing {l : ℝ} (hl : log 2 ≤ l) : ∫ x in I0, S x * max (l + log x) 0 = sg l := by
  have e0 : 0 < exp (-l) := exp_pos _
  have e1 : exp (-l) ≤ 1 / 2 := by
    rw [← le_log_iff_exp_le (by norm_num), lh]; linarith
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc (exp (-l)) (1 / 2)) measurableSet_Ioc
    (Ioc_subset_Ioc_left e0.le) (fun x hx => by
      have hx' : x ≤ exp (-l) := by
        by_contra h; exact hx.2 ⟨not_le.1 h, hx.1.2⟩
      have : log x ≤ -l := by rw [log_le_iff_le_exp hx.1.1]; exact hx'
      rw [max_eq_right (by linarith), mul_zero])]
  rw [setIntegral_congr_fun (g := fun x => (log x ^ 2 - π ^ 2 / 6) / x * (l + log x)) measurableSet_Ioc (fun x hx => by
    have : -l < log x := by rw [lt_log_iff_exp_lt (e0.trans hx.1)]; exact hx.1
    simp only [S]
    rw [max_eq_left (by linarith)])]
  have pos : ∀ x ∈ Icc (exp (-l)) (1 / 2), x ≠ 0 := fun x hx => (e0.trans_le hx.1).ne'
  have cl : ContinuousOn log (Icc (exp (-l)) (1 / 2)) := continuousOn_log.mono fun x hx => pos x hx
  rw [← intervalIntegral.integral_of_le e1, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun x => l * log x ^ 3 / 3 + log x ^ 4 / 4 - π ^ 2 / 6 * l * log x - π ^ 2 / 12 * log x ^ 2) e1 (by fun_prop (disch := assumption))
    (f' := fun x => (log x ^ 2 - π ^ 2 / 6) / x * (l + log x)) (fun x hx => ?_) ?_]
  · simp only [lh, log_exp, sg]; ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le e1]
    exact (((cl.pow 2).sub continuousOn_const).div continuousOn_id pos).mul (continuousOn_const.add cl)
  · have x0 : 0 < x := e0.trans hx.1
    have d := hasDerivAt_log x0.ne'
    refine (((((d.fun_pow 3).const_mul l).div_const 3).fun_add ((d.fun_pow 4).div_const 4)).fun_sub (d.const_mul (π ^ 2 / 6 * l))).fun_sub
      ((d.fun_pow 2).const_mul (π ^ 2 / 12)) |>.congr_deriv ?_
    norm_num
    field_simp
    ring

end Dick
end

noncomputable section
open Real MeasureTheory Set Filter Topology OMA.S_oeis_a258945
open scoped ENNReal

namespace Dick

def k1 : ℝ := ∫ x in I0, r x
def k0 : ℝ := (∫ x in I0, r x * th x) - ∫ x in I0, S x * log (1 + 2 * x)
def c1 : ℝ := 12 * (π ^ 2 / 6 * log 2 - log 2 ^ 3 / 3 + k1)
def c0 : ℝ := 12 * (log 2 ^ 4 / 4 - π ^ 2 / 12 * log 2 ^ 2 + k0)
def Pp (l : ℝ) : ℝ := l ^ 4 - π ^ 2 * l ^ 2 + c1 * l + c0

def Xf (l x : ℝ) : ℝ := S x * (max (l + th x) 0 - max (l + log x) 0) + S x * log (1 + 2 * x)
def Yf (l x : ℝ) : ℝ := r x * max (-(l + th x)) 0

lemma log2_lt : log 2 ≤ 1 := by linarith [log_two_lt_d9]
lemma log4_ge : 1 ≤ log 4 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith [log_two_gt_d9]

lemma Xf_bd (l : ℝ) {x : ℝ} (hx : x ∈ I0) : |Xf l x| ≤ 0 * log x ^ 4 + 4 * log x ^ 2 + 8 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (lg_bd hx).1]
  linarith [S_bd hx, mul_le_mul_of_nonneg_left (mxdiff (l := l) hx) (abs_nonneg (S x))]

lemma Yf_bd {l : ℝ} (hl : 0 ≤ l) {x : ℝ} (hx : x ∈ I0) : |Yf l x| ≤ 1 * log x ^ 4 + 8 * log x ^ 2 + 12 := by
  rw [Yf, abs_mul, abs_of_nonneg (le_max_right (-(l + th x)) 0)]
  have : max (-(l + th x)) 0 ≤ log x ^ 2 + 2 :=
    max_le (by linarith [neg_abs_le (th x), th_bd hx]) (by positivity)
  refine (mul_le_mul (r_bd hx) this (le_max_right _ _) (by positivity)).trans (le_of_eq ?_)
  rw [← sq4]; ring

lemma Xf_c (l : ℝ) : ContinuousOn (Xf l) I0 := (cS.mul ((cmax l cth).sub (cmax l clog))).add (cS.mul clg)
lemma Yf_c (l : ℝ) : ContinuousOn (Yf l) I0 := cr.mul (((continuousOn_const.add cth).neg).sup continuousOn_const)

lemma iX (l : ℝ) : IntegrableOn (Xf l) I0 := ibd (Xf_c l) _ _ _ fun _ hx => Xf_bd l hx
lemma iY {l : ℝ} (hl : 0 ≤ l) : IntegrableOn (Yf l) I0 := ibd (Yf_c l) _ _ _ fun _ hx => Yf_bd hl hx

lemma gdiff {l : ℝ} (hl : 1 ≤ l) : g l - Pp l = 12 * ((∫ x in I0, Xf l x) + ∫ x in I0, Yf l x) := by
  have l0 : 0 ≤ l := by linarith
  have e1 : ∫ x in I0, Xf l x = (∫ x in I0, S x * (max (l + th x) 0 - max (l + log x) 0)) + ∫ x in I0, S x * log (1 + 2 * x) :=
    integral_add (iB l) iSl
  have e2 : ∫ x in I0, r x * max (l + th x) 0 = (l * k1 + ∫ x in I0, r x * th x) + ∫ x in I0, Yf l x := by
    rw [k1, ← integral_const_mul, ← integral_add (ir.const_mul l) irth,
      ← integral_add (f := fun x => l * r x + r x * th x) ((ir.const_mul l).add irth) (iY l0)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    simp only [Yf]
    rcases le_total 0 (l + th x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [g_eq, sing (log2_lt.trans hl), e1, e2, Pp, c1, c0, k0, sg]
  ring

lemma g_lim : Tendsto (fun l => g l - Pp l) atTop (𝓝 0) := by
  have X0 : Tendsto (fun l => ∫ x in I0, Xf l x) atTop (𝓝 (∫ x in I0, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 0 * log x ^ 4 + 4 * log x ^ 2 + 8)
      (.of_forall fun l => (iX l).aestronglyMeasurable) (.of_forall fun l => ?_) (ipoly _ _ _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using Xf_bd l hx
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (-th x), eventually_ge_atTop (-log x)] with l h1 h2
      rw [Xf, max_eq_left (by linarith), max_eq_left (by linarith), th]; ring
  have Y0 : Tendsto (fun l => ∫ x in I0, Yf l x) atTop (𝓝 (∫ x in I0, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 1 * log x ^ 4 + 8 * log x ^ 2 + 12)
      ?_ ?_ (ipoly _ _ _) ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with l hl using (iY hl).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with l hl
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using Yf_bd hl hx
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (-th x)] with l h1
      rw [Yf, max_eq_right (by linarith), mul_zero]
  have := (X0.add Y0).const_mul 12
  simp only [integral_zero, add_zero, mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with l hl using (gdiff hl).symm

lemma g_bd : ∃ C, 0 ≤ C ∧ ∀ l, 1 ≤ l → |g l - Pp l| ≤ C := by
  set B1 := ∫ x in I0, (0 * log x ^ 4 + 4 * log x ^ 2 + 8)
  set B2 := ∫ x in I0, (1 * log x ^ 4 + 8 * log x ^ 2 + 12)
  have h1 (l : ℝ) : |∫ x in I0, Xf l x| ≤ B1 := norm_integral_le_of_norm_le (f := Xf l) (ipoly 8 4 0) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using Xf_bd l hx)
  have h2 (l : ℝ) (hl : 0 ≤ l) : |∫ x in I0, Yf l x| ≤ B2 := norm_integral_le_of_norm_le (f := Yf l) (ipoly 12 8 1) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using Yf_bd hl hx)
  refine ⟨12 * (B1 + B2), ?_, fun l hl => ?_⟩
  · linarith [(abs_nonneg _).trans (h1 0), (abs_nonneg _).trans (h2 0 le_rfl)]
  · rw [gdiff hl, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 12)]
    gcongr
    exact (abs_add_le _ _).trans (add_le_add (h1 l) (h2 l (by linarith)))

lemma Pp_bd (l : ℝ) : |Pp l| ≤ (1 + π ^ 2 + |c1| + |c0|) * (1 + l ^ 4) := by
  have a1 : |l| ≤ 1 + l ^ 4 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (l ^ 2 - 1), sq_nonneg (l + 1), sq_nonneg (l - 1), sq_nonneg (l ^ 2)]
  have a2 : l ^ 2 ≤ 1 + l ^ 4 := by nlinarith [sq_nonneg (l ^ 2 - 1), sq_nonneg (l ^ 2)]
  have a4 : 0 ≤ l ^ 4 := by positivity
  have b1 : |c1 * l| ≤ |c1| * (1 + l ^ 4) := by rw [abs_mul]; gcongr
  have b0 : |c0| ≤ |c0| * (1 + l ^ 4) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have b2 : |π ^ 2 * l ^ 2| ≤ π ^ 2 * (1 + l ^ 4) := by rw [abs_of_nonneg (by positivity)]; gcongr
  rw [Pp]
  calc _ ≤ |l ^ 4| + |π ^ 2 * l ^ 2| + |c1 * l| + |c0| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg a4]; linarith

lemma R_bd : ∃ K, 0 ≤ K ∧ ∀ l, 0 ≤ l → ∀ X, |g (X + l) - Pp (X + l)| ≤ K * (1 + X ^ 4) := by
  obtain ⟨C, C0, hC⟩ := g_bd
  set D := 1 + π ^ 2 + |c1| + |c0|
  have D0 : 0 ≤ D := by positivity
  refine ⟨C + 2 * D, by positivity, fun l hl X => ?_⟩
  have X4 : 0 ≤ X ^ 4 := by positivity
  rcases le_or_gt 1 (X + l) with h | h
  · refine (hC _ h).trans ?_
    nlinarith [mul_nonneg C0 X4, mul_nonneg D0 X4]
  · rw [g_zero (h.le.trans log4_ge), zero_sub, abs_neg]
    refine (Pp_bd _).trans ?_
    have : (X + l) ^ 4 ≤ 1 + X ^ 4 := by
      rcases le_total 0 (X + l) with h0 | h0
      · linarith [pow_le_one₀ (n := 4) h0 h.le]
      · have : (-(X + l)) ^ 4 ≤ (-X) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        have e1 : (-(X + l)) ^ 4 = (X + l) ^ 4 := by ring
        have e2 : (-X) ^ 4 = X ^ 4 := by ring
        linarith
    nlinarith [mul_nonneg C0 X4, mul_nonneg D0 X4, mul_le_mul_of_nonneg_left this D0]

/-! ### Transfer to the exponential measure -/

lemma mu_pos : ∀ᵐ v ∂μ, 0 < v := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact ae_restrict_mem measurableSet_Ioi

lemma mu_l (f : ℝ → ℝ≥0∞) (hf : Measurable f) : ∫⁻ v, f v ∂μ = ∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (exp (-v)) * f v := by
  rw [μ, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

instance : IsProbabilityMeasure μ := ⟨by
  have := mu_l 1 measurable_one
  simp only [lintegral_one, Pi.one_apply, mul_one] at this
  rw [this]
  have := lexp (a := 1) (s := 0) one_pos
  simpa using this⟩

lemma lap_mu (k : ℕ) (l : ℝ) : ENNReal.ofReal (Er (exp (-l)) ^ k) = ∫⁻ v, J k (exp (log v + l)) ∂μ := by
  have s0 := exp_pos (-l)
  have im : (fun v : ℝ => exp l * v) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mul_pos (exp_pos l) hx
    · intro hy
      refine ⟨exp (-l) * y, mul_pos s0 hy, ?_⟩
      simp only
      rw [← mul_assoc, ← exp_add]; simp
  have mj := J_meas k
  rw [laplace k s0, mu_l _ (by fun_prop), ← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x _ => ((hasDerivAt_id' x).const_mul (exp l)).hasDerivWithinAt) (mul_right_injective₀ (exp_pos l).ne').injOn, im]
  refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have v0 : 0 < v := hv
  simp only [mul_one]
  rw [exp_add, exp_log v0, mul_comm v, abs_of_pos (exp_pos l), mul_comm (J k _), ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos l).le]
  congr 2
  have el : exp (-l) * exp l = 1 := by rw [← exp_add]; simp
  rw [← mul_assoc, mul_comm (exp l), el, one_mul, show -exp (-l) * (exp l * v) = -(exp (-l) * exp l) * v by ring, el]
  simp

lemma transfer (k : ℕ) {G : ℝ → ℝ} (hG : ∀ u, 0 < u → J k u = ENNReal.ofReal (G (log u))) (h0 : ∀ l, 0 ≤ G l) (l : ℝ) :
    Integrable (fun v => G (log v + l)) μ ∧ Er (exp (-l)) ^ k = ∫ v, G (log v + l) ∂μ := by
  have e (x : ℝ) : J k (exp x) = ENNReal.ofReal (G x) := by rw [hG _ (exp_pos x), log_exp]
  have hm : Measurable fun v => G (log v + l) := by
    have : (fun v => G (log v + l)) = fun v => (J k (exp (log v + l))).toReal := by
      funext v; rw [e, ENNReal.toReal_ofReal (h0 _)]
    rw [this]
    have := J_meas k
    fun_prop
  have lm := lap_mu k l
  simp_rw [e] at lm
  have p := Er_nonneg (exp_pos (-l))
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun v => h0 _), ← lm]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun v => h0 _) hm.aestronglyMeasurable, ← lm,
      ENNReal.toReal_ofReal (by positivity)]

end Dick
end

noncomputable section
open Real MeasureTheory Set Filter Topology OMA.S_oeis_a258945
open scoped ENNReal

namespace Dick

lemma ipow (j : ℕ) : Integrable (fun v => log v ^ j) μ := (intble_mu _).2 (mom_int j)
lemma mom_mu (j : ℕ) : ∫ v, log v ^ j ∂μ = mom j := int_mu _

lemma poly_int (b4 b3 b2 b1 b0 : ℝ) : Integrable (fun v => b4 * log v ^ 4 + b3 * log v ^ 3 + b2 * log v ^ 2 + b1 * log v + b0) μ ∧
    ∫ v, (b4 * log v ^ 4 + b3 * log v ^ 3 + b2 * log v ^ 2 + b1 * log v + b0) ∂μ =
      b4 * mom 4 + b3 * mom 3 + b2 * mom 2 + b1 * mom 1 + b0 := by
  have i1 : Integrable (fun v => b1 * log v) μ := by simpa using (ipow 1).const_mul b1
  have m1 : ∫ v, log v ∂μ = mom 1 := by simpa using mom_mu 1
  have i4 := (ipow 4).const_mul b4
  have i3 := (ipow 3).const_mul b3
  have i2 := (ipow 2).const_mul b2
  have i0 : Integrable (fun _ : ℝ => b0) μ := integrable_const b0
  have s1 : Integrable (fun v => b4 * log v ^ 4 + b3 * log v ^ 3) μ := i4.add i3
  have s2 : Integrable (fun v => b4 * log v ^ 4 + b3 * log v ^ 3 + b2 * log v ^ 2) μ := s1.add i2
  have s3 : Integrable (fun v => b4 * log v ^ 4 + b3 * log v ^ 3 + b2 * log v ^ 2 + b1 * log v) μ := s2.add i1
  refine ⟨s3.add i0, ?_⟩
  rw [integral_add s3 i0, integral_add s2 i1, integral_add s1 i2, integral_add i4 i3]
  simp only [integral_const_mul, mom_mu, m1, integral_const]
  simp

lemma Pp_exp (l x : ℝ) : Pp (x + l) = 1 * x ^ 4 + (4 * l) * x ^ 3 + (6 * l ^ 2 - π ^ 2) * x ^ 2 +
    (4 * l ^ 3 - 2 * π ^ 2 * l + c1) * x + (l ^ 4 - π ^ 2 * l ^ 2 + c1 * l + c0) := by
  rw [Pp]; ring

lemma Er4 (l : ℝ) : Integrable (fun v => g (log v + l)) μ ∧ Er (exp (-l)) ^ 4 = ∫ v, g (log v + l) ∂μ :=
  transfer 4 (fun _ hu => J4g hu) g_nonneg l

lemma Er1 (l : ℝ) : Integrable (fun v => max (log v + l) 0) μ ∧ Er (exp (-l)) = ∫ v, max (log v + l) 0 ∂μ := by
  have := transfer 1 (G := fun x => max x 0) (fun u hu => by
    rw [J1]
    split_ifs with h
    · rw [max_eq_left (log_nonneg h.le)]
    · rw [max_eq_right (log_nonpos hu.le (not_lt.1 h)), ENNReal.ofReal_zero]) (fun _ => le_max_right _ _) l
  simpa using this

lemma Er1_bd (l : ℝ) : 0 ≤ Er (exp (-l)) - (mom 1 + l) ∧ Er (exp (-l)) - (mom 1 + l) ≤ exp (-l) := by
  obtain ⟨i, e⟩ := Er1 l
  have p := poly_int 0 0 0 1 l
  simp only [zero_mul, zero_add, one_mul] at p
  have e2 : Er (exp (-l)) - (mom 1 + l) = ∫ v, (max (log v + l) 0 - (log v + l)) ∂μ := by
    rw [integral_sub i p.1, ← e, p.2]
  rw [e2]
  have nn (v : ℝ) : 0 ≤ max (log v + l) 0 - (log v + l) := by linarith [le_max_left (log v + l) 0]
  refine ⟨integral_nonneg nn, ?_⟩
  have s0 := exp_pos (-l)
  rw [int_mu]
  have il : IntegrableOn (fun v => -l - log v) (Ioc 0 (exp (-l))) := by
    have : IntervalIntegrable (fun v => -l - log v) volume 0 (exp (-l)) :=
      intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le s0.le).1 this
  calc _ ≤ ∫ v in Ioi (0:ℝ), (Ioc 0 (exp (-l))).indicator (fun v => -l - log v) v := by
        refine setIntegral_mono_on ((intble_mu _).1 (i.sub p.1)) ((integrable_indicator_iff measurableSet_Ioc).2 il).integrableOn
          measurableSet_Ioi fun v hv => ?_
        have v0 : 0 < v := hv
        by_cases h : v ≤ exp (-l)
        · have : log v ≤ -l := by rwa [log_le_iff_le_exp v0]
          rw [indicator_of_mem (show v ∈ Ioc 0 (exp (-l)) from ⟨v0, h⟩)]
          have := nn v
          rw [max_eq_right (by linarith)] at this ⊢
          have e1 : exp (-v) ≤ 1 := exp_le_one_iff.2 (by linarith)
          nlinarith [mul_le_mul_of_nonneg_right e1 this]
        · have : -l < log v := by rw [lt_log_iff_exp_lt v0]; exact not_le.1 h
          rw [indicator_of_notMem (fun hh => h hh.2), max_eq_left (by linarith)]
          simp
    _ = ∫ v in (0:ℝ)..exp (-l), (-l - log v) := by
        rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 (fun x hx => hx.1), intervalIntegral.integral_of_le s0.le]
    _ = exp (-l) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log', integral_log]
        simp

lemma R_lim : Tendsto (fun l => Er (exp (-l)) ^ 4 - ∫ v, Pp (log v + l) ∂μ) atTop (𝓝 0) := by
  have ip (l : ℝ) : Integrable (fun v => Pp (log v + l)) μ := by
    simp_rw [Pp_exp]; exact (poly_int _ _ _ _ _).1
  have hi (l : ℝ) : Integrable (fun v => g (log v + l) - Pp (log v + l)) μ := (Er4 l).1.sub (ip l)
  obtain ⟨K, K0, hK⟩ := R_bd
  have bi : Integrable (fun v => K * (1 + log v ^ 4)) μ := ((integrable_const (1:ℝ)).add (ipow 4)).const_mul K
  have pt (v : ℝ) : Tendsto (fun l => g (log v + l) - Pp (log v + l)) atTop (𝓝 0) :=
    g_lim.comp (f := fun l : ℝ => log v + l) (tendsto_atTop_add_const_left atTop (log v) tendsto_id)
  have bb : ∀ᶠ l : ℝ in atTop, ∀ᵐ v ∂μ, ‖g (log v + l) - Pp (log v + l)‖ ≤ K * (1 + log v ^ 4) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with l hl
    exact Eventually.of_forall fun v => hK l hl (log v)
  have : Tendsto (fun l => ∫ v, (g (log v + l) - Pp (log v + l)) ∂μ) atTop (𝓝 (∫ _, (0:ℝ) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun v => K * (1 + log v ^ 4))
      (Eventually.of_forall fun l => (hi l).aestronglyMeasurable) bb bi (Eventually.of_forall pt)
  rw [integral_zero] at this
  refine this.congr fun l => ?_
  rw [integral_sub (Er4 l).1 (ip l), ← (Er4 l).2]

lemma pw (n : ℕ) : Tendsto (fun l : ℝ => l ^ n * exp (-l)) atTop (𝓝 0) := tendsto_pow_mul_exp_neg_atTop_nhds_zero n

lemma E_lim : Tendsto (fun l => Er (exp (-l)) ^ 4 - (mom 1 + l) ^ 4) atTop (𝓝 0) := by
  set c := |mom 1| + 1
  have c0' : 1 ≤ c := by have := abs_nonneg (mom 1); simp only [c]; linarith
  have lim : Tendsto (fun l => 4 * ((c + l) ^ 3 * exp (-l))) atTop (𝓝 0) := by
    have := (((((pw 0).const_mul (c ^ 3)).add ((pw 1).const_mul (3 * c ^ 2))).add ((pw 2).const_mul (3 * c))).add (pw 3)).const_mul 4
    simp only [mul_zero, add_zero] at this
    refine this.congr fun l => by ring
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with l hl
  obtain ⟨h1, h2⟩ := Er1_bd l
  have e1 : exp (-l) ≤ 1 := exp_le_one_iff.2 (by linarith)
  set y := Er (exp (-l))
  set z := mom 1 + l
  have y0 : |y| ≤ c + l := by
    have := abs_le.1 (le_refl |mom 1|)
    rw [abs_le]; simp only [c, z] at *; constructor <;> linarith
  have z0 : |z| ≤ c + l := by
    have := abs_le.1 (le_refl |mom 1|)
    rw [abs_le]; simp only [c, z] at *; constructor <;> linarith
  have p := abs_nonneg y
  have q := abs_nonneg z
  have w : 0 ≤ c + l := by linarith
  rw [norm_eq_abs, show y ^ 4 - z ^ 4 = (y ^ 3 + y ^ 2 * z + y * z ^ 2 + z ^ 3) * (y - z) by ring, abs_mul, ← mul_assoc]
  refine mul_le_mul ?_ (by rw [abs_of_nonneg h1]; exact h2) (abs_nonneg _) (by positivity)
  calc _ ≤ |y| ^ 3 + |y| ^ 2 * |z| + |y| * |z| ^ 2 + |z| ^ 3 := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
        all_goals simp [abs_mul, abs_pow]
    _ ≤ (c + l) ^ 3 + (c + l) ^ 2 * (c + l) + (c + l) * (c + l) ^ 2 + (c + l) ^ 3 := by gcongr
    _ = _ := by ring

lemma lin0 {A B : ℝ} (h : Tendsto (fun l : ℝ => A * l + B) atTop (𝓝 0)) : A = 0 ∧ B = 0 := by
  have h1 := (h.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub h
  have hA : A = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds (x := A) (f := (atTop : Filter ℝ))) ?_
    rw [sub_zero] at h1
    refine h1.congr fun l => ?_
    simp only [Function.comp, id]; ring
  subst hA
  simp only [zero_mul, zero_add] at h
  exact ⟨rfl, tendsto_nhds_unique tendsto_const_nhds h⟩

lemma c0_eq : c0 = π ^ 4 / 60 := by
  have v := var
  have q := quart
  have h := E_lim.sub R_lim
  rw [sub_zero] at h
  have e : ∀ l, (Er (exp (-l)) ^ 4 - (mom 1 + l) ^ 4) - (Er (exp (-l)) ^ 4 - ∫ v, Pp (log v + l) ∂μ) =
      (4 * mom 3 - 4 * mom 1 ^ 3 - 2 * π ^ 2 * mom 1 + c1) * l + (mom 4 - π ^ 2 * mom 2 + c1 * mom 1 + c0 - mom 1 ^ 4) := fun l => by
    simp_rw [Pp_exp]
    rw [(poly_int _ _ _ _ _).2]
    linear_combination 3 * l ^ 2 * v
  obtain ⟨a, b⟩ := lin0 (h.congr e)
  have m2 : mom 2 = mom 1 ^ 2 + π ^ 2 / 6 := by linarith
  rw [m2] at b q
  linear_combination b - mom 1 * a - q / 2

lemma final : k0 + log 2 ^ 4 / 4 - π ^ 2 / 12 * log 2 ^ 2 = π ^ 4 / 720 := by
  have := c0_eq
  rw [c0] at this
  linarith

end Dick
end

noncomputable section
open Real MeasureTheory Set Filter Topology OMA.S_oeis_a258945

namespace Dick

lemma int_eq {x : ℝ} (h0 : 0 < x) (h : x < 1 / 2) : integrand x = 1 / 2 * ((r x * th x - S x * log (1 + 2 * x)) +
    (log x ^ 3 * (1 + x)⁻¹ - π ^ 2 / 6 * (log x ^ 1 * (1 + x)⁻¹) - π ^ 2 / 6 * (log (1 + 2 * x) / x) +
      π ^ 2 / 6 * (log (1 + 2 * x) * (1 + x)⁻¹))) := by
  rw [integrand, pl_one (by rw [abs_mul, abs_of_pos h0]; norm_num; linarith), r, S, th,
    log_div h0.ne' (by positivity), show 1 - -2 * x = 1 + 2 * x by ring, show 2 * x + 1 = 1 + 2 * x by ring]
  field_simp
  ring

lemma I_eq : ∫ x in I0, integrand x = 1 / 2 * (k0 + (∫ x in I0, log x ^ 3 * (1 + x)⁻¹) - π ^ 2 / 6 * (∫ x in I0, log x ^ 1 * (1 + x)⁻¹)
    - π ^ 2 / 6 * (∫ x in I0, log (1 + 2 * x) / x) + π ^ 2 / 6 * ∫ x in I0, log (1 + 2 * x) * (1 + x)⁻¹) := by
  have j1 : IntegrableOn (fun x : ℝ => log x ^ 3 * (1 + x)⁻¹) I0 := (ilogm 3 cinv).mono_set Ioc_subset_Icc_self
  have j2 : IntegrableOn (fun x : ℝ => π ^ 2 / 6 * (log x ^ 1 * (1 + x)⁻¹)) I0 :=
    Integrable.const_mul ((ilogm 1 cinv).mono_set Ioc_subset_Icc_self) _
  have j3 : IntegrableOn (fun x : ℝ => π ^ 2 / 6 * (log (1 + 2 * x) / x)) I0 :=
    Integrable.const_mul (i3.mono_set Ioc_subset_Icc_self) _
  have j4 : IntegrableOn (fun x : ℝ => π ^ 2 / 6 * (log (1 + 2 * x) * (1 + x)⁻¹)) I0 :=
    Integrable.const_mul (((c12p.mul cinv).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self) _
  have a0 : IntegrableOn (fun x : ℝ => r x * th x - S x * log (1 + 2 * x)) I0 := irth.sub iSl
  have b1 : IntegrableOn (fun x : ℝ => log x ^ 3 * (1 + x)⁻¹ - π ^ 2 / 6 * (log x ^ 1 * (1 + x)⁻¹)) I0 := j1.sub j2
  have b2 : IntegrableOn (fun x : ℝ => log x ^ 3 * (1 + x)⁻¹ - π ^ 2 / 6 * (log x ^ 1 * (1 + x)⁻¹) -
    π ^ 2 / 6 * (log (1 + 2 * x) / x)) I0 := b1.sub j3
  have b3 : IntegrableOn (fun x : ℝ => log x ^ 3 * (1 + x)⁻¹ - π ^ 2 / 6 * (log x ^ 1 * (1 + x)⁻¹) -
    π ^ 2 / 6 * (log (1 + 2 * x) / x) + π ^ 2 / 6 * (log (1 + 2 * x) * (1 + x)⁻¹)) I0 := b2.add j4
  rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo (fun x hx => int_eq hx.1 hx.2),
    ← integral_Ioc_eq_integral_Ioo, integral_const_mul, integral_add a0 b3, integral_add b2 j4, integral_sub b1 j3,
    integral_sub j1 j2, integral_sub irth iSl]
  simp only [integral_const_mul, k0]
  ring

lemma C4_eq : C4 = π ^ 4 / 1440 := by
  have e : ∫ x in Ioc (0:ℝ) (1 / 2), integrand x = _ := I_eq
  have f := final
  have q2 := pl2_half
  have q3 := trilog_half
  rw [C4, e, A1, A2, A3, A4, third, d2, d3, d4, q2, q3]
  linear_combination f / 2

lemma dbl : doubleSum = π ^ 4 / 1440 := by
  have s : Summable fun k : ℕ => ‖(-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) ^ 2‖ := (sm 2 le_rfl (z := -1) (by simp)).norm
  have t : ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) ^ 2 = -(π ^ 2 / 12) := pl2_neg
  rw [doubleSum, show (∑' p : ℕ × ℕ, (-1 : ℝ) ^ ((p.1 + 1) + (p.2 + 1)) / ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ 2)) =
    ∑' p : ℕ × ℕ, (-1 : ℝ) ^ (p.1 + 1) / ((p.1 : ℝ) + 1) ^ 2 * ((-1 : ℝ) ^ (p.2 + 1) / ((p.2 : ℝ) + 1) ^ 2) from
    tsum_congr fun p => by rw [pow_add _ (p.1 + 1), mul_pow, div_mul_div_comm],
    ← tsum_mul_tsum_of_summable_norm s s, t]
  ring

end Dick
end

theorem OMA.root : type_of% @OMA.S_oeis_a258945.main := ⟨Dick.C4_eq, Dick.dbl⟩

/-- Step H1: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_oeis_a258945_R1.H1 := OMA.root.1
