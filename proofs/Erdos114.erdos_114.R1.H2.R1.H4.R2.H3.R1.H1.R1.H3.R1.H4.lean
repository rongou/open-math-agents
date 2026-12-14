import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1.H4`:
Antipodal circle mean lower bound for degrees `n = 5, 6, 7`.
-/

namespace Erdos114H4R2H3AntipodalH4

noncomputable section

open Complex Real Metric Set MeasureTheory Filter Finset
open scoped ENNReal Topology BigOperators

private def pochhammerCoefficient (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => pochhammerCoefficient a j * (a + j) / (j + 1)

private theorem pochhammerCoefficient_succ (a : ℝ) (j : ℕ) :
    pochhammerCoefficient a (j + 1) = pochhammerCoefficient a j * (a + j) / (j + 1) := rfl

private theorem pochhammerCoefficient_nonneg {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    0 ≤ pochhammerCoefficient a j := by
  induction j with
  | zero => simp [pochhammerCoefficient]
  | succ j ih =>
    rw [pochhammerCoefficient_succ]
    positivity








theorem continuousAt_eventuallyEq_of_punctured (f g : ℂ → ℂ)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  have h0 : f 0 = g 0 := tendsto_nhds_unique
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  change ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = g t at he
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with t ht
  by_cases ht0 : t = 0
  · simpa only [ht0] using h0
  · exact ht (by simpa using ht0)

theorem iteratedDeriv_power_mul_zero (n m : ℕ) (hnm : n < m)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t ^ m * f t) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.contDiffAt]
  apply Finset.sum_eq_zero
  intro i hi
  have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
  simp only [iteratedDeriv_fun_pow_zero, if_neg him, Nat.cast_zero, mul_zero, zero_mul]

theorem iteratedDeriv_id_mul_deriv_zero (n : ℕ)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t * deriv f t) 0 =
      (n : ℂ) * iteratedDeriv n f 0 := by
  by_cases hn : n = 0
  · subst n; simp
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.deriv.contDiffAt]
  rw [Finset.sum_eq_single 1]
  · simp only [iteratedDeriv_fun_id_zero, ite_true, mul_one, Nat.choose_one_right]
    rw [← iteratedDeriv_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · intro i hi hi1
    simp only [iteratedDeriv_fun_id_zero, if_neg hi1, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

theorem coefficient_of_analytic_power_remainder
    (n m : ℕ) (hnm : n < m) (f g R : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) (hR : AnalyticAt ℂ R 0)
    (he : f =ᶠ[𝓝 (0 : ℂ)] (fun t => g t + t ^ m * R t)) :
    iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  have hRa : AnalyticAt ℂ (fun t : ℂ => t ^ m * R t) 0 :=
    (analyticAt_id.pow m).mul hR
  rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_add hg.contDiffAt hRa.contDiffAt,
    iteratedDeriv_power_mul_zero n m hnm R hR, add_zero]








/-- Formal coefficients obtained from the actual analytic derivatives
at zero. Algebraic operations below require analyticity where needed. -/
def analyticTaylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] theorem analyticTaylorSeries_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem analyticTaylorSeries_coeff_zero (f : ℂ → ℂ) :
    PowerSeries.coeff 0 (analyticTaylorSeries f) = f 0 := by simp

theorem analyticTaylorSeries_congr (f g : ℂ → ℂ) (he : f =ᶠ[𝓝 (0 : ℂ)] g) :
    analyticTaylorSeries f = analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, he.iteratedDeriv_eq n]

@[simp] theorem analyticTaylorSeries_const (c : ℂ) :
    analyticTaylorSeries (fun _ => c) = PowerSeries.C c := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [analyticTaylorSeries_coeff, iteratedDeriv_const, hn, PowerSeries.coeff_C]

@[simp] theorem analyticTaylorSeries_id :
    analyticTaylorSeries (fun t : ℂ => t) = PowerSeries.X := by
  ext n
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst n; norm_num
  · simp [hn]

theorem analyticTaylorSeries_add (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t + g t) = analyticTaylorSeries f + analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_add,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem analyticTaylorSeries_sub (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t - g t) = analyticTaylorSeries f - analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_sub,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem analyticTaylorSeries_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t * g t) = analyticTaylorSeries f * analyticTaylorSeries g := by
  ext n
  rw [analyticTaylorSeries_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [analyticTaylorSeries_coeff]
  rw [Nat.cast_choose ℂ (by have := Finset.mem_range.mp hi; omega)]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

theorem analyticTaylorSeries_pow (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    analyticTaylorSeries (fun t => f t ^ k) = analyticTaylorSeries f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    rw [analyticTaylorSeries_mul (fun t => f t ^ k) f hk hf, ih]

theorem analyticTaylorSeries_id_mul_deriv (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries (fun t => t * deriv f t)) =
      (n : ℂ) * PowerSeries.coeff n (analyticTaylorSeries f) := by
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_id_mul_deriv_zero n f hf]
  ring








/-- Fourier coefficients on a geometric circle, with normalized angular
measure. The index is initially integral; holomorphy removes the negative
indices in the later coefficient formula. -/
def circleFourierCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    (fun θ => f (circleMap 0 r θ)) k

theorem circle_parseval (f : ℂ → ℂ) (r : ℝ)
    (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
    HasSum (fun k : ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le, hθ.2⟩
  simpa only [circleFourierCoeff, Real.circleAverage, sub_zero]
    using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hlp

theorem circleFourierCoeff_zero (f : ℂ → ℂ) (r : ℝ) :
    circleFourierCoeff f r 0 = Real.circleAverage f 0 r := by
  rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, one_div]

theorem fourier_two_pi_one (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp
  <;> ring

theorem fourier_two_pi_nat (k : ℕ) (θ : ℝ) :
    fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k := by
  induction k with
  | zero => simp [fourier_zero]
  | succ k hk =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, hk, fourier_two_pi_one, pow_succ]

theorem circleFourierCoeff_nonneg_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k *
      Real.circleAverage (fun z => f z / z ^ k) 0 r := by
  have hphase (θ : ℝ) :
      fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
    rw [fourier_neg, fourier_two_pi_nat, map_pow, ← Complex.exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add, smul_eq_mul]
    rw [mul_pow, mul_neg, Complex.exp_neg, inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k =
        Real.circleAverage (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r : ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring

theorem circle_cauchy_coefficient (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    Real.circleAverage (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero, smul_eq_mul, pow_succ]
    field_simp
  rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp

theorem circleFourierCoeff_eq_taylor (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne', circle_cauchy_coefficient f r hr hf]

theorem circleFourierCoeff_negative_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ *
      Real.circleAverage (fun z => z ^ k * f z) 0 r := by
  have hphase (θ : ℝ) :
      fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
        ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
    rw [fourier_two_pi_nat]
    simp only [circleMap, zero_add, mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k : ℤ)) =
        Real.circleAverage (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r : ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring

theorem circleFourierCoeff_negative_eq_zero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
    circleFourierCoeff f r (-(k : ℤ)) = 0 := by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H : Real.circleAverage (fun z => z ^ k * f z) 0 r = 0 := by
    have H := circleAverage_of_differentiable_on_off_countable
      (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
      (s := (∅ : Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne', zero_mul] using H
  rw [H, mul_zero]

/-- Parseval for an analytic function, with the actual Taylor
coefficients at zero and the correct powers of the circle radius. -/
theorem analytic_circle_parseval (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have H := (circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    circleFourierCoeff_eq_taylor f r hr hf, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  rw [← pow_mul]
  ring





/-- Its squared modulus on the unit circle is the kernel of an antipodal pair. -/
def antipodalAnalytic (x : ℝ) (z : ℂ) : ℂ := (1-z^2)^((-x/2:ℝ):ℂ)

private theorem antipodal_base_mem_slit (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
    1-z^2 ∈ slitPlane := by
  have h : ‖z‖<1 := mem_ball_zero_iff.mp hz
  have hs := pow_lt_pow_left₀ h (norm_nonneg z) (by decide : (2:ℕ)≠0)
  have hr := Complex.re_le_norm (z^2)
  rw [norm_pow] at hr
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [sub_re,one_re]
  linarith only [hs,hr]

theorem antipodalAnalytic_analytic (x : ℝ) :
    AnalyticOnNhd ℂ (antipodalAnalytic x) (ball (0:ℂ) 1) := by
  exact AnalyticOnNhd.cpow (analyticOnNhd_const.sub (analyticOnNhd_id.pow 2))
    analyticOnNhd_const antipodal_base_mem_slit

theorem antipodalAnalytic_even_coefficient (x : ℝ) (j : ℕ) :
    PowerSeries.coeff (2*j) (analyticTaylorSeries (antipodalAnalytic x)) =
      (pochhammerCoefficient (x/2) j : ℂ) := by
  let f := antipodalAnalytic x
  let D : ℂ → ℂ := fun z => z*deriv f z
  have ha : AnalyticAt ℂ f 0 := antipodalAnalytic_analytic x _ (mem_ball_self zero_lt_one)
  have hD : AnalyticAt ℂ D 0 := analyticAt_id.mul ha.deriv
  have he : D =ᶠ[𝓝 (0:ℂ)] (fun z => z^2*(D z+(x:ℂ)*f z)) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    have hb := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).pow 2)
    have hslit := antipodal_base_mem_slit z hz
    have h' := (hb.cpow_const (c:=((-x/2:ℝ):ℂ)) hslit).deriv
    change deriv f z = _ at h'
    have hn := Complex.slitPlane_ne_zero hslit
    simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_sub] at h'
    change deriv f z = ((-x/2:ℝ):ℂ)*(1-z^2)^(((-x/2:ℝ):ℂ)-1)*(-(2*z)) at h'
    rw [Complex.cpow_sub _ _ hn,Complex.cpow_one] at h'
    dsimp only [D]
    rw [h']
    change _ = _^2*(_+(x:ℂ)*(1-z^2)^((-x/2:ℝ):ℂ))
    push_cast
    field_simp [hn]
    ring
  let G := analyticTaylorSeries f
  have hrec (k : ℕ) : (k+2:ℂ)*PowerSeries.coeff (k+2) G =
      ((k:ℂ)+x)*PowerSeries.coeff k G := by
    have hser := analyticTaylorSeries_congr _ _ he
    rw [analyticTaylorSeries_mul (fun z:ℂ => z^2) (fun z => D z+(x:ℂ)*f z)
          (analyticAt_id.pow 2) (hD.add (analyticAt_const.mul ha)),
        analyticTaylorSeries_pow (fun z:ℂ => z) analyticAt_id,analyticTaylorSeries_id,
        analyticTaylorSeries_add D (fun z => (x:ℂ)*f z) hD (analyticAt_const.mul ha),
        analyticTaylorSeries_mul (fun _ => (x:ℂ)) f analyticAt_const ha,analyticTaylorSeries_const] at hser
    have hh := congrArg (PowerSeries.coeff (k+2)) hser
    rw [PowerSeries.coeff_X_pow_mul,map_add,PowerSeries.coeff_C_mul] at hh
    change PowerSeries.coeff (k+2) (analyticTaylorSeries (fun z => z*deriv f z)) =
      PowerSeries.coeff k (analyticTaylorSeries (fun z => z*deriv f z))+
        (x:ℂ)*PowerSeries.coeff k G at hh
    rw [analyticTaylorSeries_id_mul_deriv f ha,analyticTaylorSeries_id_mul_deriv f ha] at hh
    push_cast at hh
    change _*PowerSeries.coeff (k+2) (analyticTaylorSeries f) =
      _*PowerSeries.coeff k (analyticTaylorSeries f)
    linear_combination hh
  change PowerSeries.coeff (2*j) G = _
  induction j with
  | zero => simp [G,f,antipodalAnalytic,pochhammerCoefficient]
  | succ j ih =>
    rw [Nat.mul_succ,pochhammerCoefficient_succ]
    push_cast
    apply (eq_div_iff (by exact_mod_cast (Nat.succ_ne_zero j) : (j:ℂ)+1≠0)).mpr
    have h := hrec (2*j)
    rw [ih] at h
    push_cast at h
    linear_combination h/2



private def mobiusPairKernel (a b : ℂ) (x : ℝ) (z : ℂ) : ℝ :=
  (‖1 - z * a‖ * ‖1 - z * b‖) ^ (-x)

private lemma lintegral_Ioo_periodic_shift (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hper : Function.Periodic f (2 * π)) (c : ℝ) :
    (∫⁻ t in Ioo (0 : ℝ) (2 * π), f (t + c)) = ∫⁻ t in Ioo (0 : ℝ) (2 * π), f t := by
  have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hIoc1 : (∫⁻ t in Ioo (0 : ℝ) (2 * π), f (t + c)) =
      ∫⁻ t in Ioc (0 : ℝ) (2 * π), f (t + c) := by
    rw [MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hIoc2 : (∫⁻ t in Ioo (0 : ℝ) (2 * π), f t) =
      ∫⁻ t in Ioc (0 : ℝ) (2 * π), f t := by
    rw [MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hIoc1, hIoc2]
  have hshift : (∫⁻ t in Ioc (0 : ℝ) (2 * π), f (t + c)) =
      ∫⁻ t in Ioc c (c + 2 * π), f t := by
    have hpre : (fun t : ℝ => t + c) ⁻¹' Ioc c (c + 2 * π) = Ioc (0 : ℝ) (2 * π) := by
      ext t; simp [add_comm]
    have hmp := measurePreserving_add_right (volume : Measure ℝ) c
    have heq := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight c) f (Ioc c (c + 2 * π))
    simpa [hpre] using heq
  rw [hshift]
  haveI : Fact (0 < 2 * π) := ⟨h2pi⟩
  have hl := (AddCircle.lintegral_preimage (2 * π) c hper.lift).trans
    (AddCircle.lintegral_preimage (2 * π) 0 hper.lift).symm
  simpa using hl

private lemma lintegral_Ioo_rotate (u : ℂ) (hu : ‖u‖ = 1)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t in Ioo (0 : ℝ) (2 * π), f (u * Complex.exp ((t : ℂ) * I))) =
      ∫⁻ t in Ioo (0 : ℝ) (2 * π), f (Complex.exp ((t : ℂ) * I)) := by
  have hu_exp : Complex.exp ((Complex.arg u : ℂ) * I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rwa [hu, Complex.ofReal_one, one_mul] at h
  have hmeas : Measurable (fun t : ℝ => f (Complex.exp ((t : ℂ) * I))) :=
    hf.comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable
  have hper : Function.Periodic (fun t : ℝ => f (Complex.exp ((t : ℂ) * I))) (2 * π) := by
    intro t
    have : (((t + 2 * π : ℝ) : ℂ) * I) = (t : ℂ) * I + 2 * π * I := by push_cast; ring
    dsimp only
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  calc (∫⁻ t in Ioo (0 : ℝ) (2 * π), f (u * Complex.exp ((t : ℂ) * I)))
      = ∫⁻ t in Ioo (0 : ℝ) (2 * π), f (Complex.exp (((t + Complex.arg u : ℝ) : ℂ) * I)) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t _
        have : (((t + Complex.arg u : ℝ) : ℂ) * I) = (Complex.arg u : ℂ) * I + (t : ℂ) * I := by
          push_cast; ring
        dsimp only
        rw [this, Complex.exp_add, hu_exp]
    _ = ∫⁻ t in Ioo (0 : ℝ) (2 * π), f (Complex.exp ((t : ℂ) * I)) :=
        lintegral_Ioo_periodic_shift (fun t => f (Complex.exp ((t : ℂ) * I))) hmeas hper (Complex.arg u)

private theorem pair_kernel_four_term (a b z : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (x : ℝ) (hx : 0 ≤ x) (h₁ : 0 < ‖1 - z * a‖) (h₂ : 0 < ‖1 - z * b‖)
    (h₃ : 0 < ‖1 + z * a‖) (h₄ : 0 < ‖1 + z * b‖) :
    mobiusPairKernel a (-a) x z + mobiusPairKernel b (-b) x z ≤
      mobiusPairKernel a b x z + mobiusPairKernel (-a) (-b) x z := by
  have he : ‖1 - z * a‖ ^ 2 - ‖1 + z * b‖ ^ 2 = ‖1 - z * b‖ ^ 2 - ‖1 + z * a‖ ^ 2 := by
    simp only [norm_sub_sq_real, norm_add_sq_real, norm_mul, ha, hb]
    ring
  simp only [mobiusPairKernel, mul_neg, sub_neg_eq_add, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  by_cases hl : ‖1 - z * a‖ ≤ ‖1 + z * b‖
  · have hr : ‖1 - z * b‖ ≤ ‖1 + z * a‖ :=
      (sq_le_sq₀ h₂.le h₃.le).mp (by linarith only [he, pow_le_pow_left₀ h₁.le hl 2])
    have hA := Real.rpow_le_rpow_of_nonpos h₁ hl (neg_nonpos.mpr hx)
    have hB := Real.rpow_le_rpow_of_nonpos h₂ hr (neg_nonpos.mpr hx)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  · have hl' := le_of_not_ge hl
    have hr : ‖1 + z * a‖ ≤ ‖1 - z * b‖ :=
      (sq_le_sq₀ h₃.le h₂.le).mp (by linarith only [he, pow_le_pow_left₀ h₄.le hl' 2])
    have hA := Real.rpow_le_rpow_of_nonpos h₄ hl' (neg_nonpos.mpr hx)
    have hB := Real.rpow_le_rpow_of_nonpos h₃ hr (neg_nonpos.mpr hx)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]

private lemma ae_exp_mul_ne_one (u : ℂ) (hu : ‖u‖ = 1) :
    ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) (2 * π))), 0 < ‖1 - Complex.exp ((t : ℂ) * I) * u‖ := by
  have hfin : Set.Finite {t : ℝ | t ∈ Ioo (0 : ℝ) (2 * π) ∧ Complex.exp ((t : ℂ) * I) * u = 1} := by
    have hsub : {t : ℝ | t ∈ Ioo (0 : ℝ) (2 * π) ∧ Complex.exp ((t : ℂ) * I) * u = 1} ⊆
        {t : ℝ | ∃ k : ℤ, t = -Complex.arg u + 2 * π * k} ∩ Ioo (0 : ℝ) (2 * π) := by
      intro t ⟨ht, heq⟩
      refine ⟨?_, ht⟩
      have hu_exp : Complex.exp ((Complex.arg u : ℂ) * I) = u := by
        have h := Complex.norm_mul_exp_arg_mul_I u
        rwa [hu, Complex.ofReal_one, one_mul] at h
      rw [← hu_exp, ← Complex.exp_add] at heq
      have harg : (t : ℂ) * I + (Complex.arg u : ℂ) * I = ((t + Complex.arg u : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg, Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      refine ⟨k, ?_⟩
      have hmul : ((t + Complex.arg u : ℝ) : ℂ) = (2 * π * k : ℝ) := by
        have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
        apply mul_right_cancel₀ hI
        simpa [mul_assoc, mul_comm, mul_left_comm] using hk
      have hre : t + Complex.arg u = 2 * π * k := Complex.ofReal_injective hmul
      linarith
    apply Set.Finite.subset _ hsub
    have hbdd : ∀ k : ℤ, (-Complex.arg u + 2 * π * k) ∈ Ioo (0 : ℝ) (2 * π) →
        k ∈ Set.Icc (⌊Complex.arg u / (2 * π)⌋) (⌈(Complex.arg u + 2 * π) / (2 * π)⌉) := by
      intro k ⟨hlo, hhi⟩
      have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
      refine ⟨?_, ?_⟩
      · exact Int.floor_le_iff.mpr (by
          rw [div_lt_iff₀ h2pi]
          have : (k : ℝ) * (2 * π) > Complex.arg u := by linarith
          linarith)
      · exact Int.le_ceil_iff.mpr (by
          rw [lt_div_iff₀ h2pi]
          have : (k : ℝ) * (2 * π) < Complex.arg u + 2 * π := by linarith
          linarith)
    have hfin_k : (Set.Icc (⌊Complex.arg u / (2 * π)⌋) (⌈(Complex.arg u + 2 * π) / (2 * π)⌉) : Set ℤ).Finite :=
      Set.finite_Icc _ _
    refine (hfin_k.image (fun k : ℤ => -Complex.arg u + 2 * π * k)).subset ?_
    rintro t ⟨⟨k, rfl⟩, ht⟩
    exact ⟨k, hbdd k ht, rfl⟩
  have hmeas0 : (volume : Measure ℝ) {t : ℝ | t ∈ Ioo (0 : ℝ) (2 * π) ∧ Complex.exp ((t : ℂ) * I) * u = 1} = 0 :=
    hfin.measure_zero (volume : Measure ℝ)
  have hae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) (2 * π))),
      t ∉ {t : ℝ | t ∈ Ioo (0 : ℝ) (2 * π) ∧ Complex.exp ((t : ℂ) * I) * u = 1} := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [compl_mem_ae_iff.mpr hmeas0] with t ht _
    exact ht
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with t ht hnot
  apply norm_pos_iff.mpr
  intro h0
  apply hnot
  exact ⟨ht, (sub_eq_zero.mp h0).symm⟩

private theorem antipodal_minimum_Ioo (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫⁻ t in Ioo (0 : ℝ) (2 * π), ENNReal.ofReal (mobiusPairKernel 1 (-1) x (Complex.exp ((t : ℂ) * I)))) ≤
      ∫⁻ t in Ioo (0 : ℝ) (2 * π), ENNReal.ofReal (mobiusPairKernel a b x (Complex.exp ((t : ℂ) * I))) := by
  let K (u v : ℂ) (z : ℂ) := ENNReal.ofReal (mobiusPairKernel u v x z)
  have hmeas (u v : ℂ) : Measurable (K u v) := by unfold K mobiusPairKernel; fun_prop
  have hmeas_t (u v : ℂ) : Measurable (fun t : ℝ => K u v (Complex.exp ((t : ℂ) * I))) :=
    (hmeas u v).comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable
  have hnon (u v z : ℂ) : 0 ≤ mobiusPairKernel u v x z := Real.rpow_nonneg (by positivity) _
  let μIoo : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) (2 * π))
  have hineq : ∀ᵐ t : ℝ ∂μIoo,
      K a (-a) (Complex.exp ((t : ℂ) * I)) + K b (-b) (Complex.exp ((t : ℂ) * I)) ≤
        K a b (Complex.exp ((t : ℂ) * I)) + K (-a) (-b) (Complex.exp ((t : ℂ) * I)) := by
    filter_upwards [ae_exp_mul_ne_one a ha, ae_exp_mul_ne_one b hb,
      ae_exp_mul_ne_one (-a) (by rwa [norm_neg]), ae_exp_mul_ne_one (-b) (by rwa [norm_neg])]
      with t h₁ h₂ h₃ h₄
    simp only [mul_neg, sub_neg_eq_add] at h₃ h₄
    unfold K
    rw [← ENNReal.ofReal_add (hnon _ _ _) (hnon _ _ _), ← ENNReal.ofReal_add (hnon _ _ _) (hnon _ _ _)]
    exact ENNReal.ofReal_le_ofReal (pair_kernel_four_term a b _ ha hb x hx h₁ h₂ h₃ h₄)
  have hpair := lintegral_mono_ae hineq
  rw [lintegral_add_left (hmeas_t a (-a)), lintegral_add_left (hmeas_t a b)] at hpair
  have hanti (v : ℂ) (hv : ‖v‖ = 1) :
      (∫⁻ t in Ioo (0 : ℝ) (2 * π), K v (-v) (Complex.exp ((t : ℂ) * I))) =
        ∫⁻ t in Ioo (0 : ℝ) (2 * π), K 1 (-1) (Complex.exp ((t : ℂ) * I)) := by
    simpa only [K, mobiusPairKernel, mul_neg, mul_one, mul_comm v] using
      lintegral_Ioo_rotate v hv (K 1 (-1)) (hmeas 1 (-1))
  have hneg :
      (∫⁻ t in Ioo (0 : ℝ) (2 * π), K (-a) (-b) (Complex.exp ((t : ℂ) * I))) =
        ∫⁻ t in Ioo (0 : ℝ) (2 * π), K a b (Complex.exp ((t : ℂ) * I)) := by
    simpa only [K, mobiusPairKernel, neg_mul, mul_neg, one_mul] using
      lintegral_Ioo_rotate (-1) (by norm_num) (K a b) (hmeas a b)
  rw [hanti a ha, hanti b hb, hneg, ← two_mul, ← two_mul] at hpair
  have hh := mul_le_mul_of_nonneg_left hpair (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from bot_le)
  rwa [← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
    one_mul, one_mul] at hh

private theorem antipodal_norm_sq (x : ℝ) (z : ℂ) :
    ‖antipodalAnalytic x z‖ ^ 2 = ‖1 - z ^ 2‖ ^ (-x) := by
  rw [antipodalAnalytic, Complex.norm_cpow_real, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 1 <;> push_cast <;> ring

private theorem antipodal_kernel_eq (x : ℝ) (z : ℂ) :
    mobiusPairKernel 1 (-1) x z = ‖1 - z ^ 2‖ ^ (-x) := by
  simp only [mobiusPairKernel, mul_one, mul_neg, sub_neg_eq_add, ← norm_mul]
  congr 2; ring

private theorem radial_antipodal_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ = 1) :
    r * ‖1 - z ^ 2‖ ≤ ‖1 - ((r : ℂ) * z) ^ 2‖ := by
  apply (sq_le_sq₀ (mul_nonneg hr.le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, mul_pow, ← Complex.ofReal_pow, ← Complex.real_smul,
    norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), norm_pow, hz, one_pow, norm_one]
  nlinarith only [sq_nonneg (1 - r ^ 2)]

private theorem antipodal_radial_parseval_lower (x r : ℝ) (hr : 0 < r) (hr₁ : r < 1) (J : ℕ) :
    (∑ j ∈ range J, pochhammerCoefficient (x / 2) j ^ 2 * r ^ (4 * j)) ≤
      Real.circleAverage (fun z => ‖antipodalAnalytic x z‖ ^ 2) 0 r := by
  classical
  let f := antipodalAnalytic x
  have ha := (antipodalAnalytic_analytic x).mono (closedBall_subset_ball hr₁)
  have h := analytic_circle_parseval f r hr ha
  have hsub := h.summable.sum_le_tsum ((range J).image (fun j : ℕ => 2 * j)) (fun j _ => by positivity)
  rw [h.tsum_eq, Finset.sum_image (by intro i _ j _ hij; change 2 * i = 2 * j at hij; omega)] at hsub
  apply le_of_eq_of_le _ hsub
  apply sum_congr rfl
  intro j _
  rw [← analyticTaylorSeries_coeff, antipodalAnalytic_even_coefficient,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, show 2 * (2 * j) = 4 * j by omega]

private theorem mobius_pair_mean_series_lower_Ioo (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (x : ℝ) (hx : 0 ≤ x) (J : ℕ) :
    ENNReal.ofReal (∑ j ∈ range J, pochhammerCoefficient (x / 2) j ^ 2) ≤
      (ENNReal.ofReal (2 * π))⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) (2 * π), ENNReal.ofReal (mobiusPairKernel a b x (Complex.exp ((t : ℂ) * I))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (antipodal_minimum_Ioo a b ha hb x hx) zero_le)
  let S (r : ℝ) := ∑ j ∈ range J, pochhammerCoefficient (x / 2) j ^ 2 * r ^ (4 * j)
  let B := (ENNReal.ofReal (2 * π))⁻¹ *
    ∫⁻ t in Ioo (0 : ℝ) (2 * π), ENNReal.ofReal (mobiusPairKernel 1 (-1) x (Complex.exp ((t : ℂ) * I)))
  have h2pi_pos : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hrad (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) : ENNReal.ofReal (r ^ x * S r) ≤ B := by
    let K (t : ℝ) := ‖1 - ((r : ℂ) * Complex.exp ((t : ℂ) * I)) ^ 2‖ ^ (-x)
    have hK_cont : Continuous K := by
      have ha := (antipodalAnalytic_analytic x).mono (closedBall_subset_ball hr₁)
      have hmap : MapsTo (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * I)) Set.univ (closedBall 0 r) := by
        intro t _
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hc : Continuous (fun t : ℝ => ‖antipodalAnalytic x ((r : ℂ) * Complex.exp ((t : ℂ) * I))‖ ^ 2) :=
        ((ha.continuousOn.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))) (fun t => hmap (mem_univ t))).norm).pow 2
      exact hc.congr (fun t => antipodal_norm_sq x _)
    have hK_int : IntegrableOn K (Ioo (0 : ℝ) (2 * π)) volume :=
      (hK_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hca : Real.circleAverage (fun z => ‖antipodalAnalytic x z‖ ^ 2) 0 r =
        (2 * π)⁻¹ * ∫ t in Ioo (0 : ℝ) (2 * π), K t := by
      rw [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_of_le h2pi_pos.le,
        integral_Ioc_eq_integral_Ioo]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t _
      simp only [circleMap, zero_add, smul_eq_mul, K, antipodal_norm_sq]
    have hav : ENNReal.ofReal (S r) ≤
        (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ t in Ioo (0 : ℝ) (2 * π), ENNReal.ofReal (K t) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hK_int
        (Eventually.of_forall (fun t => Real.rpow_nonneg (norm_nonneg _) _)),
        ← ENNReal.ofReal_inv_of_pos h2pi_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr h2pi_pos.le), ← hca]
      exact ENNReal.ofReal_le_ofReal (antipodal_radial_parseval_lower x r hr hr₁ J)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    apply (mul_le_mul_of_nonneg_left hav zero_le).trans
    dsimp only [B]
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ x)), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ zero_le
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_exp_mul_ne_one 1 (by simp), ae_exp_mul_ne_one (-1) (by simp)] with t hp hm
    set z := Complex.exp ((t : ℂ) * I)
    have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hden : 0 < ‖1 - z ^ 2‖ := by
      simp only [mul_one, mul_neg, sub_neg_eq_add] at hp hm
      have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
      rw [hfac, norm_mul]
      exact mul_pos hp hm
    have hc := Real.rpow_le_rpow_of_nonpos (mul_pos hr hden)
      (radial_antipodal_bound r hr z hz) (neg_nonpos.mpr hx)
    rw [Real.mul_rpow hr.le hden.le, Real.rpow_neg hr.le] at hc
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), antipodal_kernel_eq]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hr.le _)).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr x).ne', one_mul])
  have hc : Continuous S := by dsimp [S]; fun_prop
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ x * S r)) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (∑ j ∈ range J, pochhammerCoefficient (x / 2) j ^ 2))) := by
    have h := ENNReal.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_rpow_const 1 x (Or.inl one_ne_zero)).mul hc.continuousAt)
    simpa [S, Function.comp_def] using h.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (a := 0) (b := 1) zero_lt_one] with r hr
  exact hrad r hr.1 hr.2

private def Sscale : ℕ := 1000000000

private def pochFloor (n : ℕ) : ℕ → ℕ
  | 0 => Sscale
  | j + 1 => (pochFloor n j * (2 * n * j + 1)) / (2 * n * (j + 1))

private def pochSumFloor (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => pochSumFloor n j + (pochFloor n j) ^ 2

private lemma pochFloor_le (n : ℕ) (hn : 0 < n) (j : ℕ) :
    (pochFloor n j : ℝ) / (Sscale : ℝ) ≤ pochhammerCoefficient ((1 / (n : ℝ)) / 2) j := by
  induction j with
  | zero =>
    simp [pochFloor, pochhammerCoefficient, Sscale]
  | succ j ih =>
    rw [pochhammerCoefficient_succ, pochFloor]
    have hS : (0 : ℝ) < Sscale := by norm_num [Sscale]
    have hdiv_le : (((pochFloor n j * (2 * n * j + 1)) / (2 * n * (j + 1)) : ℕ) : ℝ) ≤
        ((pochFloor n j * (2 * n * j + 1) : ℕ) : ℝ) / ((2 * n * (j + 1) : ℕ) : ℝ) :=
      Nat.cast_div_le
    have hstep1 : (((pochFloor n j * (2 * n * j + 1)) / (2 * n * (j + 1)) : ℕ) : ℝ) / Sscale ≤
        (((pochFloor n j : ℝ) / Sscale) * ((2 * (n : ℝ) * (j : ℝ) + 1) / (2 * (n : ℝ) * ((j : ℝ) + 1)))) := by
      have h1 := div_le_div_of_nonneg_right hdiv_le hS.le
      refine h1.trans_eq ?_
      push_cast
      ring
    have hcoef : (2 * (n : ℝ) * (j : ℝ) + 1) / (2 * (n : ℝ) * ((j : ℝ) + 1)) =
        ((1 / (n : ℝ)) / 2 + (j : ℝ)) / ((j : ℝ) + 1) := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hj0 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn0, hj0]
      ring
    rw [hcoef] at hstep1
    refine hstep1.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

private lemma pochSumFloor_le (n : ℕ) (hn : 0 < n) (J : ℕ) :
    (pochSumFloor n J : ℝ) / ((Sscale : ℝ) ^ 2) ≤
      ∑ j ∈ range J, pochhammerCoefficient ((1 / (n : ℝ)) / 2) j ^ 2 := by
  induction J with
  | zero => simp [pochSumFloor]
  | succ J ih =>
    rw [pochSumFloor, Finset.sum_range_succ, Nat.cast_add, add_div]
    refine add_le_add ih ?_
    have hle := pochFloor_le n hn J
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    simpa [div_pow, Nat.cast_pow] using hsq

private theorem cert_n5 : 9171 * 10 * Sscale * Sscale ≤ 10000 * 9 * pochSumFloor 5 70 := by
  decide +kernel

private theorem cert_n6 : 73949 * 100 * Sscale * Sscale ≤ 100000 * 73 * pochSumFloor 6 210 := by
  decide +kernel

private theorem cert_n7 : 370303 * 500 * Sscale * Sscale ≤ 500000 * 367 * pochSumFloor 7 30 := by
  decide +kernel

theorem prove_H4 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1.H4 := by
  intro n hn5 hn7 v₁ v₂ hv₁ hv₂
  have hS : (0 : ℝ) < Sscale := by norm_num [Sscale]
  interval_cases n
  · have hser := mobius_pair_mean_series_lower_Ioo v₁ v₂ hv₁ hv₂ (1 / (5 : ℝ)) (by norm_num) 70
    have hsum := pochSumFloor_le 5 (by decide) 70
    have hcert : (9171 / 10000 : ℝ) ≤ (9 / 10 : ℝ) * ((pochSumFloor 5 70 : ℝ) / (Sscale : ℝ) ^ 2) := by
      have hc : (9171 * 10 * Sscale * Sscale : ℝ) ≤ (10000 * 9 * pochSumFloor 5 70 : ℝ) := by
        exact_mod_cast cert_n5
      have hS2 : (0 : ℝ) < (Sscale : ℝ) ^ 2 := sq_pos_of_pos hS
      rw [mul_div_assoc', le_div_iff₀ hS2]
      nlinarith
    have hlow : (9171 / 10000 : ℝ) ≤ (9 / 10 : ℝ) * ∑ j ∈ range 70, pochhammerCoefficient ((1 / (5 : ℝ)) / 2) j ^ 2 :=
      hcert.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
    simp only [ite_true]
    calc ENNReal.ofReal (9171 / 10000 : ℝ)
        ≤ ENNReal.ofReal ((9 / 10 : ℝ) * ∑ j ∈ range 70, pochhammerCoefficient ((1 / (5 : ℝ)) / 2) j ^ 2) :=
          ENNReal.ofReal_le_ofReal hlow
      _ = ENNReal.ofReal (9 / 10 : ℝ) * ENNReal.ofReal (∑ j ∈ range 70, pochhammerCoefficient ((1 / (5 : ℝ)) / 2) j ^ 2) :=
          ENNReal.ofReal_mul (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hser zero_le
  · have hser := mobius_pair_mean_series_lower_Ioo v₁ v₂ hv₁ hv₂ (1 / (6 : ℝ)) (by norm_num) 210
    have hsum := pochSumFloor_le 6 (by decide) 210
    have hcert : (73949 / 100000 : ℝ) ≤ (73 / 100 : ℝ) * ((pochSumFloor 6 210 : ℝ) / (Sscale : ℝ) ^ 2) := by
      have hc : (73949 * 100 * Sscale * Sscale : ℝ) ≤ (100000 * 73 * pochSumFloor 6 210 : ℝ) := by
        exact_mod_cast cert_n6
      have hS2 : (0 : ℝ) < (Sscale : ℝ) ^ 2 := sq_pos_of_pos hS
      rw [mul_div_assoc', le_div_iff₀ hS2]
      nlinarith
    have hlow : (73949 / 100000 : ℝ) ≤ (73 / 100 : ℝ) * ∑ j ∈ range 210, pochhammerCoefficient ((1 / (6 : ℝ)) / 2) j ^ 2 :=
      hcert.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
    simp only [show (6 : ℕ) ≠ 5 by decide, ite_false, ite_true]
    calc ENNReal.ofReal (73949 / 100000 : ℝ)
        ≤ ENNReal.ofReal ((73 / 100 : ℝ) * ∑ j ∈ range 210, pochhammerCoefficient ((1 / (6 : ℝ)) / 2) j ^ 2) :=
          ENNReal.ofReal_le_ofReal hlow
      _ = ENNReal.ofReal (73 / 100 : ℝ) * ENNReal.ofReal (∑ j ∈ range 210, pochhammerCoefficient ((1 / (6 : ℝ)) / 2) j ^ 2) :=
          ENNReal.ofReal_mul (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hser zero_le
  · have hser := mobius_pair_mean_series_lower_Ioo v₁ v₂ hv₁ hv₂ (1 / (7 : ℝ)) (by norm_num) 30
    have hsum := pochSumFloor_le 7 (by decide) 30
    have hcert : (370303 / 500000 : ℝ) ≤ (367 / 500 : ℝ) * ((pochSumFloor 7 30 : ℝ) / (Sscale : ℝ) ^ 2) := by
      have hc : (370303 * 500 * Sscale * Sscale : ℝ) ≤ (500000 * 367 * pochSumFloor 7 30 : ℝ) := by
        exact_mod_cast cert_n7
      have hS2 : (0 : ℝ) < (Sscale : ℝ) ^ 2 := sq_pos_of_pos hS
      rw [mul_div_assoc', le_div_iff₀ hS2]
      nlinarith
    have hlow : (370303 / 500000 : ℝ) ≤ (367 / 500 : ℝ) * ∑ j ∈ range 30, pochhammerCoefficient ((1 / (7 : ℝ)) / 2) j ^ 2 :=
      hcert.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
    simp only [show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ite_false]
    calc ENNReal.ofReal (370303 / 500000 : ℝ)
        ≤ ENNReal.ofReal ((367 / 500 : ℝ) * ∑ j ∈ range 30, pochhammerCoefficient ((1 / (7 : ℝ)) / 2) j ^ 2) :=
          ENNReal.ofReal_le_ofReal hlow
      _ = ENNReal.ofReal (367 / 500 : ℝ) * ENNReal.ofReal (∑ j ∈ range 30, pochhammerCoefficient ((1 / (7 : ℝ)) / 2) j ^ 2) :=
          ENNReal.ofReal_mul (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hser zero_le

end

end Erdos114H4R2H3AntipodalH4

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1.H4 :=
  Erdos114H4R2H3AntipodalH4.prove_H4

