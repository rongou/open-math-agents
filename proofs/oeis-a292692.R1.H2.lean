import OMAReductions.R_oeis_a292692_R1
import Mathlib

/-! The diagonal coefficient is a Fourier integral on the saddle circle.
The first two positive nonconstant coefficients control the modulus on that circle.
After centering and rescaling, dominated convergence gives the Gaussian integral. -/

namespace A292692H2

open Filter MeasureTheory Set Asymptotics
open scoped Topology BigOperators

noncomputable section

private def S : PowerSeries ℚ := PowerSeries.mk fun j => (j.centralBinom : ℚ) / 2 ^ j
private def r : ℝ := (23 - Real.sqrt 17) / 64
private def s : ℝ := (Real.sqrt 17 - 1) / 2
private def v : ℝ := r * s ^ 3 * (2 * s + 1) / 2

private lemma sqrt_bounds : 4 < Real.sqrt 17 ∧ Real.sqrt 17 < 5 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  constructor <;> nlinarith [Real.sqrt_nonneg 17]

private lemma r_pos : 0 < r := by unfold r; linarith [sqrt_bounds.2]
private lemma two_r_lt_one : 2 * r < 1 := by unfold r; linarith [sqrt_bounds.1]
private lemma s_gt_one : 1 < s := by unfold s; linarith [sqrt_bounds.1]
private lemma v_pos : 0 < v := by
  have := r_pos
  have : 0 < s := by linarith [s_gt_one]
  unfold v
  positivity

private lemma saddle_equation : r * s ^ 3 = 2 * (s - 1) := by
  unfold r s
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  linear_combination (norm := ring_nf) ((-(Real.sqrt 17)^2 + 26 * Real.sqrt 17 - 89) / 512) * h

private lemma radius_equation : (1 - 2 * r) * s ^ 2 = 1 := by
  unfold r s
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  linear_combination (norm := ring_nf) ((Real.sqrt 17 + 7) / 128) * h

private lemma variance_equation : 3 * r ^ 2 * s ^ 5 / (s - 1) - 2 = v := by
  have hs : s - 1 ≠ 0 := (sub_pos.mpr s_gt_one).ne'
  calc
    _ = 6 * r * s ^ 2 - 2 := by
      field_simp [hs]
      linear_combination 3 * r * s ^ 2 * saddle_equation
    _ = v := by
      unfold v r s
      have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
      linear_combination (norm := ring_nf)
        (((Real.sqrt 17)^3 - 26*(Real.sqrt 17)^2 + 65*Real.sqrt 17 + 88) / 1024) * h

private def E (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
private def W (t : ℝ) : ℂ := 1 - 2 * (r : ℂ) * E t
private def B (t : ℝ) : ℂ := W t ^ (-(1 / 2 : ℂ))
private def G (t : ℝ) : ℂ := (B t - 1) / ((s : ℂ) - 1) * E (-2 * t)

private lemma norm_E (t : ℝ) : ‖E t‖ = 1 := by
  rw [E, mul_comm, Complex.norm_exp_I_mul_ofReal]

private lemma continuous_E : Continuous E := by unfold E; fun_prop
private lemma continuous_W : Continuous W := by
  unfold W
  exact continuous_const.sub (continuous_const.mul continuous_E)

private lemma W_slit (t : ℝ) : W t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one (z := -(2 * (r : ℂ) * E t))
  rw [norm_neg, norm_mul, norm_mul, norm_E, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos r_pos, mul_one]
  exact two_r_lt_one

private lemma B_zero : B 0 = (s : ℂ) := by
  have hs : 0 < s := by linarith [s_gt_one]
  have hr : 0 < 1 - 2 * r := by linarith [two_r_lt_one]
  have h : Real.sqrt (1 - 2 * r) = 1 / s := by
    have hh := Real.sq_sqrt hr.le
    have hpos : 0 < Real.sqrt (1 - 2 * r) := Real.sqrt_pos.2 hr
    apply (eq_div_iff hs.ne').2
    have hc : (Real.sqrt (1 - 2 * r) * s) ^ 2 = 1 := by
      rw [mul_pow, hh, radius_equation]
    nlinarith [mul_pos hpos hs]
  have hw : W 0 = ((1 - 2 * r : ℝ) : ℂ) := by simp [W, E]
  have hh := Complex.ofReal_cpow hr.le (-(1 / 2 : ℝ))
  rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, h] at hh
  rw [B, hw]
  simpa using hh.symm

private lemma choose_half (j : ℕ) :
    Ring.choose (-(1 / 2 : ℂ)) j * (-2 : ℂ) ^ j =
      (j.centralBinom : ℂ) / 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let a : ℂ := -(1 / 2)
    have hc (k : ℕ) := Ring.descPochhammer_eq_factorial_smul_choose a k
    simp only [nsmul_eq_mul] at hc
    have rec_step : ((j : ℂ) + 1) * Ring.choose a (j + 1) =
        (a - j) * Ring.choose a j := by
      have h := hc (j + 1)
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, hc j] at h
      simp only [Polynomial.smeval_sub, Polynomial.smeval_X, ← Polynomial.C_eq_natCast,
        Polynomial.smeval_C, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ] at h
      have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      apply mul_left_cancel₀ hf
      linear_combination -h
    have hnat := Nat.succ_mul_centralBinom_succ j
    have hn : ((j : ℂ) + 1) * ((j + 1).centralBinom : ℂ) =
        2 * (2 * (j : ℂ) + 1) * (j.centralBinom : ℂ) := by exact_mod_cast hnat
    apply mul_left_cancel₀ (show (j : ℂ) + 1 ≠ 0 by exact_mod_cast j.succ_ne_zero)
    change _ * (Ring.choose a (j + 1) * _) = _
    calc
      _ = (((j : ℂ) + 1) * Ring.choose a (j + 1)) * (-2 : ℂ) ^ j * (-2) := by
        rw [pow_succ]; ring
      _ = (a - (j : ℂ)) * Ring.choose a j * (-2 : ℂ) ^ j * (-2) := by rw [rec_step]
      _ = (2 * (j : ℂ) + 1) * (Ring.choose a j * (-2 : ℂ) ^ j) := by
        rw [show 2 * (j : ℂ) + 1 = (a - (j : ℂ)) * (-2) by dsimp [a]; ring]
        ring
      _ = _ := by
        change (2 * (j : ℂ) + 1) * (Ring.choose (-(1 / 2 : ℂ)) j * (-2 : ℂ) ^ j) = _
        rw [ih, pow_succ, ← mul_div_assoc, ← mul_div_assoc, hn]
        field_simp

private lemma norm_rE (t : ℝ) : ‖(r : ℂ) * E t‖ = r := by
  rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r_pos]

private lemma S_sum (t : ℝ) : HasSum
    (fun j : ℕ => ((PowerSeries.coeff j S : ℚ) : ℂ) * ((r : ℂ) * E t) ^ j) (B t) := by
  let z : ℂ := (r : ℂ) * E t
  have hz : -2 * z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right, norm_mul,
      norm_neg, Complex.norm_ofNat, show ‖z‖ = r from norm_rE t]
    exact two_r_lt_one
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℂ))).hasSum hz
  simp only [zero_add, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul] at h
  have hw : W t = 1 + -2 * z := by unfold W z; ring
  change HasSum _ (W t ^ (-(1 / 2 : ℂ)))
  rw [hw]
  have hh (j : ℕ) : Ring.choose (-(1 / 2 : ℂ)) j * (-2 * z) ^ j =
      ((PowerSeries.coeff j S : ℚ) : ℂ) * ((r : ℂ) * E t) ^ j := by
    rw [mul_pow, ← mul_assoc, choose_half]
    simp [S, z]
  simpa only [hh] using h

private lemma coeff_S (j : ℕ) :
    ((PowerSeries.coeff j S : ℚ) : ℂ) = (j.centralBinom : ℂ) / 2 ^ j := by
  simp [S]

private lemma S_abs_summable (t : ℝ) :
    Summable (fun j : ℕ => ‖((PowerSeries.coeff j S : ℚ) : ℂ) * ((r : ℂ) * E t) ^ j‖) := by
  apply (summable_geometric_of_lt_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) r_pos.le) two_r_lt_one).of_nonneg_of_le
  · intro j
    positivity
  · intro j
    rw [coeff_S, norm_mul, norm_pow, norm_rE, norm_div, norm_pow,
      Complex.norm_natCast, Complex.norm_ofNat, mul_pow]
    have hc : (j.centralBinom : ℝ) ≤ (4 : ℝ) ^ j := by
      exact_mod_cast Nat.centralBinom_le_four_pow j
    have hr := r_pos.le
    calc
      (j.centralBinom : ℝ) / 2 ^ j * r ^ j ≤ 4 ^ j / 2 ^ j * r ^ j := by gcongr
      _ = 2 ^ j * r ^ j := by rw [← div_pow]; norm_num

private def term (P : PowerSeries ℚ) (z : ℂ) (j : ℕ) : ℂ :=
  ((PowerSeries.coeff j P : ℚ) : ℂ) * z ^ j

private def Eval (P : PowerSeries ℚ) (z b : ℂ) : Prop :=
  (Summable fun j => ‖term P z j‖) ∧ HasSum (term P z) b

-- The Cauchy-product argument is adapted from oeis-a073119.
private lemma eval_mul {P Q : PowerSeries ℚ} {z b c : ℂ}
    (hP : Eval P z b) (hQ : Eval Q z c) : Eval (P * Q) z (b * c) := by
  have hn := summable_norm_sum_mul_antidiagonal_of_summable_norm hP.1 hQ.1
  have hm := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.1 hQ.1
  rw [hP.2.tsum_eq, hQ.2.tsum_eq] at hm
  have he (j : ℕ) : term (P * Q) z j =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal j, term P z kl.1 * term Q z kl.2 := by
    unfold term
    rw [PowerSeries.coeff_mul]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]
    ring
  constructor
  · simpa only [he] using hn
  · rw [hm]
    change HasSum (fun j => term (P * Q) z j) _
    simpa only [he] using hn.of_norm.hasSum

private lemma eval_one (z : ℂ) : Eval 1 z 1 := by
  have h (j : ℕ) (hj : j ∉ ({0} : Finset ℕ)) : term 1 z j = 0 := by
    have hne : j ≠ 0 := by simpa using hj
    simp [term, PowerSeries.coeff_one, hne]
  constructor
  · exact (hasSum_sum_of_ne_finset_zero (s := ({0} : Finset ℕ))
      (L := SummationFilter.unconditional ℕ) (f := fun j => ‖term 1 z j‖)
      fun j hj => by rw [h j hj, norm_zero]).summable
  · have hh := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h
    simpa [term, PowerSeries.coeff_one] using hh

private lemma eval_sub {P Q : PowerSeries ℚ} {z b c : ℂ}
    (hP : Eval P z b) (hQ : Eval Q z c) : Eval (P - Q) z (b - c) := by
  have he (j : ℕ) : term (P - Q) z j = term P z j - term Q z j := by
    simp [term, sub_mul]
  constructor
  · apply (hP.1.add hQ.1).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    simpa only [he, Pi.add_apply] using norm_sub_le (term P z j) (term Q z j)
  · change HasSum (fun j => term (P - Q) z j) (b - c)
    simpa only [he] using hP.2.sub hQ.2

private lemma eval_pow {P : PowerSeries ℚ} {z b : ℂ} (hP : Eval P z b) (n : ℕ) :
    Eval (P ^ n) z (b ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using eval_one z
  | succ n ih => simpa only [pow_succ] using eval_mul ih hP

private lemma eval_diagonal (n : ℕ) (t : ℝ) :
    Eval (S * (S - 1) ^ n) ((r : ℂ) * E t) (B t * (B t - 1) ^ n) :=
  have hs : Eval S ((r : ℂ) * E t) (B t) := ⟨S_abs_summable t, S_sum t⟩
  eval_mul hs (eval_pow (eval_sub hs (eval_one _)) n)

private lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  simp only [E, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma E_nat_mul (m : ℕ) (t : ℝ) : E ((m : ℝ) * t) = E t ^ m := by
  rw [E, E, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

-- Fourier orthogonality in the normalization of oeis-a350249.
private lemma integral_E_int (k : ℤ) :
    (∫ t in -Real.pi..Real.pi, E ((k : ℝ) * t)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [E]
    ring
  · rw [if_neg hk]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have h := intervalIntegral.integral_comp_mul_left E (a := -Real.pi) (b := Real.pi) hkR
    rw [h]
    unfold E
    rw [show (k : ℝ) * -Real.pi = -((k : ℝ) * Real.pi) by ring,
      integral_exp_mul_I_eq_sin, Real.sin_int_mul_pi]
    simp

private def h (n : ℕ) : ℚ := PowerSeries.coeff (2 * n) (S * (S - 1) ^ n)

private lemma diagonal_integral (n : ℕ) :
    (∫ t in -Real.pi..Real.pi, B t * (B t - 1) ^ n * E (-(2 * (n : ℝ)) * t)) =
      (2 * Real.pi : ℂ) * (h n : ℂ) * (r : ℂ) ^ (2 * n) := by
  let P := S * (S - 1) ^ n
  let F (j : ℕ) (t : ℝ) := term P ((r : ℂ) * E t) j * E (-(2 * (n : ℝ)) * t)
  let M (j : ℕ) := ‖((PowerSeries.coeff j P : ℚ) : ℂ)‖ * r ^ j
  have hnorm (j : ℕ) (t : ℝ) : ‖term P ((r : ℂ) * E t) j‖ = M j := by
    unfold M
    rw [term, norm_mul, norm_pow, norm_rE]
  have hM : Summable M := (eval_diagonal n 0).1.congr (fun j => hnorm j 0)
  have heval := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := -Real.pi) (b := Real.pi) (μ := volume) (F := F)
    (f := fun t => B t * (B t - 1) ^ n * E (-(2 * (n : ℝ)) * t))
    (fun j _ => M j)
    (fun j => (show Continuous (F j) by
      unfold F term
      have := continuous_E
      fun_prop).aestronglyMeasurable)
    (fun j => ae_of_all _ fun t _ => by
      dsimp only [F]
      rw [norm_mul, hnorm, norm_E, mul_one])
    (ae_of_all _ fun _ _ => hM)
    intervalIntegrable_const
    (ae_of_all _ fun t _ => (eval_diagonal n t).2.mul_right _)
  have hterm (j : ℕ) :
      (∫ t in -Real.pi..Real.pi, F j t) =
       if j = 2 * n then (2 * Real.pi : ℂ) * (h n : ℂ) * (r : ℂ) ^ (2 * n) else 0 := by
    have he (t : ℝ) : F j t =
        (((PowerSeries.coeff j P : ℚ) : ℂ) * (r : ℂ) ^ j) *
          E ((((j : ℤ) - (2 * n : ℕ) : ℤ) : ℝ) * t) := by
      unfold F term
      have hfreq : ((((j : ℤ) - (2 * n : ℕ) : ℤ) : ℝ) * t) =
          (j : ℝ) * t + -(2 * (n : ℝ)) * t := by push_cast; ring
      rw [hfreq, E_add, mul_pow, E_nat_mul]
      ring
    simp only [he, intervalIntegral.integral_const_mul, integral_E_int]
    by_cases hj : j = 2 * n
    · subst j
      simp only [Int.sub_self, if_pos]
      change (h n : ℂ) * (r : ℂ) ^ (2 * n) * _ = _
      ring
    · have hne : ((j : ℤ) - (2 * n : ℕ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj)
      rw [if_neg hne, if_neg hj, mul_zero]
  rw [← heval.tsum_eq]
  simp [hterm]

private lemma E_zero : E 0 = 1 := by simp [E]

private lemma E_linear_hasDeriv (a t : ℝ) :
    HasDerivAt (fun x : ℝ => E (a * x)) (E (a * t) * ((a : ℂ) * Complex.I)) t := by
  have h := ((((hasDerivAt_id (t : ℂ)).const_mul (a : ℂ)).mul_const Complex.I).cexp).comp_ofReal
  simpa [E, Complex.ofReal_mul, mul_assoc] using h

private lemma E_hasDeriv (t : ℝ) : HasDerivAt E (E t * Complex.I) t := by
  simpa using E_linear_hasDeriv 1 t

private lemma Wpow_hasDeriv (q : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => W x ^ q)
      (q * W t ^ (q - 1) * (-(2 * (r : ℂ)) * (E t * Complex.I))) t := by
  have hw : HasDerivAt W (-(2 * (r : ℂ)) * (E t * Complex.I)) t := by
    unfold W
    rw [show -(2 * (r : ℂ)) * (E t * Complex.I) =
      -(2 * (r : ℂ) * (E t * Complex.I)) by ring]
    exact ((E_hasDeriv t).const_mul (2 * (r : ℂ))).const_sub 1
  have hh := (Complex.hasStrictDerivAt_cpow_const (c := q) (W_slit t)).hasDerivAt.scomp t hw
  simpa only [Function.comp_def, smul_eq_mul, mul_comm (-(2 * (r : ℂ)) * (E t * Complex.I))]
    using hh

private def Bd (t : ℝ) : ℂ :=
  (r : ℂ) * Complex.I * (E t * W t ^ (-(3 / 2 : ℂ)))

private lemma B_hasDeriv (t : ℝ) : HasDerivAt B (Bd t) t := by
  have hh := Wpow_hasDeriv (-(1 / 2 : ℂ)) t
  have he : -(1 / 2 : ℂ) * W t ^ (-(1 / 2 : ℂ) - 1) *
      (-(2 * (r : ℂ)) * (E t * Complex.I)) = Bd t := by
    rw [Bd, show -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by norm_num]
    ring
  rw [he] at hh
  exact hh

private lemma Wpow_zero (k : ℕ) :
    W 0 ^ ((k : ℂ) * -(1 / 2 : ℂ)) = (s : ℂ) ^ k := by
  rw [Complex.cpow_nat_mul]
  change B 0 ^ k = _
  rw [B_zero]

private lemma Bd_zero : Bd 0 = 2 * Complex.I * ((s : ℂ) - 1) := by
  have hs : (r : ℂ) * (s : ℂ) ^ 3 = 2 * ((s : ℂ) - 1) := by
    exact_mod_cast saddle_equation
  rw [Bd, E_zero, one_mul, show -(3 / 2 : ℂ) = (3 : ℕ) * -(1 / 2 : ℂ) by norm_num,
    Wpow_zero]
  linear_combination Complex.I * hs

private lemma Bd_hasDeriv_zero :
    HasDerivAt Bd (-(r : ℂ) * (s : ℂ) ^ 3 - 3 * (r : ℂ) ^ 2 * (s : ℂ) ^ 5) 0 := by
  have hh := ((E_hasDeriv 0).mul (Wpow_hasDeriv (-(3 / 2 : ℂ)) 0)).const_mul
    ((r : ℂ) * Complex.I)
  refine hh.congr_deriv ?_
  rw [show -(3 / 2 : ℂ) - 1 = (5 : ℕ) * -(1 / 2 : ℂ) by norm_num,
    show -(3 / 2 : ℂ) = (3 : ℕ) * -(1 / 2 : ℂ) by norm_num,
    Wpow_zero, Wpow_zero, E_zero]
  linear_combination ((r : ℂ) * (s : ℂ)^3 + 3 * (r : ℂ)^2 * (s : ℂ)^5) * Complex.I_sq

private lemma s_ne : (s : ℂ) - 1 ≠ 0 := by
  exact_mod_cast (sub_pos.mpr s_gt_one).ne'

private lemma G_zero : G 0 = 1 := by
  simp [G, B_zero, E_zero, s_ne]

private def Gd (t : ℝ) : ℂ :=
  (Bd t - 2 * Complex.I * (B t - 1)) / ((s : ℂ) - 1) * E (-2 * t)

private lemma G_hasDeriv (t : ℝ) : HasDerivAt G (Gd t) t := by
  have h1 := ((B_hasDeriv t).sub_const 1).div_const ((s : ℂ) - 1)
  have h2 := E_linear_hasDeriv (-2) t
  refine (h1.mul h2).congr_deriv ?_
  simp only [Gd, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

private lemma G_deriv_zero : deriv G 0 = 0 := by
  rw [(G_hasDeriv 0).deriv]
  simp [Gd, Bd_zero, B_zero]

private lemma G_second_zero : iteratedDeriv 2 G 0 = -(v : ℂ) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [show deriv G = Gd from funext fun t => (G_hasDeriv t).deriv]
  have h1 := (Bd_hasDeriv_zero.sub (((B_hasDeriv 0).sub_const 1).const_mul
    (2 * Complex.I))).div_const ((s : ℂ) - 1)
  have hh := (h1.mul (E_linear_hasDeriv (-2) 0)).deriv
  change deriv Gd 0 = _ at hh
  rw [hh]
  simp only [Pi.sub_apply, mul_zero, E_zero, B_zero, Bd_zero, sub_self, zero_div, zero_mul,
    add_zero, one_mul, mul_one]
  have hi : 2 * Complex.I * (2 * Complex.I * ((s : ℂ) - 1)) = -4 * ((s : ℂ) - 1) := by
    linear_combination (4 * ((s : ℂ) - 1)) * Complex.I_sq
  rw [hi]
  have hs : (r : ℂ) * (s : ℂ) ^ 3 = 2 * ((s : ℂ) - 1) := by
    exact_mod_cast saddle_equation
  have hv : 3 * (r : ℂ) ^ 2 * (s : ℂ) ^ 5 / ((s : ℂ) - 1) - 2 = (v : ℂ) := by
    exact_mod_cast variance_equation
  field_simp [s_ne] at hv ⊢
  linear_combination -hv - hs

private lemma smooth_E : ContDiff ℝ 2 E := by
  unfold E
  have h : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  exact Complex.contDiff_exp.comp (h.mul contDiff_const)

private lemma smooth_B : ContDiff ℝ 2 B := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hw : ContDiff ℝ 2 W := by
    unfold W
    exact contDiff_const.sub (contDiff_const.mul smooth_E)
  have hp : AnalyticAt ℂ (fun z : ℂ => z ^ (-(1 / 2 : ℂ))) (W t) :=
    analyticAt_id.cpow analyticAt_const (W_slit t)
  have hpR : AnalyticAt ℝ (fun z : ℂ => z ^ (-(1 / 2 : ℂ))) (W t) := hp.restrictScalars
  exact hpR.contDiffAt.comp t hw.contDiffAt

private lemma smooth_G : ContDiff ℝ 2 G := by
  unfold G
  exact ((smooth_B.sub contDiff_const).div_const _).mul
    (smooth_E.comp (contDiff_const.mul contDiff_id))

private lemma G_taylor :
    (fun t : ℝ => G t - (1 - (v : ℂ) / 2 * (t : ℂ) ^ 2)) =o[𝓝 0]
      (fun t : ℝ => t ^ 2) := by
  have he (t : ℝ) : taylorWithinEval G 2 univ 0 t = 1 - (v : ℂ) / 2 * (t : ℂ) ^ 2 := by
    simp [taylor_within_apply, iteratedDerivWithin_univ,
      iteratedDeriv_one, G_zero, G_deriv_zero, G_second_zero, Complex.real_smul, Nat.factorial]
    ring
  simpa only [he, sub_zero] using taylor_isLittleO_univ (x₀ := 0) smooth_G

private def weight (j : ℕ) : ℝ := (j.centralBinom : ℝ) / 2 ^ j * r ^ j
private def a₂ : ℝ := 3 / 2 * r ^ 2
private def d : ℝ := r * a₂ / (r + a₂)
private def c : ℝ := d * (2 / Real.pi ^ 2) / (s - 1)

private lemma weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight
  have := r_pos.le
  positivity

private lemma a₂_pos : 0 < a₂ := by unfold a₂; have := r_pos; positivity
private lemma d_pos : 0 < d := by unfold d; have := r_pos; have := a₂_pos; positivity
private lemma c_pos : 0 < c := by
  unfold c
  have := d_pos
  have := sub_pos.mpr s_gt_one
  positivity

private lemma term_weight (j : ℕ) (t : ℝ) :
    term S ((r : ℂ) * E t) j = (weight j : ℂ) * E t ^ j := by
  rw [term, coeff_S, mul_pow]
  push_cast [weight]
  ring

private lemma weight_sum : HasSum weight s := by
  have hh := (S_sum 0).map Complex.reCLM Complex.reCLM.continuous
  change HasSum (fun j => (term S ((r : ℂ) * E 0) j).re) (B 0).re at hh
  have he (j : ℕ) : (term S ((r : ℂ) * E 0) j).re = weight j := by
    rw [term_weight, E_zero, one_pow, mul_one, Complex.ofReal_re]
  simpa only [B_zero, Complex.ofReal_re, he] using hh

private lemma weight_zero : weight 0 = 1 := by simp [weight]
private lemma weight_one : weight 1 = r := by norm_num [weight, Nat.centralBinom, Nat.choose]
private lemma weight_two : weight 2 = a₂ := by norm_num [weight, a₂, Nat.centralBinom, Nat.choose]

private def tail (t : ℝ) : ℂ := ∑' j : ℕ, term S ((r : ℂ) * E t) (j + 3)

private lemma tail_norm (t : ℝ) : ‖tail t‖ ≤ s - 1 - r - a₂ := by
  have hw := weight_sum.summable.sum_add_tsum_nat_add 3
  rw [weight_sum.tsum_eq] at hw
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    weight_zero, weight_one, weight_two] at hw
  have he (j : ℕ) : ‖term S ((r : ℂ) * E t) (j + 3)‖ = weight (j + 3) := by
    rw [term_weight, norm_mul, norm_pow, norm_E, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _)]
  have hs : Summable (fun j : ℕ => ‖term S ((r : ℂ) * E t) (j + 3)‖) := by
    simpa only [he] using (summable_nat_add_iff 3).mpr weight_sum.summable
  unfold tail
  calc
    _ ≤ ∑' j : ℕ, ‖term S ((r : ℂ) * E t) (j + 3)‖ := norm_tsum_le_tsum_norm hs
    _ = _ := by simp only [he]; linarith

private lemma B_split (t : ℝ) :
    B t - 1 = E t * ((r : ℂ) + (a₂ : ℂ) * E t) + tail t := by
  have hh : HasSum (term S ((r : ℂ) * E t)) (B t) := S_sum t
  have hs := hh.summable.sum_add_tsum_nat_add 3
  rw [hh.tsum_eq] at hs
  change _ + tail t = B t at hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    term_weight, weight_zero, weight_one, weight_two, Complex.ofReal_one, pow_zero,
    pow_one, mul_one] at hs
  rw [← hs]
  ring

private lemma norm_B_le (t : ℝ) : ‖B t‖ ≤ s := by
  have hh : HasSum (term S ((r : ℂ) * E t)) (B t) := S_sum t
  rw [← hh.tsum_eq]
  refine (norm_tsum_le_tsum_norm (S_abs_summable t)).trans_eq ?_
  have he (j : ℕ) : ‖term S ((r : ℂ) * E t) j‖ = weight j := by
    rw [term_weight, norm_mul, norm_pow, norm_E, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _)]
  change (∑' j, ‖term S ((r : ℂ) * E t) j‖) = s
  rw [show (fun j => ‖term S ((r : ℂ) * E t) j‖) = weight from funext he, weight_sum.tsum_eq]

private lemma pair_norm (t : ℝ) :
    ‖(r : ℂ) + (a₂ : ℂ) * E t‖ ≤ r + a₂ - d * (1 - Real.cos t) := by
  let N := ‖(r : ℂ) + (a₂ : ℂ) * E t‖
  have hN : N ^ 2 = (r + a₂) ^ 2 - 2 * r * a₂ * (1 - Real.cos t) := by
    unfold N
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm (r : ℂ),
      ← Complex.sq_norm ((a₂ : ℂ) * E t), norm_mul, norm_E, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos r_pos, abs_of_pos a₂_pos]
    simp [E, Complex.mul_re, Complex.exp_re, Complex.mul_im]
    ring
  have hL : 0 < r + a₂ := add_pos r_pos a₂_pos
  have hb : (r + a₂) * N ≤ (r + a₂) ^ 2 - r * a₂ * (1 - Real.cos t) := by
    nlinarith only [hN, sq_nonneg (r + a₂ - N)]
  change N ≤ _
  apply (mul_le_mul_iff_right₀ hL).mp
  calc
    _ ≤ (r + a₂) ^ 2 - r * a₂ * (1 - Real.cos t) := hb
    _ = _ := by unfold d; field_simp [hL.ne']

private lemma norm_G_le {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖G t‖ ≤ Real.exp (-c * t ^ 2) := by
  have hs : 0 < s - 1 := sub_pos.mpr s_gt_one
  have hB : ‖B t - 1‖ ≤ s - 1 - d * (1 - Real.cos t) := by
    rw [B_split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_E, one_mul]
    linarith [tail_norm t, pair_norm t]
  have hcos := Real.cos_le_one_sub_mul_cos_sq ht
  have hl := mul_le_mul_of_nonneg_left (show 2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos t by linarith)
    d_pos.le
  unfold G
  rw [norm_mul, norm_div, norm_E, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc
    _ ≤ (s - 1 - d * (1 - Real.cos t)) / (s - 1) := div_le_div_of_nonneg_right hB hs.le
    _ ≤ 1 - c * t ^ 2 := by
      apply (div_le_iff₀ hs).mpr
      have he : (1 - c * t ^ 2) * (s - 1) = s - 1 - d * (2 / Real.pi ^ 2 * t ^ 2) := by
        unfold c
        field_simp [hs.ne', Real.pi_pos.ne']
      rw [he]
      linarith only [hl]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (-c * t ^ 2)]

private def scale (n : ℕ) : ℝ := Real.sqrt n

private lemma scale_atTop : Tendsto scale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma rescale_tendsto (u : ℝ) :
    Tendsto (fun n => u / scale n) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_const_nhds (x := u)).mul (tendsto_inv_atTop_zero.comp scale_atTop)

private lemma rescale_sq (u : ℝ) (n : ℕ) : (u / scale n) ^ 2 = u ^ 2 / (n : ℝ) := by
  rw [div_pow, scale, Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma power_limit (u : ℝ) :
    Tendsto (fun n => G (u / scale n) ^ n) atTop
      (𝓝 (Complex.exp (-(v : ℂ) / 2 * (u : ℂ) ^ 2))) := by
  apply Complex.tendsto_pow_exp_of_isLittleO_sub_add_div
  have ht := G_taylor.comp_tendsto (rescale_tendsto u)
  have hb : (fun n : ℕ => (u / scale n) ^ 2) =O[atTop] (fun n => 1 / (n : ℂ)) := by
    refine IsBigO.of_bound (u ^ 2) (.of_forall fun n => ?_)
    rw [rescale_sq, Real.norm_eq_abs, norm_div, norm_one, Complex.norm_natCast,
      abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / (n : ℝ)), div_eq_mul_inv, one_div]
  have hp (n : ℕ) :
      1 - (v : ℂ) / 2 * ((u / scale n : ℝ) : ℂ) ^ 2 =
        1 + (-(v : ℂ) / 2 * (u : ℂ) ^ 2) / (n : ℂ) := by
    rw [← Complex.ofReal_pow, rescale_sq]
    push_cast
    ring
  simpa only [Function.comp_def, hp] using ht.trans_isBigO hb

private def integrand (n : ℕ) (t : ℝ) : ℂ := B t * G t ^ n

private def gaussian (u : ℝ) : ℂ := (s * Real.exp (-(v / 2) * u ^ 2) : ℝ)

private lemma scaled_limit (u : ℝ) :
    Tendsto (fun n => integrand n (u / scale n)) atTop (𝓝 (gaussian u)) := by
  have hB := (smooth_B.continuous.continuousAt (x := 0)).tendsto.comp (rescale_tendsto u)
  have hh := hB.mul (power_limit u)
  rw [B_zero] at hh
  have he : Complex.exp (-(v : ℂ) / 2 * (u : ℂ) ^ 2) =
      (Real.exp (-(v / 2) * u ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  simpa only [integrand, gaussian, he, Complex.ofReal_mul, Function.comp_apply] using hh

private lemma scaled_bound {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu : |u| ≤ Real.pi * scale n) :
    ‖integrand n (u / scale n)‖ ≤ s * Real.exp (-c * u ^ 2) := by
  have hs : 0 < scale n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have ht : |u / scale n| ≤ Real.pi := by
    rw [abs_div, abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr hu
  rw [integrand, norm_mul, norm_pow]
  calc
    _ ≤ s * Real.exp (-c * (u / scale n) ^ 2) ^ n :=
      mul_le_mul (norm_B_le _) (pow_le_pow_left₀ (norm_nonneg _) (norm_G_le ht) _) (by positivity)
        (by linarith [s_gt_one])
    _ = _ := by
      rw [← Real.exp_nat_mul, rescale_sq]
      congr 2
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [hn0]

-- The expanding-interval dominated convergence argument is adapted from oeis-a350249.
private lemma expanding_integral_tendsto
    (F : ℕ → ℝ → ℂ) (g : ℝ → ℂ) (R : ℕ → ℝ) (M : ℝ → ℝ)
    (hR : Tendsto R atTop atTop) (hc : ∀ n, Continuous (F n))
    (hg : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    (hM : Integrable M) (hM0 : ∀ x, 0 ≤ M x)
    (hb : ∀ᶠ n in atTop, ∀ x, |x| ≤ R n → ‖F n x‖ ≤ M x) :
    Tendsto (fun n => ∫ x in -R n..R n, F n x) atTop (𝓝 (∫ x, g x)) := by
  let J (n : ℕ) := (Icc (-R n) (R n)).indicator (F n)
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (J n) :=
    Eventually.of_forall fun n => (hc n).aestronglyMeasurable.indicator measurableSet_Icc
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x, ‖J n x‖ ≤ M x := by
    filter_upwards [hb] with n hn
    apply ae_of_all
    intro x
    by_cases hx : x ∈ Icc (-R n) (R n)
    · simpa [J, hx] using hn x (abs_le.mpr hx)
    · simpa [J, hx] using hM0 x
  have hlim : ∀ᵐ x, Tendsto (fun n => J n x) atTop (𝓝 (g x)) := by
    apply ae_of_all
    intro x
    apply (hg x).congr'
    filter_upwards [hR.eventually (eventually_ge_atTop |x|)] with n hn
    have hx : x ∈ Icc (-R n) (R n) := abs_le.mp hn
    simp [J, hx]
  have h := tendsto_integral_filter_of_dominated_convergence M hmeas hbound hM hlim
  apply h.congr'
  filter_upwards [hR.eventually (eventually_ge_atTop 0)] with n hn
  rw [intervalIntegral.integral_of_le (by linarith : -R n ≤ R n)]
  rw [← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]

private lemma gaussian_integral :
    (∫ u, gaussian u) = (s * Real.sqrt (Real.pi / (v / 2)) : ℝ) := by
  simp only [gaussian]
  rw [integral_complex_ofReal, integral_const_mul, integral_gaussian]

private lemma integral_limit :
    Tendsto (fun n => ∫ u in -(Real.pi * scale n)..Real.pi * scale n, integrand n (u / scale n))
      atTop (𝓝 ((s * Real.sqrt (Real.pi / (v / 2)) : ℝ) : ℂ)) := by
  rw [← gaussian_integral]
  refine expanding_integral_tendsto (fun n u => integrand n (u / scale n)) gaussian
    (fun n => Real.pi * scale n) (fun u => s * Real.exp (-c * u ^ 2))
    (Tendsto.const_mul_atTop Real.pi_pos scale_atTop) ?_ scaled_limit
    ((integrable_exp_neg_mul_sq c_pos).const_mul _) ?_ ?_
  · intro n
    unfold integrand
    have := smooth_B.continuous
    have := smooth_G.continuous
    fun_prop
  · intro u
    have hs : 0 < s := by linarith [s_gt_one]
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn u hu
    exact scaled_bound hn hu

private lemma integral_normalized (n : ℕ) :
    (∫ t in -Real.pi..Real.pi, integrand n t) =
      (2 * Real.pi : ℂ) * (h n : ℂ) * (r : ℂ) ^ (2 * n) / ((s : ℂ) - 1) ^ n := by
  have he (t : ℝ) : integrand n t =
      (((s : ℂ) - 1) ^ n)⁻¹ * (B t * (B t - 1) ^ n * E (-(2 * (n : ℝ)) * t)) := by
    have harg : (n : ℝ) * (-2 * t) = -(2 * (n : ℝ)) * t := by ring
    rw [integrand, G, mul_pow, div_pow, ← E_nat_mul, harg]
    ring
  simp only [he, intervalIntegral.integral_const_mul, diagonal_integral]
  ring

private lemma integral_rescaled {n : ℕ} (hn : 0 < n) :
    (∫ u in -(Real.pi * scale n)..Real.pi * scale n, integrand n (u / scale n)) =
      ((2 * Real.pi * ((h n : ℚ) : ℝ) * scale n / ((s - 1) / r ^ 2) ^ n : ℝ) : ℂ) := by
  have hns : scale n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast r_pos.ne'
  rw [intervalIntegral.integral_comp_div _ hns,
    show -(Real.pi * scale n) / scale n = -Real.pi by field_simp,
    show Real.pi * scale n / scale n = Real.pi by field_simp,
    integral_normalized, Complex.real_smul]
  push_cast
  rw [div_pow, pow_mul]
  field_simp [s_ne, hr]

private lemma limit_constant :
    s * Real.sqrt (Real.pi / (v / 2)) / (2 * Real.pi) = s / Real.sqrt (2 * Real.pi * v) := by
  have hπ := Real.pi_pos
  have hv := v_pos
  have hp : 0 < Real.sqrt (2 * Real.pi * v) := by positivity
  have hprod : Real.sqrt (Real.pi / (v / 2)) * Real.sqrt (2 * Real.pi * v) =
      2 * Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show Real.pi / (v / 2) * (2 * Real.pi * v) = (2 * Real.pi) ^ 2 by
      field_simp [hv.ne'], Real.sqrt_sq (by positivity)]
  apply (div_eq_div_iff (by positivity) hp.ne').mpr
  rw [mul_assoc, hprod]

theorem h2 :
    Tendsto (fun n : ℕ => ((h n : ℚ) : ℝ) * scale n / ((s - 1) / r ^ 2) ^ n)
      atTop (𝓝 (s / Real.sqrt (2 * Real.pi * v))) := by
  have hh := Complex.continuous_re.continuousAt.tendsto.comp integral_limit
  simp only [Complex.ofReal_re] at hh
  rw [← limit_constant]
  apply (hh.div_const (2 * Real.pi)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_def]
  rw [integral_rescaled hn, Complex.ofReal_re]
  field_simp [Real.pi_pos.ne']

end
end A292692H2

theorem OMA.solution : OMA.R_oeis_a292692_R1.H2 := A292692H2.h2
