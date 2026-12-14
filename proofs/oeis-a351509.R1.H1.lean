import OMAReductions.R_oeis_a351509_R1
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# The analytic germ of the OEIS A351509 square-root iteration

The exact quadratic error identity yields a locally uniform limit on the small
disk. Taylor coefficients commute with this limit and agree with the
stabilised coefficients in the landed reduction by minimumnz.

Source: Paul D. Hanna, OEIS A351509, https://oeis.org/A351509
Credit: AI agents by Baris Ari
-/

open Complex Filter Metric
open scoped Topology

namespace A351509Bridge

private def disk := ball (0 : ℂ) (1 / 8)

/-- The rescaled square-root iterates, starting from zero. -/
private noncomputable def q (z : ℂ) : ℕ → ℂ :=
  Nat.rec 0 (fun _ v => (1 + z * (v - 1)) ^ ((1 : ℂ) / 2))

/-- The exact discrepancy from the fixed point one. -/
private noncomputable def e (n : ℕ) (z : ℂ) : ℂ := 1 - q z n

/-- The radicand is in the right half-plane when the prior error is at most one. -/
private theorem rad_re {z u : ℂ} (hz : ‖z‖ < 1 / 8) (hu : ‖u‖ ≤ 1) :
    0 < (1 - z * u).re := by
  have h := re_le_norm (z * u)
  rw [norm_mul] at h
  have hm : ‖z‖ * ‖u‖ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) hu
  simp only [sub_re, one_re]
  linarith

/-- The principal square root squares back to the radicand, including at zero. -/
private theorem q_sq (z : ℂ) (n : ℕ) : q z (n + 1) ^ 2 = 1 - z * e n z := by
  change ((1 + z * (q z n - 1)) ^ ((1 : ℂ) / 2)) ^ (2 : ℕ) = _
  rw [← cpow_mul_nat]
  norm_num [e]
  ring

/-- The principal square root has nonnegative real part, so the denominator stays large. -/
private theorem denominator_bound (z : ℂ) (n : ℕ) : 1 ≤ ‖1 + q z (n + 1)‖ := by
  apply le_trans _ (re_le_norm _)
  rw [add_re, one_re, le_add_iff_nonneg_right]
  change 0 ≤ ((1 + z * (q z n - 1)) ^ ((1 : ℂ) / 2)).re
  rw [one_div, cpow_inv_two_re]
  exact Real.sqrt_nonneg _

/-- Factoring the difference of squares gives the next error exactly. -/
private theorem step_identity (z : ℂ) (n : ℕ) :
    e (n + 1) z * (1 + q z (n + 1)) = z * e n z := by
  have hs := q_sq z n
  unfold e at hs ⊢
  linear_combination -hs

/-- The regularising denominator never vanishes. -/
private theorem denominator_ne (z : ℂ) (n : ℕ) : 1 + q z (n + 1) ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (denominator_bound z n))

/-- The raw iteration errors decay geometrically across the small disk. -/
private theorem error_le (z : ℂ) (n : ℕ) :
    ‖e n z‖ ≤ ‖z‖ ^ n := by
  induction n with
  | zero => simp [e, q]
  | succ n ih =>
    calc
      _ ≤ ‖e (n + 1) z‖ * ‖1 + q z (n + 1)‖ :=
        le_mul_of_one_le_right (norm_nonneg _) (denominator_bound z n)
      _ = ‖z‖ * ‖e n z‖ := by rw [← norm_mul, step_identity, norm_mul]
      _ ≤ ‖z‖ ^ (n + 1) := by rw [pow_succ']; gcongr

/-- Recursing with the regular denominator removes the apparent pole at zero. -/
private noncomputable def W : ℕ → ℂ → ℂ
  | 0 => fun _ => 1
  | n + 1 => fun z => 2 * W n z / (1 + q z (n + 1))

/-- The regularised iteration equals the original rescaled error. -/
private theorem error_factor (z : ℂ) (n : ℕ) :
    e n z = (z / 2) ^ n * W n z := by
  induction n with
  | zero => simp [W, e, q]
  | succ n ih =>
    have hs := step_identity z n
    rw [ih] at hs
    simp only [W]
    rw [← mul_div_assoc, eq_div_iff (denominator_ne z n), hs, pow_succ]
    ring

/-- The normalised iteration has summable differences. -/
private theorem W_difference (z : ℂ) (n : ℕ) :
    W (n + 1) z - W n z = (z / 2) ^ (n + 1) * (W (n + 1) z) ^ 2 / 2 := by
  have hp : W (n + 1) z * (1 + q z (n + 1)) = 2 * W n z :=
    div_mul_cancel₀ _ (denominator_ne z n)
  have hq : q z (n + 1) = 1 - (z / 2) ^ (n + 1) * W (n + 1) z := by
    rw [← error_factor z]; simp [e]
  rw [hq] at hp
  linear_combination hp / 2

/-- The holomorphic iteration stays within the slit-plane branch. -/
private theorem q_diff (n : ℕ) : DifferentiableOn ℂ (fun z => q z n) disk := by
  have dc (c : ℂ) : DifferentiableOn ℂ (fun _ : ℂ => c) disk := differentiableOn_const c
  induction n with
  | zero => exact dc 0
  | succ n ih =>
    have h : DifferentiableOn ℂ (fun z => 1 - z * e n z) disk :=
      (dc 1).sub (differentiableOn_id.mul ((dc 1).sub ih))
    have hr : ∀ z ∈ disk, 1 - z * e n z ∈ slitPlane := by
      intro z hz
      have hz' : ‖z‖ < 1 / 8 := by simpa [disk, mem_ball_zero_iff] using hz
      exact mem_slitPlane_iff.mpr (.inl (rad_re hz' ((error_le z n).trans
        (pow_le_one₀ (norm_nonneg _) (by linarith)))))
    refine (h.cpow_const (c := (1 : ℂ) / 2) hr).congr fun z _ => ?_
    change (1 + z * (q z n - 1)) ^ ((1 : ℂ) / 2) = (1 - z * e n z) ^ ((1 : ℂ) / 2)
    congr 1
    dsimp [e]; ring

/-- Each regularised error is holomorphic on the small disk. -/
private theorem W_diff (n : ℕ) : DifferentiableOn ℂ (W n) disk := by
  have dc (c : ℂ) : DifferentiableOn ℂ (fun _ : ℂ => c) disk := differentiableOn_const c
  induction n with
  | zero => exact dc 1
  | succ n ih =>
    exact ((dc 2).mul ih).div ((dc 1).add (q_diff (n + 1)))
      (fun z _ => denominator_ne z n)

/-- A uniform geometric bound on the normalised increments. -/
private theorem increment_bound {z : ℂ} (hz : ‖z‖ < 1 / 8) (n : ℕ) :
    ‖W (n + 1) z - W n z‖ ≤ (1 / 4 : ℝ) ^ (n + 1) / 2 := by
  have hw (k : ℕ) : ‖W k z‖ ≤ (2 : ℝ) ^ k := by
    induction k with
    | zero => simp [W]
    | succ k ih =>
      simp only [W, norm_div, norm_mul, Complex.norm_ofNat, pow_succ']
      exact (div_le_self (by positivity) (denominator_bound z k)).trans (by gcongr)
  rw [W_difference, norm_div, norm_mul, norm_pow, norm_pow, norm_div,
    Complex.norm_ofNat]
  calc
    _ ≤ (‖z‖ / 2) ^ (n + 1) * ((2 : ℝ) ^ (n + 1)) ^ 2 / 2 := by gcongr; exact hw _
    _ = (2 * ‖z‖) ^ (n + 1) / 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
      congr 2
      ring
    _ ≤ _ := by gcongr; linarith

/-- The difference series gives the locally uniform limit of the regularised iterates. -/
private theorem W_limit : ∃ L : ℂ → ℂ, TendstoUniformlyOn W L atTop disk := by
  let b (n : ℕ) (z : ℂ) := W (n + 1) z - W n z
  let u (n : ℕ) : ℝ := (1 / 4) ^ (n + 1) / 2
  have hu : Summable u := by
    dsimp [u]
    simp only [pow_succ]
    exact ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).mul_right (1 / 4)).div_const 2
  have hb : ∀ n z, z ∈ disk → ‖b n z‖ ≤ u n := fun n z hz =>
    increment_bound (by simpa [disk, mem_ball_zero_iff] using hz) n
  have h := tendstoUniformlyOn_tsum_nat hu hb
  refine ⟨fun z => (∑' n, b n z) + 1, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn z hz
  have he (k : ℕ) : (∑ i ∈ Finset.range k, b i z) = W k z - 1 :=
    Finset.sum_range_sub (fun i => W i z) k
  specialize hn z hz
  rw [he n, dist_eq_norm] at hn
  rw [dist_eq_norm]
  convert hn using 2; ring

/-- Each positive-index square-root iterate is nonzero on the disk. -/
private theorem q_ne_zero {z : ℂ} (hz : z ∈ disk) {n : ℕ} (hn : 0 < n) : q z n ≠ 0 := by
  have hz' : ‖z‖ < 1 / 8 := by simpa [disk, mem_ball_zero_iff] using hz
  have he := (error_le z n).trans_lt (pow_lt_one₀ (norm_nonneg _) (by linarith) hn.ne')
  intro h
  simp [e, h] at he

/-- Every positive-index inverse-error iterate is holomorphic on the disk. -/
private theorem G_diff {n : ℕ} (hn : 0 < n) :
    DifferentiableOn ℂ (fun z => W n z / q z n) disk :=
  (W_diff n).div (q_diff n) fun _ hz => q_ne_zero hz hn

/-- The regularised inverse-error iterates converge locally uniformly. -/
private theorem G_limit : ∃ L : ℂ → ℂ, DifferentiableOn ℂ L disk ∧
    TendstoLocallyUniformlyOn (fun n z => W n z / q z n) L atTop disk := by
  obtain ⟨L, hL⟩ := W_limit
  have hLc := hL.continuousOn (Frequently.of_forall fun n => (W_diff n).continuousOn)
  have hq : TendstoUniformlyOn (fun n z => q z n) (fun _ => 1) atTop disk := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num)).eventually (gt_mem_nhds hε)
    filter_upwards [hp] with n hn z hz
    rw [dist_eq_norm]
    have hz' : ‖z‖ < 1 / 8 := by simpa [disk, mem_ball_zero_iff] using hz
    exact ((error_le z n).trans (pow_le_pow_left₀ (norm_nonneg _) hz'.le n)).trans_lt hn
  have hG := hL.tendstoLocallyUniformlyOn.div₀ hq.tendstoLocallyUniformlyOn
    hLc continuousOn_const (fun _ _ => one_ne_zero)
  have hGc : TendstoLocallyUniformlyOn (fun n z => W n z / q z n) L atTop disk := by
    change TendstoLocallyUniformlyOn (W / fun n z => q z n) L atTop disk
    rwa [show L / (fun _ : ℂ => (1 : ℂ)) = L by ext z; simp] at hG
  refine ⟨L, hGc.differentiableOn ?_ isOpen_ball, hGc⟩
  exact (eventually_gt_atTop (0 : ℕ)).mono fun n hn => G_diff hn

open PowerSeries hiding map

/-- The Taylor series at the origin, with standard factorial normalisation. -/
private noncomputable def T (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / n.factorial

/-- The Taylor series depends only on the germ at the origin. -/
private theorem Taylor_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) : T f = T g := by
  ext n
  simp only [T, coeff_mk, h.iteratedDeriv_eq]

/-- Leibniz's rule becomes the power-series product after factorial normalisation. -/
private theorem Taylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    T (fun z => f z * g z) = T f * T g := by
  ext n
  simp only [T, coeff_mk, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.sum_div]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hm := congrArg (fun k : ℕ => (k : ℂ)) (Nat.choose_mul_factorial_mul_factorial hid)
  push_cast at hm
  field_simp [Nat.factorial_ne_zero]
  linear_combination hm * iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0

/-- Taylor coefficients respect subtraction of analytic germs. -/
private theorem Taylor_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    T (fun z => f z - g z) = T f - T g := by
  ext n
  simp only [T, coeff_mk, map_sub]
  change iteratedDeriv n (f - g) 0 / _ = _
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, sub_div]

/-- The Taylor series of a constant is the corresponding constant series. -/
private theorem Taylor_const (c : ℂ) : T (fun _ => c) = C c := by
  ext n
  cases n <;> simp [T, iteratedDeriv_const]

/-- The series of a monomial is the matching formal power of X. -/
private theorem Taylor_monomial (m : ℕ) : T (fun z => z ^ m) = (X : PowerSeries ℂ) ^ m := by
  ext n
  rw [T, coeff_mk, iteratedDeriv_fun_pow_zero, coeff_X_pow]
  split <;> simp_all [eq_comm, Nat.factorial_ne_zero]

/-- The normalisation disk contains the Taylor centre. -/
private theorem origin_mem : (0 : ℂ) ∈ disk := by simp [disk]

/-- Each square-root iterate is analytic at the origin. -/
private theorem q_analytic (n : ℕ) : AnalyticAt ℂ (fun z => q z n) 0 :=
  (q_diff n).analyticAt (isOpen_ball.mem_nhds origin_mem)

/-- Every positive-index iterate takes value one at the origin. -/
private theorem q_origin (n : ℕ) : q 0 (n + 1) = 1 := by
  change (1 + (0 : ℂ) * (q 0 n - 1)) ^ ((1 : ℂ) / 2) = 1
  simp

/-- The Taylor series of each square root satisfies the exact quadratic recurrence. -/
private theorem q_Taylor_succ (n : ℕ) :
    T (fun z => q z (n + 1)) ^ 2 = 1 - X * (1 - T (fun z => q z n)) := by
  have eq : (fun z => q z (n + 1) ^ 2) = (fun z => 1 - z * (1 - q z n)) :=
    funext (fun z => q_sq z n)
  simp only [pow_two] at eq ⊢
  rw [← Taylor_mul (q_analytic (n + 1)) (q_analytic (n + 1)), eq]
  have T_id : T (fun z => z) = X := by simpa using Taylor_monomial 1
  have ha : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  have hb : AnalyticAt ℂ (fun z => (1 : ℂ) - q z n) 0 := analyticAt_const.sub (q_analytic n)
  have hc : AnalyticAt ℂ (fun z => z * (1 - q z n)) 0 := ha.mul hb
  rw [Taylor_sub analyticAt_const hc, Taylor_mul ha hb, Taylor_sub analyticAt_const (q_analytic n),
    Taylor_const, T_id, map_one]

/-- Two formal square roots with constant term one coincide. -/
private theorem root_unique {p r : PowerSeries ℂ} (hp : constantCoeff p = 1)
    (hr : constantCoeff r = 1) (h : p ^ 2 = r ^ 2) : p = r := by
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right fun he => ?_
  have bad := congrArg (constantCoeff (R := ℂ)) he
  norm_num [hp, hr] at bad

/-- The constant coefficient of the Taylor series is its value at zero. -/
private theorem coeff_T_zero (f : ℂ → ℂ) : constantCoeff (T f) = f 0 := by
  simp [T, ← coeff_zero_eq_constantCoeff_apply]

/-- The Taylor series of the reciprocal is a multiplicative inverse. -/
private theorem Taylor_inverse {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0) :
    T (fun z => (f z)⁻¹) * T f = 1 := by
  have hi : AnalyticAt ℂ (fun z => (f z)⁻¹) 0 := hf.inv hn
  rw [← Taylor_mul hi hf, ← map_one C, ← Taylor_const]
  apply Taylor_congr
  filter_upwards [hf.continuousAt.eventually_ne hn] with z hz
  exact inv_mul_cancel₀ hz

/-- Cast to the complex numbers and substitute a quarter of the variable. -/
private noncomputable def F : PowerSeries ℚ →+* PowerSeries ℂ :=
  (rescale (1 / 4 : ℂ)).comp (PowerSeries.map (Rat.castHom ℂ))

/-- Rescaling by one fourth sends the source variable 4X to X. -/
private theorem mapped_four_X : F (4 * X) = X := by
  change (rescale (1 / 4 : ℂ)) ((PowerSeries.map (Rat.castHom ℂ)) (4 * X)) = X
  simp only [map_mul, map_ofNat, PowerSeries.map_X, rescale_X]
  rw [← mul_assoc, show (4 : PowerSeries ℂ) = C 4 from (map_ofNat C 4).symm, ← map_mul]
  norm_num

/-- Coefficient transport preserves the constant term up to the scalar cast. -/
private theorem F_constant (g : PowerSeries ℚ) :
    constantCoeff (F g) = ((constantCoeff g : ℚ) : ℂ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  simp only [F, RingHom.comp_apply, coeff_rescale, coeff_map, pow_zero, one_mul]
  rfl

/-- Every positive-index catalogue iterate has constant term one. -/
private theorem P_constant (P : ℕ → PowerSeries ℚ) (hP : OMA.S_oeis_a351509.IsP P) (j : ℕ) :
    constantCoeff (P (j + 1)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  cases j with
  | zero => exact hP.1.1
  | succ j => exact (hP.2 (j + 1) (by omega)).1

/-- The formal square-root recurrence matches the analytic recurrence after rescaling. -/
private theorem q_matches (P : ℕ → PowerSeries ℚ) (hP : OMA.S_oeis_a351509.IsP P) (n : ℕ) :
    T (fun z => q z (n + 1)) = F ((P (n + 1))⁻¹) := by
  let a (j : ℕ) := if j = 0 then (0 : PowerSeries ℚ) else (P j)⁻¹
  have unit (j : ℕ) : ((P (j + 1))⁻¹ : PowerSeries ℚ) * P (j + 1) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [P_constant P hP])
  have hs (j : ℕ) : ((P (j + 1))⁻¹ : PowerSeries ℚ) ^ 2 = 1 - 4 * X * (1 - a j) := by
    have hmul : P (j + 1) ^ 2 * (1 - 4 * X * (1 - a j)) = 1 := by
      cases j with
      | zero => simpa [a] using hP.1.2
      | succ j =>
          have h := (hP.2 (j + 1) (by omega)).2
          simp only [a, Nat.add_one_ne_zero, if_false]
          convert h using 2; ring
    have e := congrArg (fun v => (((P (j + 1))⁻¹ : PowerSeries ℚ) ^ 2) * v) hmul
    rw [← mul_assoc, ← mul_pow, unit, one_pow, one_mul, mul_one] at e
    exact e.symm
  have match_all (j : ℕ) : T (fun z => q z j) = F (a j) := by
    induction j with
    | zero => simpa [q, a] using Taylor_const 0
    | succ j ih =>
      simp only [a, Nat.add_one_ne_zero, if_false]
      apply root_unique (by rw [coeff_T_zero, q_origin]) (by simp [F_constant, P_constant P hP])
      rw [q_Taylor_succ, ih, ← map_pow, hs, map_sub, map_one, map_mul, mapped_four_X,
        map_sub, map_one]
  simpa [a] using match_all (n + 1)

/-- Reciprocating identifies the analytic germ with the catalogue series. -/
private theorem p_matches (P : ℕ → PowerSeries ℚ) (hP : OMA.S_oeis_a351509.IsP P)
    (n : ℕ) : T (fun z => (q z (n + 1))⁻¹) = F (P (n + 1)) := by
  have h := Taylor_inverse (q_analytic (n + 1)) (by rw [q_origin]; exact one_ne_zero)
  have hu := congrArg F (PowerSeries.inv_mul_cancel (P (n + 1)) (by simp [P_constant P hP]))
  simp only [map_mul, map_one] at hu
  rw [q_matches P hP] at h
  exact left_inv_eq_right_inv h hu

/-- Normalisation shifts the degree and rescales the catalogue coefficient. -/
private theorem G_matches (P : ℕ → PowerSeries ℚ) (hP : OMA.S_oeis_a351509.IsP P)
    (n m : ℕ) :
    coeff m (T (fun z => W (n + 1) z / q z (n + 1))) =
      (((coeff (m + (n + 1)) (P (n + 1)) / 2 ^ (n + 1) : ℚ) : ℂ)) / (4 : ℂ)^m := by
  let k := n + 1
  let g (z : ℂ) := W k z / q z k
  have hn : 0 < k := Nat.succ_pos _
  have hf : AnalyticAt ℂ g 0 := (G_diff hn).analyticAt (isOpen_ball.mem_nhds origin_mem)
  have eq : (fun z => (q z k)⁻¹ - 1) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => (1 / 2 : ℂ)^k * (z^k * g z)) := by
    filter_upwards [isOpen_ball.mem_nhds origin_mem] with z hz
    have hnz := q_ne_zero hz hn
    have he := error_factor z k
    unfold e at he
    dsimp [g]
    rw [show (q z k)⁻¹ - 1 = (1 - q z k) / q z k by field_simp]
    rw [he, show z / 2 = (1 / 2 : ℂ) * z by ring, mul_pow]
    ring
  have h : F (P k) - 1 = C ((1 / 2 : ℂ)^k) * (X^k * T g) := by
    have ha : AnalyticAt ℂ (fun z => (q z k)⁻¹) 0 :=
      (q_analytic k).inv (q_ne_zero origin_mem hn)
    have hpow : AnalyticAt ℂ (fun z : ℂ => z^k) 0 := by fun_prop
    have hprod : AnalyticAt ℂ (fun z => z^k * g z) 0 := hpow.mul hf
    rw [← p_matches P hP n, ← map_one C, ← Taylor_const,
      ← Taylor_sub ha analyticAt_const, Taylor_congr eq, Taylor_mul analyticAt_const hprod,
      Taylor_const, Taylor_mul hpow hf, Taylor_monomial]
  have hcoef := congrArg (coeff (m + k)) h
  rw [map_sub, coeff_one, if_neg (by omega : m + k ≠ 0), sub_zero, coeff_C_mul,
    coeff_X_pow_mul] at hcoef
  change coeff m (T g) = _
  rw [show coeff (m + k) (F (P k)) = (1 / 4 : ℂ) ^ (m + k) *
      ((coeff (m + k) (P k) : ℚ) : ℂ) by simp [F, coeff_rescale, coeff_map], pow_add] at hcoef
  push_cast
  have hm : (4 : ℂ)^k = (2 : ℂ)^k * (2 : ℂ)^k := by rw [← mul_pow]; norm_num
  simp only [one_div, inv_pow, hm] at hcoef
  change coeff m (T g) = ((coeff (m + k) (P k) : ℚ) : ℂ) / (2 : ℂ)^k / (4 : ℂ)^m
  field_simp at hcoef ⊢
  linear_combination -hcoef

/-- Local uniform convergence of holomorphic functions passes to Taylor coefficients. -/
private theorem coefficient_limit {G : ℕ → ℂ → ℂ} {L : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn G L atTop disk)
    (ha : ∀ᶠ n in atTop, DifferentiableOn ℂ (G n) disk) (m : ℕ) :
    Tendsto (fun n => coeff m (T (G n))) atTop (𝓝 (coeff m (T L))) := by
  have H (j : ℕ) :
      TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (G n)) (iteratedDeriv j L) atTop disk ∧
      ∀ᶠ n in atTop, AnalyticOnNhd ℂ (iteratedDeriv j (G n)) disk := by
    induction j with
    | zero => simpa using And.intro h (ha.mono fun n hn => hn.analyticOnNhd isOpen_ball)
    | succ j ih =>
      simp_rw [iteratedDeriv_succ]
      exact ⟨ih.1.deriv (ih.2.mono fun n hn => hn.differentiableOn) isOpen_ball,
        ih.2.mono fun n hn => hn.deriv⟩
  simpa [T] using ((H m).1.tendsto_at origin_mem).div_const (m.factorial : ℂ)

/-- Locally uniform convergence identifies the analytic germ with the stabilised coefficients. -/
private theorem checked_bridge : OMA.R_oeis_a351509_R1.H1 := by
  intro P hP t ht0 ht
  have htD : t ∈ disk := by simpa [disk, mem_ball_zero_iff] using ht
  obtain ⟨L, hLd, hGl⟩ := G_limit
  have hGd := (eventually_gt_atTop (0 : ℕ)).mono fun n hn => G_diff hn
  obtain ⟨b, hb⟩ := OMA.R_oeis_a351509_R1.actual_stabilization P hP
  have hc (m : ℕ) : coeff m (T L) = (b m : ℂ) / (4 : ℂ)^m := by
    apply tendsto_nhds_unique (coefficient_limit hGl hGd m)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop m] with k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change (b m : ℂ) / (4 : ℂ)^m = coeff m (T (fun z => W (n + 1) z / q z (n + 1)))
    rw [G_matches P hP, hb m (n + 1) hk]
  refine ⟨L t, ?_, ?_⟩
  · refine (hasSum_taylorSeries_on_ball hLd htD).congr_fun fun m => ?_
    have hm := hc m
    rw [← hb m (m + 1) (Nat.lt_succ_self _)] at hm
    simp only [T, coeff_mk] at hm
    simp only [sub_zero, smul_eq_mul]
    rw [← hm]
    ring
  · apply (hGl.tendsto_at htD).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hq := q_ne_zero htD hk
    have htz : t ≠ 0 := norm_pos_iff.mp ht0
    have hf := error_factor t k
    dsimp [e] at hf
    change W k t / q t k = ((q t k)⁻¹ - 1) / (t/2)^k
    rw [show (q t k)⁻¹ - 1 = (1 - q t k) / q t k by field_simp, hf]
    have hp : (t / 2)^k ≠ 0 := pow_ne_zero _ (div_ne_zero htz (by norm_num))
    field_simp [hq, hp]

end A351509Bridge

/-- OEIS A351509's stabilised coefficients define the local analytic limit. -/
theorem OMA.solution : OMA.R_oeis_a351509_R1.H1 := A351509Bridge.checked_bridge
