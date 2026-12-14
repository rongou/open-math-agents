import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1.H3 (Gamma numerics in degrees
8 and 9): with `x = 1/n`, `U_n - J_n < 72713/100000` for `n = 8` and `< 7295/10000` for `n = 9`,
where `U_n = 2π - 2π Γ(-x)/Γ((1-x)/2)²` and `J_n = 2^x √π Γ(x/2)/Γ((1+x)/2)`.

Both constants are Beta integrals: `U_n = 2π + 2π n / B(b, b)` with `b = (1-x)/2` (from
`Γ(1-x) = -x Γ(-x)`), and `J_n = 2π n / B(c, c)` with `c = (1+x)/2` (from Legendre's duplication
formula and `Γ(1+x) = x Γ(x)`). The diagonal Beta integrals `B(s, s)` are enclosed by Zhang's
half-interval hypergeometric series (`EHP.realBetaIntegral_diagonal_bounds`, 20 terms plus the
geometric tail), whose numerical bounds are those of `EHP.octic_universal_gap` and
`EHP.nonic_universal_gap`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H3

open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

noncomputable section

def realBetaIntegral (s t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (t - 1)

theorem beta_kernel_ofReal (s t x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ ((t : ℂ) - 1) =
      ((x ^ (s - 1) * (1 - x) ^ (t - 1) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.1,
    ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2), Complex.ofReal_mul]

theorem realBetaIntegral_convergent (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    IntervalIntegrable (fun x : ℝ => x ^ (s - 1) * (1 - x) ^ (t - 1)) volume 0 1 := by
  have H := Complex.betaIntegral_convergent (u := (s : ℂ)) (v := (t : ℂ)) hs ht
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  apply H.1.re.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [beta_kernel_ofReal s t x ⟨hx.1.le, hx.2⟩]
  rfl

theorem realBetaIntegral_complex (s t : ℝ) :
    Complex.betaIntegral (s : ℂ) (t : ℂ) = (realBetaIntegral s t : ℂ) := by
  rw [realBetaIntegral, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  exact intervalIntegral.integral_congr fun x hx =>
    beta_kernel_ofReal s t x (by simpa only [uIcc_of_le zero_le_one] using hx)

theorem realBetaIntegral_eq_gamma (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    realBetaIntegral s t = Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) := by
  apply Complex.ofReal_injective
  rw [← realBetaIntegral_complex, Complex.betaIntegral_eq_Gamma_mul_div _ _ hs ht]
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.Gamma_ofReal]

theorem realBetaIntegral_pos (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    0 < realBetaIntegral s t := by
  rw [realBetaIntegral_eq_gamma s t hs ht]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))
    (Real.Gamma_pos_of_pos (add_pos hs ht))

theorem realBetaIntegral_add_one_left (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    realBetaIntegral (s + 1) t = s / (s + t) * realBetaIntegral s t := by
  rw [realBetaIntegral_eq_gamma (s + 1) t (by linarith) ht,
    realBetaIntegral_eq_gamma s t hs ht,
    show s + 1 + t = (s + t) + 1 by ring,
    Real.Gamma_add_one hs.ne', Real.Gamma_add_one (add_pos hs ht).ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem realBetaIntegral_add_nat (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (k : ℕ) :
    realBetaIntegral (s + k) t =
      (ascPochhammer ℝ k).eval s / (ascPochhammer ℝ k).eval (s + t) * realBetaIntegral s t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      realBetaIntegral_add_one_left (s + k) t (by positivity) ht, ih,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have h₁ : s + (k : ℝ) + t ≠ 0 := by positivity
    have h₂ : s + t + (k : ℝ) ≠ 0 := by positivity
    have h₃ := (ascPochhammer_pos k (s + t) (add_pos hs ht)).ne'
    field_simp
    ring

theorem realBetaIntegral_unit_sum_moment (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (k : ℕ) :
    realBetaIntegral (a + k) (1 - a) =
      (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) * realBetaIntegral a (1 - a) := by
  rw [realBetaIntegral_add_nat a (1 - a) ha (by linarith) k]
  simp only [add_sub_cancel, ascPochhammer_eval_one]

theorem choose_shift_eq_pochhammer (a : ℝ) (k : ℕ) :
    Ring.choose (a + k - 1) k = (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) := by
  rw [← Ring.multichoose_eq]
  apply (eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0)).mpr
  have H := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a k
  simpa only [nsmul_eq_mul, ascPochhammer_smeval_cast, ascPochhammer_smeval_eq_eval, mul_comm] using H

theorem hasSum_pochhammer_rpow (a u : ℝ) (hu : |u| < 1) :
    HasSum (fun k : ℕ => (ascPochhammer ℝ k).eval a / (k.factorial : ℝ) * u ^ k)
      (1 / (1 - u) ^ a) := by
  have H := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum
    (show u ∈ Metric.eball (0 : ℝ) 1 from by simpa [enorm_eq_nnnorm] using! hu)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    choose_shift_eq_pochhammer, zero_add] using H

def pochhammerCoefficient (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / (k.factorial : ℝ)

theorem pochhammerCoefficient_pos (a : ℝ) (ha : 0 < a) (k : ℕ) :
    0 < pochhammerCoefficient a k :=
  div_pos (ascPochhammer_pos k a ha) (by positivity)


theorem pochhammerCoefficient_succ (a : ℝ) (k : ℕ) :
    pochhammerCoefficient a (k + 1) = pochhammerCoefficient a k * (a + k) / (k + 1) := by
  unfold pochhammerCoefficient
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

theorem pochhammerCoefficient_le_one (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (k : ℕ) :
    pochhammerCoefficient a k ≤ 1 := by
  induction k with
  | zero => simp [pochhammerCoefficient]
  | succ k ih =>
    rw [pochhammerCoefficient_succ]
    apply (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by linarith)

def betaHalfTerm (s : ℝ) (k : ℕ) : ℝ :=
  pochhammerCoefficient (1 - s) k * (1 / 2 : ℝ) ^ k / (s + k)

theorem betaHalfTerm_nonneg (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (k : ℕ) :
    0 ≤ betaHalfTerm s k := by
  unfold betaHalfTerm
  exact div_nonneg (mul_nonneg (pochhammerCoefficient_pos _ (by linarith) k).le
    (pow_nonneg (by norm_num) k)) (by positivity)

theorem betaHalfTerm_le_geometric (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (k : ℕ) :
    betaHalfTerm s k ≤ (1 / 2 : ℝ) ^ k / s := by
  unfold betaHalfTerm
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pochhammerCoefficient_le_one _ (by linarith) (by linarith) k)
    (pow_nonneg (by norm_num) k)) (by positivity)).trans
  simp only [one_mul]
  exact div_le_div_of_nonneg_left (pow_nonneg (by norm_num) k) hs (le_add_of_nonneg_right (Nat.cast_nonneg k))

theorem summable_betaHalfTerm (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Summable (betaHalfTerm s) := by
  apply Summable.of_nonneg_of_le (betaHalfTerm_nonneg s hs hs1)
    (betaHalfTerm_le_geometric s hs hs1)
  exact (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.div_const s

theorem lintegral_rpow_zero_Ioc (q s : ℝ) (hq : 0 < q) (hs : 0 < s) :
    (∫⁻ t in Ioc (0 : ℝ) q, ENNReal.ofReal (t ^ (s - 1))) =
      ENNReal.ofReal (q ^ s / s) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (s - 1)) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _)]
  rw [← intervalIntegral.integral_of_le hq.le,
    integral_rpow (Or.inl (by linarith : -1 < s - 1))]
  simp only [sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]

theorem beta_half_integrand_series (s t : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (t ^ (s - 1) * (1 - t) ^ (s - 1)) =
      ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) := by
  have H := (hasSum_pochhammer_rpow (1 - s) t (by rw [abs_of_pos ht.1]; linarith [ht.2])).mul_left
    (t ^ (s - 1))
  have he (k : ℕ) : t ^ (s - 1) *
      ((ascPochhammer ℝ k).eval (1 - s) / (k.factorial : ℝ) * t ^ k) =
      pochhammerCoefficient (1 - s) k * t ^ (s + k - 1) := by
    rw [show s + (k : ℝ) - 1 = (s - 1) + k by ring, Real.rpow_add ht.1,
      Real.rpow_natCast]
    unfold pochhammerCoefficient
    ring
  have hr : 1 / (1 - t) ^ (1 - s) = (1 - t) ^ (s - 1) := by
    rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg (by linarith [ht.2])]
    exact one_div _
  have H' : HasSum (fun k : ℕ => pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))
      (t ^ (s - 1) * (1 - t) ^ (s - 1)) := by simpa only [he, hr] using H
  rw [← H'.tsum_eq]
  apply ENNReal.ofReal_tsum_of_nonneg _ H'.summable
  intro k
  exact mul_nonneg (pochhammerCoefficient_pos _ (by linarith) k).le (Real.rpow_nonneg ht.1.le _)

theorem lintegral_beta_half_series (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ (s - 1) * (1 - t) ^ (s - 1))) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ s * ∑' k : ℕ, betaHalfTerm s k) := by
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ∑' k : ℕ, ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => beta_half_integrand_series s t hs hs1 ht
    _ = ∑' k : ℕ, ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1)) := by
      apply lintegral_tsum
      intro k
      have hm : Measurable (fun t : ℝ => ENNReal.ofReal
        (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))) := by fun_prop
      exact hm.aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ s * betaHalfTerm s k) := by
      apply tsum_congr
      intro k
      rw [show (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient (1 - s) k * t ^ (s + k - 1))) =
        (fun t : ℝ => ENNReal.ofReal (pochhammerCoefficient (1 - s) k) *
          ENNReal.ofReal (t ^ (s + k - 1))) by
        funext t; exact ENNReal.ofReal_mul (pochhammerCoefficient_pos _ (by linarith) k).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_rpow_zero_Ioc (1 / 2) (s + k) (by norm_num) (by positivity),
        ← ENNReal.ofReal_mul (pochhammerCoefficient_pos _ (by linarith) k).le,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast]
      congr 1
      unfold betaHalfTerm
      ring
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (betaHalfTerm_nonneg s hs hs1 k))
      ((summable_betaHalfTerm s hs hs1).mul_left _)).symm.trans (by
        rw [tsum_mul_left])

theorem realBetaIntegral_diagonal_half (s : ℝ) (hs : 0 < s) :
    realBetaIntegral s s =
      2 * ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
  have hi := realBetaIntegral_convergent s s hs hs
  have hmid : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by norm_num
  obtain ⟨hi₁, hi₂⟩ := (IntervalIntegrable.trans_iff hmid).mp hi
  have hsym : (∫ t in (1 / 2 : ℝ)..1, t ^ (s - 1) * (1 - t) ^ (s - 1)) =
      ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
    have H := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => t ^ (s - 1) * (1 - t) ^ (s - 1)) (a := (0 : ℝ)) (b := 1 / 2) 1
    norm_num only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at H
    rw [← H]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show 1 - (1 - t) = t by ring, mul_comm]
  unfold realBetaIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hsym]
  ring

theorem realBetaIntegral_diagonal_series (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    realBetaIntegral s s =
      2 * (1 / 2 : ℝ) ^ s * ∑' k : ℕ, betaHalfTerm s k := by
  rw [realBetaIntegral_diagonal_half s hs]
  have hi := ((IntervalIntegrable.trans_iff
    (show (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 by norm_num)).mp (realBetaIntegral_convergent s s hs hs)).1
  have H := lintegral_beta_half_series s hs hs1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (1 / 2))]
      (fun t : ℝ => t ^ (s - 1) * (1 - t) ^ (s - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at H
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), t ^ (s - 1) * (1 - t) ^ (s - 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact integral_nonneg_of_ae hn
  have he := (ENNReal.ofReal_eq_ofReal_iff hnonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (tsum_nonneg (betaHalfTerm_nonneg s hs hs1)))).mp H
  rw [he]
  ring

def betaHalfPartial (s : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, betaHalfTerm s k

theorem betaHalfPartial_le (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    betaHalfPartial s N ≤ ∑' k : ℕ, betaHalfTerm s k :=
  (summable_betaHalfTerm s hs hs1).sum_le_tsum _ (fun k _ => betaHalfTerm_nonneg s hs hs1 k)

theorem betaHalfSeries_le (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    (∑' k : ℕ, betaHalfTerm s k) ≤ betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s := by
  have ht (k : ℕ) : betaHalfTerm s (k + N) ≤ ((1 / 2 : ℝ) ^ N / s) * (1 / 2 : ℝ) ^ k := by
    apply (betaHalfTerm_le_geometric s hs hs1 (k + N)).trans_eq
    rw [pow_add]
    ring
  have hsumm : Summable (fun k : ℕ => betaHalfTerm s (k + N)) :=
    (summable_nat_add_iff N).mpr (summable_betaHalfTerm s hs hs1)
  have hgeom := (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
    ((1 / 2 : ℝ) ^ N / s)
  have htail := hsumm.tsum_le_tsum ht hgeom.summable
  rw [hgeom.tsum_eq] at htail
  have hsplit := (summable_betaHalfTerm s hs hs1).sum_add_tsum_nat_add N
  dsimp only [betaHalfPartial]
  rw [← hsplit]
  have he : ((1 / 2 : ℝ) ^ N / s) * (1 - 1 / 2)⁻¹ = 2 * (1 / 2 : ℝ) ^ N / s := by ring
  rw [he] at htail
  exact add_le_add le_rfl htail

theorem realBetaIntegral_diagonal_bounds (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    2 * (1 / 2 : ℝ) ^ s * betaHalfPartial s N ≤ realBetaIntegral s s ∧
    realBetaIntegral s s ≤ 2 * (1 / 2 : ℝ) ^ s *
      (betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s) := by
  rw [realBetaIntegral_diagonal_series s hs hs1]
  constructor
  · exact mul_le_mul_of_nonneg_left (betaHalfPartial_le s hs hs1 N) (by positivity)
  · exact mul_le_mul_of_nonneg_left (betaHalfSeries_le s hs hs1 N) (by positivity)

set_option maxHeartbeats 1200000 in
private theorem octic_beta_lower :
    (376253741/100000000 : ℝ) ≤ realBetaIntegral (7/16) (7/16) := by
  have hp : (2*(1/2 : ℝ)^(7/16 : ℝ))^16 = 512 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(7/16 : ℝ)) 16,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : (73841307/50000000 : ℝ) ≤ 2*(1/2 : ℝ)^(7/16 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=16) (by decide) (by positivity)
    rw [hp]
    norm_num
  have hpart : (254771859/100000000 : ℝ) ≤ betaHalfPartial (7/16) 20 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hh := (mul_le_mul hfac hpart (by norm_num) (by positivity)).trans
    (realBetaIntegral_diagonal_bounds (7/16) (by norm_num) (by norm_num) 20).1
  linarith only [hh]

set_option maxHeartbeats 1200000 in
private theorem octic_beta_upper :
    realBetaIntegral (9/16) (9/16) ≤ (132868357/50000000 : ℝ) := by
  have hp : (2*(1/2 : ℝ)^(9/16 : ℝ))^16 = 128 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(9/16 : ℝ)) 16,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : 2*(1/2 : ℝ)^(9/16 : ℝ) ≤ (27085111/20000000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=16) (by decide) (by norm_num)
    rw [hp]
    norm_num
  have hpart : betaHalfPartial (9/16) 20 + 2*(1/2 : ℝ)^20/(9/16) ≤
      (196223463/100000000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hnon : 0 ≤ betaHalfPartial (9/16) 20 + 2*(1/2 : ℝ)^20/(9/16) :=
    add_nonneg (Finset.sum_nonneg (fun k _ =>
      betaHalfTerm_nonneg (9/16) (by norm_num) (by norm_num) k)) (by positivity)
  have hh := (realBetaIntegral_diagonal_bounds (9/16) (by norm_num) (by norm_num) 20).2.trans
    (mul_le_mul hfac hpart hnon (by norm_num))
  linarith only [hh]


set_option maxHeartbeats 1200000 in
private theorem nonic_beta_lower :
    (36850769/10000000 : ℝ) ≤ realBetaIntegral (4/9) (4/9) := by
  have hp : (2*(1/2 : ℝ)^(4/9 : ℝ))^9 = 32 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(4/9 : ℝ)) 9,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : (114823/78125 : ℝ) ≤ 2*(1/2 : ℝ)^(4/9 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by positivity)
    rw [hp]
    norm_num
  have hpart : (25073081/10000000 : ℝ) ≤ betaHalfPartial (4/9) 20 := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hh := (mul_le_mul hfac hpart (by norm_num) (by positivity)).trans
    (realBetaIntegral_diagonal_bounds (4/9) (by norm_num) (by norm_num) 20).1
  linarith only [hh]

set_option maxHeartbeats 1200000 in
private theorem nonic_beta_upper :
    realBetaIntegral (5/9) (5/9) ≤ (13528989/5000000 : ℝ) := by
  have hp : (2*(1/2 : ℝ)^(5/9 : ℝ))^9 = 16 := by
    rw [mul_pow, ←Real.rpow_natCast ((1/2 : ℝ)^(5/9 : ℝ)) 9,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_natCast]
  have hfac : 2*(1/2 : ℝ)^(5/9 : ℝ) ≤ (13607901/10000000 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by norm_num)
    rw [hp]
    norm_num
  have hpart : betaHalfPartial (5/9) 20 + 2*(1/2 : ℝ)^20/(5/9) ≤
      (994201/500000 : ℝ) := by
    norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]
  have hnon : 0 ≤ betaHalfPartial (5/9) 20 + 2*(1/2 : ℝ)^20/(5/9) :=
    add_nonneg (Finset.sum_nonneg (fun k _ =>
      betaHalfTerm_nonneg (5/9) (by norm_num) (by norm_num) k)) (by positivity)
  have hh := (realBetaIntegral_diagonal_bounds (5/9) (by norm_num) (by norm_num) 20).2.trans
    (mul_le_mul hfac hpart hnon (by norm_num))
  linarith only [hh]


/-- `U_n = 2π + 2π n / B(b, b)` with `b = (1 - 1/n)/2`. -/
private theorem universal_eq_beta (n : ℕ) (hn : 2 ≤ n) :
    2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 =
      2 * Real.pi + 2 * Real.pi * (n : ℝ) /
        realBetaIntegral ((1 - 1 / (n : ℝ)) / 2) ((1 - 1 / (n : ℝ)) / 2) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hx0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) < 1 := by rw [div_lt_one hn0]; linarith
  have hb : (0 : ℝ) < (1 - 1 / (n : ℝ)) / 2 := by linarith
  rw [realBetaIntegral_eq_gamma _ _ hb hb, show (1 - 1 / (n : ℝ)) / 2 + (1 - 1 / (n : ℝ)) / 2 =
    1 - 1 / (n : ℝ) by ring]
  have hrec : Real.Gamma (1 - 1 / (n : ℝ)) = -(1 / (n : ℝ)) * Real.Gamma (-(1 / (n : ℝ))) := by
    have := Real.Gamma_add_one (show -(1 / (n : ℝ)) ≠ 0 by linarith)
    rwa [show -(1 / (n : ℝ)) + 1 = 1 - 1 / (n : ℝ) by ring] at this
  have hG1 : 0 < Real.Gamma (1 - 1 / (n : ℝ)) := Real.Gamma_pos_of_pos (by linarith)
  have hGb : 0 < Real.Gamma ((1 - 1 / (n : ℝ)) / 2) := Real.Gamma_pos_of_pos hb
  have hneg : Real.Gamma (-(1 / (n : ℝ))) = -(n : ℝ) * Real.Gamma (1 - 1 / (n : ℝ)) := by
    rw [hrec]; field_simp
  rw [hneg]
  field_simp
  ring

/-- `J_n = 2π n / B(c, c)` with `c = (1 + 1/n)/2` (Legendre's duplication formula). -/
private theorem model_eq_beta (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2) =
      2 * Real.pi * (n : ℝ) /
        realBetaIntegral ((1 + 1 / (n : ℝ)) / 2) ((1 + 1 / (n : ℝ)) / 2) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  set x : ℝ := 1 / (n : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hc : 0 < (1 + x) / 2 := by linarith
  have hxn : x * (n : ℝ) = 1 := one_div_mul_cancel hn0.ne'
  rw [realBetaIntegral_eq_gamma _ _ hc hc, show (1 + x) / 2 + (1 + x) / 2 = x + 1 by ring,
    Real.Gamma_add_one hx0.ne']
  have hleg := Real.Gamma_mul_Gamma_add_half (x / 2)
  rw [show 2 * (x / 2) = x by ring, show x / 2 + 1 / 2 = (1 + x) / 2 by ring] at hleg
  have hhalf : 1 / (2 * (n : ℝ)) = x / 2 := by rw [hx]; field_simp
  rw [hhalf]
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
  have hGc : 0 < Real.Gamma ((1 + x) / 2) := Real.Gamma_pos_of_pos hc
  have hGh : 0 < Real.Gamma (x / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2x : (2 : ℝ) ^ (1 - x) * 2 ^ x = 2 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have h2p : (0 : ℝ) < 2 ^ (1 - x) := Real.rpow_pos_of_pos two_pos _
  have hnx : (n : ℝ) = 1 / x := by rw [hx]; field_simp
  rw [hnx]
  field_simp
  have hlegs : Real.Gamma x * 2 ^ (1 - x) * Real.sqrt Real.pi =
      Real.Gamma (x / 2) * Real.Gamma ((1 + x) / 2) := hleg.symm
  have key : 2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) * Real.Gamma ((1 + x) / 2) =
      2 * Real.pi * Real.Gamma x := by
    calc 2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) * Real.Gamma ((1 + x) / 2)
        = 2 ^ x * Real.sqrt Real.pi * (Real.Gamma (x / 2) * Real.Gamma ((1 + x) / 2)) := by ring
      _ = 2 ^ x * Real.sqrt Real.pi * (Real.Gamma x * 2 ^ (1 - x) * Real.sqrt Real.pi) := by
          rw [hlegs]
      _ = (2 ^ (1 - x) * 2 ^ x) * (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.Gamma x := by
          ring
      _ = 2 * Real.pi * Real.Gamma x := by rw [h2x, hpi]
  linarith [key]

set_option maxHeartbeats 1200000 in
private theorem octic_gap :
    2 * Real.pi + 2 * Real.pi * (8 : ℝ) / realBetaIntegral (7 / 16) (7 / 16) -
        2 * Real.pi * (8 : ℝ) / realBetaIntegral (9 / 16) (9 / 16) < 72713 / 100000 := by
  have ha := realBetaIntegral_pos (9 / 16) (9 / 16) (by norm_num) (by norm_num)
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi * 8)
    (by norm_num : (0 : ℝ) < 376253741 / 100000000) octic_beta_lower
  have hc := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi * 8) ha octic_beta_upper
  linarith only [hb, hc, Real.pi_lt_d6]

set_option maxHeartbeats 1200000 in
private theorem nonic_gap :
    2 * Real.pi + 2 * Real.pi * (9 : ℝ) / realBetaIntegral (4 / 9) (4 / 9) -
        2 * Real.pi * (9 : ℝ) / realBetaIntegral (5 / 9) (5 / 9) < 7295 / 10000 := by
  have ha := realBetaIntegral_pos (5 / 9) (5 / 9) (by norm_num) (by norm_num)
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi * 9)
    (by norm_num : (0 : ℝ) < 36850769 / 10000000) nonic_beta_lower
  have hc := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi * 9) ha nonic_beta_upper
  linarith only [hb, hc, Real.pi_lt_d6]

end

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H3

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1.H3 := by
  intro n hn8 hn9
  rw [OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H3.universal_eq_beta n (by omega),
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H3.model_eq_beta n (by omega)]
  rcases (by omega : n = 8 ∨ n = 9) with rfl | rfl
  · norm_num only [Nat.cast_ofNat, if_true,
      show (1 - 1 / (8 : ℝ)) / 2 = 7 / 16 by norm_num,
      show (1 + 1 / (8 : ℝ)) / 2 = 9 / 16 by norm_num]
    exact OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H3.octic_gap
  · norm_num only [Nat.cast_ofNat, show (1 - 1 / (9 : ℝ)) / 2 = 4 / 9 by norm_num,
      show (1 + 1 / (9 : ℝ)) / 2 = 5 / 9 by norm_num]
    exact lt_of_lt_of_eq
      OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H3.nonic_gap (by norm_num)
