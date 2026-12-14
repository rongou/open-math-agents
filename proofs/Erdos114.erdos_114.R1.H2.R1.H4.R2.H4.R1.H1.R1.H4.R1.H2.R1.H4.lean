import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.E114H4bBeta

open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

/-! Beta integrals and their half-interval series (port of Zhang's `EHP.RealBetaIntegral`,
`EHP.HypergeometricEuler`, `EHP.BetaHalfSeries`, `EHP.BetaHalfBounds`). -/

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
  exact div_le_div_of_nonneg_left (pow_nonneg (by norm_num) k) hs
    (le_add_of_nonneg_right (Nat.cast_nonneg k))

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
  have H := (hasSum_pochhammer_rpow (1 - s) t
    (by rw [abs_of_pos ht.1]; linarith [ht.2])).mul_left (t ^ (s - 1))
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

/-! Gamma ratios in terms of beta integrals (Zhang `EHP.MassBetaNormalization`). -/

theorem negative_gamma_ratio_beta (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    -(Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2) =
      1 / (x * realBetaIntegral ((1 - x) / 2) ((1 - x) / 2)) := by
  have hb : 0 < (1 - x) / 2 := by linarith
  have hg := (Real.Gamma_pos_of_pos hb).ne'
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  have hgn : Real.Gamma (-x) ≠ 0 := by
    have hp := Real.Gamma_pos_of_pos (show 0 < -x + 1 by linarith)
    rw [hrec] at hp
    exact (mul_ne_zero_iff.mp hp.ne').2
  rw [realBetaIntegral_eq_gamma _ _ hb hb,
    show (1 - x) / 2 + (1 - x) / 2 = -x + 1 by ring, hrec]
  field_simp

theorem model_gamma_ratio_beta (x : ℝ) (hx : 0 < x) :
    2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) / Real.Gamma ((1 + x) / 2) =
      2 * Real.pi / (x * realBetaIntegral ((1 + x) / 2) ((1 + x) / 2)) := by
  have ha : 0 < (1 + x) / 2 := by linarith
  have hga := (Real.Gamma_pos_of_pos ha).ne'
  have hgx := (Real.Gamma_pos_of_pos hx).ne'
  have hdup := Real.Gamma_mul_Gamma_add_half (x / 2)
  rw [show x / 2 + 1 / 2 = (1 + x) / 2 by ring, show 2 * (x / 2) = x by ring,
    show 1 - x = 1 + -x by ring] at hdup
  have h2 : (2 : ℝ) ^ x * (2 : ℝ) ^ (1 + -x) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  rw [realBetaIntegral_eq_gamma _ _ ha ha,
    show (1 + x) / 2 + (1 + x) / 2 = x + 1 by ring, Real.Gamma_add_one hx.ne']
  have key : 2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) * Real.Gamma ((1 + x) / 2) =
      2 * Real.pi * Real.Gamma x := by
    calc 2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) * Real.Gamma ((1 + x) / 2)
        = 2 ^ x * Real.sqrt Real.pi * (Real.Gamma x * 2 ^ (1 + -x) * Real.sqrt Real.pi) := by
          rw [← hdup]; ring
      _ = (2 ^ x * 2 ^ (1 + -x)) * (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.Gamma x := by
          ring
      _ = _ := by rw [h2, hpi]
  field_simp
  exact key

/-- `U_n - J_n` in terms of the two diagonal beta integrals. -/
theorem gap_beta (n : ℕ) (hn : 2 ≤ n) :
    2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 -
      2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2) =
      2 * Real.pi + 2 * Real.pi * (n : ℝ) /
          realBetaIntegral ((1 - 1 / (n : ℝ)) / 2) ((1 - 1 / (n : ℝ)) / 2) -
        2 * Real.pi * (n : ℝ) /
          realBetaIntegral ((1 + 1 / (n : ℝ)) / 2) ((1 + 1 / (n : ℝ)) / 2) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hneg := negative_gamma_ratio_beta _ hx hx1
  have hpos := model_gamma_ratio_beta _ hx
  rw [show 1 / (n : ℝ) / 2 = 1 / (2 * (n : ℝ)) by ring] at hpos
  have hnr : (n : ℝ) ≠ 0 := by positivity
  have e1 : 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 =
      -(2 * Real.pi) * -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) := by
    ring
  rw [e1, hneg, hpos]
  field_simp
  ring

/-- `U_n/(2π) - 1` in terms of the lower diagonal beta integral. -/
theorem energy_beta (n : ℕ) (hn : 2 ≤ n) :
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) =
      (n : ℝ) / realBetaIntegral ((1 - 1 / (n : ℝ)) / 2) ((1 - 1 / (n : ℝ)) / 2) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [negative_gamma_ratio_beta _ hx hx1]
  have hnr : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem energy_of_partial (n : ℕ) (hn : 2 ≤ n) (s T r t : ℝ) (N : ℕ)
    (hs : 0 < s) (hs1 : s < 1) (hsval : (1 - 1 / (n : ℝ)) / 2 = s) (hT : 0 < T)
    (ht : 0 ≤ t) (hr : r ≤ 2 * (1 / 2 : ℝ) ^ s) (hpart : t ≤ betaHalfPartial s N)
    (hnum : (n : ℝ) / T ≤ r * t) :
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ T := by
  rw [energy_beta n hn, hsval]
  have hb := ((mul_le_mul hr hpart ht (by positivity)).trans
    (realBetaIntegral_diagonal_bounds s hs hs1 N).1)
  have h := hnum.trans hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply (div_le_iff₀ ((div_pos hn' hT).trans_le h)).mpr
  simpa only [mul_comm] using (div_le_iff₀ hT).mp h

end

end OMA.E114H4bBeta

namespace OMA.E114H4bBeta

noncomputable section

theorem two_half_rpow_pow (s : ℝ) (q e : ℕ) (he : s * q = e) :
    (2 * (1 / 2 : ℝ) ^ s) ^ q = 2 ^ q / 2 ^ e := by
  rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ s) q,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), he, Real.rpow_natCast, div_pow, one_pow]
  ring

theorem beta_lo_cert (s r t : ℝ) (q e N : ℕ) (hs : 0 < s) (hs1 : s < 1) (hq : q ≠ 0)
    (he : s * q = e) (_hr0 : 0 ≤ r) (ht0 : 0 ≤ t) (hr : r ^ q ≤ 2 ^ q / 2 ^ e)
    (ht : t ≤ betaHalfPartial s N) : r * t ≤ realBetaIntegral s s := by
  have hf : r ≤ 2 * (1 / 2 : ℝ) ^ s :=
    le_of_pow_le_pow_left₀ hq (by positivity) (by rw [two_half_rpow_pow s q e he]; exact hr)
  exact (mul_le_mul hf ht ht0 (by positivity)).trans
    (realBetaIntegral_diagonal_bounds s hs hs1 N).1

theorem beta_hi_cert (s r u : ℝ) (q e N : ℕ) (hs : 0 < s) (hs1 : s < 1) (hq : q ≠ 0)
    (he : s * q = e) (hr0 : 0 ≤ r) (hr : 2 ^ q / 2 ^ e ≤ r ^ q)
    (hu : betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s ≤ u) :
    realBetaIntegral s s ≤ r * u := by
  have hf : 2 * (1 / 2 : ℝ) ^ s ≤ r :=
    le_of_pow_le_pow_left₀ hq hr0 (by rw [two_half_rpow_pow s q e he]; exact hr)
  have hnon : 0 ≤ betaHalfPartial s N + 2 * (1 / 2 : ℝ) ^ N / s :=
    add_nonneg (Finset.sum_nonneg fun k _ => betaHalfTerm_nonneg s hs hs1 k) (by positivity)
  exact (realBetaIntegral_diagonal_bounds s hs hs1 N).2.trans
    (mul_le_mul hf hu hnon (by positivity))

theorem gap_cert (n : ℕ) (hn : 2 ≤ n) (Lb Ua g : ℝ) (hLb : 0 < Lb) (_hUa : 0 < Ua)
    (hb : Lb ≤ realBetaIntegral ((1 - 1 / (n : ℝ)) / 2) ((1 - 1 / (n : ℝ)) / 2))
    (ha : realBetaIntegral ((1 + 1 / (n : ℝ)) / 2) ((1 + 1 / (n : ℝ)) / 2) ≤ Ua)
    (hnn : 0 ≤ 1 + (n : ℝ) / Lb - (n : ℝ) / Ua)
    (hnum : 2 * (3141593 / 1000000) * (1 + (n : ℝ) / Lb - (n : ℝ) / Ua) < g) :
    2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 -
      2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2) < g := by
  rw [gap_beta n hn]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb' : (n : ℝ) / realBetaIntegral ((1 - 1 / (n : ℝ)) / 2) ((1 - 1 / (n : ℝ)) / 2) ≤
      (n : ℝ) / Lb := div_le_div_of_nonneg_left hn0 hLb hb
  have hapos : 0 < realBetaIntegral ((1 + 1 / (n : ℝ)) / 2) ((1 + 1 / (n : ℝ)) / 2) := by
    have : (0 : ℝ) < (1 + 1 / (n : ℝ)) / 2 := by positivity
    exact realBetaIntegral_pos _ _ this this
  have ha' : (n : ℝ) / Ua ≤
      (n : ℝ) / realBetaIntegral ((1 + 1 / (n : ℝ)) / 2) ((1 + 1 / (n : ℝ)) / 2) :=
    div_le_div_of_nonneg_left hn0 hapos ha
  have e : 2 * Real.pi + 2 * Real.pi * (n : ℝ) /
        realBetaIntegral ((1 - 1 / (n : ℝ)) / 2) ((1 - 1 / (n : ℝ)) / 2) -
      2 * Real.pi * (n : ℝ) /
        realBetaIntegral ((1 + 1 / (n : ℝ)) / 2) ((1 + 1 / (n : ℝ)) / 2) =
      2 * Real.pi * (1 + (n : ℝ) /
        realBetaIntegral ((1 - 1 / (n : ℝ)) / 2) ((1 - 1 / (n : ℝ)) / 2) - (n : ℝ) /
        realBetaIntegral ((1 + 1 / (n : ℝ)) / 2) ((1 + 1 / (n : ℝ)) / 2)) := by ring
  rw [e]
  have h1 : 2 * Real.pi * (1 + (n : ℝ) /
        realBetaIntegral ((1 - 1 / (n : ℝ)) / 2) ((1 - 1 / (n : ℝ)) / 2) - (n : ℝ) /
        realBetaIntegral ((1 + 1 / (n : ℝ)) / 2) ((1 + 1 / (n : ℝ)) / 2)) ≤
      2 * Real.pi * (1 + (n : ℝ) / Lb - (n : ℝ) / Ua) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 2 * Real.pi * (1 + (n : ℝ) / Lb - (n : ℝ) / Ua) ≤
      2 * (3141593 / 1000000) * (1 + (n : ℝ) / Lb - (n : ℝ) / Ua) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d6]) hnn
  linarith

theorem energy_cert (n : ℕ) (hn : 2 ≤ n) (Lb T : ℝ) (hLb : 0 < Lb)
    (hb : Lb ≤ realBetaIntegral ((1 - 1 / (n : ℝ)) / 2) ((1 - 1 / (n : ℝ)) / 2))
    (hT : (n : ℝ) / Lb ≤ T) :
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ T := by
  rw [energy_beta n hn]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hLb hb).trans hT


set_option maxHeartbeats 4000000 in
theorem beta_lo_8 : (73841307/50000000 : ℝ) * (254771859/100000000) ≤
    realBetaIntegral ((1 - 1 / (8 : ℝ)) / 2) ((1 - 1 / (8 : ℝ)) / 2) := by
  rw [show (1 - 1 / (8 : ℝ)) / 2 = 7/16 by norm_num]
  apply beta_lo_cert (7/16) _ _ 16 7 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]

set_option maxHeartbeats 4000000 in
theorem beta_hi_8 :
    realBetaIntegral ((1 + 1 / (8 : ℝ)) / 2) ((1 + 1 / (8 : ℝ)) / 2) ≤
      (27085111/20000000 : ℝ) * (196223463/100000000) := by
  rw [show (1 + 1 / (8 : ℝ)) / 2 = 9/16 by norm_num]
  apply beta_hi_cert (9/16) _ _ 16 9 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]


set_option maxHeartbeats 4000000 in
theorem beta_lo_9 : (146973449/100000000 : ℝ) * (62682703/25000000) ≤
    realBetaIntegral ((1 - 1 / (9 : ℝ)) / 2) ((1 - 1 / (9 : ℝ)) / 2) := by
  rw [show (1 - 1 / (9 : ℝ)) / 2 = 4/9 by norm_num]
  apply beta_lo_cert (4/9) _ _ 9 4 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]

set_option maxHeartbeats 4000000 in
theorem beta_hi_9 :
    realBetaIntegral ((1 + 1 / (9 : ℝ)) / 2) ((1 + 1 / (9 : ℝ)) / 2) ≤
      (136079001/100000000 : ℝ) * (198840541/100000000) := by
  rw [show (1 + 1 / (9 : ℝ)) / 2 = 5/9 by norm_num]
  apply beta_hi_cert (5/9) _ _ 9 5 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]


set_option maxHeartbeats 4000000 in
theorem beta_lo_10 : (146408569/100000000 : ℝ) * (247580851/100000000) ≤
    realBetaIntegral ((1 - 1 / (10 : ℝ)) / 2) ((1 - 1 / (10 : ℝ)) / 2) := by
  rw [show (1 - 1 / (10 : ℝ)) / 2 = 9/20 by norm_num]
  apply beta_lo_cert (9/20) _ _ 20 9 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [betaHalfPartial, Finset.sum_range_succ, betaHalfTerm, pochhammerCoefficient,
      ascPochhammer_succ_eval, Nat.factorial_succ]


end
end OMA.E114H4bBeta

open Polynomial Metric Set Filter MeasureTheory in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro n hn h10
  interval_cases n
  · exact OMA.E114H4bBeta.energy_cert 8 (by norm_num) _ _ (by norm_num) OMA.E114H4bBeta.beta_lo_8 (by norm_num)
  · exact OMA.E114H4bBeta.energy_cert 9 (by norm_num) _ _ (by norm_num) OMA.E114H4bBeta.beta_lo_9 (by norm_num)
  · exact OMA.E114H4bBeta.energy_cert 10 (by norm_num) _ _ (by norm_num) OMA.E114H4bBeta.beta_lo_10 (by norm_num)
