import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
(`lem:mobius-deformation` + `eq:new-parseval` truncated at `k = 0, 1`).

We split this target into two self-contained, independent analytical leaves:
- H1 (`lem:mobius-deformation` + holomorphic square-root Jacobian `u(β, z)` + Taylor polynomials
  `A_k`): existence of the boundary Mobius family `F`, normalized interior family `P(r, t)`,
  holomorphic square-root Jacobian `u(β, z) = √(Φ_β'(z))` on `|β| < 1` × `∂E_1(q)` satisfying
  `(1 - r^2)^(-x) * L(P r t) = ∫_{∂E_1(q)} |u(r e^{it}, z)|^2 dμH[1]`, and polynomial Taylor
  coefficients `A_k` of degree `n * k` with leading coefficient `(a)_k / k!`, `A_0 = 1`, and
  `A_1 = (1/2) * Q_q'`.
- H2 (`lemniscateLength q ≠ ⊤` + leading-term weighted exterior Parseval lower bound from
  `cor:weighted-exterior-parseval`): for any monic degree-`n` polynomial `q` with all critical
  values on the unit circle, `lemniscateLength q ≠ ⊤` and for every polynomial `B : ℂ[X]`,
  `2π ‖B.leadingCoeff‖^2 ≤ ∫_{∂E_1(q)} ‖B.eval z‖^2 dμH[1]`.

The main theorem combines H1 and H2 via measurability/integrability of deformed lengths, scalar
Parseval on `|β| = r < 1` for `β ↦ u(β, z)`, Tonelli's theorem on `∂E_1(q) × (Icc 0 (2π))`,
comparison for summability of the hypergeometric series `∑ ((a)_j / j!)^2 (r^2)^j`, and
truncation at `k = 0, 1` using H2 on every `A_k` (`k ≥ 2`).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Polynomial MeasureTheory Set Metric Filter Topology Finset Complex Erdos114
open scoped ENNReal Real

/- Helper lemmas for scalar Parseval, compactness, and Tonelli -/

private noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial : ℂ)

private lemma hasSum_taylorCoeff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ‖taylorCoeff f k‖ * r ^ k) ∧
    ∀ β : ℂ, ‖β‖ ≤ r → HasSum (fun k : ℕ => taylorCoeff f k * β ^ k) (f β) := by
  set R : ℝ := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR0 : 0 < R := lt_trans hr0 hrR
  have hR1 : R < 1 := by dsimp [R]; linarith
  set Rnn : NNReal := ⟨R, hR0.le⟩
  have hsub : Metric.closedBall (0 : ℂ) (Rnn : ℝ) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right] at hw
    simp only [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hw hR1
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 Rnn) 0 Rnn :=
    (hf.mono hsub).hasFPowerSeriesOnBall (by exact_mod_cast hR0)
  have hcoeff : ∀ k : ℕ, ∀ w : ℂ,
      cauchyPowerSeries f 0 Rnn k (fun _ => w) = taylorCoeff f k * w ^ k := by
    intro k w
    have hfac := hp.factorial_smul (1 : ℂ) k
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfac
    have h1 : cauchyPowerSeries f 0 Rnn k (fun _ => (1 : ℂ)) = taylorCoeff f k := by
      have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfac' : (k.factorial : ℂ) * cauchyPowerSeries f 0 Rnn k (fun _ => (1 : ℂ)) =
          iteratedDeriv k f 0 := by
        simpa [nsmul_eq_mul] using hfac
      rw [taylorCoeff, eq_div_iff hk, mul_comm]
      exact hfac'
    have hpow : cauchyPowerSeries f 0 Rnn k (fun _ => w) =
        w ^ k * cauchyPowerSeries f 0 Rnn k (fun _ => (1 : ℂ)) := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, h1, mul_comm]
  have hs : Summable (fun k : ℕ => ‖taylorCoeff f k‖ * r ^ k) := by
    have hlt : (ENNReal.ofReal r) < (Rnn : ENNReal) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hr0.le]
      exact_mod_cast hrR
    have hrad : (r : ℂ) ∈ Metric.eball (0 : ℂ) (cauchyPowerSeries f 0 Rnn).radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      exact lt_of_lt_of_le hlt hp.r_le
    have hsum := (cauchyPowerSeries f 0 Rnn).summable_norm_apply hrad
    refine hsum.congr (fun k => ?_)
    rw [hcoeff k (r : ℂ), norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  refine ⟨hs, fun β hβ => ?_⟩
  have hmem : β ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_eq_coe_nnreal (norm_nonneg β)]
    exact_mod_cast (lt_of_le_of_lt hβ hrR)
  have hhas := hp.hasSum hmem
  simpa [zero_add, hcoeff] using hhas

private lemma integral_exp_I_int_mul_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) = 0 := by
  have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
  have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hc
  have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [h, hexp]
  simp

private lemma parseval_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : Summable (fun k : ℕ => ‖a k‖ * r ^ k))
    (hsum : ∀ φ : ℝ,
      HasSum (fun k : ℕ => a k * ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ k)
        (f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) :
    (∑' k : ℕ, ENNReal.ofReal (‖a k‖ ^ 2 * (r ^ 2) ^ k)) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2) := by
  set M : ℝ := ∑' k : ℕ, ‖a k‖ * r ^ k
  let S : ℕ → ℝ → ℂ := fun N φ =>
    ∑ k ∈ Finset.range N, a k * ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ k
  have hS_cont : ∀ N : ℕ, Continuous (fun φ : ℝ => ‖S N φ‖ ^ 2) := fun N =>
    ((continuous_finset_sum _ fun k _ =>
      continuous_const.mul ((continuous_const.mul
        ((Complex.continuous_ofReal.mul continuous_const).cexp)).pow k)).norm).pow 2
  have hS_norm : ∀ N φ, ‖S N φ‖ ≤ M := by
    intro N φ
    calc ‖S N φ‖
        ≤ ∑ k ∈ Finset.range N,
            ‖a k * ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ k‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range N, ‖a k‖ * r ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ M := hs.sum_le_tsum (Finset.range N) (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
  have hS_int : ∀ N : ℕ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖S N φ‖ ^ 2 =
        (2 * Real.pi) * ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 * (r ^ 2) ^ k := by
    intro N
    have hnorm_sq : ∀ φ : ℝ, ‖S N φ‖ ^ 2 =
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          a j * star (a k) * (r : ℂ) ^ (j + k) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ))).re := by
      intro φ
      have hmul : (S N φ) * star (S N φ) = ((‖S N φ‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (S N φ)
      have hexp_star : ∀ k : ℕ,
          star (((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ k) =
            (r : ℂ) ^ k * Complex.exp (-(Complex.I * (k : ℂ) * (φ : ℂ))) := by
        intro k
        rw [star_pow, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        rw [mul_pow, ← Complex.exp_nat_mul]
        congr 2; ring
      have hexpand : (S N φ) * star (S N φ) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            a j * star (a k) * (r : ℂ) ^ (j + k) *
              Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
        dsimp only [S]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_mul', hexp_star k, mul_pow, ← Complex.exp_nat_mul]
        have he : Complex.exp ((j : ℂ) * ((φ : ℂ) * Complex.I)) *
            Complex.exp (-(Complex.I * (k : ℂ) * (φ : ℂ))) =
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        calc a j * ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * ((φ : ℂ) * Complex.I))) *
              (star (a k) * ((r : ℂ) ^ k * Complex.exp (-(Complex.I * (k : ℂ) * (φ : ℂ)))))
            = a j * star (a k) * ((r : ℂ) ^ j * (r : ℂ) ^ k) *
              (Complex.exp ((j : ℂ) * ((φ : ℂ) * Complex.I)) *
                Complex.exp (-(Complex.I * (k : ℂ) * (φ : ℂ)))) := by ring
          _ = a j * star (a k) * (r : ℂ) ^ (j + k) *
              Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
              rw [← pow_add, he]
      have hre := congrArg Complex.re (hmul.symm.trans hexpand)
      rw [Complex.ofReal_re] at hre
      exact hre
    simp_rw [hnorm_sq]
    have hcont_term : ∀ j k : ℕ, Continuous
        (fun φ : ℝ => a j * star (a k) * (r : ℂ) ^ (j + k) *
          Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ))) :=
      fun j k => continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
    have hint_term : ∀ j k : ℕ, IntervalIntegrable
        (fun φ : ℝ => a j * star (a k) * (r : ℂ) ^ (j + k) *
          Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)))
        volume 0 (2 * Real.pi) :=
      fun j k => (hcont_term j k).intervalIntegrable _ _
    have hint_inner : ∀ j : ℕ, IntervalIntegrable
        (fun φ : ℝ => ∑ k ∈ Finset.range N,
          a j * star (a k) * (r : ℂ) ^ (j + k) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)))
        volume 0 (2 * Real.pi) :=
      fun j => (continuous_finset_sum _ fun k _ => hcont_term j k).intervalIntegrable _ _
    have hint_sum : IntervalIntegrable
        (fun φ : ℝ => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          a j * star (a k) * (r : ℂ) ^ (j + k) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (continuous_finset_sum _ fun j _ =>
        continuous_finset_sum _ fun k _ => hcont_term j k).intervalIntegrable _ _
    have hre_int : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          a j * star (a k) * (r : ℂ) ^ (j + k) *
            Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ))).re =
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            a j * star (a k) * (r : ℂ) ^ (j + k) *
              Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ))).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint_sum)
    rw [hre_int, intervalIntegral.integral_finsetSum (fun j _ => hint_inner j)]
    have hinner : ∀ j ∈ Finset.range N,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∑ k ∈ Finset.range N,
            a j * star (a k) * (r : ℂ) ^ (j + k) *
              Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ))) =
        a j * star (a j) * (r : ℂ) ^ (2 * j) * ((2 * Real.pi : ℝ) : ℂ) := by
      intro j hj
      rw [intervalIntegral.integral_finsetSum (fun k _ => hint_term j k)]
      simp_rw [intervalIntegral.integral_const_mul]
      rw [Finset.sum_eq_single j]
      · simp [two_mul]
      · intro k _ hkj
        have hm : (j : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkj.symm)
        rw [integral_exp_I_int_mul_zero hm, mul_zero]
      · intro hj'; exact absurd hj hj'
    rw [Finset.sum_congr rfl hinner, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 : (a j * star (a j) * (r : ℂ) ^ (2 * j) * ((2 * Real.pi : ℝ) : ℂ)) =
        (((2 * Real.pi) * (‖a j‖ ^ 2 * (r ^ 2) ^ j) : ℝ) : ℂ) := by
      have hconj_j : a j * star (a j) = ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (a j)
      rw [hconj_j, pow_mul]
      push_cast
      ring
    rw [h1, Complex.ofReal_re]
  have htend_pt : ∀ φ : ℝ, Tendsto (fun N => ‖S N φ‖ ^ 2) atTop
      (𝓝 (‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2)) := by
    intro φ
    exact (((hsum φ).tendsto_sum_nat).norm).pow 2
  have htend_int : Tendsto (fun N => ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖S N φ‖ ^ 2) atTop
      (𝓝 (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M ^ 2)
      (Eventually.of_forall fun N => (hS_cont N).aestronglyMeasurable)
      (Eventually.of_forall fun N => Eventually.of_forall fun φ _ => ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun φ _ => htend_pt φ)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hS_norm N φ) 2
  have hs2 : Summable (fun k : ℕ => ‖a k‖ ^ 2 * (r ^ 2) ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg r) _))
      (fun k => ?_) (hs.mul_left M)
    have hle : ‖a k‖ * r ^ k ≤ M :=
      hs.le_tsum k (fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
    have hsq : ‖a k‖ ^ 2 * (r ^ 2) ^ k = (‖a k‖ * r ^ k) * (‖a k‖ * r ^ k) := by
      rw [← pow_mul, two_mul, pow_add]; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hle (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
  have heq_real : (2 * Real.pi) * (∑' k : ℕ, ‖a k‖ ^ 2 * (r ^ 2) ^ k) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2 := by
    have h1 : Tendsto (fun N => (2 * Real.pi) * ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 * (r ^ 2) ^ k)
        atTop (𝓝 ((2 * Real.pi) * ∑' k : ℕ, ‖a k‖ ^ 2 * (r ^ 2) ^ k)) :=
      hs2.hasSum.tendsto_sum_nat.const_mul (2 * Real.pi)
    simp_rw [← hS_int] at h1
    exact tendsto_nhds_unique h1 htend_int
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hf_int : IntegrableOn
      (fun φ : ℝ => ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2)
      (Set.Icc 0 (2 * Real.pi)) := by
    have hmeas : AEStronglyMeasurable
        (fun φ : ℝ => ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2)
        (volume.restrict (Set.Icc 0 (2 * Real.pi))) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun N => (hS_cont N).aestronglyMeasurable)
        (Eventually.of_forall htend_pt)
    refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M ^ 2)) hmeas ?_
    refine Eventually.of_forall fun φ => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_of_tendsto (htend_pt φ) (Eventually.of_forall fun N =>
      pow_le_pow_left₀ (norm_nonneg _) (hS_norm N φ) 2)
  have hlint_eq : ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2) =
      ENNReal.ofReal (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    rw [intervalIntegral.integral_of_le h2pi.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hlint_eq, ← heq_real, ENNReal.ofReal_mul h2pi.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top, one_mul,
    ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg r) _)) hs2]

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (htop : (∑' k : ℕ, ENNReal.ofReal (f k)) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le hf (c := (∑' k : ℕ, ENNReal.ofReal (f k)).toReal) fun s => ?_
  have hle : ∑ k ∈ s, ENNReal.ofReal (f k) ≤ ∑' k : ℕ, ENNReal.ofReal (f k) :=
    ENNReal.sum_le_tsum s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hf k)] at hle
  have h2 := ENNReal.toReal_mono htop hle
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hf k)] at h2

private lemma isCompact_lemniscate {q : ℂ[X]} (hqm : q.Monic) (hqd : 1 ≤ q.natDegree) :
    IsCompact {z : ℂ | ‖q.eval z‖ = 1} := by
  have hclosed : IsClosed {z : ℂ | ‖q.eval z‖ = 1} :=
    isClosed_eq q.continuous.norm continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [isBounded_iff_forall_norm_le]
  set R : ℝ := 2 + ∑ k ∈ Finset.range q.natDegree, ‖q.coeff k‖
  refine ⟨R, fun z hz => ?_⟩
  by_contra hnot
  have hgt : R < ‖z‖ := not_le.mp hnot
  have hz1 : 1 ≤ ‖z‖ := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range q.natDegree, ‖q.coeff k‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hzn : q.eval z = z ^ q.natDegree + ∑ k ∈ Finset.range q.natDegree, q.coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hqm.coeff_natDegree, one_mul, add_comm]
  have htail : ‖∑ k ∈ Finset.range q.natDegree, q.coeff k * z ^ k‖ ≤
      (∑ k ∈ Finset.range q.natDegree, ‖q.coeff k‖) * ‖z‖ ^ (q.natDegree - 1) := by
    calc ‖∑ k ∈ Finset.range q.natDegree, q.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range q.natDegree, ‖q.coeff k * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range q.natDegree, ‖q.coeff k‖ * ‖z‖ ^ k := by
          refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
      _ ≤ ∑ k ∈ Finset.range q.natDegree, ‖q.coeff k‖ * ‖z‖ ^ (q.natDegree - 1) := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hz1 (Nat.le_pred_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range q.natDegree, ‖q.coeff k‖) * ‖z‖ ^ (q.natDegree - 1) := by
          rw [Finset.sum_mul]
  have hlb : ‖z‖ ^ q.natDegree - ‖∑ k ∈ Finset.range q.natDegree, q.coeff k * z ^ k‖ ≤ ‖q.eval z‖ := by
    have htri := norm_add_le (z ^ q.natDegree + ∑ k ∈ Finset.range q.natDegree, q.coeff k * z ^ k)
      (-(∑ k ∈ Finset.range q.natDegree, q.coeff k * z ^ k))
    simp only [add_neg_cancel_right, norm_neg, norm_pow] at htri
    rw [hzn]
    linarith
  have hpow : ‖z‖ ^ q.natDegree = ‖z‖ * ‖z‖ ^ (q.natDegree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hqd, pow_succ']
  have hpow_ge : 1 ≤ ‖z‖ ^ (q.natDegree - 1) := one_le_pow₀ hz1
  have hdiff : 2 ≤ ‖z‖ - ∑ k ∈ Finset.range q.natDegree, ‖q.coeff k‖ := by linarith
  have h1 : 2 ≤ ‖q.eval z‖ := by nlinarith
  have hz_eq : ‖q.eval z‖ = 1 := hz
  linarith

private lemma measurable_indicator_of_continuousOn_closed {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {S : Set α} (hS : IsClosed S) {f : α → ENNReal}
    (hf : ContinuousOn f S) : Measurable (S.indicator f) := by
  refine measurable_of_isOpen fun U hU => ?_
  have hpre : (S.indicator f) ⁻¹' U = (S ∩ f ⁻¹' U) ∪ (Sᶜ ∩ (fun _ : α => (0 : ENNReal)) ⁻¹' U) := by
    ext x
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  rw [hpre]
  refine MeasurableSet.union ?_ (hS.measurableSet.compl.inter (measurable_const hU.measurableSet))
  have hcont : Continuous (S.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.mp (hU.preimage hcont)
  have hSV : S ∩ f ⁻¹' U = S ∩ V := by
    ext x
    constructor
    · rintro ⟨hxS, hxU⟩
      have : (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' V := by
        rw [hVS]; exact hxU
      exact ⟨hxS, this⟩
    · rintro ⟨hxS, hxV⟩
      have : (⟨x, hxS⟩ : S) ∈ (S.domRestrict f) ⁻¹' U := by
        rw [← hVS]; exact hxV
      exact ⟨hxS, this⟩
  rw [hSV]
  exact hS.measurableSet.inter hV.measurableSet

private lemma aemeasurable_of_continuousOn_prod_restrict {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    {A : Set α} {B : Set β} (hA : IsClosed A) (hB : IsClosed B)
    {μ₁ : Measure α} {μ₂ : Measure β} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (hμ₁ : μ₁ Aᶜ = 0) (hμ₂ : μ₂ Bᶜ = 0)
    {f : α × β → ENNReal} (hf : ContinuousOn f (A ×ˢ B)) :
    AEMeasurable f (μ₁.prod μ₂) := by
  have hmeas : Measurable ((A ×ˢ B).indicator f) :=
    measurable_indicator_of_continuousOn_closed (hA.prod hB) hf
  refine ⟨(A ×ˢ B).indicator f, hmeas, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {p : α × β | ¬ f p = (A ×ˢ B).indicator f p} ⊆
      (Aᶜ ×ˢ (univ : Set β)) ∪ ((univ : Set α) ×ˢ Bᶜ) := by
    intro p hp
    by_contra hnot
    simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and, not_or, not_not] at hnot
    exact hp (by simp [Set.indicator, hnot.1, hnot.2])
  refine measure_mono_null hsub ?_
  refine measure_union_null ?_ ?_
  · rw [Measure.prod_prod, hμ₁, zero_mul]
  · rw [Measure.prod_prod, hμ₂, mul_zero]

private lemma parseval_tonelli_eq
    {E : Set ℂ} (hE_closed : IsClosed E) (hE_compact : IsCompact E) (hE_fin : μH[1] E ≠ ⊤)
    {u : ℂ → ℂ → ℂ} {A : ℕ → ℂ[X]} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f_len : ℝ → ℝ} (hf_nn : ∀ t : ℝ, 0 ≤ f_len t)
    (hf_eq : ∀ t : ℝ, f_len t = ∫ z in E, ‖u ((r : ℂ) * cexp ((t : ℂ) * I)) z‖ ^ 2 ∂(μH[1]))
    (hu_cont : ContinuousOn (Function.uncurry u) (Metric.ball (0 : ℂ) 1 ×ˢ E))
    (hu_diff : ∀ z ∈ E,
      DifferentiableOn ℂ (fun β => u β z) (Metric.ball (0 : ℂ) 1) ∧
      ∀ k : ℕ, iteratedDeriv k (fun β => u β z) 0 / (k.factorial : ℂ) = (A k).eval z) :
    IntegrableOn f_len (Icc (0 : ℝ) (2 * π)) ∧
    (∑' k : ℕ, ENNReal.ofReal ((∫ z in E, ‖(A k).eval z‖ ^ 2 ∂(μH[1])) * (r ^ 2) ^ k)) =
      ENNReal.ofReal ((1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), f_len t) := by
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hμE_fin : IsFiniteMeasure ((μH[1]).restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hE_fin⟩
  have hμ₁_fin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) (2 * π))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hg_cont : ContinuousOn (fun p : ℂ × ℝ => ‖u ((r : ℂ) * cexp ((p.2 : ℂ) * I)) p.1‖ ^ 2)
      (E ×ˢ Icc (0 : ℝ) (2 * π)) := by
    have hmap : ContinuousOn (fun p : ℂ × ℝ => ((r : ℂ) * cexp ((p.2 : ℂ) * I), p.1))
        (E ×ˢ Icc (0 : ℝ) (2 * π)) :=
      (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).cexp).continuousOn.prodMk
        continuous_fst.continuousOn
    have hmaps : Set.MapsTo (fun p : ℂ × ℝ => ((r : ℂ) * cexp ((p.2 : ℂ) * I), p.1))
        (E ×ˢ Icc (0 : ℝ) (2 * π)) (Metric.ball (0 : ℂ) 1 ×ˢ E) := by
      rintro ⟨z, t⟩ ⟨hz, _⟩
      refine ⟨?_, hz⟩
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    exact ((hu_cont.comp hmap hmaps).norm).pow 2
  have hK_compact : IsCompact (E ×ˢ Icc (0 : ℝ) (2 * π)) := hE_compact.prod isCompact_Icc
  obtain ⟨M_r, hM_r⟩ := hK_compact.exists_bound_of_continuousOn hg_cont
  set B_r : ℝ := max M_r 0
  have hf_aem : AEMeasurable
      (fun p : ℂ × ℝ => ENNReal.ofReal (‖u ((r : ℂ) * cexp ((p.2 : ℂ) * I)) p.1‖ ^ 2))
      (((μH[1]).restrict E).prod (volume.restrict (Icc (0 : ℝ) (2 * π)))) :=
    aemeasurable_of_continuousOn_prod_restrict hE_closed isClosed_Icc
      (by rw [Measure.restrict_apply hE_closed.measurableSet.compl, Set.compl_inter_self, measure_empty])
      (by rw [Measure.restrict_apply isClosed_Icc.measurableSet.compl, Set.compl_inter_self, measure_empty])
      (ENNReal.continuous_ofReal.comp_continuousOn hg_cont)
  have hint_z : ∀ t ∈ Icc (0 : ℝ) (2 * π),
      IntegrableOn (fun z : ℂ => ‖u ((r : ℂ) * cexp ((t : ℂ) * I)) z‖ ^ 2) E (μH[1]) := by
    intro t ht
    have h1 : ContinuousOn (fun z : ℂ => ((r : ℂ) * cexp ((t : ℂ) * I), z)) E :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h2 : Set.MapsTo (fun z : ℂ => ((r : ℂ) * cexp ((t : ℂ) * I), z)) E
        (Metric.ball (0 : ℂ) 1 ×ˢ E) := by
      intro z hz
      refine ⟨?_, hz⟩
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hct : ContinuousOn (fun z : ℂ => ‖u ((r : ℂ) * cexp ((t : ℂ) * I)) z‖ ^ 2) E :=
      ((hu_cont.comp h1 h2).norm).pow 2
    refine Integrable.mono' (integrable_const B_r)
      (hct.aestronglyMeasurable hE_closed.measurableSet) ?_
    exact (ae_restrict_iff' hE_closed.measurableSet).mpr
      (Eventually.of_forall fun z hz => (hM_r (z, t) ⟨hz, ht⟩).trans (le_max_left _ _))
  have hinner_u : ∀ t ∈ Icc (0 : ℝ) (2 * π),
      ∫⁻ z in E, ENNReal.ofReal (‖u ((r : ℂ) * cexp ((t : ℂ) * I)) z‖ ^ 2) ∂(μH[1]) =
      ENNReal.ofReal (f_len t) := by
    intro t ht
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_z t ht) (Eventually.of_forall fun _ => sq_nonneg _),
      hf_eq t]
  have hf_aem_t : AEMeasurable f_len (volume.restrict (Icc (0 : ℝ) (2 * π))) := by
    have h1 : AEMeasurable
        (fun t : ℝ => (∫⁻ z in E, ENNReal.ofReal (‖u ((r : ℂ) * cexp ((t : ℂ) * I)) z‖ ^ 2) ∂(μH[1])).toReal)
        (volume.restrict (Icc (0 : ℝ) (2 * π))) :=
      ENNReal.measurable_toReal.comp_aemeasurable hf_aem.lintegral_prod_left'
    refine h1.congr ?_
    refine (ae_restrict_iff' isClosed_Icc.measurableSet).mpr (Eventually.of_forall fun t ht => ?_)
    dsimp only
    rw [hinner_u t ht, ENNReal.toReal_ofReal (hf_nn t)]
  have hf_int_Icc : IntegrableOn f_len (Icc (0 : ℝ) (2 * π)) := by
    refine Integrable.mono' (integrable_const (B_r * (μH[1] E).toReal))
      hf_aem_t.aestronglyMeasurable
      ((ae_restrict_iff' isClosed_Icc.measurableSet).mpr (Eventually.of_forall fun t ht => ?_))
    rw [Real.norm_of_nonneg (hf_nn t), hf_eq t]
    calc ∫ z in E, ‖u ((r : ℂ) * cexp ((t : ℂ) * I)) z‖ ^ 2 ∂(μH[1])
        ≤ ∫ _ in E, B_r ∂(μH[1]) := by
          refine setIntegral_mono_on (hint_z t ht) (integrable_const B_r) hE_closed.measurableSet fun z hz => ?_
          have h1 := hM_r (z, t) ⟨hz, ht⟩
          rw [Real.norm_of_nonneg (sq_nonneg _)] at h1
          exact h1.trans (le_max_left _ _)
      _ = B_r * (μH[1] E).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  refine ⟨hf_int_Icc, ?_⟩
  have hParseval_pt : ∀ z ∈ E,
      (∑' k : ℕ, ENNReal.ofReal (‖(A k).eval z‖ ^ 2 * (r ^ 2) ^ k)) =
      (ENNReal.ofReal (2 * π))⁻¹ *
        ∫⁻ t in Icc (0 : ℝ) (2 * π),
          ENNReal.ofReal (‖u ((r : ℂ) * cexp ((t : ℂ) * I)) z‖ ^ 2) := by
    intro z hz
    obtain ⟨hdiff_z, htc_z⟩ := hu_diff z hz
    obtain ⟨hs_z, hsum_z⟩ := hasSum_taylorCoeff hdiff_z hr0 hr1
    have htc_eq : ∀ k : ℕ, taylorCoeff (fun β => u β z) k = (A k).eval z := htc_z
    have hs_A : Summable (fun k : ℕ => ‖(A k).eval z‖ * r ^ k) := by
      simpa [htc_eq] using hs_z
    have hsum_A : ∀ t : ℝ,
        HasSum (fun k : ℕ => (A k).eval z * ((r : ℂ) * cexp ((t : ℂ) * I)) ^ k)
          (u ((r : ℂ) * cexp ((t : ℂ) * I)) z) := by
      intro t
      have hnorm : ‖(r : ℂ) * cexp ((t : ℂ) * I)‖ ≤ r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa [htc_eq] using hsum_z _ hnorm
    exact parseval_of_hasSum (f := fun β => u β z) hr0 hs_A hsum_A
  have hAk_int : ∀ k : ℕ, IntegrableOn (fun z : ℂ => ‖(A k).eval z‖ ^ 2) E (μH[1]) := by
    intro k
    have hcont : ContinuousOn (fun z : ℂ => ‖(A k).eval z‖ ^ 2) E :=
      ((A k).continuous.norm.pow 2).continuousOn
    obtain ⟨C_k, hC_k⟩ := hE_compact.exists_bound_of_continuousOn hcont
    refine Integrable.mono' (integrable_const C_k)
      (hcont.aestronglyMeasurable hE_closed.measurableSet) ?_
    exact (ae_restrict_iff' hE_closed.measurableSet).mpr (Eventually.of_forall hC_k)
  have hLHS_lint :
      ∫⁻ z in E, (∑' k : ℕ, ENNReal.ofReal (‖(A k).eval z‖ ^ 2 * (r ^ 2) ^ k)) ∂(μH[1]) =
      ∑' k : ℕ, ENNReal.ofReal ((∫ z in E, ‖(A k).eval z‖ ^ 2 ∂(μH[1])) * (r ^ 2) ^ k) := by
    have hmeas_k : ∀ k : ℕ,
        AEMeasurable (fun z : ℂ => ENNReal.ofReal (‖(A k).eval z‖ ^ 2 * (r ^ 2) ^ k))
          ((μH[1]).restrict E) := fun k =>
      (ENNReal.continuous_ofReal.comp
        (((A k).continuous.norm.pow 2).mul (continuous_const (y := (r ^ 2) ^ k)))).aemeasurable
    rw [lintegral_tsum hmeas_k]
    refine tsum_congr fun k => ?_
    have hmul : ∀ z : ℂ, ENNReal.ofReal (‖(A k).eval z‖ ^ 2 * (r ^ 2) ^ k) =
        ENNReal.ofReal (‖(A k).eval z‖ ^ 2) * ENNReal.ofReal ((r ^ 2) ^ k) := fun z =>
      ENNReal.ofReal_mul (sq_nonneg _)
    simp_rw [hmul]
    have hEk_nn : 0 ≤ ∫ z in E, ‖(A k).eval z‖ ^ 2 ∂(μH[1]) :=
      setIntegral_nonneg hE_closed.measurableSet fun _ _ => sq_nonneg _
    have hmeas_sq : Measurable (fun z : ℂ => ENNReal.ofReal (‖(A k).eval z‖ ^ 2)) :=
      (ENNReal.continuous_ofReal.comp ((A k).continuous.norm.pow 2)).measurable
    rw [lintegral_mul_const _ hmeas_sq,
      ← ofReal_integral_eq_lintegral_ofReal (hAk_int k) (Eventually.of_forall fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul hEk_nn]
  have hRHS_lint :
      ∫⁻ z in E, ((ENNReal.ofReal (2 * π))⁻¹ *
        ∫⁻ t in Icc (0 : ℝ) (2 * π),
          ENNReal.ofReal (‖u ((r : ℂ) * cexp ((t : ℂ) * I)) z‖ ^ 2)) ∂(μH[1]) =
      ENNReal.ofReal ((1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), f_len t) := by
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h2pi_pos).ne')]
    rw [lintegral_lintegral_swap hf_aem]
    rw [setLIntegral_congr_fun isClosed_Icc.measurableSet hinner_u]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int_Icc (Eventually.of_forall hf_nn)]
    rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm,
      ← ENNReal.ofReal_inv_of_pos h2pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr h2pi_pos.le)]
    congr 1
    ring
  rw [← hLHS_lint, ← hRHS_lint]
  exact setLIntegral_congr_fun hE_closed.measurableSet hParseval_pt

private lemma parseval_truncation_from_eq
    {a r RHS_real : ℝ} {E_k : ℕ → ℝ}
    (hRHS_nn : 0 ≤ RHS_real) (hEk_nn : ∀ k : ℕ, 0 ≤ E_k k)
    (htsum_eq_enn : (∑' k : ℕ, ENNReal.ofReal (E_k k * (r ^ 2) ^ k)) = ENNReal.ofReal RHS_real)
    (h2pic_le_Ek : ∀ k : ℕ,
      2 * π * ((∏ i ∈ Finset.range k, (a + (i : ℝ))) / (k.factorial : ℝ)) ^ 2 ≤ E_k k) :
    E_k 0 + (E_k 1 - 2 * π * a ^ 2) * r ^ 2 ≤
      2 * π + RHS_real -
        2 * π * ∑' j : ℕ,
          ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * (r ^ 2) ^ j := by
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hEk_summable : Summable (fun k : ℕ => E_k k * (r ^ 2) ^ k) :=
    summable_of_tsum_ofReal_ne_top
      (fun k => mul_nonneg (hEk_nn k) (pow_nonneg (sq_nonneg r) _))
      (htsum_eq_enn.symm ▸ ENNReal.ofReal_ne_top)
  have htsum_eq_real : (∑' k : ℕ, E_k k * (r ^ 2) ^ k) = RHS_real := by
    have h1 := htsum_eq_enn
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (hEk_nn k) (pow_nonneg (sq_nonneg r) _)) hEk_summable] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun k =>
      mul_nonneg (hEk_nn k) (pow_nonneg (sq_nonneg r) _)) hRHS_nn).mp h1
  set c_k : ℕ → ℝ := fun k =>
    ((∏ i ∈ Finset.range k, (a + (i : ℝ))) / (k.factorial : ℝ)) ^ 2
  have h2pic_summable : Summable (fun k : ℕ => 2 * π * c_k k * (r ^ 2) ^ k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg h2pi_pos.le (sq_nonneg _)) (pow_nonneg (sq_nonneg r) _))
      (fun k => mul_le_mul_of_nonneg_right (h2pic_le_Ek k) (pow_nonneg (sq_nonneg r) _))
      hEk_summable
  have hc_summable : Summable (fun k : ℕ => c_k k * (r ^ 2) ^ k) := by
    have h := h2pic_summable.mul_left (2 * π)⁻¹
    refine h.congr fun k => ?_
    field_simp [h2pi_pos.ne']
  have hEk_split : (∑' k : ℕ, E_k k * (r ^ 2) ^ k) =
      E_k 0 + E_k 1 * r ^ 2 + ∑' k : ℕ, E_k (k + 2) * (r ^ 2) ^ (k + 2) := by
    rw [← hEk_summable.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have hc_split : 2 * π * (∑' k : ℕ, c_k k * (r ^ 2) ^ k) =
      2 * π + 2 * π * a ^ 2 * r ^ 2 +
        ∑' k : ℕ, 2 * π * c_k (k + 2) * (r ^ 2) ^ (k + 2) := by
    rw [← hc_summable.sum_add_tsum_nat_add 2, mul_add, ← tsum_mul_left]
    have hc0 : c_k 0 = 1 := by simp [c_k]
    have hc1 : c_k 1 = a ^ 2 := by simp [c_k]
    have hsum2 : ∑ i ∈ Finset.range 2, c_k i * (r ^ 2) ^ i = 1 + a ^ 2 * r ^ 2 := by
      simp [Finset.sum_range_succ, hc0, hc1]
    rw [hsum2]
    have htail : (∑' i : ℕ, 2 * π * (c_k (i + 2) * (r ^ 2) ^ (i + 2))) =
        ∑' i : ℕ, 2 * π * c_k (i + 2) * (r ^ 2) ^ (i + 2) :=
      tsum_congr fun i => by ring
    rw [htail]
    ring
  have htail_le :
      (∑' k : ℕ, 2 * π * c_k (k + 2) * (r ^ 2) ^ (k + 2)) ≤
      (∑' k : ℕ, E_k (k + 2) * (r ^ 2) ^ (k + 2)) :=
    ((summable_nat_add_iff 2).mpr h2pic_summable).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_right (h2pic_le_Ek (k + 2)) (pow_nonneg (sq_nonneg r) _))
      ((summable_nat_add_iff 2).mpr hEk_summable)
  dsimp only [c_k] at hc_split
  linarith [htsum_eq_real, hEk_split, hc_split, htail_le]

/- Reduction hypotheses -/

/-- Global Mobius deformation (`lem:mobius-deformation`) with holomorphic square-root Jacobian
`u(β, z) = √(Φ_β'(z))` and explicit polynomial Taylor coefficients `A_k`. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2;
  ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    (∃ z w, q.derivative.IsRoot z ∧ q.derivative.IsRoot w ∧ q.eval z ≠ q.eval w) →
    ∃ (F : ℝ → ℂ[X]) (P : ℝ → ℝ → ℂ[X]) (u : ℂ → ℂ → ℂ) (A : ℕ → ℂ[X]),
      (∀ t : ℝ, (∀ z, q.derivative.IsRoot z → cexp (t * I) * q.eval z ≠ 1) →
        (F t).Monic ∧ (F t).natDegree = n ∧
        (∀ z, q.derivative.IsRoot z → ∃ y, (F t).derivative.IsRoot y ∧
          (F t).eval y = q.eval z / (1 - cexp (t * I) * q.eval z)) ∧
        ∀ k, Tendsto (fun r : ℝ => (C ((1 - r ^ 2 : ℂ)⁻¹) *
          ((P r t).comp (C (((1 - r ^ 2) ^ x : ℝ) : ℂ) * X) +
            C (r * cexp (-t * I)))).coeff k) (nhdsWithin 1 (Iio 1)) (nhds ((F t).coeff k))) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n ∧
          ∀ y, (P r t).derivative.IsRoot y → ∃ z, q.derivative.IsRoot z ∧
            (P r t).eval y = (q.eval z - r * cexp (-t * I)) / (1 - r * cexp (t * I) * q.eval z)) ∧
        (∀ t : ℝ, (1 - r ^ 2) ^ (-x) * (lemniscateLength (P r t)).toReal =
          ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖u ((r : ℂ) * cexp ((t : ℂ) * I)) z‖ ^ 2 ∂(μH[1]))) ∧
      ContinuousOn (Function.uncurry u) (Metric.ball (0 : ℂ) 1 ×ˢ {z : ℂ | ‖q.eval z‖ = 1}) ∧
      (∀ z ∈ {z : ℂ | ‖q.eval z‖ = 1},
        DifferentiableOn ℂ (fun β => u β z) (Metric.ball (0 : ℂ) 1) ∧
        ∀ k : ℕ, iteratedDeriv k (fun β => u β z) 0 / (k.factorial : ℂ) = (A k).eval z) ∧
      A 0 = 1 ∧
      A 1 = C (1 / 2 : ℂ) *
        (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative ∧
      ∀ k : ℕ, (A k).natDegree = n * k ∧
        (A k).leadingCoeff =
          (((∏ i ∈ Finset.range k, (a + (i : ℝ))) / (k.factorial : ℝ) : ℝ) : ℂ)

/-- Finiteness of lemniscate length and leading-coefficient weighted exterior Parseval lower
bound (`cor:weighted-exterior-parseval`) for monic polynomials with unit-circle critical values. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
  ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    lemniscateLength q ≠ ⊤ ∧
    ∀ B : ℂ[X], 2 * π * ‖B.leadingCoeff‖ ^ 2 ≤
      ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖B.eval z‖ ^ 2 ∂(μH[1])

/- Main reduction theorem -/

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn
  dsimp only
  intro q hqm hqd hqcrit hqdist
  set x : ℝ := 1 / (n : ℝ)
  set a : ℝ := (1 + x) / 2
  obtain ⟨F, P, u, A, hF, hP_all, hu_cont, hu_diff, hA0, hA1, hAk_spec⟩ :=
    h1 n hn q hqm hqd hqcrit hqdist
  obtain ⟨hq_fin, hExt⟩ := h2 n hn q hqm hqd hqcrit
  set E : Set ℂ := {z : ℂ | ‖q.eval z‖ = 1}
  have hE_closed : IsClosed E := isClosed_eq q.continuous.norm continuous_const
  have hE_compact : IsCompact E := isCompact_lemniscate hqm (by omega)
  have ha_pos : 0 < a := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hx_pos : 0 < x := one_div_pos.mpr hn_pos
    dsimp only [a]; linarith
  refine ⟨F, P, hq_fin, hF, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hP_r := (hP_all r hr).1
  have hLen_r := (hP_all r hr).2
  set f_len : ℝ → ℝ := fun t => (1 - r ^ 2) ^ (-x) * (lemniscateLength (P r t)).toReal
  have hf_nn : ∀ t : ℝ, 0 ≤ f_len t := fun t =>
    mul_nonneg (Real.rpow_nonneg h1mr2_pos.le _) ENNReal.toReal_nonneg
  obtain ⟨hf_int_Icc, htsum_eq_enn⟩ :=
    parseval_tonelli_eq hE_closed hE_compact hq_fin hr0 hr1 hf_nn hLen_r hu_cont hu_diff
  have hP_int_Icc : IntegrableOn (fun t : ℝ => (lemniscateLength (P r t)).toReal)
      (Icc (0 : ℝ) (2 * π)) := by
    have h1 := hf_int_Icc.const_mul ((1 - r ^ 2) ^ x)
    refine Integrable.congr h1 (Eventually.of_forall (fun t => ?_))
    dsimp only [f_len]
    rw [← mul_assoc, ← Real.rpow_add h1mr2_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hP_int : IntegrableOn (fun t : ℝ => (lemniscateLength (P r t)).toReal)
      (Ioo (0 : ℝ) (2 * π)) := hP_int_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨hP_r, hP_int, ?_⟩
  have hRHS_eq : (1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), f_len t =
      (1 - r ^ 2) ^ (-x) * ((1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), (lemniscateLength (P r t)).toReal) := by
    dsimp only [f_len]
    rw [integral_const_mul]
    ring
  rw [hRHS_eq] at htsum_eq_enn
  have hRHS_nn : 0 ≤ (1 - r ^ 2) ^ (-x) *
      ((1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), (lemniscateLength (P r t)).toReal) :=
    mul_nonneg (Real.rpow_nonneg h1mr2_pos.le _)
      (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ => ENNReal.toReal_nonneg))
  have hEk_nn : ∀ k : ℕ, 0 ≤ ∫ z in E, ‖(A k).eval z‖ ^ 2 ∂(μH[1]) := fun k =>
    setIntegral_nonneg hE_closed.measurableSet fun _ _ => sq_nonneg _
  have h2pic_le_Ek : ∀ k : ℕ,
      2 * π * ((∏ i ∈ Finset.range k, (a + (i : ℝ))) / (k.factorial : ℝ)) ^ 2 ≤
        ∫ z in E, ‖(A k).eval z‖ ^ 2 ∂(μH[1]) := by
    intro k
    have hbd := hExt (A k)
    have hlc := (hAk_spec k).2
    have hprod_nn : 0 ≤ (∏ i ∈ Finset.range k, (a + (i : ℝ))) / (k.factorial : ℝ) := by
      refine div_nonneg (Finset.prod_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have hnorm_lc : ‖(A k).leadingCoeff‖ ^ 2 =
        ((∏ i ∈ Finset.range k, (a + (i : ℝ))) / (k.factorial : ℝ)) ^ 2 := by
      rw [hlc, Complex.norm_real, Real.norm_of_nonneg hprod_nn]
    simpa [hnorm_lc] using hbd
  have htrunc := parseval_truncation_from_eq hRHS_nn hEk_nn htsum_eq_enn h2pic_le_Ek
  have hE0_eq : (∫ z in E, ‖(A 0).eval z‖ ^ 2 ∂(μH[1])) = (lemniscateLength q).toReal := by
    simp only [hA0, Polynomial.eval_one, norm_one, one_pow, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def]
    rfl
  have hE1_eq : (∫ z in E, ‖(A 1).eval z‖ ^ 2 ∂(μH[1])) = ∫ z in E,
      ‖(1 / 2 : ℂ) *
        (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative.eval z‖ ^ 2
        ∂(μH[1]) := by
    simp only [hA1, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hE0_eq, hE1_eq] at htrunc
  exact htrunc

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
