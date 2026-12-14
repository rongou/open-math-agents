import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H1.R1.H2
(Möbius Mass-Averaging and `k = 1` Exterior Parseval Lower Bound, `n ≥ 3`)

Follows Teng Zhang (arXiv:2611.12830, Sections 3 and 6, `prop:new-mass`, `lem:affine-second-coefficient`,
`lem:exterior-parseval`, and `eq:circle-mean-28`):
- `H1`: Möbius mass-averaging identity (`prop:new-mass`) with the `k = 1` exterior energy term
  `2π b² |h_n(p)|²` (where `b = (1 - 1/n)/2` and `h_n(p)` is extracted via Cauchy contour
  integration on a large circle `R = ∑ ‖p_k‖ + 1`), plus finiteness of `lemniscateLength p`.
- `H2`: Affine scaling relation for `h_n` (`lem:affine-second-coefficient`) combined with the
  exterior Parseval upper bound (`lem:exterior-parseval`, `cor:universal-length-bound`) for
  unit-disk critical values: `|h_n(p)| ≥ b ‖c‖ - r √(-Γ(-1/n)/Γ(b)²)`.
- `H3`: Rescaled line-deficit circular average lower bound (`eq:circle-mean-28`): using the
  uniform affine-line deficit hypothesis `> μ`, `(1 / 2π) ∫ D ≥ μ δ^(1/n) circleAverage ...`.

We prove `-(Γ(-1/n)/Γ((1 - 1/n)/2)²) ≤ n / π` cleanly via Beta-function monotonicity and assemble
the `ENNReal` inequality of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1.H2` in `main`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1

open Polynomial Complex MeasureTheory Set Filter Topology
open scoped ENNReal

section Helpers

private lemma real_beta_integrable {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1)) volume 0 1 := by
  have hc : IntervalIntegrable
      (fun t : ℝ => ((t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1))) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using hu) (by simpa using hv)
  have hr : IntervalIntegrable
      (fun t : ℝ => ((t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1)).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hc.1, Complex.reCLM.integrable_comp hc.2⟩
  refine hr.congr_ae ?_
  change ∀ᵐ t ∂volume.restrict (uIoc 0 1), _
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h1 : (t : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht0]
  have h2 : (1 - (t : ℂ)) ^ ((v : ℂ) - 1) = (((1 - t) ^ (v - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.ofReal_cpow ht1]
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma real_Gamma_mul_Gamma_eq_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.Gamma u * Real.Gamma v =
      Real.Gamma (u + v) * ∫ t in (0 : ℝ)..1, t ^ (u - 1) * (1 - t) ^ (v - 1) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (u : ℂ)) (t := (v : ℂ))
    (by simpa using hu) (by simpa using hv)
  have hb : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ((∫ t in (0 : ℝ)..1, t ^ (u - 1) * (1 - t) ^ (v - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1 : (t : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht0]
    have h2 : (1 - (t : ℂ)) ^ ((v : ℂ) - 1) = (((1 - t) ^ (v - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.ofReal_cpow ht1]
    rw [h1, h2, Complex.ofReal_mul]
  rw [hb, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

private lemma H_sq_le {n : ℕ} (hn : 2 ≤ n) :
    -(Real.Gamma (-(n : ℝ)⁻¹) / (Real.Gamma ((1 - (n : ℝ)⁻¹) / 2)) ^ 2) ≤ (n : ℝ) / Real.pi := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set x : ℝ := (n : ℝ)⁻¹
  have hx0 : 0 < x := by positivity
  have h1x : 0 < 1 - x := by
    have : x ≤ 1 / 2 := by
      dsimp only [x]
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  have hb : 0 < (1 - x) / 2 := by linarith
  have hGneg : Real.Gamma (1 - x) = (-x) * Real.Gamma (-x) := by
    have := Real.Gamma_add_one (show -x ≠ 0 by linarith)
    rwa [show -x + 1 = 1 - x by ring] at this
  have hbg_b := real_Gamma_mul_Gamma_eq_beta hb hb
  have hbg_half := real_Gamma_mul_Gamma_eq_beta (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hadd_b : (1 - x) / 2 + (1 - x) / 2 = 1 - x := by ring
  rw [hadd_b, ← sq] at hbg_b
  have hhalf_val : ∫ t in (0 : ℝ)..1,
      t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) = Real.pi := by
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, one_mul,
      Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le] at hbg_half
    exact hbg_half.symm
  have hmono : ∫ t in (0 : ℝ)..1,
      t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤
      ∫ t in (0 : ℝ)..1,
      t ^ ((1 - x) / 2 - 1) * (1 - t) ^ ((1 - x) / 2 - 1) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (real_beta_integrable (by norm_num) (by norm_num))
      (real_beta_integrable hb hb) fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [Real.zero_rpow (show (1 / 2 : ℝ) - 1 ≠ 0 by norm_num),
        Real.zero_rpow (show (1 - x) / 2 - 1 ≠ 0 by linarith)]
      simp
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp only [sub_self]
        rw [Real.zero_rpow (show (1 / 2 : ℝ) - 1 ≠ 0 by norm_num),
          Real.zero_rpow (show (1 - x) / 2 - 1 ≠ 0 by linarith)]
        simp
      · have h1t0 : 0 < 1 - t := sub_pos.mpr ht1
        have h1 : t ^ ((1 / 2 : ℝ) - 1) ≤ t ^ ((1 - x) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith)
        have h2 : (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤ (1 - t) ^ ((1 - x) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge h1t0 (by linarith) (by linarith)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [hhalf_val] at hmono
  have hG1x : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos h1x
  have hGb : 0 < Real.Gamma ((1 - x) / 2) := Real.Gamma_pos_of_pos hb
  have hpi_le : Real.Gamma (1 - x) * Real.pi ≤ Real.Gamma ((1 - x) / 2) ^ 2 := by
    rw [hbg_b]
    exact mul_le_mul_of_nonneg_left hmono hG1x.le
  have hrew : -(Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2) =
      (n : ℝ) * Real.Gamma (1 - x) / Real.Gamma ((1 - x) / 2) ^ 2 := by
    have : -Real.Gamma (-x) = (n : ℝ) * Real.Gamma (1 - x) := by
      have hxn : x * (n : ℝ) = 1 := inv_mul_cancel₀ hn_pos.ne'
      nlinarith [hGneg]
    rw [← neg_div, this]
  rw [hrew, div_le_div_iff₀ (pow_pos hGb 2) Real.pi_pos]
  nlinarith [hpi_le, hn_pos]

end Helpers

/-- Möbius mass-averaging identity (`prop:new-mass`) with the `k = 1` exterior energy term for
degree `n ≥ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
    (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
    ∃ (F : ℝ → ℂ[X]) (D : ℝ → ℝ),
      Erdos114.lemniscateLength p ≠ ⊤ ∧
      (∀ t : ℝ, D t = (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * (F t).eval (Complex.exp ((θ : ℂ) *
          Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ))) ∧
      (∀ t : ℝ, (∀ x : ℂ, p.derivative.IsRoot x →
          Complex.exp ((t : ℂ) * Complex.I) * p.eval x ≠ 1) →
        (F t).Monic ∧ (F t).natDegree = n ∧ ∀ x : ℂ, p.derivative.IsRoot x →
          ∃ y : ℂ, (F t).derivative.IsRoot y ∧
            (F t).eval y = p.eval x / (1 - Complex.exp ((t : ℂ) * Complex.I) * p.eval x)) ∧
      IntegrableOn D (Set.Ioo 0 (2 * Real.pi)) ∧
      (Erdos114.lemniscateLength p).toReal +
        2 * Real.pi * (((1 - (n : ℝ)⁻¹) / 2) ^ 2) * (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
          (p.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
          (p.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
          (∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ + 1)‖ / (2 * Real.pi)) ^ 2 +
        (1 / (2 * Real.pi)) * ∫ t in Set.Ioo 0 (2 * Real.pi), D t ≤
        2 * Real.pi - 2 * Real.pi * Real.Gamma (-(n : ℝ)⁻¹) /
          (Real.Gamma ((1 - (n : ℝ)⁻¹) / 2)) ^ 2

/-- Affine second-coefficient and exterior Parseval lower bound (`lem:affine-second-coefficient`
and `lem:exterior-parseval`) for `3 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
    (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    ∀ c : ℂ, ∀ r : ℝ, 0 < r → (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x - c‖ ≤ r) →
      ((1 - (n : ℝ)⁻¹) / 2) * ‖c‖ -
          r * Real.sqrt (-(Real.Gamma (-(n : ℝ)⁻¹) / (Real.Gamma ((1 - (n : ℝ)⁻¹) / 2)) ^ 2)) ≤
        ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
          (p.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
          (p.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
          (∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ + 1)‖ / (2 * Real.pi)

/-- Rescaled line-deficit circular average lower bound (`eq:circle-mean-28`) for `3 ≤ n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ μ : ℝ, 0 < μ →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧ ‖F.eval x - F.eval y‖ = 2) →
      (∀ x y : ℂ, F.derivative.IsRoot x → F.derivative.IsRoot y → ‖F.eval x - F.eval y‖ ≤ 2) →
      ∀ w₀ : ℂ, ∀ ψ : ℝ, μ <
        (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
            (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
      ∀ x₁ x₂ : ℂ, p.derivative.IsRoot x₁ → p.derivative.IsRoot x₂ → p.eval x₁ ≠ p.eval x₂ →
      ∀ (F : ℝ → ℂ[X]) (D : ℝ → ℝ),
        (∀ t : ℝ, D t = (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (Complex.exp ((t : ℂ) * Complex.I) * (F t).eval (Complex.exp ((θ : ℂ) *
            Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ))) →
        (∀ t : ℝ, (∀ x : ℂ, p.derivative.IsRoot x →
            Complex.exp ((t : ℂ) * Complex.I) * p.eval x ≠ 1) →
          (F t).Monic ∧ (F t).natDegree = n ∧ ∀ x : ℂ, p.derivative.IsRoot x →
            ∃ y : ℂ, (F t).derivative.IsRoot y ∧
              (F t).eval y = p.eval x / (1 - Complex.exp ((t : ℂ) * Complex.I) * p.eval x)) →
        IntegrableOn D (Set.Ioo 0 (2 * Real.pi)) →
        μ * (‖p.eval x₁ - p.eval x₂‖ / 2) ^ ((n : ℝ)⁻¹) *
            Real.circleAverage (fun ξ : ℂ =>
              ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
              ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1 ≤
          (1 / (2 * Real.pi)) * ∫ t in Set.Ioo 0 (2 * Real.pi), D t

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn μ hμ hLine p hp hdp hcp hp_unit x₁ x₂ hx₁ hx₂ hne12 c r hr hball
  obtain ⟨F, D, hp_fin, hD, hF, hint, hmass⟩ :=
    h1 n hn p hp hdp hcp hp_unit ⟨x₁, x₂, hx₁, hx₂, hne12⟩
  set h : ℝ := ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
    (p.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
    (p.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
    (∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ + 1)‖ / (2 * Real.pi)
  have hh0 : 0 ≤ h := by dsimp only [h]; positivity
  have hh_pre : ((1 - (n : ℝ)⁻¹) / 2) * ‖c‖ -
      r * Real.sqrt (-(Real.Gamma (-(n : ℝ)⁻¹) / (Real.Gamma ((1 - (n : ℝ)⁻¹) / 2)) ^ 2)) ≤ h :=
    h2 n hn p hp hdp hcp hp_unit c r hr hball
  have hsqrt_le : Real.sqrt (-(Real.Gamma (-(n : ℝ)⁻¹) /
      (Real.Gamma ((1 - (n : ℝ)⁻¹) / 2)) ^ 2)) ≤ Real.sqrt ((n : ℝ) / Real.pi) :=
    Real.sqrt_le_sqrt (H_sq_le (by omega))
  have hh_lo : ((1 - (n : ℝ)⁻¹) / 2) * ‖c‖ - Real.sqrt ((n : ℝ) / Real.pi) * r ≤ h := by
    have hmul : r * Real.sqrt (-(Real.Gamma (-(n : ℝ)⁻¹) /
        (Real.Gamma ((1 - (n : ℝ)⁻¹) / 2)) ^ 2)) ≤ r * Real.sqrt ((n : ℝ) / Real.pi) :=
      mul_le_mul_of_nonneg_left hsqrt_le hr.le
    linarith
  have hD_avg := h3 n hn μ hμ hLine p hp hdp hp_unit x₁ x₂ hx₁ hx₂ hne12 F D hD hF hint
  have hreal : (Erdos114.lemniscateLength p).toReal +
      (2 * Real.pi * (((1 - (n : ℝ)⁻¹) / 2) ^ 2) * h ^ 2 +
        μ * (‖p.eval x₁ - p.eval x₂‖ / 2) ^ ((n : ℝ)⁻¹) *
          Real.circleAverage (fun ξ : ℂ =>
            ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
            ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1) ≤
      2 * Real.pi - 2 * Real.pi * Real.Gamma (-(n : ℝ)⁻¹) /
        (Real.Gamma ((1 - (n : ℝ)⁻¹) / 2)) ^ 2 := by
    linarith
  have havg_nn : 0 ≤ Real.circleAverage (fun ξ : ℂ =>
      ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
      ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => by positivity
  have hE_nn : 0 ≤ 2 * Real.pi * (((1 - (n : ℝ)⁻¹) / 2) ^ 2) * h ^ 2 +
      μ * (‖p.eval x₁ - p.eval x₂‖ / 2) ^ ((n : ℝ)⁻¹) *
        Real.circleAverage (fun ξ : ℂ =>
          ‖1 - ξ * p.eval x₁‖ ^ (-(n : ℝ)⁻¹) *
          ‖1 - ξ * p.eval x₂‖ ^ (-(n : ℝ)⁻¹)) 0 1 :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg hμ.le (by positivity)) havg_nn)
  refine ⟨h, hh0, hh_lo, ?_⟩
  rw [← ENNReal.ofReal_toReal hp_fin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hE_nn]
  exact ENNReal.ofReal_le_ofReal hreal

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1
