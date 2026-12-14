import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H2.R1.H1 (`3 ≤ n`) (prop:new-mass + lem:mobius-deformation
+ lem:circle-line-limit + lem:exterior-coefficients at k = 1).

We split prop:new-mass into three clean, independent analytical leaves:
- H1 (lem:mobius-deformation + eq:new-parseval + lem:exterior-coefficients at k = 1 +
  lem:hypergeometric-connection): existence of the boundary Mobius family F and normalized
  interior family P(r, t) with boundary critical values, coefficient convergence as r -> 1^-,
  integrability of deformed lengths, and the pre-limit Parseval + k = 1 exterior energy +
  hypergeometric asymptotic bound.
- H2 (lem:circle-line-limit): for every non-exceptional direction t, the scaled length
  difference (1 - r^2)^(-1/n) * (L_0 - L(P(r, t))) converges as r -> 1^- to the line deficit D(t).
- H3 (prop:new-mass Step 2, via lem:local-model + lem:critical-compactness): the integral of the
  negative part max(0, (1 - r^2)^(-1/n) * (L(P(r, t)) - L_0)) over (0, 2 pi) tends to 0 as r -> 1^-.

In main, taking r_k = 1 - 1 / (k + 2) -> 1^- and applying Fatou's lemma to both negative and
positive parts of D_{r_k} yields D >= 0 a.e., IntegrableOn D (0, 2 pi), and the exact mass bound.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Set Filter Complex Erdos114
open scoped Real

section Helpers

private lemma norm_mobius_unit (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) (v : ℂ)
    (hv : ‖v‖ = 1) :
    ‖(v - r * cexp (-t * I)) / (1 - r * cexp (t * I) * v)‖ = 1 := by
  set β : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * I)
  have hβ_conj : starRingEnd ℂ β = (r : ℂ) * Complex.exp (-(t : ℂ) * I) := by
    simp [β, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  have hβ_norm : ‖β‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hv_mul : v * starRingEnd ℂ v = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv, one_pow, Complex.ofReal_one]
  have hrel : starRingEnd ℂ (1 - β * v) = starRingEnd ℂ v * (v - starRingEnd ℂ β) := by
    rw [map_sub, map_one, map_mul, mul_sub, mul_comm (starRingEnd ℂ v) v, hv_mul]
    ring
  have hnorm_eq : ‖1 - β * v‖ = ‖v - starRingEnd ℂ β‖ := by
    calc ‖1 - β * v‖
        = ‖starRingEnd ℂ (1 - β * v)‖ := (Complex.norm_conj _).symm
      _ = ‖starRingEnd ℂ v * (v - starRingEnd ℂ β)‖ := by rw [hrel]
      _ = ‖starRingEnd ℂ v‖ * ‖v - starRingEnd ℂ β‖ := norm_mul _ _
      _ = ‖v - starRingEnd ℂ β‖ := by rw [Complex.norm_conj, hv, one_mul]
  have hden_ne : ‖1 - β * v‖ ≠ 0 := by
    have hlt : ‖β * v‖ < 1 := by
      rw [norm_mul, hβ_norm, hv, mul_one]
      exact hr.2
    have hpos : 0 < ‖(1 : ℂ)‖ - ‖β * v‖ := by simpa using sub_pos.mpr hlt
    exact (lt_of_lt_of_le hpos (norm_sub_norm_le 1 (β * v))).ne'
  rw [← hβ_conj, norm_div, ← hnorm_eq, div_self hden_ne]

private lemma finite_exceptional_dirs {n : ℕ} (hn : 3 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdq : q.natDegree = n) :
    ({t ∈ Ioo (0 : ℝ) (2 * π) |
      ∃ x : ℂ, q.derivative.IsRoot x ∧ cexp (t * I) * q.eval x = 1}).Finite := by
  have hq'_ne : q.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℂ[X] => p.coeff (n - 1)) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, ← hdq, hq.coeff_natDegree, one_mul] at hc
    have h2 : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast h1
    rw [hdq, h2] at hc
    exact (Nat.cast_ne_zero.mpr (by omega) : (n : ℂ) ≠ 0) hc
  have hroots : ({x : ℂ | q.derivative.IsRoot x}).Finite := by
    refine (q.derivative.roots.toFinset.finite_toSet).subset ?_
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq'_ne]
    exact hx
  have hsub : {t ∈ Ioo (0 : ℝ) (2 * π) |
      ∃ x : ℂ, q.derivative.IsRoot x ∧ cexp (t * I) * q.eval x = 1} ⊆
      ⋃ x ∈ ({x : ℂ | q.derivative.IsRoot x}),
        {t ∈ Ioo (0 : ℝ) (2 * π) | cexp (t * I) * q.eval x = 1} := by
    intro t ⟨ht, x, hx, h1⟩
    exact Set.mem_biUnion hx ⟨ht, h1⟩
  refine (hroots.biUnion fun x _ => ?_).subset hsub
  refine Set.Subsingleton.finite ?_
  intro t₁ ⟨ht₁, h1⟩ t₂ ⟨ht₂, h2⟩
  have hv_ne : q.eval x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hexp : Complex.exp ((t₁ : ℂ) * I) = Complex.exp ((t₂ : ℂ) * I) :=
    mul_right_cancel₀ hv_ne (h1.trans h2.symm)
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hdiff : t₁ - t₂ = (k : ℝ) * (2 * π) := by
    have hI : ((t₁ - t₂ : ℝ) : ℂ) * I = ((k : ℝ) * (2 * π) : ℂ) * I := by
      push_cast
      linear_combination hk
    have hC : ((t₁ - t₂ : ℝ) : ℂ) = (((k : ℝ) * (2 * π) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul] using mul_right_cancel₀ Complex.I_ne_zero hI
    exact Complex.ofReal_injective hC
  have hpi : 0 < 2 * π := by positivity
  have hk_lt : (k : ℝ) < 1 := by
    have : (k : ℝ) * (2 * π) < 1 * (2 * π) := by
      rw [← hdiff, one_mul]
      linarith [ht₁.2, ht₂.1]
    exact lt_of_mul_lt_mul_right this hpi.le
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by
    have : (-1 : ℝ) * (2 * π) < (k : ℝ) * (2 * π) := by
      rw [← hdiff]
      linarith [ht₁.1, ht₂.2]
    exact lt_of_mul_lt_mul_right this hpi.le
  have hk0 : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast hk_lt
    have h2' : -1 < k := by exact_mod_cast hk_gt
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hdiff
  linarith

end Helpers


/-- Mobius deformation family (F, P) with boundary critical values, coefficient convergence
at non-exceptional directions, integrability of deformed lemniscate lengths, and the pre-limit
Parseval + k=1 exterior energy + hypergeometric asymptotic bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let b : ℝ := (1 - x) / 2;
  ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
    (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    (∃ z w, q.derivative.IsRoot z ∧ q.derivative.IsRoot w ∧ q.eval z ≠ q.eval w) →
    ∃ (F : ℝ → ℂ[X]) (P : ℝ → ℝ → ℂ[X]),
      lemniscateLength q ≠ ⊤ ∧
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
        IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π))) ∧
      ∀ ε > 0, ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₀ 1,
        (lemniscateLength q).toReal +
        2 * π * b ^ 2 * (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
          (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
          (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
          (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1)‖ / (2 * π)) ^ 2 * r ^ 2 +
        (1 / (2 * π)) * ∫ t in Ioo 0 (2 * π), (1 - r ^ 2) ^ (-x) *
          ((lemniscateLength (X ^ n - 1)).toReal - (lemniscateLength (P r t)).toReal) ≤
        2 * π - 2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2 + ε

/-- Circle-to-line limit (lem:circle-line-limit): if normalized degree-n polynomials P r
converge after rescaling and translation to a monic degree-n polynomial F_t as r -> 1^-,
then (1 - r^2)^(-1/n) * (L_0 - lemniscateLength (P r)) converges to the line deficit D(F_t, t). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (t : ℝ) (F_t : ℂ[X]) (P : ℝ → ℂ[X]),
    F_t.Monic → F_t.natDegree = n →
    (∀ r ∈ Ioo (0 : ℝ) 1, (P r).Monic ∧ (P r).natDegree = n ∧
      ∀ y, (P r).derivative.IsRoot y → ‖(P r).eval y‖ = 1) →
    (∀ k, Tendsto (fun r : ℝ => (C ((1 - r ^ 2 : ℂ)⁻¹) *
        ((P r).comp (C (((1 - r ^ 2) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * X) +
          C (r * cexp (-t * I)))).coeff k)
      (nhdsWithin 1 (Iio 1)) (nhds (F_t.coeff k))) →
    Tendsto (fun r : ℝ => (1 - r ^ 2) ^ (-(1 / (n : ℝ))) *
        ((lemniscateLength (X ^ n - 1)).toReal -
          (lemniscateLength (P r)).toReal))
      (nhdsWithin 1 (Iio 1))
      (nhds ((1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) π, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (cexp (t * I) * F_t.eval (cexp (θ * I) *
          ((x : ℂ) + (h : ℂ) * I))).re = -1 / 2}).ncard : ℝ))))

/-- Exceptional-direction negative part vanishes (prop:new-mass Step 2, via lem:local-model
and lem:critical-compactness): the integral of max(0, (1 - r^2)^(-1/n) * (L(P r t) - L_0))
over (0, 2 pi) tends to 0 as r -> 1^-. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
    (∀ x, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    ∀ P : ℝ → ℝ → ℂ[X],
      (∀ r ∈ Ioo (0 : ℝ) 1,
        (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n ∧
          ∀ y, (P r t).derivative.IsRoot y → ∃ x, q.derivative.IsRoot x ∧
            (P r t).eval y = (q.eval x - r * cexp (-t * I)) / (1 - r * cexp (t * I) * q.eval x)) ∧
        IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π))) →
      Tendsto (fun r : ℝ => ∫ t in Ioo 0 (2 * π),
          max 0 ((1 - r ^ 2) ^ (-(1 / (n : ℝ))) *
            ((lemniscateLength (P r t)).toReal -
              (lemniscateLength (X ^ n - 1)).toReal)))
        (nhdsWithin 1 (Iio 1)) (nhds 0)


theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn q hq hdq hcq hunit hmulti
  obtain ⟨F, P, hq_fin, hF, hP, hbound⟩ := h1 n hn q hq hdq hcq hunit hmulti
  let D : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) π, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (Complex.exp ((t : ℂ) * I) * (F t).eval (Complex.exp ((θ : ℂ) *
        I) * ((x : ℂ) + (h : ℂ) * I))).re = -1 / 2}).ncard : ℝ))
  set J : Set ℝ := Ioo (0 : ℝ) (2 * π)
  set μ : Measure ℝ := volume.restrict J
  have : IsFiniteMeasure μ := ⟨by simp only [μ, J, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_lt_top⟩
  set L₀ : ℝ := (lemniscateLength (X ^ n - 1)).toReal
  set U : ℝ := 2 * π - 2 * π * Real.Gamma (-(1 / (n : ℝ))) /
    Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2
  set Y : ℝ := ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
    (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
    (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
    (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1)‖ / (2 * π)
  set b : ℝ := (1 - 1 / (n : ℝ)) / 2
  set r : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hr_mem : ∀ k : ℕ, r k ∈ Ioo (0 : ℝ) 1 := by
    intro k
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hlt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hr_tend : Tendsto r atTop (nhdsWithin 1 (Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) := by
        have h' := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
        simpa [Function.comp_def] using h'
      simpa [r] using tendsto_const_nhds.sub h0
    · exact Eventually.of_forall fun k => (hr_mem k).2
  let Dseq : ℕ → ℝ → ℝ := fun k t =>
    (1 - (r k) ^ 2) ^ (-(1 / (n : ℝ))) *
      (L₀ - (lemniscateLength (P (r k) t)).toReal)
  let Dpos : ℕ → ℝ → ℝ := fun k t => max 0 (Dseq k t)
  let Dneg : ℕ → ℝ → ℝ := fun k t => max 0 (-Dseq k t)
  have hDseq_int : ∀ k : ℕ, Integrable (Dseq k) μ := by
    intro k
    have hPint : Integrable (fun t => (lemniscateLength (P (r k) t)).toReal) μ :=
      (hP (r k) (hr_mem k)).2
    exact ((integrable_const L₀).sub hPint).const_mul _
  have hDpos_int : ∀ k : ℕ, Integrable (Dpos k) μ := fun k =>
    (integrable_const (0 : ℝ)).sup (hDseq_int k)
  have hDneg_int : ∀ k : ℕ, Integrable (Dneg k) μ := fun k =>
    (integrable_const (0 : ℝ)).sup (hDseq_int k).neg
  have hE_fin : ({t ∈ J | ∃ x : ℂ, q.derivative.IsRoot x ∧
      cexp (t * I) * q.eval x = 1}).Finite :=
    finite_exceptional_dirs hn hq hdq
  have hae_tend : ∀ᵐ t ∂μ, Tendsto (fun k => Dseq k t) atTop (nhds (D t)) := by
    have hzero : μ {t ∈ J | ∃ x : ℂ, q.derivative.IsRoot x ∧
        cexp (t * I) * q.eval x = 1} = 0 :=
      nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le J _).trans (hE_fin.measure_zero volume).le)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hzero] with t htJ htE
    have hnonexc : ∀ x : ℂ, q.derivative.IsRoot x → cexp (t * I) * q.eval x ≠ 1 := by
      intro x hx h1
      exact htE ⟨htJ, x, hx, h1⟩
    obtain ⟨hFm, hFd, _, hFconv⟩ := hF t hnonexc
    have hPcrit : ∀ s ∈ Ioo (0 : ℝ) 1,
        (P s t).Monic ∧ (P s t).natDegree = n ∧
        ∀ y : ℂ, (P s t).derivative.IsRoot y → ‖(P s t).eval y‖ = 1 := by
      intro s hs
      obtain ⟨hPm, hPd, hPc⟩ := (hP s hs).1 t
      refine ⟨hPm, hPd, fun y hy => ?_⟩
      obtain ⟨x, hx, hval⟩ := hPc y hy
      rw [hval]
      exact norm_mobius_unit s hs t (q.eval x) (hunit x hx)
    exact (h2 n hn t (F t) (fun s => P s t) hFm hFd hPcrit hFconv).comp hr_tend
  have hD_meas : AEStronglyMeasurable D μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hDseq_int k).aestronglyMeasurable) hae_tend
  have hDneg_tend : Tendsto (fun k => ∫ t, Dneg k t ∂μ) atTop (nhds 0) := by
    have h3_res := (h3 n hn q hq hdq hcq hunit P hP).comp hr_tend
    refine h3_res.congr fun k => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp only [Dneg, Dseq]
    congr 1
    ring
  have hD_nonneg : ∀ᵐ t ∂μ, 0 ≤ D t := by
    have hfatou : ∫⁻ t, ENNReal.ofReal (max 0 (-D t)) ∂μ ≤
        liminf (fun k => ∫⁻ t, ENNReal.ofReal (Dneg k t) ∂μ) atTop := by
      have hlim : (fun t => ENNReal.ofReal (max 0 (-D t))) =ᵐ[μ]
          fun t => liminf (fun k => ENNReal.ofReal (Dneg k t)) atTop := by
        filter_upwards [hae_tend] with t ht
        have ht' : Tendsto (fun k => ENNReal.ofReal (Dneg k t)) atTop
            (nhds (ENNReal.ofReal (max 0 (-D t)))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((continuous_const.max continuous_neg).continuousAt.tendsto.comp ht)
        exact ht'.liminf_eq.symm
      rw [lintegral_congr_ae hlim]
      exact lintegral_liminf_le' fun k =>
        (hDneg_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hlim_zero : liminf (fun k => ∫⁻ t, ENNReal.ofReal (Dneg k t) ∂μ) atTop = 0 := by
      have hrew : (fun k => ∫⁻ t, ENNReal.ofReal (Dneg k t) ∂μ) =
          fun k => ENNReal.ofReal (∫ t, Dneg k t ∂μ) := by
        ext k
        exact (ofReal_integral_eq_lintegral_ofReal (hDneg_int k)
          (Eventually.of_forall fun t => le_max_left 0 _)).symm
      rw [hrew]
      have ht0 : Tendsto (fun k => ENNReal.ofReal (∫ t, Dneg k t ∂μ)) atTop (nhds 0) := by
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hDneg_tend
      exact ht0.liminf_eq
    rw [hlim_zero, nonpos_iff_eq_zero] at hfatou
    have hae0 := (lintegral_eq_zero_iff'
      ((continuous_const (y := (0 : ℝ)).max continuous_neg).comp_aestronglyMeasurable hD_meas).aemeasurable.ennreal_ofReal).mp
      hfatou
    filter_upwards [hae0] with t ht
    have hle0 : max 0 (-D t) ≤ 0 := ENNReal.ofReal_eq_zero.mp ht
    linarith [le_max_right (0 : ℝ) (-D t)]
  set B : ℝ := 2 * π * (U - (lemniscateLength q).toReal -
    2 * π * b ^ 2 * Y ^ 2)
  have hDpos_limsup : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∫ t, Dpos k t ∂μ ≤ B + ε := by
    intro ε hε
    have hpi : 0 < 2 * π := by positivity
    obtain ⟨r₀, hr₀, hbr⟩ := hbound (ε / (6 * π)) (by positivity)
    have h1_ev : ∀ᶠ k in atTop, r k ∈ Ioo r₀ 1 := by
      have hlt : ∀ᶠ k in atTop, r₀ < r k :=
        (tendsto_nhdsWithin_iff.mp hr_tend).1.eventually (Ioi_mem_nhds hr₀.2)
      filter_upwards [hlt] with k hk
      exact ⟨hk, (hr_mem k).2⟩
    have h2_ev : ∀ᶠ k in atTop,
        2 * π * b ^ 2 * Y ^ 2 * (1 - (r k) ^ 2) ≤ ε / (6 * π) := by
      have ht : Tendsto (fun k => 2 * π * b ^ 2 * Y ^ 2 * (1 - (r k) ^ 2))
          atTop (nhds 0) := by
        have hr1 : Tendsto r atTop (nhds 1) := (tendsto_nhdsWithin_iff.mp hr_tend).1
        have hsq : Tendsto (fun k => 1 - (r k) ^ 2) atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hr1.pow 2)
        simpa using hsq.const_mul (2 * π * b ^ 2 * Y ^ 2)
      exact ht.eventually (Iic_mem_nhds (by positivity))
    have h3_ev : ∀ᶠ k in atTop, ∫ t, Dneg k t ∂μ ≤ ε / 3 :=
      hDneg_tend.eventually (Iic_mem_nhds (by positivity))
    filter_upwards [h1_ev, h2_ev, h3_ev] with k hk1 hk2 hk3
    have hbk := hbr (r k) hk1
    change (lemniscateLength q).toReal + 2 * π * b ^ 2 * Y ^ 2 * (r k) ^ 2 +
      (1 / (2 * π)) * ∫ t, Dseq k t ∂μ ≤ U + ε / (6 * π) at hbk
    have hsplit : ∫ t, Dpos k t ∂μ = (∫ t, Dseq k t ∂μ) + (∫ t, Dneg k t ∂μ) := by
      rw [← integral_add (hDseq_int k) (hDneg_int k)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [Dpos, Dneg]
      rcases le_total 0 (Dseq k t) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), add_zero]
      · rw [max_eq_left h, max_eq_right (by linarith), add_neg_cancel]
    have hseq_le : ∫ t, Dseq k t ∂μ ≤ B + 2 * ε / 3 := by
      have hstep : (1 / (2 * π)) * ∫ t, Dseq k t ∂μ ≤
          U - (lemniscateLength q).toReal -
            2 * π * b ^ 2 * Y ^ 2 + ε / (3 * π) := by
        have hadd : ε / (6 * π) + ε / (6 * π) = ε / (3 * π) := by ring
        linarith [hbk, hk2, hadd]
      have hmul := mul_le_mul_of_nonneg_left hstep hpi.le
      have hcancel : 2 * π * ((1 / (2 * π)) * ∫ t, Dseq k t ∂μ) =
          ∫ t, Dseq k t ∂μ := by field_simp
      rw [hcancel] at hmul
      have hpi_cancel : 2 * π * (ε / (3 * π)) = 2 * ε / 3 := by field_simp
      linarith
    linarith
  have hB_nonneg : 0 ≤ B := by
    by_contra hlt
    push Not at hlt
    have hev := hDpos_limsup (-B / 2) (by linarith)
    obtain ⟨k, hk⟩ := hev.exists
    have hpos : 0 ≤ ∫ t, Dpos k t ∂μ :=
      integral_nonneg fun t => le_max_left 0 _
    linarith
  have hlintegral_le : ∫⁻ t, ENNReal.ofReal (D t) ∂μ ≤ ENNReal.ofReal B := by
    have hfatou : ∫⁻ t, ENNReal.ofReal (D t) ∂μ ≤
        liminf (fun k => ∫⁻ t, ENNReal.ofReal (Dpos k t) ∂μ) atTop := by
      have hlim : (fun t => ENNReal.ofReal (D t)) =ᵐ[μ]
          fun t => liminf (fun k => ENNReal.ofReal (Dpos k t)) atTop := by
        filter_upwards [hae_tend, hD_nonneg] with t ht h0
        have ht' : Tendsto (fun k => ENNReal.ofReal (Dpos k t)) atTop
            (nhds (ENNReal.ofReal (max 0 (D t)))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((continuous_const.max continuous_id).continuousAt.tendsto.comp ht)
        rw [max_eq_right h0] at ht'
        exact ht'.liminf_eq.symm
      rw [lintegral_congr_ae hlim]
      exact lintegral_liminf_le' fun k =>
        (hDpos_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    refine hfatou.trans ?_
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        liminf (fun k => ∫⁻ t, ENNReal.ofReal (Dpos k t) ∂μ) atTop ≤ ENNReal.ofReal (B + ε) := by
      intro ε hε
      refine liminf_le_of_frequently_le' ((hDpos_limsup ε hε).frequently.mono fun k hk => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hDpos_int k)
        (Eventually.of_forall fun t => le_max_left 0 _)]
      exact ENNReal.ofReal_le_ofReal hk
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := (atTop : Filter ℕ)))
      (g := fun m : ℕ => ENNReal.ofReal (B + 1 / ((m : ℝ) + 1))) ?_ fun m =>
      hle_eps (1 / ((m : ℝ) + 1)) (by positivity)
    have h0 : Tendsto (fun m : ℕ => B + 1 / ((m : ℝ) + 1)) atTop (nhds B) := by
      have h' := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
      have h'' : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) := by
        simpa [Function.comp_def] using h'
      simpa using tendsto_const_nhds.add h''
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  have hD_int : IntegrableOn D J := by
    refine ⟨hD_meas, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (fun t => ‖D t‖ₑ) =ᵐ[μ] fun t => ENNReal.ofReal (D t) := by
      filter_upwards [hD_nonneg] with t ht
      exact Real.enorm_eq_ofReal ht
    rw [lintegral_congr_ae heq]
    exact lt_of_le_of_lt hlintegral_le ENNReal.ofReal_lt_top
  refine ⟨F, D, hq_fin, fun _ => rfl, fun t ht => ?_, hD_int, ?_⟩
  · obtain ⟨hFm, hFd, hFc, _⟩ := hF t ht
    exact ⟨hFm, hFd, hFc⟩
  · have hint_le : ∫ t in J, D t ≤ B := by
      have h1' : ENNReal.ofReal (∫ t in J, D t) ≤ ENNReal.ofReal B := by
        rw [ofReal_integral_eq_lintegral_ofReal hD_int hD_nonneg]
        exact hlintegral_le
      exact (ENNReal.ofReal_le_ofReal_iff hB_nonneg).mp h1'
    have hpi : 0 < 2 * π := by positivity
    have hmean_le : (1 / (2 * π)) * ∫ t in J, D t ≤
        U - (lemniscateLength q).toReal - 2 * π * b ^ 2 * Y ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / (2 * π))
      have hcancel : (1 / (2 * π)) * B =
          U - (lemniscateLength q).toReal - 2 * π * b ^ 2 * Y ^ 2 := by
        simp only [B]
        field_simp
      linarith
    have hq_le : (lemniscateLength q).toReal + 2 * π * b ^ 2 * Y ^ 2 +
        (1 / (2 * π)) * ∫ t in J, D t ≤ U := by
      linarith
    have hb_eq : b = (1 - (n : ℝ)⁻¹) / 2 := by dsimp only [b]; rw [one_div]
    have hU_eq : U = 2 * π - 2 * π * Real.Gamma (-(n : ℝ)⁻¹) /
        (Real.Gamma ((1 - (n : ℝ)⁻¹) / 2)) ^ 2 := by
      dsimp only [U]; rw [one_div]
    dsimp only [Y] at hq_le
    rw [hb_eq, hU_eq] at hq_le
    exact hq_le

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1
