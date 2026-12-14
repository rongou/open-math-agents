import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.Prod.Lex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
section

noncomputable section
open FormalMultilinearSeries Filter Set
open scoped Topology NNReal ENNReal
namespace YMAux.Wick

def coefD (c : ℕ → ℝ) (n : ℕ) : ℝ := (n+1 : ℝ) * c (n+1)

theorem scalarDeriv_series {c : ℕ → ℝ} {f : ℝ → ℝ} {R : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (ofScalars ℝ c) 0 R) :
    HasFPowerSeriesOnBall (deriv f) (ofScalars ℝ (coefD c)) 0 R := by
  let L : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1:ℝ)
  have H := L.comp_hasFPowerSeriesOnBall h.fderiv
  have hp : L.compFormalMultilinearSeries (ofScalars ℝ c).derivSeries = ofScalars ℝ (coefD c) := by
    ext n
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self
      ((L.compFormalMultilinearSeries (ofScalars ℝ c).derivSeries) n)]
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self ((ofScalars ℝ (coefD c)) n)]
    congr 2
    change (ofScalars ℝ c).derivSeries.coeff n 1 = (ofScalars ℝ (coefD c)).coeff n
    rw [derivSeries_coeff_one, coeff_ofScalars, coeff_ofScalars]
    simp [coefD, nsmul_eq_mul, Nat.cast_succ]
  rw [hp] at H
  exact H.congr (fun r _ => by simp [L])


theorem ofScalars_coeff_self (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    ofScalars ℝ p.coeff = p := by
  ext n
  rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self ((ofScalars ℝ p.coeff) n)]
  rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p n)]
  congr 2
  exact coeff_ofScalars

def coefPrimitive (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => c n / (n+1 : ℝ)

theorem coefD_coefPrimitive (c : ℕ → ℝ) : coefD (coefPrimitive c) = c := by
  funext n
  unfold coefD coefPrimitive
  field_simp

theorem analyticAt_has_analytic_primitive_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ H : ℝ → ℝ, AnalyticAt ℝ H 0 ∧ deriv H =ᶠ[𝓝 0] f := by
  obtain ⟨p,R,hp⟩ := hf
  obtain ⟨ρ,hρ,hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let q := ofScalars ℝ (coefPrimitive p.coeff)
  have hs := p.summable_norm_mul_pow (hρR.trans_le hp.r_le)
  have hsum : Summable (fun n => ‖q n‖ * (ρ:ℝ)^n) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le (fun i => by positivity) _ (hs.mul_left (ρ:ℝ))
    intro n
    change ‖ofScalars ℝ (coefPrimitive p.coeff) (n+1)‖ * (ρ:ℝ)^(n+1) ≤
      (ρ:ℝ) * (‖p n‖ * (ρ:ℝ)^n)
    rw [ofScalars_norm, coefPrimitive, norm_div, norm_apply_eq_norm_coef, pow_succ]
    have hd : 1 ≤ ‖(n:ℝ)+1‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [show (0:ℝ) ≤ (n:ℝ) by positivity]
    calc
      _ ≤ ‖p.coeff n‖ * ((ρ:ℝ)^n * ρ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_self (norm_nonneg _) hd
      _ = _ := by ring
  have hqr : (ρ : ℝ≥0∞) ≤ q.radius := q.le_radius_of_summable hsum
  have hh := (q.hasFPowerSeriesOnBall (hρ.trans_le hqr)).mono hρ hqr
  have hD := scalarDeriv_series hh
  rw [coefD_coefPrimitive, ofScalars_coeff_self] at hD
  refine ⟨q.sum,hh.analyticAt,?_⟩
  exact (hD.unique (hp.mono hρ hρR.le)).eventuallyEq_of_mem (Metric.eball_mem_nhds 0 hρ)

end YMAux.Wick

end

section

/-! Terminal limit argument for Wick exclusion, separate from the radial
Laplace expansion and from the OMA project. Time is (t = \log (1/r)). -/

open Filter
open scoped Topology

namespace YMAux.Wick

theorem pow_mul_neg_exp_tendsto_zero (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-(b*t))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ => b*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hlin).const_mul
    (b ^ k)⁻¹
  rw [mul_zero] at h
  apply h.congr
  intro t
  dsimp
  rw [mul_pow]
  have hb' : b ^ k ≠ 0 := pow_ne_zero _ hb.ne'
  field_simp

theorem neg_exp_div_pow_tendsto_zero (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun t : ℝ => Real.exp (-(b*t)) / t ^ (n+2)) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_nonneg (Real.exp_nonneg _) (pow_nonneg (by linarith) _)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    calc
      Real.exp (-(b*t)) / t ^ (n+2) ≤ 1 / t ^ (n+2) := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg ht0.le _)
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ ≤ 1 / t := by
        apply one_div_le_one_div_of_le ht0
        simpa using pow_le_pow_right₀ ht.le (show 1 ≤ n+2 by omega)
  · simpa only [← one_div] using (tendsto_inv_atTop_zero :
      Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))

/-- A leading nonnegative log power cannot coexist with a nonzero finite
limit under the reciprocal-log-squared normalization. -/
theorem incompatible_wick_limits (f : ℝ → ℝ) (u v : ℝ) (n : ℕ)
    {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (h₁ : Tendsto (fun t => f t * Real.exp (-(u*t)) / t^n) atTop (𝓝 a))
    (h₂ : Tendsto (fun t => f t * Real.exp (-(v*t)) * t^2) atTop (𝓝 c)) :
    False := by
  rcases lt_or_ge u v with huv | hvu
  · have h := h₁.mul (pow_mul_neg_exp_tendsto_zero (n+2) (sub_pos.mpr huv))
    rw [mul_zero] at h
    have h' : Tendsto (fun t => f t * Real.exp (-(v*t)) * t^2) atTop (𝓝 0) := by
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have he : Real.exp (-(v*t)) =
          Real.exp (-(u*t)) * Real.exp (-((v-u)*t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, pow_add]
      have htn : t^n ≠ 0 := pow_ne_zero _ ht.ne'
      field_simp
    exact hc (tendsto_nhds_unique h₂ h')
  · have h := h₂.mul (neg_exp_div_pow_tendsto_zero n (sub_nonneg.mpr hvu))
    rw [mul_zero] at h
    have h' : Tendsto (fun t => f t * Real.exp (-(u*t)) / t^n) atTop (𝓝 0) := by
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have he : Real.exp (-(u*t)) =
          Real.exp (-(v*t)) * Real.exp (-((u-v)*t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, pow_add]
      have htn : t^n ≠ 0 := pow_ne_zero _ ht.ne'
      field_simp
    exact ha (tendsto_nhds_unique h₁ h')

/-- The complex-valued version, obtained by passing to norms. -/
theorem incompatible_complex_wick_limits (f : ℝ → ℂ) (u v : ℝ) (n : ℕ)
    {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (h₁ : Tendsto (fun t => (Real.exp (-(u*t)) / t^n) • f t) atTop (𝓝 a))
    (h₂ : Tendsto (fun t => (Real.exp (-(v*t)) * t^2) • f t) atTop (𝓝 c)) :
    False := by
  apply incompatible_wick_limits (fun t => ‖f t‖) u v n
    (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hc)
  · apply h₁.norm.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (Real.exp_pos _) (pow_pos ht n))]
    ring
  · apply h₂.norm.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) (pow_pos ht 2))]
    ring

/-- Exact short-distance normalization used by the OMA TraceTest. The leading
coefficient hypothesis is stated after the substitution r = exp(-t). -/
theorem short_distance_excludes_leading_wick (f : ℝ → ℂ) (u : ℝ) (n : ℕ)
    {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hlead : Tendsto
      (fun t => (Real.exp (-(u*t)) / t^n) • f (Real.exp (-t))) atTop (𝓝 a))
    (htrace : Tendsto (fun r => (r^8 * (Real.log r⁻¹)^2) • f r)
      (𝓝[>] 0) (𝓝 c)) : False := by
  have hchange : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero, ?_⟩
    exact Eventually.of_forall (fun t => Real.exp_pos (-t))
  apply incompatible_complex_wick_limits (fun t => f (Real.exp (-t))) u 8 n ha hc hlead
  apply (htrace.comp hchange).congr
  intro t
  simp only [Function.comp_apply, ← Real.exp_neg, neg_neg, Real.log_exp,
    ← Real.exp_nat_mul]
  congr 3
  push_cast
  ring

/-- Compositional endpoint: a candidate profile is either negligible at the
TraceTest scale or has a nonnegative leading log power with finite nonzero
leading coefficient. Either alternative rules out eventual equality. -/
theorem exclude_eventuallyEq_of_wick_dichotomy (f w : ℝ → ℂ) {c : ℂ}
    (hc : c ≠ 0)
    (htrace : Tendsto (fun r => (r^8 * (Real.log r⁻¹)^2) • f r)
      (𝓝[>] 0) (𝓝 c))
    (hwick :
      Tendsto (fun r => (r^8 * (Real.log r⁻¹)^2) • w r) (𝓝[>] 0) (𝓝 0) ∨
      ∃ (u : ℝ) (n : ℕ) (a : ℂ), a ≠ 0 ∧
        Tendsto (fun t => (Real.exp (-(u*t)) / t^n) • w (Real.exp (-t)))
          atTop (𝓝 a)) :
    ¬ f =ᶠ[𝓝[>] 0] w := by
  intro heq
  have hwtrace : Tendsto (fun r => (r^8 * (Real.log r⁻¹)^2) • w r)
      (𝓝[>] 0) (𝓝 c) := by
    apply htrace.congr'
    filter_upwards [heq] with r hr
    rw [hr]
  rcases hwick with hzero | ⟨u, n, a, ha, hlead⟩
  · have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
    exact hc (tendsto_nhds_unique hwtrace hzero)
  · exact short_distance_excludes_leading_wick w u n ha hc hlead hwtrace


end YMAux.Wick

end

section

noncomputable section
open Filter
open scoped Topology BigOperators
namespace YMAux.Wick

/-- A finite pole at zero, measured on the positive real side. -/
def PoleGerm (f : ℝ → ℂ) : Prop :=
  ∃ (N : ℕ) (g : ℝ → ℂ), AnalyticAt ℝ g 0 ∧
    (fun r : ℝ => r^N • f r) =ᶠ[𝓝[>] 0] g

theorem PoleGerm.const (c : ℂ) : PoleGerm (fun _ => c) :=
  ⟨0, fun _ => c, analyticAt_const, Eventually.of_forall (by simp)⟩

theorem PoleGerm.mul {f g : ℝ → ℂ} (hf : PoleGerm f) (hg : PoleGerm g) :
    PoleGerm (fun r => f r * g r) := by
  obtain ⟨n,F,hF,hf⟩ := hf
  obtain ⟨m,G,hG,hg⟩ := hg
  refine ⟨n+m, fun r => F r * G r, hF.mul hG, ?_⟩
  filter_upwards [hf,hg] with r hr hs
  rw [← hr, ← hs]
  simp only [Complex.real_smul, pow_add, Complex.ofReal_mul]
  ring

theorem PoleGerm.add {f g : ℝ → ℂ} (hf : PoleGerm f) (hg : PoleGerm g) :
    PoleGerm (fun r => f r + g r) := by
  obtain ⟨n,F,hF,hf⟩ := hf
  obtain ⟨m,G,hG,hg⟩ := hg
  refine ⟨n+m, fun r => r^m • F r + r^n • G r,
    ((analyticAt_id.pow _).smul hF).add ((analyticAt_id.pow _).smul hG), ?_⟩
  filter_upwards [hf,hg] with r hr hs
  rw [← hr, ← hs, smul_add, smul_smul, smul_smul, pow_add]
  rw [mul_comm (r^m) (r^n)]

theorem PoleGerm.prod {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, PoleGerm (F i)) : PoleGerm (fun r => ∏ i ∈ s, F i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PoleGerm.const 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem PoleGerm.dichotomy {f : ℝ → ℂ} (hf : PoleGerm f) :
    Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r) (𝓝[>] 0) (𝓝 0) ∨
      ∃ (u : ℝ) (n : ℕ) (a : ℂ), a ≠ 0 ∧
        Tendsto (fun t => (Real.exp (-(u*t)) / t^n) • f (Real.exp (-t))) atTop (𝓝 a) := by
  obtain ⟨N,g,hg,heq⟩ := hf
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  by_cases hzero : analyticOrderAt g 0 = ⊤
  · left
    have hz := analyticOrderAt_eq_top.mp hzero
    apply (tendsto_const_nhds (x := (0 : ℂ))).congr'
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds, heq, hp] with r hr hrg hrpos
    have hrg' : r^N • f r = 0 := hrg.trans hr
    have hz' := (smul_eq_zero.mp hrg').resolve_left (pow_ne_zero N hrpos.ne')
    rw [hz', smul_zero]
  · right
    let k := analyticOrderNatAt g 0
    obtain ⟨G,hG,hG0,hfact⟩ := (hg.analyticOrderAt_eq_natCast).mp (Nat.cast_analyticOrderNatAt hzero).symm
    refine ⟨(N : ℝ)-k, 0, G 0, hG0, ?_⟩
    have hchange : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
        Eventually.of_forall (fun t => Real.exp_pos (-t))⟩
    have hlim := hG.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
    apply hlim.congr'
    filter_upwards [hchange.eventually heq, hchange.eventually
      (hfact.filter_mono nhdsWithin_le_nhds)] with t hft hgt
    have H : (Real.exp (-t))^N • f (Real.exp (-t)) =
        (Real.exp (-t))^k • G (Real.exp (-t)) := by
      simpa [k] using hft.trans hgt
    have h2 : (Real.exp (-t))^k ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
    change G (Real.exp (-t)) = _
    have he : (Real.exp (-t))^k * Real.exp (-(((N : ℝ)-(k : ℝ))*t)) =
        (Real.exp (-t))^N := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    simp only [pow_zero, div_one]
    apply smul_right_injective ℂ h2
    change (Real.exp (-t))^k • G (Real.exp (-t)) =
      (Real.exp (-t))^k • (Real.exp (-(((N : ℝ)-(k : ℝ))*t)) • f (Real.exp (-t)))
    rw [smul_smul, he, H]

end YMAux.Wick

end

section

open Filter
open scoped Topology BigOperators

namespace YMAux.Wick

theorem inv_pow_tendsto (k : ℕ) :
    Tendsto (fun t : ℝ => (t^k)⁻¹) atTop (𝓝 (if k = 0 then 1 else 0)) := by
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, inv_one]
    exact tendsto_const_nhds
  · rw [if_neg hk]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)

/-- Normalize a subleading exponential/log monomial by the leading one. -/
theorem lower_monomial_tendsto_zero (v u : ℝ) (k n : ℕ)
    (h : v < u ∨ v = u ∧ k < n) :
    Tendsto (fun t : ℝ => Real.exp ((v-u)*t) * t^k / t^n) atTop (𝓝 0) := by
  rcases h with h | ⟨rfl, h⟩
  · have hp := (pow_mul_neg_exp_tendsto_zero k (sub_pos.mpr h)).mul (inv_pow_tendsto n)
    simp only [zero_mul] at hp
    apply hp.congr
    intro t
    rw [← neg_sub u v, neg_mul, div_eq_mul_inv]
    ring
  · have hp := inv_pow_tendsto (n-k)
    rw [if_neg (by omega)] at hp
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [sub_self, zero_mul, Real.exp_zero, one_mul]
    have he : n = k+(n-k) := by omega
    conv_rhs => rw [he, pow_add]
    have htk : t^k ≠ 0 := pow_ne_zero _ ht.ne'
    field_simp

/-- A finite jet with its leading exponent selected and like terms combined
has the claimed complex leading coefficient, provided the normalized
remainder vanishes. -/
theorem finite_jet_leading_limit {ι : Type*} (s : Finset ι)
    (v : ι → ℝ) (k : ι → ℕ) (c : ι → ℂ) (u : ℝ) (n : ℕ) (a : ℂ)
    (R : ℝ → ℂ)
    (hlower : ∀ i ∈ s, v i < u ∨ v i = u ∧ k i < n)
    (hR : Tendsto (fun t => (Real.exp (-(u*t)) / t^n) • R t) atTop (𝓝 0)) :
    Tendsto (fun t =>
      (Real.exp (-(u*t)) / t^n) •
        ((Real.exp (u*t)*t^n) • a +
          (∑ i ∈ s, (Real.exp (v i*t)*t^(k i)) • c i) + R t)) atTop (𝓝 a) := by
  have hsub (i) (hi : i ∈ s) :
      Tendsto (fun t : ℝ => (Real.exp ((v i-u)*t)*t^(k i)/t^n) • c i) atTop (𝓝 0) := by
    simpa only [zero_smul] using (lower_monomial_tendsto_zero (v i) u (k i) n (hlower i hi)).smul
      (tendsto_const_nhds (x := c i))
  have hsum : Tendsto (fun t : ℝ => ∑ i ∈ s, (Real.exp ((v i-u)*t)*t^(k i)/t^n) • c i)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s hsub
  have H := ((tendsto_const_nhds (x := a)).add hsum).add hR
  simp only [add_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [smul_add, smul_add, Finset.smul_sum, smul_smul]
  congr 2
  · have he : Real.exp (-(u*t)) * Real.exp (u*t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [div_mul_eq_mul_div, ← mul_assoc, he, one_mul, div_self (pow_ne_zero _ ht.ne'), one_smul]
  · apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, div_mul_eq_mul_div, ← mul_assoc, ← Real.exp_add]
    have he : -(u*t) + v i*t = (v i-u)*t := by ring
    rw [he]

/-- Direct Wick exclusion for a candidate with a finite Laurent-log jet
written in the coordinate t = log(1/r) after collecting like terms. -/
theorem exclude_eventuallyEq_of_finite_jet {ι : Type*} (s : Finset ι)
    (v : ι → ℝ) (k : ι → ℕ) (c : ι → ℂ) (u : ℝ) (n : ℕ)
    (a b : ℂ) (f w : ℝ → ℂ) (R : ℝ → ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hlower : ∀ i ∈ s, v i < u ∨ v i = u ∧ k i < n)
    (hR : Tendsto (fun t => (Real.exp (-(u*t)) / t^n) • R t) atTop (𝓝 0))
    (hjet : (fun t => w (Real.exp (-t))) =ᶠ[atTop] (fun t =>
      (Real.exp (u*t)*t^n) • a +
        (∑ i ∈ s, (Real.exp (v i*t)*t^(k i)) • c i) + R t))
    (htrace : Tendsto (fun r => (r^8 * (Real.log r⁻¹)^2) • f r)
      (𝓝[>] 0) (𝓝 b)) :
    ¬ f =ᶠ[𝓝[>] 0] w := by
  apply exclude_eventuallyEq_of_wick_dichotomy f w hb htrace
  refine Or.inr ⟨u, n, a, ha, ?_⟩
  apply (finite_jet_leading_limit s v k c u n a R hlower hR).congr'
  filter_upwards [hjet] with t ht
  rw [ht]


end YMAux.Wick

end

section

noncomputable section
open Filter
open scoped Topology BigOperators
namespace YMAux.Wick

/-- Laurent-log germ with finite log degree and real-analytic coefficients.
No preselected nonzero leading coefficient is required. -/
def LogGerm (f : ℝ → ℂ) : Prop :=
  ∃ (N J : ℕ) (a : ℕ → ℝ → ℂ), (∀ j ∈ Finset.range J, AnalyticAt ℝ (a j) 0) ∧
    (fun r : ℝ => r^N • f r) =ᶠ[𝓝[>] 0]
      (fun r => ∑ j ∈ Finset.range J, (Real.log r⁻¹)^j • a j r)

private theorem analytic_factor_or_zero {a : ℝ → ℂ} (ha : AnalyticAt ℝ a 0) :
    ∃ (n : ℕ) (g : ℝ → ℂ), AnalyticAt ℝ g 0 ∧
      (∀ᶠ r in 𝓝 0, a r = r^n • g r) ∧ (g 0 = 0 → g = fun _ => 0) := by
  by_cases h : analyticOrderAt a 0 = ⊤
  · exact ⟨0, fun _ => 0, analyticAt_const,
      (analyticOrderAt_eq_top.mp h).mono (fun _ hx => by rw [hx, smul_zero]), fun _ => rfl⟩
  · obtain ⟨g,hg,hg0,hfact⟩ := (ha.analyticOrderAt_eq_natCast).mp (Nat.cast_analyticOrderNatAt h).symm
    exact ⟨analyticOrderNatAt a 0,g,hg,hfact.mono (fun _ hx => by simpa only [sub_zero] using hx),
      fun h' => (hg0 h').elim⟩

theorem LogGerm.dichotomy {f : ℝ → ℂ} (hf : LogGerm f) :
    Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r) (𝓝[>] 0) (𝓝 0) ∨
      ∃ (u : ℝ) (n : ℕ) (a : ℂ), a ≠ 0 ∧
        Tendsto (fun t => (Real.exp (-(u*t)) / t^n) • f (Real.exp (-t))) atTop (𝓝 a) := by
  classical
  obtain ⟨N,J,a,ha,hf⟩ := hf
  have mex (i : ℕ) : ∃ (n : ℕ) (g : ℝ → ℂ), AnalyticAt ℝ g 0 ∧
      (i ∈ Finset.range J → ∀ᶠ r in 𝓝 0, a i r = r^n • g r) ∧
      (g 0 = 0 → g = fun _ => 0) := by
    by_cases h : i ∈ Finset.range J
    · obtain ⟨n,g,hg,h1,h2⟩ := analytic_factor_or_zero (ha i h)
      exact ⟨n,g,hg,fun _ => h1,h2⟩
    · exact ⟨0,fun _ => 0,analyticAt_const, fun h' => (h h').elim, fun _ => rfl⟩
  choose n g hg hfact htriv using mex
  let s := (Finset.range J).filter (fun i => g i 0 ≠ 0)
  have hs : ∀ i, i ∈ s ↔ i ∈ Finset.range J ∧ g i 0 ≠ 0 := fun _ => Finset.mem_filter
  have heq : ∀ᶠ r : ℝ in 𝓝[>] 0, r^N • f r =
      ∑ i ∈ s, ((Real.log r⁻¹)^i * r^(n i)) • g i r := by
    have hall : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range J, a i r = r^n i • g i r :=
      ((Finset.eventually_all (Finset.range J)).2 fun i hi => (hfact i hi).filter_mono nhdsWithin_le_nhds)
    filter_upwards [hf,hall] with r hf' hall'
    rw [hf', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hall' i hi, smul_smul]
    by_cases hh : g i 0 = 0
    · simp only [hh, ne_eq, not_true_eq_false, if_false]
      rw [htriv i hh, smul_zero]
    · simp [hh]
  by_cases hne : s.Nonempty
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s
      (fun i => toLex ((n i), -(i : ℤ))) hne
    right
    refine ⟨(N : ℝ)-n j,j,g j 0,((hs j).mp hj).2,?_⟩
    let B : ℕ → ℝ → ℂ := fun i t =>
      (Real.exp (((n j : ℝ)-(n i : ℝ))*t) * t^i / t^j) • g i (Real.exp (-t))
    have hlim (i : ℕ) (hi : i ∈ s) :
        Tendsto (B i) atTop (𝓝 (if i = j then g j 0 else 0)) := by
      have hc := (hg i).continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
      by_cases hij : i = j
      · subst i
        rw [if_pos rfl]
        apply hc.congr'
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        change g j (Real.exp (-t)) = _
        simp only [B, sub_self, zero_mul, Real.exp_zero, one_mul,
          div_self (pow_ne_zero j ht.ne'), one_smul]
      · rw [if_neg hij]
        have hh := Prod.Lex.toLex_le_toLex.mp (hmin i hi)
        have hh' : (-(n i : ℝ) < -(n j : ℝ)) ∨
            (-(n i : ℝ) = -(n j : ℝ) ∧ i < j) := by
          rcases hh with h | ⟨h1,h2⟩
          · exact Or.inl (by exact_mod_cast (neg_lt_neg (show (n j : ℤ) < (n i : ℤ) by exact_mod_cast h)))
          · change n j = n i at h1
            change -(j : ℤ) ≤ -(i : ℤ) at h2
            have h₂ : i ≤ j := by omega
            exact Or.inr ⟨by rw [h1], h₂.lt_of_ne hij⟩
        have H := (lower_monomial_tendsto_zero (-(n i : ℝ)) (-(n j : ℝ)) i j hh').smul hc
        simpa only [zero_smul, B, neg_sub_neg, Function.comp_apply] using H
    have H := tendsto_finsetSum s hlim
    rw [Finset.sum_ite_eq' _ _ (fun _ => g j 0), if_pos hj] at H
    apply H.congr'
    have hchange : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
        Eventually.of_forall (fun t => Real.exp_pos (-t))⟩
    filter_upwards [hchange.eventually heq] with t ht
    have hN : (Real.exp (-t))^N ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
    apply smul_right_injective ℂ hN
    change ((Real.exp (-t))^N) • (∑ i ∈ s, B i t) =
      ((Real.exp (-t))^N) • ((Real.exp (-(((N : ℝ)-(n j : ℝ))*t)) / t^j) • f (Real.exp (-t)))
    rw [Finset.smul_sum, smul_comm, ht, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [B, smul_smul, ← Real.exp_neg, neg_neg, Real.log_exp, ← Real.exp_nat_mul]
    congr 1
    calc
      _ = (Real.exp (↑N * -t) * Real.exp ((↑(n j) - ↑(n i)) * t)) * (t^i / t^j) := by ring
      _ = _ := by
        rw [← Real.exp_add, show (↑N : ℝ) * -t + ((↑(n j) : ℝ) - ↑(n i))*t =
          -((↑N - ↑(n j))*t) + ↑(n i)* -t by ring, Real.exp_add]
        ring
  · left
    apply (tendsto_const_nhds (x := (0 : ℂ))).congr'
    filter_upwards [heq,self_mem_nhdsWithin] with r hr (hrpos : 0 < r)
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hr
    rw [(smul_eq_zero.mp hr).resolve_left (pow_ne_zero N hrpos.ne'), smul_zero]

end YMAux.Wick

end

section

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set
namespace YMAux.Wick

abbrev UnitSphere := Metric.sphere (0 : Space) 1

def shellEnergy (m : ℝ) (ρ : ℝ) : ℝ := Real.sqrt (m^2 + ρ^2)

def angularCoefficient (m : Hierarchy.Mode) : ℝ :=
  ∫ ω : UnitSphere, m.numerator ω ∂(volume : Measure Space).toSphere

def radialDensity (m : Hierarchy.Mode) (r ρ : ℝ) : ℝ :=
  let E := shellEnergy m.mass ρ
  1 / (2*E) * E^m.timeOrder * ρ^m.spatialOrder * Real.exp (-r*E)

theorem mode_integral_polar (m : Hierarchy.Mode) (r : ℝ) :
    (∫ p : Space, m.kernel r p) =
      angularCoefficient m * ∫ ρ in Ioi (0 : ℝ), ρ^2 * radialDensity m r ρ := by
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  let e := homeomorphUnitSphereProd Space
  have h := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  rw [hdim, show 3-1=2 by decide] at h
  let f : UnitSphere × Ioi (0 : ℝ) → ℝ :=
    fun q => m.numerator q.1 * radialDensity m r q.2
  have he (x : ({(0 : Space)}ᶜ : Set Space)) : m.kernel r x = f (e x) := by
    let q := e x
    have hs : ‖(q.1 : Space)‖ = 1 := by
      have hh := q.1.property
      simp only [Metric.mem_sphere, dist_zero_right] at hh
      exact hh
    have hq : (q.2 : ℝ) > 0 := q.2.property
    have hx : (x : Space) = (q.2 : ℝ) • (q.1 : Space) := by
      have H := congrArg Subtype.val (e.symm_apply_apply x)
      simpa only [e, homeomorphUnitSphereProd_symm_apply_coe, q] using H.symm
    change m.kernel r x = m.numerator q.1 * radialDensity m r q.2
    rw [hx]
    simp only [Hierarchy.Mode.kernel, norm_smul, Real.norm_eq_abs, abs_of_pos hq, hs,
      mul_one, m.homogeneous _ _ hq, radialDensity, shellEnergy]
    ring
  calc
    (∫ p : Space, m.kernel r p) =
        ∫ x : ({(0 : Space)}ᶜ : Set Space), m.kernel r x ∂(volume : Measure Space).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ q, f q ∂(volume : Measure Space).toSphere.prod (Measure.volumeIoiPow 2) := by
      simp only [he]
      exact h.integral_comp e.measurableEmbedding f
    _ = angularCoefficient m * ∫ ρ : Ioi (0 : ℝ), radialDensity m r ρ ∂Measure.volumeIoiPow 2 := by
      exact integral_prod_mul (fun (x : UnitSphere) => m.numerator x) (fun (x : Ioi (0 : ℝ)) => radialDensity m r x)
    _ = _ := by
      congr 1
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi (fun a ↦ Real.toNNReal (a^2) • radialDensity m r a)]
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change Real.toNNReal (x^2) • radialDensity m r x = x^2 * radialDensity m r x
        rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg x), smul_eq_mul]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem shellEnergy_image (m : ℝ) (hm : 0 ≤ m) :
    shellEnergy m '' Ioi 0 = Ioi m := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : 0 < x := hx
    have hs := Real.sq_sqrt (by positivity : 0 ≤ m^2+x^2)
    have hp := Real.sqrt_nonneg (m^2 + x^2)
    change m < Real.sqrt (m^2 + x^2)
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ m + Real.sqrt (m^2+x^2) by positivity)]
  · intro hy
    have hy' : m < y := hy
    have yp : 0 ≤ y := by linarith
    have hq : 0 < y^2-m^2 := by
      nlinarith [mul_pos (sub_pos.mpr hy') (show 0 < y+m by linarith)]
    refine ⟨Real.sqrt (y^2-m^2), Real.sqrt_pos.2 hq, ?_⟩
    rw [shellEnergy, Real.sq_sqrt hq.le, show m^2+(y^2-m^2)=y^2 by ring,
      Real.sqrt_sq yp]

theorem shellEnergy_injOn (m : ℝ) : InjOn (shellEnergy m) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hx2 := Real.sq_sqrt (by positivity : 0 ≤ m^2+x^2)
  have hy2 := Real.sq_sqrt (by positivity : 0 ≤ m^2+y^2)
  change Real.sqrt (m^2+x^2) = Real.sqrt (m^2+y^2) at hxy
  rw [hxy, hy2] at hx2
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : x^2 = y^2)).resolve_right (by linarith)

theorem shellEnergy_hasDerivAt (m : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (shellEnergy m) (ρ / shellEnergy m ρ) ρ := by
  have h := ((hasDerivAt_id ρ).pow 2).const_add (m^2)
  have hpos : 0 < m^2+ρ^2 := by positivity
  convert h.sqrt hpos.ne' using 1
  · rfl
  · dsimp [shellEnergy]; ring

/-- Energy-variable formula for all masses and all spatial orders. -/
theorem mode_integral_shell (m : Hierarchy.Mode) (r : ℝ) :
    (∫ p : Space, m.kernel r p) = (angularCoefficient m / 2) *
      ∫ e in Ioi (m.mass : ℝ),
        e^m.timeOrder * (Real.sqrt (e^2-(m.mass:ℝ)^2))^(m.spatialOrder+1) *
          Real.exp (-r*e) := by
  let M : ℝ := m.mass
  let G : ℝ → ℝ := fun e =>
    e^m.timeOrder * (Real.sqrt (e^2-M^2))^(m.spatialOrder+1) * Real.exp (-r*e)
  have h := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := shellEnergy M) (f' := fun x => x / shellEnergy M x)
    measurableSet_Ioi
    (fun x hx => (shellEnergy_hasDerivAt M hx).hasDerivWithinAt)
    (shellEnergy_injOn M) G
  rw [shellEnergy_image M (by exact m.mass.coe_nonneg)] at h
  rw [mode_integral_polar]
  have heq : (∫ ρ in Ioi (0 : ℝ), ρ^2 * radialDensity m r ρ) =
      (1/2 : ℝ) * ∫ e in Ioi M, G e := by
    rw [h, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    have hρ' : 0 < ρ := hρ
    let E := shellEnergy M ρ
    have hE : 0 < E := Real.sqrt_pos.2 (by unfold M; positivity)
    have hE2 : E^2 = M^2+ρ^2 := Real.sq_sqrt (by positivity)
    have hx : Real.sqrt (E^2-M^2) = ρ := by
      rw [hE2, show M^2+ρ^2-M^2 = ρ^2 by ring, Real.sqrt_sq hρ'.le]
    change ρ^2 * (1/(2*E) * E^m.timeOrder * ρ^m.spatialOrder * Real.exp (-r*E)) =
      (1/2) * (|ρ/E| * (E^m.timeOrder * (Real.sqrt (E^2-M^2))^(m.spatialOrder+1) * Real.exp (-r*E)))
    rw [hx, abs_of_pos (div_pos hρ' hE), pow_succ]
    field_simp
    ring
  rw [heq]
  change angularCoefficient m * (1/2 * ∫ e in Ioi M, G e) =
    angularCoefficient m / 2 * ∫ e in Ioi M, G e
  ring
end YMAux.Wick

end

section

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Filter
open scoped Topology
namespace YMAux.Wick

theorem massless_kernel_smul (m : Hierarchy.Mode) (hm : m.mass = 0)
    {r : ℝ} (hr : 0 < r) (p : Space) :
    m.kernel 1 (r • p) = (r^(m.spatialOrder+m.timeOrder) / r) * m.kernel r p := by
  simp only [Hierarchy.Mode.kernel, hm, NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add, Real.sqrt_sq_eq_abs, abs_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    one_mul, m.homogeneous p r hr, mul_pow, neg_mul, pow_add]
  rw [← mul_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg hr.le (norm_nonneg p))]
  rw [mul_pow]
  by_cases hp : ‖p‖ = 0
  · simp [hp]
  · field_simp

/-- Exact scaling of the actual OMA kernel, for arbitrary continuous homogeneous
numerators including those whose angular average is zero. -/
theorem massless_mode_integral (m : Hierarchy.Mode) (hm : m.mass = 0)
    {r : ℝ} (hr : 0 < r) :
    (∫ p : Space, m.kernel r p) =
      (r^(m.spatialOrder+m.timeOrder+2))⁻¹ * (∫ p : Space, m.kernel 1 p) := by
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Space) (m.kernel 1) r
    (hR := hr.le)
  simp only [hdim, smul_eq_mul, massless_kernel_smul m hm hr, integral_const_mul] at h
  have hpow : r^(m.spatialOrder+m.timeOrder+2) ≠ 0 := pow_ne_zero _ hr.ne'
  apply (eq_div_iff hpow).mpr ?_ |>.trans (div_eq_inv_mul _ _)
  calc
    (∫ p : Space, m.kernel r p) * r^(m.spatialOrder+m.timeOrder+2) =
        ((r^(m.spatialOrder+m.timeOrder) / r) * ∫ p : Space, m.kernel r p) * r^3 := by
      rw [pow_add]; field_simp
    _ = ∫ p : Space, m.kernel 1 p := by
      rw [h]
      field_simp


open Polynomial
open scoped BigOperators

def modeDegree (m : Hierarchy.Mode) := m.spatialOrder + m.timeOrder + 2

def trackDegree (t : Hierarchy.Track) := ∑ i, modeDegree (t.modes i)

def trackCoefficient (t : Hierarchy.Track) : ℝ :=
  ∏ i, ∫ p : Space, (t.modes i).kernel 1 p

/-- Collect all massless monomials before looking for the largest power. -/
def profilePolynomial (terms : List (ℂ × Hierarchy.Track)) : ℂ[X] :=
  (terms.map fun (c,t) => C (c * (trackCoefficient t : ℂ)) * X ^ trackDegree t).sum

theorem wickProfile_eq_polynomial_of_massless (terms : List (ℂ × Hierarchy.Track))
    (hm : ∀ ct ∈ terms, ∀ i, (ct.2.modes i).mass = 0)
    {r : ℝ} (hr : 0 < r) :
    Hierarchy.wickProfile terms r = (profilePolynomial terms).eval ((r⁻¹ : ℝ) : ℂ) := by
  induction terms with
  | nil => simp [Hierarchy.wickProfile, profilePolynomial]
  | cons ct terms ih =>
    rcases ct with ⟨c,t⟩
    have hmt (i : Fin t.n) : (t.modes i).mass = 0 := hm (c,t) (by simp) i
    have htail := ih (fun ct hct => hm ct (List.mem_cons_of_mem _ hct))
    change c * (((∏ i, ∫ p : Space, (t.modes i).kernel r p) : ℝ) : ℂ)
      + Hierarchy.wickProfile terms r = _
    rw [htail]
    simp only [profilePolynomial, List.map_cons, List.sum_cons, eval_add, eval_mul,
      eval_C, eval_pow, eval_X]
    have hprod : (∏ i, ∫ p : Space, (t.modes i).kernel r p) =
         r⁻¹ ^ trackDegree t * trackCoefficient t := by
      simp only [massless_mode_integral _ (hmt _) hr, ← inv_pow, modeDegree,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, trackCoefficient, trackDegree]
    rw [hprod]
    push_cast
    ring

theorem polynomial_leading_at_exp (P : ℂ[X]) :
    Tendsto (fun t : ℝ =>
      (Real.exp (-(P.natDegree * t))) • P.eval (Real.exp t : ℂ))
      atTop (𝓝 P.leadingCoeff) := by
  let d := P.natDegree
  have h := finite_jet_leading_limit (Finset.range d) (fun i : ℕ => (i : ℝ))
    (fun _ => 0) P.coeff (d : ℝ) 0 P.leadingCoeff (fun _ => 0)
    (fun i hi => Or.inl (by exact_mod_cast Finset.mem_range.mp hi))
    (by simpa only [smul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0)))
  apply h.congr
  intro t
  simp only [pow_zero, mul_one, div_one, add_zero]
  congr 1
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
  simp only [Polynomial.coeff_natDegree, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
    Complex.real_smul, mul_comm, d]

/-- Exact Wick exclusion for all finite OMA profiles whose modes are massless,
including arbitrary cancellations and the identically zero polynomial. -/
theorem trace_excludes_massless_wick_profile (f : ℝ → ℂ)
    (terms : List (ℂ × Hierarchy.Track))
    (hm : ∀ ct ∈ terms, ∀ i, (ct.2.modes i).mass = 0)
    {b : ℂ} (hb : b ≠ 0)
    (htrace : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r)
      (𝓝[>] 0) (𝓝 b)) :
    ¬ f =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms := by
  apply exclude_eventuallyEq_of_wick_dichotomy f (Hierarchy.wickProfile terms) hb htrace
  let P := profilePolynomial terms
  by_cases hP : P = 0
  · left
    apply (tendsto_const_nhds (x := (0 : ℂ))).congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [wickProfile_eq_polynomial_of_massless terms hm hr]
    change 0 = (r ^ 8 * (Real.log r⁻¹)^2) • P.eval _
    rw [hP, eval_zero, smul_zero]
  · right
    refine ⟨(P.natDegree : ℝ), 0, P.leadingCoeff, leadingCoeff_ne_zero.mpr hP, ?_⟩
    apply (polynomial_leading_at_exp P).congr
    intro t
    rw [wickProfile_eq_polynomial_of_massless terms hm (Real.exp_pos _)]
    simp [← Real.exp_neg, P]

/-- The massless subfamily of the exact hierarchy TraceTest exclusion,
without assuming the TraceTest record or a general radial dichotomy. -/
theorem hierarchy_trace_excludes_massless
    {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (terms : List (ℂ × Hierarchy.Track))
    (hm : ∀ ct ∈ terms, ∀ i, (ct.2.modes i).mass = 0)
    (hpos : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4)
    (htrace : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
      (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))) :
    ¬ T.traceTwo =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms := by
  have hn : ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact trace_excludes_massless_wick_profile T.traceTwo terms hm hn htrace

end YMAux.Wick

end

section

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Polynomial Filter
open scoped Topology BigOperators
namespace YMAux.Wick

theorem laplace_nat_moment {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), x^k * Real.exp (-(r*x))) = (r^(k+1))⁻¹ * k.factorial := by
  have ha : 0 < (k : ℝ)+1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  rw [show (k : ℝ)+1-1 = (k : ℝ) by ring, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_succ] at h
  simpa only [Real.rpow_natCast, one_div, inv_pow] using h

theorem integrable_laplace_nat {r : ℝ} (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x^k * Real.exp (-(r*x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1)
    (by linarith [show (0 : ℝ) ≤ k by positivity]) one_pos hr
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using h

def laplacePoly (P : ℝ[X]) (r : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), P.eval x * Real.exp (-(r*x))

theorem laplace_poly_formula (P : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    laplacePoly P r =
      ∑ k ∈ Finset.range (P.natDegree+1), P.coeff k * ((r^(k+1))⁻¹ * k.factorial) := by
  simp only [laplacePoly, eval_eq_sum_range, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [mul_assoc, integral_const_mul, laplace_nat_moment hr]
  · intro k hk
    simpa only [mul_assoc] using (integrable_laplace_nat hr k).const_mul (P.coeff k)

def clearedLaplace (P : ℝ[X]) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree+1), P.coeff k * k.factorial * r^(P.natDegree-k)

theorem cleared_laplace_eq (P : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    r^(P.natDegree+1) * laplacePoly P r = clearedLaplace P r := by
  rw [laplace_poly_formula P hr, Finset.mul_sum, clearedLaplace]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ P.natDegree := by have := Finset.mem_range.mp hk; omega
  have hexp : P.natDegree+1 = k+1+(P.natDegree-k) := by omega
  rw [hexp, pow_add]
  field_simp

theorem analyticAt_clearedLaplace (P : ℝ[X]) : AnalyticAt ℝ (clearedLaplace P) 0 := by
  unfold clearedLaplace
  exact Finset.analyticAt_fun_sum _ (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))

theorem integral_translate_Ioi (f : ℝ → ℝ) (a : ℝ) :
    (∫ x in Ioi a, f x) = ∫ x in Ioi (0 : ℝ), f (x+a) := by
  have hs : (fun x : ℝ => x+a) '' Ioi 0 = Ioi a := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (show a < x+a by linarith [show 0 < x from hx])
    · intro hy
      exact ⟨y-a, (show 0 < y-a from sub_pos.mpr hy), sub_add_cancel _ _⟩
  rw [← hs, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (s := Ioi (0 : ℝ)) (f := fun x : ℝ => x+a) (f' := fun _ => 1)
    (fun x _ => ((hasDerivAt_id x).add_const a).hasDerivWithinAt)
    (fun x _ y _ h => add_right_cancel h)]
  simp

def shiftedShellPoly (m : Hierarchy.Mode) (k : ℕ) : ℝ[X] :=
  (X+C (m.mass:ℝ))^m.timeOrder *
    ((X+C (m.mass:ℝ))^2-C ((m.mass:ℝ)^2))^(k+1)

theorem odd_mode_laplace (m : Hierarchy.Mode) (k : ℕ)
    (hs : m.spatialOrder = 2*k+1) (r : ℝ) :
    (∫ p : Space, m.kernel r p) =
      (angularCoefficient m / 2) * Real.exp (-(r*m.mass)) *
        laplacePoly (shiftedShellPoly m k) r := by
  rw [mode_integral_shell, integral_translate_Ioi, laplacePoly]
  rw [mul_assoc]
  apply congrArg (fun y : ℝ => (angularCoefficient m / 2) * y)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hp : 0 < x := hx
  let M : ℝ := m.mass
  have hm : 0 ≤ M := m.mass.coe_nonneg
  have hq : 0 ≤ (x+M)^2-M^2 := by nlinarith [mul_nonneg hp.le hm, sq_nonneg x]
  dsimp only
  rw [hs, show 2*k+1+1 = 2*(k+1) by omega, pow_mul, Real.sq_sqrt hq]
  simp only [shiftedShellPoly, eval_mul, eval_sub, eval_pow, eval_add, eval_C, eval_X]
  rw [show -r*(x+(m.mass:ℝ)) = -(r*(m.mass:ℝ)) + -(r*x) by ring, Real.exp_add]
  ring

theorem poleGerm_of_odd_mode (m : Hierarchy.Mode) (k : ℕ)
    (hs : m.spatialOrder = 2*k+1) :
    PoleGerm (fun r => ((∫ p : Space, m.kernel r p : ℝ) : ℂ)) := by
  let P := shiftedShellPoly m k
  let G : ℝ → ℝ := fun r =>
    (angularCoefficient m / 2) * Real.exp (-(r*m.mass)) * clearedLaplace P r
  have ha : AnalyticAt ℝ G 0 := by
    unfold G
    apply AnalyticAt.mul _ (analyticAt_clearedLaplace P)
    apply AnalyticAt.mul analyticAt_const
    exact analyticAt_rexp.comp ((analyticAt_id.mul analyticAt_const).neg)
  refine ⟨P.natDegree+1, fun r => (G r : ℂ), (Complex.ofRealCLM.analyticAt _).comp ha, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_inj]
  rw [odd_mode_laplace m k hs]
  unfold G
  rw [← cleared_laplace_eq P hr]
  change r^(P.natDegree+1) *
      ((angularCoefficient m / 2) * Real.exp (-(r*m.mass)) * laplacePoly P r) =
    (angularCoefficient m / 2) * Real.exp (-(r*m.mass)) * (r^(P.natDegree+1) * laplacePoly P r)
  ring

end YMAux.Wick

namespace YMAux.Wick

theorem poleGerm_of_massless_mode (m : Hierarchy.Mode) (hm : m.mass = 0) :
    PoleGerm (fun r => ((∫ p : Space, m.kernel r p : ℝ) : ℂ)) := by
  refine ⟨m.spatialOrder+m.timeOrder+2, fun _ => ((∫ p : Space, m.kernel 1 p : ℝ) : ℂ),
    analyticAt_const, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  change r^(m.spatialOrder+m.timeOrder+2) • ((∫ p : Space, m.kernel r p : ℝ) : ℂ) =
    ((∫ p : Space, m.kernel 1 p : ℝ) : ℂ)
  rw [massless_mode_integral m hm hr, Complex.real_smul, ← Complex.ofReal_mul,
    Complex.ofReal_inj]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

theorem poleGerm_of_angular_zero (m : Hierarchy.Mode) (hm : angularCoefficient m = 0) :
    PoleGerm (fun r => ((∫ p : Space, m.kernel r p : ℝ) : ℂ)) := by
  have h : (fun r => ((∫ p : Space, m.kernel r p : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
    funext r
    rw [mode_integral_polar, hm, zero_mul, Complex.ofReal_zero]
  rw [h]
  exact PoleGerm.const 0

/-- Closed under arbitrarily many tracks and cancellations. -/
theorem wickProfile_poleGerm (terms : List (ℂ × Hierarchy.Track))
    (h : ∀ ct ∈ terms, ∀ i, PoleGerm (fun r => ((∫ p : Space, (ct.2.modes i).kernel r p : ℝ) : ℂ))) :
    PoleGerm (Hierarchy.wickProfile terms) := by
  induction terms with
  | nil =>
    exact PoleGerm.const 0
  | cons ct terms ih =>
    rcases ct with ⟨c,t⟩
    have hT := PoleGerm.prod Finset.univ
      (fun i r => ((∫ p : Space, (t.modes i).kernel r p : ℝ) : ℂ))
      (fun i _ => h (c,t) (by simp) i)
    have hTail := ih (fun ct hm => h ct (List.mem_cons_of_mem _ hm))
    have H := ((PoleGerm.const c).mul hT).add hTail
    change PoleGerm (fun r => c * ((∏ i, ∫ p : Space, (t.modes i).kernel r p : ℝ) : ℂ) +
      Hierarchy.wickProfile terms r)
    simpa only [Complex.ofReal_prod] using H

theorem trace_excludes_elementary_wick_profile (f : ℝ → ℂ)
    (terms : List (ℂ × Hierarchy.Track))
    (hm : ∀ ct ∈ terms, ∀ i,
      (ct.2.modes i).mass = 0 ∨ Odd (ct.2.modes i).spatialOrder ∨
      angularCoefficient (ct.2.modes i) = 0)
    {b : ℂ} (hb : b ≠ 0)
    (htrace : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r)
      (𝓝[>] 0) (𝓝 b)) :
    ¬ f =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms := by
  apply exclude_eventuallyEq_of_wick_dichotomy f (Hierarchy.wickProfile terms) hb htrace
  apply PoleGerm.dichotomy (wickProfile_poleGerm terms _)
  intro ct hct i
  rcases hm ct hct i with hz | ⟨k,hk⟩ | hz
  · exact poleGerm_of_massless_mode _ hz
  · exact poleGerm_of_odd_mode _ k (by omega)
  · exact poleGerm_of_angular_zero _ hz

theorem hierarchy_trace_excludes_elementary
    {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (terms : List (ℂ × Hierarchy.Track))
    (hm : ∀ ct ∈ terms, ∀ i,
      (ct.2.modes i).mass = 0 ∨ Odd (ct.2.modes i).spatialOrder ∨
      angularCoefficient (ct.2.modes i) = 0)
    (hpos : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4)
    (htrace : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
      (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))) :
    ¬ T.traceTwo =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms := by
  have hn : ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact trace_excludes_elementary_wick_profile T.traceTwo terms hm hn htrace

end YMAux.Wick

end

section

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Polynomial Filter MeasureTheory
open scoped Topology BigOperators
namespace YMAux.Wick

def analyticCoeff : Subring (ℝ → ℂ) where
  carrier := {a | AnalyticAt ℝ a 0}
  mul_mem' := AnalyticAt.mul
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  zero_mem' := analyticAt_const
  neg_mem' := AnalyticAt.neg

def coeffEval (r : ℝ) : analyticCoeff →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℝ => ℂ) r).comp analyticCoeff.subtype

def logEval (r : ℝ) : Polynomial analyticCoeff →+* ℂ :=
  Polynomial.eval₂RingHom (coeffEval r) (Real.log r⁻¹ : ℂ)

theorem logEval_apply (r : ℝ) (P : Polynomial analyticCoeff) :
    logEval r P = P.eval₂ (coeffEval r) (Real.log r⁻¹ : ℂ) := rfl

theorem logEval_C (r : ℝ) (a : analyticCoeff) : logEval r (C a) = a.val r := by
  rw [logEval_apply, eval₂_C]
  rfl

def PolyLogGerm (f : ℝ → ℂ) : Prop :=
  ∃ (N : ℕ) (P : Polynomial analyticCoeff),
    (fun r : ℝ => r^N • f r) =ᶠ[𝓝[>] 0] fun r => logEval r P

theorem PolyLogGerm.toLogGerm {f : ℝ → ℂ} (hf : PolyLogGerm f) : LogGerm f := by
  obtain ⟨N,P,hP⟩ := hf
  refine ⟨N,P.natDegree+1,fun i => (P.coeff i).val,fun i _ => (P.coeff i).property, ?_⟩
  filter_upwards [hP] with r hr
  rw [hr]
  simp only [logEval_apply, eval₂_eq_sum_range, coeffEval, RingHom.comp_apply,
    Pi.evalRingHom_apply, Subring.coe_subtype, Complex.real_smul, Complex.ofReal_pow]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem PoleGerm.toPolyLogGerm {f : ℝ → ℂ} (hf : PoleGerm f) : PolyLogGerm f := by
  obtain ⟨N,g,hg,h⟩ := hf
  refine ⟨N,C ⟨g,hg⟩,?_⟩
  filter_upwards [h] with r hr
  simpa [logEval, coeffEval] using hr

theorem PolyLogGerm.const (c : ℂ) : PolyLogGerm (fun _ => c) :=
  (PoleGerm.const c).toPolyLogGerm

theorem PolyLogGerm.mul {f g : ℝ → ℂ} (hf : PolyLogGerm f) (hg : PolyLogGerm g) :
    PolyLogGerm (fun r => f r * g r) := by
  obtain ⟨n,F,hf⟩ := hf
  obtain ⟨m,G,hg⟩ := hg
  refine ⟨n+m,F*G,?_⟩
  filter_upwards [hf,hg] with r hr hs
  rw [map_mul, ← hr, ← hs]
  simp only [Complex.real_smul, pow_add, Complex.ofReal_mul]
  ring

def powerCoeff (n : ℕ) : analyticCoeff :=
  ⟨fun r : ℝ => (r^n : ℝ), (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.pow n)⟩

theorem PolyLogGerm.add {f g : ℝ → ℂ} (hf : PolyLogGerm f) (hg : PolyLogGerm g) :
    PolyLogGerm (fun r => f r + g r) := by
  obtain ⟨n,F,hf⟩ := hf
  obtain ⟨m,G,hg⟩ := hg
  refine ⟨n+m, C (powerCoeff m)*F + C (powerCoeff n)*G,?_⟩
  filter_upwards [hf,hg] with r hr hs
  rw [map_add, map_mul, map_mul]
  rw [logEval_C, logEval_C, ← hr, ← hs]
  simp only [powerCoeff, pow_add, Complex.real_smul, Complex.ofReal_mul]
  ring

theorem PolyLogGerm.prod {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, PolyLogGerm (F i)) : PolyLogGerm (fun r => ∏ i ∈ s, F i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyLogGerm.const 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem wickProfile_polyLogGerm (terms : List (ℂ × Hierarchy.Track))
    (h : ∀ ct ∈ terms, ∀ i, PolyLogGerm (fun r =>
      ((∫ p : Space, (ct.2.modes i).kernel r p : ℝ) : ℂ))) :
    PolyLogGerm (Hierarchy.wickProfile terms) := by
  induction terms with
  | nil => exact PolyLogGerm.const 0
  | cons ct terms ih =>
    rcases ct with ⟨c,t⟩
    have hT := PolyLogGerm.prod Finset.univ
      (fun i r => ((∫ p : Space, (t.modes i).kernel r p : ℝ) : ℂ))
      (fun i _ => h (c,t) (by simp) i)
    have hTail := ih (fun ct hm => h ct (List.mem_cons_of_mem _ hm))
    have H := ((PolyLogGerm.const c).mul hT).add hTail
    change PolyLogGerm (fun r => c * ((∏ i, ∫ p : Space, (t.modes i).kernel r p : ℝ) : ℂ) +
      Hierarchy.wickProfile terms r)
    simpa only [Complex.ofReal_prod] using H

end YMAux.Wick

end

section

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Polynomial Filter
open scoped Topology BigOperators
namespace YMAux.Wick

def coshShellPoly (t k : ℕ) : ℝ[X] := X^t * (X^2-1)^(k+1)

def coshLaplace (P : ℝ[X]) (z : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), P.eval (Real.cosh u) * Real.exp (-(z*Real.cosh u))

theorem cosh_image_mass (M : ℝ) (hm : 0 < M) :
    (fun u => M * Real.cosh u) '' Ioi 0 = Ioi M := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hu' : 0 < u := hu
    have h := mul_lt_mul_of_pos_left (Real.one_lt_cosh.mpr hu'.ne') hm
    change M < M * Real.cosh u
    simpa only [mul_one] using h
  · intro hx
    have hx' : M < x := hx
    have h : 1 < x/M := (lt_div_iff₀ hm).2 (by simpa only [one_mul] using hx')
    refine ⟨Real.arcosh (x/M),Real.arcosh_pos h,?_⟩
    change M * Real.cosh (Real.arcosh (x/M)) = x
    rw [Real.cosh_arcosh h.le]; field_simp

theorem even_mode_cosh_laplace (m : Hierarchy.Mode) (hm : 0 < (m.mass : ℝ))
    (k : ℕ) (hs : m.spatialOrder = 2*k) (r : ℝ) :
    (∫ p : Space, m.kernel r p) =
      (angularCoefficient m / 2 * (m.mass:ℝ)^(m.timeOrder+2*(k+1))) *
        coshLaplace (coshShellPoly m.timeOrder k) (r*m.mass) := by
  let M : ℝ := m.mass
  let F : ℝ → ℝ := fun e =>
    e^m.timeOrder * (Real.sqrt (e^2-M^2))^(m.spatialOrder+1) * Real.exp (-r*e)
  have H := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := fun u => M*Real.cosh u) (f' := fun u => M*Real.sinh u)
    measurableSet_Ioi (fun u _ => ((Real.hasDerivAt_cosh u).const_mul M).hasDerivWithinAt)
    (fun x hx y hy h => Real.cosh_strictMonoOn.injOn (show 0 ≤ x from le_of_lt hx) (show 0 ≤ y from le_of_lt hy)
      (mul_left_cancel₀ hm.ne' h)) F
  rw [cosh_image_mass M hm] at H
  rw [mode_integral_shell]
  change (angularCoefficient m / 2) * (∫ e in Ioi M, F e) = _
  rw [H, mul_assoc]
  apply congrArg (fun y : ℝ => (angularCoefficient m/2) * y)
  rw [coshLaplace, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hsin := Real.sinh_nonneg_iff.mpr (le_of_lt (show 0 < u from hu))
  have hv : (M * Real.cosh u)^2 - M^2 = (M * Real.sinh u)^2 := by
    have hh := Real.cosh_sq_sub_sinh_sq u
    linear_combination M^2 * hh
  have hv' : Real.sqrt ((M * Real.cosh u)^2 - M^2) = M*Real.sinh u := by
    rw [hv, Real.sqrt_sq (mul_nonneg hm.le hsin)]
  simp only [F, smul_eq_mul, hv', hs,
    coshShellPoly, eval_mul, eval_sub, eval_pow, eval_one, eval_X]
  rw [show Real.cosh u ^ 2 - 1 = Real.sinh u ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq u]]
  rw [← pow_mul, show 2*k+1=2*(k+1)-1 by omega]
  have hpow : 0 < 2*(k+1) := by omega
  rw [abs_of_nonneg (show 0 ≤ M * Real.sinh u from mul_nonneg hm.le hsin)]
  rw [show M * Real.sinh u * ((M * Real.cosh u)^m.timeOrder *
        (M * Real.sinh u)^(2*(k+1)-1) * Real.exp (-r*(M*Real.cosh u))) =
      (M * Real.sinh u * (M*Real.sinh u)^(2*(k+1)-1)) *
        ((M*Real.cosh u)^m.timeOrder * Real.exp (-r*(M*Real.cosh u))) by ring]
  rw [← pow_succ' (M*Real.sinh u) (2*(k+1)-1),
    Nat.sub_add_cancel (by omega : 1 ≤ 2*(k+1))]
  simp only [mul_pow, pow_add]
  rw [show -r*(M*Real.cosh u) = -(r*M*Real.cosh u) by ring]
  dsimp only [M]
  ring


def coshMoment (n : ℕ) (z : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.cosh u ^ n * Real.exp (-(z*Real.cosh u))

theorem cosh_integrand_bound {z : ℝ} (hz : 0 < z) (n : ℕ)
    {u : ℝ} (hu' : 0 ≤ u) :
    Real.cosh u ^ n * Real.exp (-(z*Real.cosh u)) ≤
      Real.exp (((n:ℝ)+1)^2/z) * Real.exp (-u) := by
  let K : ℝ := ((n : ℝ)+1)^2/z
  have hcos : 0 ≤ Real.cosh u := (Real.cosh_pos _).le
  have hup : Real.cosh u ≤ Real.exp u := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -u ≤ u by linarith)]
  have hlow : u^2/4 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    linarith [Real.quadratic_le_exp_of_nonneg hu', Real.exp_pos (-u)]
  have hq : (n : ℝ)*u - z*Real.cosh u ≤ K - u := by
    have hi : 0 ≤ (z*u/2-((n:ℝ)+1))^2 / z := div_nonneg (sq_nonneg _) hz.le
    have hj : 0 ≤ z * (Real.cosh u-u^2/4) := mul_nonneg hz.le (sub_nonneg.mpr hlow)
    have he : (z*u/2-((n:ℝ)+1))^2 / z =
        z*u^2/4 - ((n:ℝ)+1)*u + K := by
      unfold K
      field_simp
      ring
    rw [he] at hi
    linarith
  calc
    _ ≤ Real.exp u ^ n * Real.exp (-(z*Real.cosh u)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcos hup _) (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ)*u-z*Real.cosh u) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

theorem integrable_cosh_moment {z : ℝ} (hz : 0 < z) (n : ℕ) :
    IntegrableOn (fun u : ℝ => Real.cosh u ^ n * Real.exp (-(z*Real.cosh u))) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (Real.exp (((n:ℝ)+1)^2/z))).mono'
  · fun_prop
  · filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    have hu' : 0 ≤ u := le_of_lt (show 0 < u from hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact cosh_integrand_bound hz n hu'


theorem cosh_laplace_eq_moments (P : ℝ[X]) {z : ℝ} (hz : 0 < z) :
    coshLaplace P z = ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * coshMoment i z := by
  simp only [coshLaplace, eval_eq_sum_range, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [coshMoment, mul_assoc, integral_const_mul]
  · intro i hi
    simpa only [mul_assoc] using (integrable_cosh_moment hz i).const_mul (P.coeff i)

def CoshMomentGerms : Prop :=
  ∀ (M : ℝ), 0 < M → ∀ (n : ℕ),
    PolyLogGerm (fun r => (coshMoment n (r*M) : ℂ))

theorem PolyLogGerm.congr_eventually {f g : ℝ → ℂ} (h : PolyLogGerm f)
    (he : f =ᶠ[𝓝[>] 0] g) : PolyLogGerm g := by
  obtain ⟨N,P,hP⟩ := h
  refine ⟨N,P,?_⟩
  filter_upwards [hP,he] with r hr hs
  rw [← hs, hr]

theorem PolyLogGerm.sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, PolyLogGerm (F i)) : PolyLogGerm (fun r => ∑ i ∈ s, F i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyLogGerm.const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem polyLogGerm_of_coshLaplace (hG : CoshMomentGerms) (P : ℝ[X]) {M : ℝ} (hm : 0 < M) :
    PolyLogGerm (fun r => (coshLaplace P (r*M) : ℂ)) := by
  have h := PolyLogGerm.sum (Finset.range (P.natDegree+1))
    (fun i r => (P.coeff i : ℂ) * (coshMoment i (r*M) : ℂ))
    (fun i _ => (PolyLogGerm.const (P.coeff i : ℂ)).mul (hG M hm i))
  apply h.congr_eventually
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [cosh_laplace_eq_moments P (mul_pos hr hm)]
  push_cast
  rfl

theorem mode_polyLogGerm_of_coshMomentGerms (hG : CoshMomentGerms) (m : Hierarchy.Mode) :
    PolyLogGerm (fun r => ((∫ p : Space, m.kernel r p : ℝ) : ℂ)) := by
  by_cases hz : m.mass = 0
  · exact (poleGerm_of_massless_mode m hz).toPolyLogGerm
  have hp : 0 < (m.mass : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
  rcases Nat.even_or_odd m.spatialOrder with ⟨k,hk⟩ | ⟨k,hk⟩
  · have he := (PolyLogGerm.const ((angularCoefficient m / 2 *
        (m.mass:ℝ)^(m.timeOrder+2*(k+1)) : ℝ) : ℂ)).mul
        (polyLogGerm_of_coshLaplace hG (coshShellPoly m.timeOrder k) hp)
    apply he.congr_eventually
    filter_upwards with r
    rw [even_mode_cosh_laplace m hp k (by omega)]
    push_cast
    rfl
  · exact (poleGerm_of_odd_mode m k (by omega)).toPolyLogGerm

/-- The remaining scalar analytic lemma suffices for every exact OMA profile. -/
theorem trace_excludes_full_wick_of_coshMomentGerms (hG : CoshMomentGerms)
    (f : ℝ → ℂ) (terms : List (ℂ × Hierarchy.Track)) {b : ℂ} (hb : b ≠ 0)
    (htrace : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r)
      (𝓝[>] 0) (𝓝 b)) :
    ¬ f =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms :=
  exclude_eventuallyEq_of_wick_dichotomy f _ hb htrace
    ((wickProfile_polyLogGerm terms (fun _ _ _ =>
      mode_polyLogGerm_of_coshMomentGerms hG _)).toLogGerm.dichotomy)

end YMAux.Wick

end

section

noncomputable section
open Filter Set MeasureTheory OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open scoped Topology
namespace YMAux.Wick

def momentDensity (z : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.cosh u ^ n * Real.exp (-(z*Real.cosh u))

def momentPrimitive (z : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.sinh u * Real.cosh u ^ n * Real.exp (-(z*Real.cosh u))

def momentDerivative (z : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (↑n+1) * momentDensity z (n+1) u - ↑n * momentDensity z (n-1) u -
    z * (momentDensity z (n+2) u - momentDensity z n u)

theorem momentPrimitive_deriv (z : ℝ) (n : ℕ) (u : ℝ) :
    HasDerivAt (momentPrimitive z n) (momentDerivative z n u) u := by
  have hh := (Real.hasDerivAt_cosh u).pow n
  have he := ((Real.hasDerivAt_cosh u).const_mul z).neg.exp
  have H := ((Real.hasDerivAt_sinh u).mul hh).mul he
  convert H using 1 <;> try rfl
  · simp only [momentDerivative, momentDensity, Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]
    have Hcos := Real.cosh_sq_sub_sinh_sq u
    cases n with
    | zero =>
      simp [pow_succ] at *
      linear_combination (-z * Real.exp (-(z * Real.cosh u))) * Hcos
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      linear_combination ((↑n+1) * Real.cosh u ^ n * Real.exp (-(z * Real.cosh u)) -
        z * Real.cosh u ^ n * Real.cosh u * Real.exp (-(z * Real.cosh u))) * Hcos

theorem momentPrimitive_tendsto_zero {z : ℝ} (hz : 0 < z) (n : ℕ) :
    Tendsto (momentPrimitive z n) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    unfold momentPrimitive
    positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have hsc : Real.sinh u ≤ Real.cosh u := by
      rw [Real.cosh_eq, Real.sinh_eq]
      linarith [Real.exp_pos (-u)]
    calc
      momentPrimitive z n u ≤ momentDensity z (n+1) u := by
        unfold momentPrimitive momentDensity
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsc (pow_nonneg (Real.cosh_pos _).le _)) (Real.exp_pos _).le
      _ ≤ _ := cosh_integrand_bound hz (n+1) hu
  · simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
      (Real.exp ((((n+1 : ℕ) : ℝ)+1)^2/z))

theorem coshMoment_recurrence {z : ℝ} (hz : 0 < z) (n : ℕ) :
    coshMoment (n+2) z =
      coshMoment n z + (((n:ℝ)+1)*coshMoment (n+1) z - (n:ℝ)*coshMoment (n-1) z)/z := by
  have hi (k : ℕ) : IntegrableOn (momentDensity z k) (Ioi 0) := integrable_cosh_moment hz k
  have h1 := (hi (n+1)).const_mul ((n:ℝ)+1)
  have h2 := (hi (n-1)).const_mul (n:ℝ)
  have h3 : IntegrableOn (fun u => z*(momentDensity z (n+2) u - momentDensity z n u)) (Ioi 0) :=
    ((hi (n+2)).sub (hi n)).const_mul z
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := 0) (f := momentPrimitive z n) (f' := momentDerivative z n)
    (fun x _ => momentPrimitive_deriv z n x) ((h1.sub h2).sub h3)
    (momentPrimitive_tendsto_zero hz n)
  simp only [momentPrimitive, Real.sinh_zero, zero_mul, sub_zero] at h
  unfold momentDerivative at h
  have ht := integral_sub (h1.sub h2) h3
  simp only [Pi.sub_apply] at ht
  rw [h] at ht
  symm at ht
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul] at ht
  have hd := integral_sub (hi (n+2)) (hi n)
  rw [hd] at ht
  change ((n:ℝ)+1)*coshMoment (n+1) z - (n:ℝ)*coshMoment (n-1) z -
    z*(coshMoment (n+2) z - coshMoment n z) = 0 at ht
  field_simp
  nlinarith


theorem PolyLogGerm.div_scaled {f : ℝ → ℂ} (hf : PolyLogGerm f) {M : ℝ} (hm : 0 < M) :
    PolyLogGerm (fun r => f r / ((r*M : ℝ) : ℂ)) := by
  have hp : PoleGerm (fun r => (((r*M)⁻¹ : ℝ) : ℂ)) := by
    refine ⟨1,fun _ => ((M⁻¹ : ℝ) : ℂ),analyticAt_const,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [pow_one, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_inj]
    field_simp
  simpa only [div_eq_mul_inv, Complex.ofReal_inv] using hf.mul hp.toPolyLogGerm

def CoshBaseGerms : Prop :=
  ∀ (M : ℝ), 0 < M →
    PolyLogGerm (fun r => (coshMoment 0 (r*M) : ℂ)) ∧
    PolyLogGerm (fun r => (coshMoment 1 (r*M) : ℂ))

theorem coshMomentGerms_of_base (h : CoshBaseGerms) : CoshMomentGerms := by
  intro M hM n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact (h M hM).1
    | 1 => exact (h M hM).2
    | k+2 =>
      have h0 := ih k (by omega)
      have h1 := ih (k+1) (by omega)
      have h2 := ih (k-1) (by omega)
      have hsum := h0.add ((((PolyLogGerm.const (((k:ℝ)+1 : ℝ) : ℂ)).mul h1).add
        ((PolyLogGerm.const (-((k:ℝ) : ℂ))).mul h2)).div_scaled hM)
      apply hsum.congr_eventually
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [coshMoment_recurrence (mul_pos hr hM) k]
      push_cast
      ring

theorem full_wick_excludes_of_base (hbase : CoshBaseGerms)
    (f : ℝ → ℂ) (terms : List (ℂ × Hierarchy.Track)) {b : ℂ} (hb : b ≠ 0)
    (htrace : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r)
      (𝓝[>] 0) (𝓝 b)) :
    ¬ f =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms :=
  trace_excludes_full_wick_of_coshMomentGerms (coshMomentGerms_of_base hbase) f terms hb htrace

theorem traceTest_of_cosh_base_germs (hbase : CoshBaseGerms)
    {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hcenter : ∀ f : TestFunction, inner ℂ T.theory.fields.vacuum.1
      (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0)
    (hpos : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4)
    (htrace : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
      (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))) :
    T.TraceTest := by
  refine ⟨hcenter, hpos, htrace, ?_⟩
  intro terms
  have hn : ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact full_wick_excludes_of_base hbase T.traceTwo terms hn htrace

end YMAux.Wick

end

section

noncomputable section
open Filter Polynomial OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open scoped Topology
namespace YMAux.Wick

/-- Only the positive-side, unit-scale scalar special-function identity is
needed. Its analytic coefficients need not be given in closed form. -/
def AffineLogExpansion (N : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ (A B : ℝ → ℂ), AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧
    (fun r : ℝ => r^N • f r) =ᶠ[𝓝[>] 0]
      (fun r => A r + Real.log r⁻¹ • B r)

theorem polyLogGerm_rescale_affine {f : ℝ → ℂ} {N : ℕ}
    (hf : AffineLogExpansion N f) {M : ℝ} (hm : 0 < M) :
    PolyLogGerm (fun r => f (r*M)) := by
  obtain ⟨A,B,hA,hB,h⟩ := hf
  have hsc : AnalyticAt ℝ (fun r : ℝ => r*M) 0 := analyticAt_id.mul analyticAt_const
  have hsc0 : (fun r : ℝ => r*M) 0 = 0 := zero_mul _
  have hA' : AnalyticAt ℝ (fun r : ℝ => A (r*M)) 0 :=
    hA.comp_of_eq hsc hsc0
  have hB' : AnalyticAt ℝ (fun r : ℝ => B (r*M)) 0 :=
    hB.comp_of_eq hsc hsc0
  have hA1 : AnalyticAt ℝ (fun r : ℝ => (M^N)⁻¹ • (A (r*M) - Real.log M • B (r*M))) 0 :=
    (hA'.sub (hB'.const_smul (c := Real.log M))).const_smul (c := (M^N)⁻¹)
  have hB1 : AnalyticAt ℝ (fun r : ℝ => (M^N)⁻¹ • B (r*M)) 0 :=
    hB'.const_smul (c := (M^N)⁻¹)
  let a : analyticCoeff := ⟨_,hA1⟩
  let b : analyticCoeff := ⟨_,hB1⟩
  refine ⟨N, C a + X * C b,?_⟩
  have ht : Tendsto (fun r : ℝ => r*M) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ht0 := hsc.continuousAt.tendsto
    rw [zero_mul] at ht0
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    exact ⟨ht0.mono_left nhdsWithin_le_nhds, hpos.mono (fun r hr => mul_pos hr hm)⟩
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  rw [map_add, map_mul, logEval_C, logEval_C, logEval_apply, eval₂_X]
  have hh : Real.log (r*M)⁻¹ = Real.log r⁻¹ - Real.log M := by
    rw [Real.log_inv, Real.log_inv, Real.log_mul hr0.ne' hm.ne']
    ring
  rw [hh, mul_pow, ← smul_smul] at hr
  have hmn : M^N ≠ 0 := pow_ne_zero _ hm.ne'
  have he : r^N • f (r*M) = (M^N)⁻¹ •
      (A (r*M) + (Real.log r⁻¹ - Real.log M) • B (r*M)) := by
    apply smul_right_injective ℂ hmn
    change M^N • (r^N • f (r*M)) = M^N • _
    rw [smul_comm (M^N) (r^N), hr, smul_smul, mul_inv_cancel₀ hmn, one_smul]
  rw [he]
  simp only [a,b, Complex.real_smul, Complex.ofReal_sub]
  ring

/-- The two standard integer-order Bessel expansions, stated solely in
terms of actual half-line integrals and real-analytic germs. -/
def UnitBesselExpansions : Prop :=
  AffineLogExpansion 0 (fun r => (coshMoment 0 r : ℂ)) ∧
  AffineLogExpansion 1 (fun r => (coshMoment 1 r : ℂ))

theorem coshBaseGerms_of_unit (h : UnitBesselExpansions) : CoshBaseGerms :=
  fun _ hm => ⟨polyLogGerm_rescale_affine h.1 hm, polyLogGerm_rescale_affine h.2 hm⟩

theorem traceTest_of_unit_bessel_expansions (hbase : UnitBesselExpansions)
    {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hcenter : ∀ f : TestFunction, inner ℂ T.theory.fields.vacuum.1
      (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0)
    (hpos : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4)
    (htrace : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
      (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))) :
    T.TraceTest :=
  traceTest_of_cosh_base_germs (coshBaseGerms_of_unit hbase) T hcenter hpos htrace

end YMAux.Wick

end

section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace YMAux.Wick

theorem coshMoment_hasDerivAt {z : ℝ} (hz : 0 < z) (n : ℕ) :
    HasDerivAt (coshMoment n) (-coshMoment (n+1) z) z := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let a := z / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have haz : a < z := by dsimp [a]; linarith
  let D : ℝ → ℝ → ℝ := fun y u => -momentDensity y (n+1) u
  have hid (u y : ℝ) : HasDerivAt (fun r => momentDensity r n u) (D y u) y := by
    have h := (((hasDerivAt_id y).mul_const (Real.cosh u)).neg.exp).const_mul (Real.cosh u^n)
    convert h using 1 <;> try rfl
    simp only [D, momentDensity, pow_succ, id_eq, one_mul, Pi.neg_apply]
    ring
  have hF (r : ℝ) : AEStronglyMeasurable (momentDensity r n) μ := by
    exact (show Continuous (momentDensity r n) by unfold momentDensity; fun_prop).aestronglyMeasurable
  have hD : AEStronglyMeasurable (D z) μ := by
    exact (show Continuous (D z) by unfold D momentDensity; fun_prop).aestronglyMeasurable
  have hbound : ∀ u : ℝ, ∀ y ∈ Ioi a, ‖D y u‖ ≤ momentDensity a (n+1) u := by
    intro u y hy
    have hc := (Real.cosh_pos u).le
    have hy' : a < y := hy
    simp only [D, norm_neg, momentDensity, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hy'.le hc))) (pow_nonneg hc _)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Ioi a) (F := fun r => momentDensity r n)
    (F' := D) (bound := momentDensity a (n+1))
    (Ioi_mem_nhds haz) (Eventually.of_forall hF) (integrable_cosh_moment hz n) hD
    (Eventually.of_forall hbound) (integrable_cosh_moment ha (n+1))
    (Eventually.of_forall (fun u y _ => hid u y))
  change HasDerivAt (fun r => ∫ u, momentDensity r n u ∂μ)
    (-(∫ u, momentDensity z (n+1) u ∂μ)) z
  rw [← integral_neg]
  exact H.2

theorem coshMoment_deriv {z : ℝ} (hz : 0 < z) (n : ℕ) :
    deriv (coshMoment n) z = -coshMoment (n+1) z :=
  (coshMoment_hasDerivAt hz n).deriv

/-- Derivative of the function r ↦ r K₀'(r) on the positive axis. -/
theorem bessel_zero_flux_hasDerivAt {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun r => r * deriv (coshMoment 0) r) (z * coshMoment 0 z) z := by
  have H := (hasDerivAt_id z).mul (coshMoment_hasDerivAt hz 1).neg
  have hrec := coshMoment_recurrence hz 0
  simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, sub_zero] at hrec
  have H' : HasDerivAt (fun r => r * (-coshMoment 1 r)) (z*coshMoment 0 z) z := by
    convert H using 1 <;> try rfl
    simp only [one_mul, neg_neg, id_eq, Pi.neg_apply]
    rw [hrec]
    field_simp
    ring
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with r hr
  rw [coshMoment_deriv hr 0]

theorem bessel_zero_second_hasDerivAt {z : ℝ} (hz : 0 < z) :
    HasDerivAt (deriv (coshMoment 0))
      (coshMoment 0 z - deriv (coshMoment 0) z / z) z := by
  have H := (coshMoment_hasDerivAt hz 1).neg
  have hrec := coshMoment_recurrence hz 0
  simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, sub_zero] at hrec
  have H' : HasDerivAt (fun r => -coshMoment 1 r)
      (coshMoment 0 z - deriv (coshMoment 0) z / z) z := by
    rw [coshMoment_deriv hz 0]
    simp only [zero_add, neg_div, sub_neg_eq_add]
    rw [← hrec]
    convert H using 1 <;> try rfl
    simp
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with r hr
  exact coshMoment_deriv hr 0

end YMAux.Wick

end

section

noncomputable section
open Filter Set
open scoped Topology
namespace YMAux.Wick

/-- Real coefficient form avoids any appeal to special-function normalization. -/
def RealK0Expansion : Prop :=
  ∃ A B : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧
    coshMoment 0 =ᶠ[𝓝[>] 0] (fun r => A r + Real.log r⁻¹ * B r)

theorem unitBesselExpansions_of_realK0 (h : RealK0Expansion) :
    UnitBesselExpansions := by
  obtain ⟨A,B,hA,hB,h⟩ := h
  have anC {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
      AnalyticAt ℝ (fun r => (g r : ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt _).comp hg
  constructor
  · refine ⟨fun r => (A r : ℂ),fun r => (B r : ℂ),anC hA,anC hB,?_⟩
    filter_upwards [h] with r hr
    simp only [pow_zero, one_smul, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    exact congrArg Complex.ofReal hr
  · let C := fun r : ℝ => B r - r * deriv A r
    let D := fun r : ℝ => -r * deriv B r
    have aC : AnalyticAt ℝ C 0 := hB.sub (analyticAt_id.mul hA.deriv)
    have aD : AnalyticAt ℝ D 0 := analyticAt_id.neg.mul hB.deriv
    refine ⟨fun r => (C r : ℂ),fun r => (D r : ℂ),anC aC,anC aD,?_⟩
    have hAnear := hA.eventually_analyticAt
    have hBnear := hB.eventually_analyticAt
    obtain ⟨ε,hε,hEq⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp h
    have hint := (nhdsGT_basis (0:ℝ)).mem_of_mem hε
    filter_upwards [hAnear.filter_mono nhdsWithin_le_nhds,
      hBnear.filter_mono nhdsWithin_le_nhds,hint] with r hrA hrB (hr : r ∈ Ioo 0 ε)
    have he' : coshMoment 0 =ᶠ[𝓝 r] (fun t => A t + Real.log t⁻¹ * B t) :=
      Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) hEq
    have hr0 := hr.1
    have hl : HasDerivAt (fun t : ℝ => Real.log t⁻¹) (-r⁻¹) r := by
      have hl' := (Real.hasDerivAt_log hr0.ne').neg
      simp only [Real.log_inv]
      convert hl' using 1 <;> try rfl
    have hp := hrA.differentiableAt.hasDerivAt.add (hl.mul hrB.differentiableAt.hasDerivAt)
    have H := ((hp.congr_of_eventuallyEq he').deriv).symm
    rw [coshMoment_deriv hr0 0] at H
    simp only [pow_one, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]
    unfold C D
    have hh := congrArg (fun x : ℝ => -r*x) H
    field_simp at hh
    field_simp
    nlinarith

end YMAux.Wick

end

section

noncomputable section
open Filter Set
open scoped Topology
namespace YMAux.Wick

def besselWronskian (A y : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * (A r * deriv y r - deriv A r * y r)

theorem besselWronskian_hasDerivAt {A y : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hA : HasDerivAt A (deriv A r) r)
    (hy : HasDerivAt y (deriv y r) r)
    (hA' : HasDerivAt (deriv A) (A r - deriv A r / r) r)
    (hy' : HasDerivAt (deriv y) (y r - deriv y r / r) r) :
    HasDerivAt (besselWronskian A y) 0 r := by
  have h := (hasDerivAt_id r).mul ((hA.mul hy').sub (hA'.mul hy))
  convert h using 1 <;> try rfl
  simp only [one_mul, id_eq, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

theorem besselRatio_hasDerivAt {A y : ℝ → ℝ} {r C : ℝ} (hr : r ≠ 0)
    (hn : A r ≠ 0) (hA : HasDerivAt A (deriv A r) r) (hy : HasDerivAt y (deriv y r) r)
    (hw : besselWronskian A y r = C) :
    HasDerivAt (fun t => y t / A t) (C / (r * A r ^ 2)) r := by
  convert hy.div hA hn using 1 <;> try rfl
  rw [← hw, besselWronskian]
  field_simp

/-- Reduction of order for the exact moment: analytic ODE data for a regular
solution and an analytic primitive of the nonsingular part suffice. -/
theorem real_wick_log_coefficients {A H : ℝ → ℝ}
    (hA : AnalyticAt ℝ A 0) (hH : AnalyticAt ℝ H 0) (hA0 : A 0 = 1)
    (hODE : ∀ᶠ r : ℝ in 𝓝[>] 0,
      HasDerivAt (deriv A) (A r - deriv A r / r) r)
    (hPrim : ∀ᶠ r : ℝ in 𝓝[>] 0,
      HasDerivAt H ((1 / A r ^ 2 - 1) / r) r) :
    ∃ P Q : ℝ → ℝ, AnalyticAt ℝ P 0 ∧ AnalyticAt ℝ Q 0 ∧
      coshMoment 0 =ᶠ[𝓝[>] 0] (fun r => P r + Real.log r⁻¹ * Q r) := by
  let y := coshMoment 0
  have hAne : ∀ᶠ r : ℝ in 𝓝 0, A r ≠ 0 := hA.continuousAt.eventually_ne (by simp [hA0])
  obtain ⟨ε,hε,he⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    ((hA.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).and
    ((hAne.filter_mono nhdsWithin_le_nhds).and (hODE.and hPrim)))
  let S := Ioo (0 : ℝ) ε
  have hS : IsOpen S := isOpen_Ioo
  have hSc : IsPreconnected S := (convex_Ioo (0:ℝ) ε).isPreconnected
  have hwd (r) (hr : r ∈ S) : HasDerivAt (besselWronskian A y) 0 r := by
    obtain ⟨ha,hn,ho,hp⟩ := he hr
    exact besselWronskian_hasDerivAt (ne_of_gt hr.1) ha.differentiableAt.hasDerivAt
      ((coshMoment_hasDerivAt hr.1 0).differentiableAt.hasDerivAt) ho
      (bessel_zero_second_hasDerivAt hr.1)
  let r₀ := ε / 2
  have hr₀ : r₀ ∈ S := ⟨by dsimp [r₀]; linarith,by dsimp [r₀]; linarith⟩
  let C := besselWronskian A y r₀
  have hw (r) (hr : r ∈ S) : besselWronskian A y r = C :=
    hS.is_const_of_deriv_eq_zero hSc
      (fun r hr => (hwd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hwd r hr).deriv) hr hr₀
  let R := fun r => y r / A r - C * Real.log r - C * H r
  have hRd (r) (hr : r ∈ S) : HasDerivAt R 0 r := by
    obtain ⟨ha,hn,ho,hp⟩ := he hr
    have hr0 : r ≠ 0 := ne_of_gt hr.1
    have hq := besselRatio_hasDerivAt hr0 hn ha.differentiableAt.hasDerivAt
      ((coshMoment_hasDerivAt hr.1 0).differentiableAt.hasDerivAt) (hw r hr)
    have hl := (Real.hasDerivAt_log hr0).const_mul C
    have hh := hp.const_mul C
    convert (hq.sub hl).sub hh using 1 <;> try rfl
    field_simp
    ring
  let D := R r₀
  have hR (r) (hr : r ∈ S) : R r = D :=
    hS.is_const_of_deriv_eq_zero hSc
      (fun r hr => (hRd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hRd r hr).deriv) hr hr₀
  refine ⟨fun r => A r * (D+C*H r),fun r => -(A r*C),
    hA.mul (analyticAt_const.add (analyticAt_const.mul hH)),
    (hA.mul analyticAt_const).neg,?_⟩
  filter_upwards [(nhdsGT_basis (0:ℝ)).mem_of_mem hε] with r hr
  have hn := (he hr).2.1
  have hR' := hR r hr
  change y r / A r - C * Real.log r - C * H r = D at hR'
  rw [Real.log_inv]
  have H' : y r / A r = D + C * (Real.log r + H r) := by linarith
  have H'' := (div_eq_iff hn).mp H'
  change y r = _
  rw [H'']
  ring

end YMAux.Wick

end

section

noncomputable section
open Filter Set FormalMultilinearSeries
open scoped Topology
namespace YMAux.Wick

theorem analytic_factor_at_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ f =ᶠ[𝓝 0] (fun r => r*g r) := by
  have hne : analyticOrderAt f 0 ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hf,h0⟩
  have hle : (1 : ℕ) ≤ analyticOrderAt f 0 := by
    obtain he | he := eq_or_ne (analyticOrderAt f 0) ⊤
    · simp [he]
    · rw [← Nat.cast_analyticOrderNatAt he, ENat.natCast_le_natCast]
      have hh : analyticOrderNatAt f 0 ≠ 0 := by
        intro hh
        apply hne
        rw [← Nat.cast_analyticOrderNatAt he, hh]
        rfl
      omega
  obtain ⟨g,hg,h⟩ := (natCast_le_analyticOrderAt hf).mp hle
  exact ⟨g,hg,h.mono (fun r hr => by simpa only [sub_zero,pow_one,smul_eq_mul] using hr)⟩

theorem realK0Expansion_of_analytic_regular_solution {A : ℝ → ℝ}
    (hA : AnalyticAt ℝ A 0) (h0 : A 0 = 1)
    (hODE : ∀ᶠ r : ℝ in 𝓝[>] 0,
      HasDerivAt (deriv A) (A r - deriv A r / r) r) :
    RealK0Expansion := by
  have hf : AnalyticAt ℝ (fun r : ℝ => 1 / A r ^ 2 - 1) 0 := by
    have ha : AnalyticAt ℝ (fun r : ℝ => (A r ^ 2)⁻¹) 0 :=
      (hA.pow 2).inv (by simp [h0])
    rw [show (fun r : ℝ => 1 / A r ^ 2 - 1) = ((fun r : ℝ => (A r ^ 2)⁻¹) - (fun _ : ℝ => 1)) by funext r; simp [one_div]]
    exact ha.sub (analyticAt_const (v := (1:ℝ)))
  obtain ⟨g,hg,hfactor⟩ := analytic_factor_at_zero hf (by simp [h0])
  obtain ⟨H,hH,hDeriv⟩ := analyticAt_has_analytic_primitive_zero hg
  refine real_wick_log_coefficients hA hH h0 hODE ?_
  have hHnear := hH.eventually_analyticAt.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  filter_upwards [hHnear,hfactor.filter_mono nhdsWithin_le_nhds,
    hDeriv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hHr hf' hd (hr : 0 < r)
  have hh : (1 / A r ^ 2 - 1) / r = g r := by
    have hh' : 1 / A r ^ 2 - 1 = r*g r := hf'
    rw [hh']
    field_simp
  rw [hh, ← show deriv H r = g r from hd]
  exact hHr.differentiableAt.hasDerivAt

end YMAux.Wick

end

section

noncomputable section
open Filter Set FormalMultilinearSeries MeasureTheory
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open scoped Topology NNReal ENNReal
namespace YMAux.Wick

def regularCoef : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => regularCoef n / (n+2 : ℝ)^2

theorem regularCoef_nonneg_le (n : ℕ) : 0 ≤ regularCoef n ∧ regularCoef n ≤ 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [regularCoef]
  | one => norm_num [regularCoef]
  | more n hn _ =>
    rw [regularCoef]
    have h : 1 ≤ ((n:ℝ)+2)^2 := by
      nlinarith [show (0:ℝ) ≤ n by positivity, sq_nonneg (n:ℝ)]
    exact ⟨div_nonneg hn.1 (by positivity), (div_le_self hn.1 h).trans hn.2⟩

def regularSol := (ofScalars ℝ regularCoef).sum

theorem regularSol_series : HasFPowerSeriesOnBall regularSol (ofScalars ℝ regularCoef) 0 1 := by
  let p := ofScalars ℝ regularCoef
  have h : (1:ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (r := 1) 1
    intro n
    simp only [NNReal.coe_one, one_pow, mul_one, p, ofScalars_norm, Real.norm_eq_abs,
      abs_of_nonneg (regularCoef_nonneg_le n).1]
    exact (regularCoef_nonneg_le n).2
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le h)).mono zero_lt_one h

theorem regularSol_zero : regularSol 0 = 1 := by
  change ofScalarsSum regularCoef (0 : ℝ) = 1
  simp [ofScalarsSum_zero, regularCoef]

theorem scalarSeries_sum {c : ℕ → ℝ} {f : ℝ → ℝ} {R : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (ofScalars ℝ c) 0 R) {r : ℝ} (hr : r ∈ Metric.eball 0 R) :
    HasSum (fun n : ℕ => c n * r^n) (f r) := by
  simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using h.hasSum hr

theorem regularSol_flux_eq {r : ℝ} (hr : r ∈ Metric.eball (0:ℝ) 1) :
    r * deriv (deriv regularSol) r + deriv regularSol r = r*regularSol r := by
  have h0 := scalarSeries_sum regularSol_series hr
  have h1 := scalarSeries_sum (scalarDeriv_series regularSol_series) hr
  have h2 := scalarSeries_sum (scalarDeriv_series (scalarDeriv_series regularSol_series)) hr
  let G : ℕ → ℝ := fun n => coefD regularCoef n * r^n
  have hg : G 0 = 0 := by norm_num [G, coefD, regularCoef]
  have h1' : HasSum (fun n => G (n+1)) (deriv regularSol r) := by
    have HH : (∑' n, G (n+1)) = deriv regularSol r := by
      have HT := h1.summable.tsum_eq_zero_add
      change (∑' n, G n) = G 0 + ∑' n, G (n+1) at HT
      rw [h1.tsum_eq, hg, zero_add] at HT
      exact HT.symm
    rw [← HH]
    exact ((summable_nat_add_iff 1).2 h1.summable).hasSum
  have H := (h2.mul_left r).add h1'
  change HasSum (fun n => r * (coefD (coefD regularCoef) n * r^n) + G (n+1)) _ at H
  have heq : (fun n => r * (coefD (coefD regularCoef) n * r^n) + G (n+1)) =
      (fun n => r * (regularCoef n * r^n)) := by
    funext n
    unfold G coefD
    rw [pow_succ, regularCoef]
    push_cast
    field_simp
    ring
  rw [heq] at H
  exact H.unique (h0.mul_left r)

theorem regularSol_ode_on_positive :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      HasDerivAt (deriv regularSol) (regularSol r - deriv regularSol r / r) r := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have eb : Metric.eball (0:ℝ) 1 ∈ 𝓝 (0:ℝ) := Metric.eball_mem_nhds _ zero_lt_one
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds eb, hp] with r hr hrp
  have hcod : HasDerivAt (deriv regularSol) (deriv (deriv regularSol) r) r :=
    (((scalarDeriv_series regularSol_series).analyticAt_of_mem hr).differentiableAt).hasDerivAt
  have h := regularSol_flux_eq hr
  have he : deriv (deriv regularSol) r = regularSol r - deriv regularSol r / r := by
    field_simp
    linarith
  exact he ▸ hcod

theorem unit_bessel_expansions_proved : UnitBesselExpansions :=
  unitBesselExpansions_of_realK0
    (realK0Expansion_of_analytic_regular_solution regularSol_series.analyticAt
      regularSol_zero regularSol_ode_on_positive)

/-- Exact unconditional Wick exclusion from the UV limit. -/
theorem full_wick_excludes (f : ℝ → ℂ) (terms : List (ℂ × Hierarchy.Track)) {b : ℂ} (hb : b ≠ 0)
    (htrace : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • f r)
      (𝓝[>] 0) (𝓝 b)) :
    ¬ f =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms :=
  full_wick_excludes_of_base (coshBaseGerms_of_unit unit_bessel_expansions_proved) f terms hb htrace

theorem traceTest_of_centered_uv_limit
    {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hcenter : ∀ f : TestFunction, inner ℂ T.theory.fields.vacuum.1
      (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0)
    (hpos : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4)
    (htrace : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
      (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))) :
    T.TraceTest :=
  traceTest_of_unit_bessel_expansions unit_bessel_expansions_proved T hcenter hpos htrace

end YMAux.Wick

end

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open scoped Topology
namespace YMAux.Wick.Historical

theorem amplitude_positive_of_simple (g : GaugeGroup) (hg : g.IsSimple) :
    0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 := by
  obtain ⟨X,hX,Y,_,hxy⟩ := hg.1
  have hX0 : X ≠ 0 := by intro h; simp [h] at hxy
  have : Nontrivial g.lieAlgebra := ⟨⟨⟨X,hX⟩,0,fun h => hX0 (congrArg Subtype.val h)⟩⟩
  have hfin : 0 < Module.finrank ℝ g.lieAlgebra := Module.finrank_pos
  have hp : 0 < (Module.finrank ℝ g.lieAlgebra : ℝ) := Nat.cast_pos.mpr hfin
  positivity

end YMAux.Wick.Historical
open YMAux.Wick YMAux.Wick.Historical

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1.H3 := by
  intro g _ hg h
  obtain ⟨C,hC,o,ho,T,hconv,hrec,hop,hcenter,huv⟩ := h
  exact ⟨C,hC,o,ho,T,hconv,hrec,hop,hcenter,huv,
    (traceTest_of_centered_uv_limit T hcenter (amplitude_positive_of_simple g hg) huv).excludes⟩


