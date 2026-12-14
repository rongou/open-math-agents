import OMAStatements.S_mo_307473
import Mathlib


/-!
# Counterexample to the proposed moving-boundary gradient upper bound

For the quarter-power boundary and a smooth nonnegative initial profile,
the boundary gradient grows at least as a positive constant times (1-t)^(-1/2).
The proposed upper bound in this case has exponent -1/4.
-/

section

open Set MeasureTheory
open scoped Interval

namespace OMA.S_mo_307473.Work

/-- Gaussian for the generator one half of the spatial Laplacian. -/
noncomputable def halfHeatGaussian (t x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(1 / (2 * t)) * x^2)

theorem halfHeatGaussian_hasDerivAt (t x : ℝ) :
    HasDerivAt (halfHeatGaussian t) (-(x / t) * halfHeatGaussian t x) x := by
  have h := ((((hasDerivAt_id x).pow 2).const_mul (-(1 / (2 * t)))).exp).const_mul
    (Real.sqrt (2 * Real.pi * t))⁻¹
  convert h using 1
  all_goals first | rfl | (simp [halfHeatGaussian, div_eq_mul_inv]; ring)

private theorem integral_abs_gaussian_moment_HalfHeatKernelBounds {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, |x| * Real.exp (-b * x^2)) = b⁻¹ := by
  have hpos := integral_rpow_mul_exp_neg_mul_rpow
    (p := (2 : ℝ)) (q := (1 : ℝ)) (by norm_num) (by norm_num) hb
  have hhalf : (∫ x in Ioi (0 : ℝ), x * Real.exp (-b * x^2)) = b⁻¹ / 2 := by
    have heq : (-(1 + 1) / 2 : ℝ) = -1 := by norm_num
    rw [heq, Real.rpow_neg_one, show ((1 + 1) / 2 : ℝ) = 1 by norm_num] at hpos
    simpa [Real.Gamma_one, div_eq_mul_inv] using hpos
  have habs : (∫ x : ℝ, |x| * Real.exp (-b * x^2)) =
      ∫ x : ℝ, (fun y : ℝ => y * Real.exp (-b * y^2)) |x| := by
    congr 1
    funext x
    simp only [sq_abs]
  rw [habs, integral_comp_abs (f := fun y : ℝ => y * Real.exp (-b * y^2)), hhalf]
  ring

/-- The sharp spatial L¹ derivative estimate used in the half-line
Dirichlet Duhamel contraction. -/
theorem integral_abs_deriv_halfHeatGaussian {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, |deriv (halfHeatGaussian t) x|) =
      2 * (Real.sqrt (2 * Real.pi * t))⁻¹ := by
  have hb : 0 < 1 / (2 * t) := by positivity
  have hn : 0 ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ := by positivity
  have heq : (fun x : ℝ => |deriv (halfHeatGaussian t) x|) =
      fun x => ((Real.sqrt (2 * Real.pi * t))⁻¹ / t) *
        (|x| * Real.exp (-(1 / (2 * t)) * x^2)) := by
    funext x
    rw [(halfHeatGaussian_hasDerivAt t x).deriv, abs_mul, abs_neg, abs_div, abs_of_pos ht]
    unfold halfHeatGaussian
    rw [abs_mul, abs_of_nonneg hn, abs_of_pos (Real.exp_pos _)]
    ring
  rw [heq, integral_const_mul, integral_abs_gaussian_moment_HalfHeatKernelBounds hb]
  field_simp

/-- The time singularity in the derivative kernel is integrable, with
the exact short-time factor needed for contraction. -/
theorem integral_heatAge_inv_sqrt {t : ℝ} :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ)) = 2 * Real.sqrt t := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-1 / 2 : ℝ)) t,
    sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
    Real.sqrt_eq_rpow]
  ring

/-- Integrated Gaussian derivative norm on a finite time interval. -/
theorem integral_heatAge_spatialDerivative_norm {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ∫ x : ℝ, |deriv (halfHeatGaussian (t - s)) x|) =
      (4 / Real.sqrt (2 * Real.pi)) * Real.sqrt t := by
  have hpoint (s : ℝ) (hs : s ∈ [[(0 : ℝ),t]]) :
      (∫ x : ℝ, |deriv (halfHeatGaussian (t - s)) x|) =
        (2 / Real.sqrt (2 * Real.pi)) * (t - s) ^ (-1 / 2 : ℝ) := by
    have hs' : s ≤ t := ((uIcc_of_le ht ▸ hs) : s ∈ Icc 0 t).2
    by_cases hEq : s = t
    · subst s
      rw [sub_self, Real.zero_rpow (by norm_num), mul_zero]
      have hz : halfHeatGaussian 0 = fun _ => 0 := by
        funext x
        simp [halfHeatGaussian]
      simp [hz]
    have hτ : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs' hEq)
    rw [integral_abs_deriv_halfHeatGaussian hτ, Real.sqrt_mul Real.two_pi_pos.le,
      mul_inv, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
      Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
    ring
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_const_mul,
    integral_heatAge_inv_sqrt]
  ring

end OMA.S_mo_307473.Work

end

section

open MeasureTheory Set Filter
open scoped Interval

namespace OMA.S_mo_307473.Work

noncomputable def heatAgeClamp (T t : ℝ) : ℝ := max 0 (min t T)

noncomputable def heatGradientConvolution
    (g : ℝ × ℝ → ℝ) (τ s z : ℝ) : ℝ :=
  ∫ x : ℝ, deriv (halfHeatGaussian τ) x * g (s, z - x)

noncomputable def heatGradientVolterra
    (T : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(heatAgeClamp T p.1),
    heatGradientConvolution g (heatAgeClamp T p.1 - s) s p.2

theorem measurable_heatGaussianDeriv :
    Measurable (fun p : ℝ × ℝ => deriv (halfHeatGaussian p.1) p.2) := by
  have hEq : (fun p : ℝ × ℝ => deriv (halfHeatGaussian p.1) p.2) =
      fun p : ℝ × ℝ => -(p.2 / p.1) * halfHeatGaussian p.1 p.2 := by
    funext p
    exact (halfHeatGaussian_hasDerivAt p.1 p.2).deriv
  rw [hEq]
  unfold halfHeatGaussian
  fun_prop

theorem integrable_heatGaussianDeriv {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (deriv (halfHeatGaussian τ)) := by
  by_cases hzero : τ = 0
  · subst τ
    have hEq : deriv (halfHeatGaussian 0) = fun _ => 0 := by
      funext x
      rw [(halfHeatGaussian_hasDerivAt 0 x).deriv]
      simp
    rw [hEq]
    exact integrable_zero _ _ _
  have hp := lt_of_le_of_ne hτ (Ne.symm hzero)
  have hEq : deriv (halfHeatGaussian τ) =
      fun x => (-(Real.sqrt (2 * Real.pi * τ))⁻¹ / τ) *
        (x * Real.exp (-(1 / (2 * τ)) * x^2)) := by
    funext x
    rw [(halfHeatGaussian_hasDerivAt τ x).deriv]
    unfold halfHeatGaussian
    ring
  rw [hEq]
  exact (integrable_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * τ))).const_mul _

theorem measurable_heatGradientConvolution {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun p : ℝ × ℝ × ℝ => heatGradientConvolution g p.1 p.2.1 p.2.2) := by
  have h : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      deriv (halfHeatGaussian p.1.1) p.2 * g (p.1.2.1, p.1.2.2 - p.2)) := by
    have h₁ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.1,p.2)) := by fun_prop
    have h₂ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.2.1,p.1.2.2 - p.2)) := by fun_prop
    exact (measurable_heatGaussianDeriv.comp h₁).mul (hg.comp h₂)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_heatGradientVolterra {g : ℝ × ℝ → ℝ} (T : ℝ) (hg : Measurable g) :
    Measurable (heatGradientVolterra T g) := by
  have hcl : Measurable (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
  let D : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ∈ Ioc 0 (heatAgeClamp T q.1.1)}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hcl.comp measurable_fst.fst))
  have hK : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      heatGradientConvolution g (heatAgeClamp T q.1.1 - q.2) q.2 q.1.2) := by
    have hq : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        (heatAgeClamp T q.1.1 - q.2,q.2,q.1.2)) :=
      ((hcl.comp measurable_fst.fst).sub measurable_snd).prodMk
        (measurable_snd.prodMk measurable_fst.snd)
    exact (measurable_heatGradientConvolution hg).comp hq
  have hi := ((hK.indicator hD).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  convert hi using 1
  funext p
  unfold heatGradientVolterra
  have ht : 0 ≤ heatAgeClamp T p.1 := le_max_left _ _
  rw [intervalIntegral.integral_of_le ht]
  have hEq : (fun s => D.indicator (fun q : (ℝ × ℝ) × ℝ =>
      heatGradientConvolution g (heatAgeClamp T q.1.1 - q.2) q.2 q.1.2) (p,s)) =
      (Ioc 0 (heatAgeClamp T p.1)).indicator
        (fun s => heatGradientConvolution g (heatAgeClamp T p.1 - s) s p.2) := rfl
  rw [hEq, integral_indicator measurableSet_Ioc]

theorem heatGradientConvolution_integrable {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {B τ : ℝ} (hB : ∀ p, |g p| ≤ B) (hτ : 0 ≤ τ) (s z : ℝ) :
    Integrable (fun x : ℝ => deriv (halfHeatGaussian τ) x * g (s, z - x)) := by
  have hmeas : Measurable (fun x : ℝ => deriv (halfHeatGaussian τ) x * g (s, z - x)) :=
    (measurable_heatGaussianDeriv.comp (show Measurable (fun x : ℝ => (τ,x)) by fun_prop)).mul
      (hg.comp (show Measurable (fun x : ℝ => (s,z-x)) by fun_prop))
  apply ((integrable_heatGaussianDeriv hτ).norm.const_mul B).mono' hmeas.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simp only [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |deriv (halfHeatGaussian τ) x| * B :=
        mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
      _ = _ := mul_comm _ _

theorem abs_heatGradientConvolution_le {g : ℝ × ℝ → ℝ}
    {B τ : ℝ} (hB : ∀ p, |g p| ≤ B) (hτ : 0 ≤ τ) (s z : ℝ) :
    |heatGradientConvolution g τ s z| ≤
      B * ∫ x : ℝ, |deriv (halfHeatGaussian τ) x| := by
  have h := norm_integral_le_of_norm_le ((integrable_heatGaussianDeriv hτ).norm.const_mul B)
    (Eventually.of_forall fun x : ℝ => by
      change ‖deriv (halfHeatGaussian τ) x * g (s, z - x)‖ ≤ B * ‖deriv (halfHeatGaussian τ) x‖
      simp only [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)).trans_eq (mul_comm _ _))
  simpa only [heatGradientConvolution, Real.norm_eq_abs, integral_const_mul] using h

private theorem heatGradientMass_eq_DuhamelVolterraKernel (τ : ℝ) (hτ : 0 ≤ τ) :
    (∫ x : ℝ, |deriv (halfHeatGaussian τ) x|) =
      (2 / Real.sqrt (2 * Real.pi)) * τ ^ (-1 / 2 : ℝ) := by
  by_cases hzero : τ = 0
  · subst τ
    have hz : deriv (halfHeatGaussian 0) = fun _ => 0 := by
      funext x
      rw [(halfHeatGaussian_hasDerivAt 0 x).deriv]
      simp
    rw [hz, Real.zero_rpow (by norm_num)]
    simp
  have hp := lt_of_le_of_ne hτ (Ne.symm hzero)
  rw [integral_abs_deriv_halfHeatGaussian hp, Real.sqrt_mul Real.two_pi_pos.le,
    mul_inv, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg hτ, ← Real.sqrt_eq_rpow]
  ring

theorem heatGradientMass_intervalIntegrable (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => ∫ x : ℝ, |deriv (halfHeatGaussian (t - s)) x|)
      volume 0 t := by
  have hp := (intervalIntegral.intervalIntegrable_rpow'
    (a := t - t) (b := t - 0) (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_left t
  have hp' : IntervalIntegrable (fun s : ℝ => (t - s)^(-1 / 2 : ℝ)) volume 0 t := by
    simpa using hp.symm
  apply (hp'.const_mul (2 / Real.sqrt (2 * Real.pi))).congr
  intro s hs
  rw [uIoc_of_le ht] at hs
  exact (heatGradientMass_eq_DuhamelVolterraKernel (t - s) (sub_nonneg.mpr hs.2)).symm
theorem heatGradientConvolution_intervalIntegrable {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ p, |g p| ≤ B) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    IntervalIntegrable (fun s => heatGradientConvolution g (t-s) s z) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hmass := (heatGradientMass_intervalIntegrable t ht).1.const_mul B
  have hm : Measurable (fun s : ℝ => heatGradientConvolution g (t - s) s z) :=
    (measurable_heatGradientConvolution hg).comp
      (show Measurable (fun s : ℝ => (t-s,s,z)) by fun_prop)
  exact hmass.mono' hm.aestronglyMeasurable <| (ae_restrict_mem measurableSet_Ioc).mono
    fun s hs => by
      simpa only [Real.norm_eq_abs] using abs_heatGradientConvolution_le hB
        (sub_nonneg.mpr hs.2) s z

theorem abs_heatGradientVolterra_le {g : ℝ × ℝ → ℝ}
    {B T : ℝ} (hT : 0 ≤ T) (hB : ∀ p, |g p| ≤ B) (p : ℝ × ℝ) :
    |heatGradientVolterra T g p| ≤
      B * ((4 / Real.sqrt (2 * Real.pi)) * Real.sqrt T) := by
  let t := heatAgeClamp T p.1
  have ht : 0 ≤ t := le_max_left _ _
  have htT : t ≤ T := max_le hT (min_le_right _ _)
  have hmass := (heatGradientMass_intervalIntegrable t ht).1.const_mul B
  have hb : 0 ≤ B := (abs_nonneg _).trans (hB p)
  have h := norm_integral_le_of_norm_le
    (f := fun s => heatGradientConvolution g (t-s) s p.2) hmass <| (ae_restrict_mem measurableSet_Ioc).mono
    fun s hs => by
      simpa only [Real.norm_eq_abs] using
        abs_heatGradientConvolution_le hB (sub_nonneg.mpr hs.2) s p.2
  unfold heatGradientVolterra
  rw [intervalIntegral.integral_of_le ht]
  change |∫ s in Ioc 0 t, heatGradientConvolution g (t - s) s p.2| ≤ _
  have hh : |∫ s in Ioc 0 t, heatGradientConvolution g (t - s) s p.2| ≤
      B * ((4 / Real.sqrt (2 * Real.pi)) * Real.sqrt t) := by
    have hmassEq : (∫ s in Ioc 0 t, ∫ x : ℝ, |deriv (halfHeatGaussian (t-s)) x|) =
        (4 / Real.sqrt (2 * Real.pi)) * Real.sqrt t := by
      rw [← intervalIntegral.integral_of_le ht]
      exact integral_heatAge_spatialDerivative_norm ht
    simpa only [Real.norm_eq_abs, integral_const_mul, hmassEq] using h
  exact hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htT) (by positivity)) hb)

theorem heatGradientVolterra_sub {g h : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hh : Measurable h) {B C : ℝ}
    (hB : ∀ p, |g p| ≤ B) (hC : ∀ p, |h p| ≤ C) (T : ℝ) (p : ℝ × ℝ) :
    heatGradientVolterra T (fun q => g q - h q) p =
      heatGradientVolterra T g p - heatGradientVolterra T h p := by
  let t := heatAgeClamp T p.1
  have ht : 0 ≤ t := le_max_left _ _
  unfold heatGradientVolterra
  change (∫ s in 0..t, heatGradientConvolution (fun q => g q - h q) (t-s) s p.2) =
    (∫ s in 0..t, heatGradientConvolution g (t-s) s p.2) -
    (∫ s in 0..t, heatGradientConvolution h (t-s) s p.2)
  rw [← intervalIntegral.integral_sub (heatGradientConvolution_intervalIntegrable hg hB ht p.2)
    (heatGradientConvolution_intervalIntegrable hh hC ht p.2)]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ≤ t := ((uIcc_of_le ht ▸ hs) : s ∈ Icc 0 t).2
  unfold heatGradientConvolution
  dsimp only
  rw [← integral_sub (heatGradientConvolution_integrable hg hB (sub_nonneg.mpr hs') _ _)
    (heatGradientConvolution_integrable hh hC (sub_nonneg.mpr hs') _ _)]
  congr 1
  funext x
  ring

end OMA.S_mo_307473.Work

end

section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

noncomputable def heatConvolution (g : ℝ → ℝ) (τ z : ℝ) : ℝ :=
  ∫ x : ℝ, halfHeatGaussian τ x * g (z - x)

theorem heatConvolution_hasDerivAt {g : ℝ → ℝ} (hg : Measurable g)
    {M τ : ℝ} (hM : 0 ≤ M) (hgM : ∀ x, |g x| ≤ M) (hτ : 0 < τ) (z : ℝ) :
    HasDerivAt (heatConvolution g τ)
      (∫ x : ℝ, deriv (halfHeatGaussian τ) x * g (z - x)) z := by
  let b := 1 / (2 * τ)
  let C := (Real.sqrt (2 * Real.pi * τ))⁻¹
  let F := fun (e x : ℝ) => halfHeatGaussian τ (x + (e-z)) * g (z-x)
  let D := fun (e x : ℝ) => deriv (halfHeatGaussian τ) (x + (e-z)) * g (z-x)
  let major := fun x : ℝ => (C / τ * M * Real.exp b) *
    ((|x| + 1) * Real.exp (-(b/2) * x^2))
  have hb : 0 < b := by dsimp [b]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF (e : ℝ) : Measurable (F e) :=
    (by unfold F halfHeatGaussian; fun_prop)
  have hG : Integrable (halfHeatGaussian τ) :=
    (integrable_exp_neg_mul_sq hb).const_mul C
  have hInt : Integrable (F z) := by
    refine (hG.norm.const_mul M).mono' (hF z).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      simp only [F, sub_self, add_zero, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hgM _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hD : Measurable (D z) := by
    exact (measurable_heatGaussianDeriv.comp
      (show Measurable (fun x : ℝ => (τ,x + (z-z))) by fun_prop)).mul
      (hg.comp (show Measurable (fun x : ℝ => z-x) by fun_prop))
  have hmajor : Integrable major := by
    have hhalf : 0 < b/2 := by positivity
    have h1 := (integrable_mul_exp_neg_mul_sq hhalf).norm
    have h2 := integrable_exp_neg_mul_sq hhalf
    have heq : (fun x : ℝ => (|x| + 1) * Real.exp (-(b/2) * x^2)) =
        fun x => ‖x * Real.exp (-(b/2) * x^2)‖ + Real.exp (-(b/2) * x^2) := by
      funext x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      ring
    unfold major
    have hh : Integrable (fun x : ℝ => (|x| + 1) * Real.exp (-(b/2) * x^2)) := by
      rw [heq]
      exact h1.add h2
    exact hh.const_mul _
  have hbd : ∀ᵐ x : ℝ, ∀ e ∈ Metric.ball z 1, ‖D e x‖ ≤ major x := by
    exact Eventually.of_forall fun x e he => by
      let d := e-z
      have hd' : |d| < 1 := by simpa [d, Real.dist_eq] using (Metric.mem_ball.mp he : dist e z < 1)
      have hd := hd'.le
      have hxd : |x+d| ≤ |x|+1 := (abs_add_le x d).trans (by linarith)
      have hd2 : d^2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg d]
      have hexp : Real.exp (-b * (x+d)^2) ≤ Real.exp b * Real.exp (-(b/2) * x^2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq : x^2 / 2 - d^2 ≤ (x+d)^2 := by nlinarith [sq_nonneg (x+2*d)]
        nlinarith [mul_le_mul_of_nonneg_left hsq hb.le, mul_le_mul_of_nonneg_left hd2 hb.le]
      have hE : 0 ≤ Real.exp (-b * (x + d)^2) := (Real.exp_pos _).le
      have hprod := mul_le_mul hxd hexp hE (by positivity : 0 ≤ |x| + 1)
      have hprod' := mul_le_mul (hgM (z-x)) hprod
        (mul_nonneg (abs_nonneg _) hE) hM
      have hCτ : 0 ≤ C/τ := div_nonneg hC hτ.le
      change ‖deriv (halfHeatGaussian τ) (x+d) * g (z-x)‖ ≤ _
      rw [(halfHeatGaussian_hasDerivAt τ (x+d)).deriv, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hτ]
      change |x+d| / τ * |C * Real.exp (-b * (x+d)^2)| * |g (z-x)| ≤ _
      rw [abs_mul, abs_of_nonneg hC, abs_of_pos (Real.exp_pos _)]
      dsimp [major]
      calc
        _ = (C/τ) * (|g (z-x)| * (|x+d| * Real.exp (-b * (x+d)^2))) := by ring
        _ ≤ (C/τ) * (M * ((|x|+1) * (Real.exp b * Real.exp (-(b/2)*x^2)))) :=
          mul_le_mul_of_nonneg_left hprod' hCτ
        _ = _ := by ring
  have hdiff : ∀ᵐ x : ℝ, ∀ e ∈ Metric.ball z 1, HasDerivAt (F · x) (D e x) e := by
    exact Eventually.of_forall fun x e _ => by
      have hinner : HasDerivAt (fun y : ℝ => x + (y-z)) 1 e :=
        ((hasDerivAt_id e).sub_const z).const_add x
      simpa [F, D, Function.comp_def, (halfHeatGaussian_hasDerivAt τ _).deriv] using
        (((halfHeatGaussian_hasDerivAt τ (x+(e-z))).comp e hinner).mul_const (g (z-x)))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun e => (hF e).aestronglyMeasurable)
    hInt hD.aestronglyMeasurable hbd hmajor hdiff).2
  have heq : (fun e => ∫ x : ℝ, F e x) = heatConvolution g τ := by
    funext e
    let f := fun x : ℝ => halfHeatGaussian τ x * g (e-x)
    have hshift := integral_add_right_eq_self f (e-z) (μ := volume)
    have hfun : (fun x : ℝ => f (x+(e-z))) = F e := by
      funext x
      have he : e - (x + (e-z)) = z-x := by ring
      simp [f, F, he]
    rw [hfun] at hshift
    exact hshift
  rw [heq] at h
  simpa [D] using h

end OMA.S_mo_307473.Work

end

section

open MeasureTheory

namespace OMA.S_mo_307473.Work

private theorem halfHeatGaussian_nonneg_HalfHeatPropagator (t x : ℝ) : 0 ≤ halfHeatGaussian t x := by
  unfold halfHeatGaussian
  positivity

private theorem halfHeatGaussian_integrable_HalfHeatPropagator {t : ℝ} (ht : 0 < t) :
    Integrable (halfHeatGaussian t) := by
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * t))).const_mul _

theorem integral_halfHeatGaussian {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, halfHeatGaussian t x) = 1 := by
  unfold halfHeatGaussian
  rw [integral_const_mul, integral_gaussian,
    show Real.pi / (1 / (2 * t)) = 2 * Real.pi * t by
      rw [div_div_eq_mul_div, div_one]
      ring]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi * t)).ne'

/-- Odd extension of a half-line profile. Its value at the boundary is 0. -/
noncomputable def oddHeatExtension (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then f x else if x < 0 then -f (-x) else 0

theorem oddHeatExtension_odd (f : ℝ → ℝ) : Function.Odd (oddHeatExtension f) := by
  intro x
  rcases lt_trichotomy x 0 with h | h | h
  · simp [oddHeatExtension, h, neg_pos.mpr h, not_lt.mpr h.le]
  · simp [oddHeatExtension, h]
  · simp [oddHeatExtension, h, neg_lt_zero.mpr h, not_lt.mpr h.le]

noncomputable def halfHeatPropagator (f : ℝ → ℝ) (t z : ℝ) : ℝ :=
  ∫ x : ℝ, halfHeatGaussian t x * oddHeatExtension f (z - x)

theorem halfHeatPropagator_odd (f : ℝ → ℝ) (t : ℝ) :
    Function.Odd (halfHeatPropagator f t) := by
  intro z
  let g := fun x : ℝ => halfHeatGaussian t x * oddHeatExtension f (-z - x)
  have hNeg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding g
  have hEq : g ∘ (fun x : ℝ => -x) =
      fun x => -(halfHeatGaussian t x * oddHeatExtension f (z - x)) := by
    funext x
    change halfHeatGaussian t (-x) * oddHeatExtension f (-z - -x) = _
    rw [show -z - -x = -(z - x) by ring, oddHeatExtension_odd]
    simp [halfHeatGaussian]
  change (∫ x : ℝ, g x) = _
  rw [← hNeg]
  change (∫ x : ℝ, (g ∘ (fun y : ℝ => -y)) x) = _
  rw [hEq, integral_neg]
  rfl

theorem halfHeatPropagator_boundary_zero (f : ℝ → ℝ) (t : ℝ) :
    halfHeatPropagator f t 0 = 0 := by
  have h := halfHeatPropagator_odd f t 0
  rw [neg_zero] at h
  linarith

theorem abs_halfHeatPropagator_le {f : ℝ → ℝ} {M t : ℝ}
    (hM : 0 ≤ M) (ht : 0 < t) (hf : ∀ x, |f x| ≤ M) (z : ℝ) :
    |halfHeatPropagator f t z| ≤ M := by
  have hext (x : ℝ) : |oddHeatExtension f x| ≤ M := by
    unfold oddHeatExtension
    split
    · exact hf x
    · split
      · simpa only [abs_neg] using hf (-x)
      · simpa only [abs_zero] using hM
  have hI := (halfHeatGaussian_integrable_HalfHeatPropagator ht).const_mul M
  have hbound := norm_integral_le_of_norm_le hI
    (Filter.Eventually.of_forall fun x : ℝ => by
      change ‖halfHeatGaussian t x * oddHeatExtension f (z - x)‖ ≤ M * halfHeatGaussian t x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfHeatGaussian_nonneg_HalfHeatPropagator t x)]
      simpa only [mul_comm (halfHeatGaussian t x) M] using
        mul_le_mul_of_nonneg_left (hext (z - x)) (halfHeatGaussian_nonneg_HalfHeatPropagator t x))
  rwa [Real.norm_eq_abs, integral_const_mul, integral_halfHeatGaussian ht, mul_one] at hbound

end OMA.S_mo_307473.Work

end

section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

noncomputable def duhamelResponse (g : ℝ × ℝ → ℝ) (t z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, heatConvolution (fun y => g (s,y)) (t-s) z

theorem measurable_heatConvolution {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun p : ℝ × ℝ × ℝ => heatConvolution (fun y => g (p.2.1,y)) p.1 p.2.2) := by
  have hG : Measurable (fun p : ℝ × ℝ => halfHeatGaussian p.1 p.2) := by
    unfold halfHeatGaussian
    fun_prop
  have h₁ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.1,p.2)) := by fun_prop
  have h₂ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.2.1,p.1.2.2 - p.2)) := by fun_prop
  exact ((hG.comp h₁).mul (hg.comp h₂)).stronglyMeasurable.integral_prod_right'.measurable

theorem abs_heatConvolution_le {g : ℝ → ℝ} {M τ : ℝ} (hM : 0 ≤ M)
    (h : ∀ y, |g y| ≤ M) (hτ : 0 ≤ τ) (z : ℝ) :
    |heatConvolution g τ z| ≤ M := by
  by_cases hzero : τ = 0
  · subst τ
    simpa [heatConvolution, halfHeatGaussian] using hM
  have ht := lt_of_le_of_ne hτ (Ne.symm hzero)
  have hI : Integrable (halfHeatGaussian τ) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * τ))).const_mul _
  have hbound := norm_integral_le_of_norm_le (μ := volume)
    (f := fun x : ℝ => halfHeatGaussian τ x * g (z - x))
    (hI.const_mul M) (Eventually.of_forall fun x => by
      have hG : 0 ≤ halfHeatGaussian τ x := by unfold halfHeatGaussian; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
      exact (mul_le_mul_of_nonneg_left (h _) hG).trans_eq (mul_comm _ _))
  simpa only [Real.norm_eq_abs, heatConvolution, integral_const_mul,
    integral_halfHeatGaussian ht, mul_one] using hbound

/-- Differentiating the time-integrated response costs only the integrable
Gaussian gradient singularity. This is valid for bounded measurable forcing. -/
theorem duhamelResponse_hasDerivAt {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {M t : ℝ} (hM : 0 ≤ M) (hgM : ∀ p, |g p| ≤ M) (ht : 0 ≤ t) (z : ℝ) :
    HasDerivAt (duhamelResponse g t)
      (∫ s in (0 : ℝ)..t, heatGradientConvolution g (t-s) s z) z := by
  let F := fun e s => heatConvolution (fun y => g (s,y)) (t-s) e
  let D := fun e s => heatGradientConvolution g (t-s) s e
  let B := fun s => M * ∫ x : ℝ, |deriv (halfHeatGaussian (t - s)) x|
  have hF (e : ℝ) : Measurable (F e) :=
    (measurable_heatConvolution hg).comp
      (show Measurable (fun s : ℝ => (t-s,s,e)) by fun_prop)
  have hD (e : ℝ) : Measurable (D e) :=
    (measurable_heatGradientConvolution hg).comp
      (show Measurable (fun s : ℝ => (t-s,s,e)) by fun_prop)
  have hB : IntervalIntegrable B volume 0 t :=
    (heatGradientMass_intervalIntegrable t ht).const_mul M
  have hInt : IntervalIntegrable (F z) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    apply (integrableOn_const (C := M) (measure_Ioc_lt_top.ne)).mono' (hF z).aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
      rw [Real.norm_eq_abs]
      exact abs_heatConvolution_le hM (fun x => hgM (s,x)) (sub_nonneg.mpr hs.2) z
  have hbound : ∀ᵐ s : ℝ, s ∈ Ι (0 : ℝ) t → ∀ e ∈ (univ : Set ℝ), ‖D e s‖ ≤ B s := by
    exact Eventually.of_forall fun s hs e _ => by
      rw [uIoc_of_le ht] at hs
      rw [Real.norm_eq_abs]
      exact abs_heatGradientConvolution_le hgM (sub_nonneg.mpr hs.2) s e
  have hdiff : ∀ᵐ s : ℝ, s ∈ Ι (0 : ℝ) t →
      ∀ e ∈ (univ : Set ℝ), HasDerivAt (fun x => F x s) (D e s) e := by
    exact Eventually.of_forall fun s hs e _ => by
      rw [uIoc_of_le ht] at hs
      by_cases hst : s = t
      · subst s
        have hG : halfHeatGaussian 0 = fun _ => 0 := by
          funext x
          simp [halfHeatGaussian]
        simpa [F, D, heatConvolution, heatGradientConvolution, hG] using
          (hasDerivAt_const e (0 : ℝ))
      · exact heatConvolution_hasDerivAt
          (hg.comp (show Measurable (fun y : ℝ => (s,y)) by fun_prop))
          hM (fun y => hgM (s,y)) (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) e
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall fun e => (hF e).aestronglyMeasurable) hInt
    (hD z).aestronglyMeasurable hbound hB hdiff).2

end OMA.S_mo_307473.Work

end

section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

/-- Heat smoothing of a bounded measurable profile is continuous in
the heat age at every strictly positive age. -/
theorem continuousAt_heatConvolution_age {g : ℝ → ℝ} (hg : Measurable g)
    {M τ : ℝ} (_hM : 0 ≤ M) (hgb : ∀ y, |g y| ≤ M) (hτ : 0 < τ) (z : ℝ) :
    ContinuousAt (fun t => heatConvolution g t z) τ := by
  let B := fun x : ℝ => (M * (Real.sqrt (2 * Real.pi * (τ/2)))⁻¹) *
    Real.exp (-(1 / (4*τ)) * x^2)
  have hI : Integrable B :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4*τ))).const_mul _
  have hg' : Measurable (fun x : ℝ => g (z-x)) :=
    hg.comp (measurable_const.sub measurable_id)
  unfold heatConvolution
  apply continuousAt_of_dominated (bound := B) ?_ ?_ hI ?_
  · exact Eventually.of_forall fun t =>
      ((show Measurable (halfHeatGaussian t) by unfold halfHeatGaussian; fun_prop).mul
        hg').aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (show τ/2 < τ by linarith) (show τ < 2*τ by linarith)]
      with t ht
    exact Eventually.of_forall fun x => by
      have ht₀ : 0 < t := (by positivity : 0 < τ/2).trans ht.1
      have hcoeff : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤
          (Real.sqrt (2 * Real.pi * (τ/2)))⁻¹ := by
        apply inv_anti₀
        · exact Real.sqrt_pos.2 (by positivity)
        · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.1.le Real.two_pi_pos.le)
      have hrecip : 1 / (4 * τ) ≤ 1 / (2 * t) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith [ht.2]
      have he : Real.exp (-(1/(2*t)) * x^2) ≤ Real.exp (-(1/(4*τ)) * x^2) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (neg_le_neg hrecip) (sq_nonneg _)
      have hG : 0 ≤ halfHeatGaussian t x := by unfold halfHeatGaussian; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
      unfold halfHeatGaussian B
      have hprod := mul_le_mul hcoeff he (Real.exp_pos _).le
        (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * (τ/2)))⁻¹)
      calc
        _ ≤ ((Real.sqrt (2 * Real.pi * (τ/2)))⁻¹ *
            Real.exp (-(1/(4*τ)) * x^2)) * M :=
          mul_le_mul hprod (hgb _) (abs_nonneg _) (by positivity)
        _ = _ := by ring
  · exact Eventually.of_forall fun x => by
      apply ContinuousAt.mul _ continuousAt_const
      unfold halfHeatGaussian
      have hden : ContinuousAt (fun t : ℝ => Real.sqrt (2 * Real.pi * t)) τ := by fun_prop
      apply (hden.inv₀ (Real.sqrt_pos.2 (by positivity)).ne').mul
      apply Real.continuous_exp.continuousAt.comp
      have hr : ContinuousAt (fun t : ℝ => 1 / (2*t)) τ :=
        continuousAt_const.div (by fun_prop) (by positivity)
      exact hr.neg.mul continuousAt_const

/-- Time continuity of the response, including at initial time, without
requiring time continuity of the bounded forcing. -/
theorem duhamelResponse_continuousOn_time {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M) (T z : ℝ) :
    ContinuousOn (fun t => duhamelResponse g t z) (Icc (0 : ℝ) T) := by
  let F := fun t => (Ioc 0 t).indicator (fun s => heatConvolution (fun y => g (s,y)) (t-s) z)
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T) : duhamelResponse g t z =
      ∫ s in Ioc 0 T, F t s := by
    unfold duhamelResponse
    rw [intervalIntegral.integral_of_le ht.1]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc le_rfl ht.2)]
  have hcont : ContinuousOn (fun t => ∫ s in Ioc 0 T, F t s) (Icc (0 : ℝ) T) := by
    intro t ht
    apply continuousWithinAt_of_dominated (bound := fun _ => M)
    · apply Eventually.of_forall
      intro e
      have hm : Measurable (fun s : ℝ => heatConvolution (fun y => g (s,y)) (e-s) z) :=
        (measurable_heatConvolution hg).comp (show Measurable (fun s : ℝ => (e-s,s,z)) by fun_prop)
      exact (hm.indicator measurableSet_Ioc).aestronglyMeasurable
    · apply Eventually.of_forall
      intro t
      exact Eventually.of_forall fun s => by
        unfold F
        by_cases hs : s ∈ Ioc 0 t
        · rw [indicator_of_mem hs, Real.norm_eq_abs]
          exact abs_heatConvolution_le hM (fun y => hgb (s,y)) (sub_nonneg.mpr hs.2) z
        · rw [indicator_of_notMem hs, norm_zero]
          exact hM
    · exact integrableOn_const (C := M) (measure_Ioc_lt_top.ne)
    · have hne : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), s ≠ t := by
        rw [ae_iff]
        rw [show {x : ℝ | ¬ x ≠ t} = {t} by ext x; simp]
        exact measure_singleton t
      filter_upwards [hne] with s hst
      by_cases hs₀ : 0 < s
      · rcases lt_or_gt_of_ne hst with hs | hs
        · have hbase := continuousAt_heatConvolution_age
            (hg.comp (show Measurable (fun y : ℝ => (s,y)) by fun_prop))
            hM (fun y => hgb (s,y)) (sub_pos.mpr hs) z
          have hshiftC : Continuous (fun e : ℝ => e-s) := continuous_id.sub continuous_const
          have hshift : ContinuousAt (fun e : ℝ => e-s) t := hshiftC.continuousAt
          have hconv : ContinuousAt
              ((fun r : ℝ => heatConvolution (fun y => g (s,y)) r z) ∘ (fun e => e-s)) t :=
            hbase.comp (f := fun e : ℝ => e-s) (x := t) hshift
          apply ContinuousAt.continuousWithinAt
          apply hconv.congr_of_eventuallyEq
          filter_upwards [Ioi_mem_nhds hs] with e he
          exact indicator_of_mem (show s ∈ Ioc 0 e from ⟨hs₀,(mem_Ioi.mp he).le⟩) _
        · apply ContinuousAt.continuousWithinAt
          have hh : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t := continuousAt_const
          apply hh.congr_of_eventuallyEq
          filter_upwards [Iio_mem_nhds hs] with e he
          exact indicator_of_notMem (fun h => (not_le_of_gt he) h.2) _
      · have hzero : (fun t => F t s) = fun _ => 0 := by
          funext e
          exact indicator_of_notMem (fun h => hs₀ h.1) _
        rw [hzero]
        exact continuousWithinAt_const
  exact hcont.congr (fun t ht => hEq t ht)

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

noncomputable def transitionDatum (x : ℝ) : ℝ := 2 * Real.smoothTransition (-10 * x)

theorem transitionDatum_isInitialData : IsInitialData transitionDatum := by
  have hsmooth : ContDiff ℝ 2 transitionDatum := by unfold transitionDatum; fun_prop
  refine ⟨hsmooth.contDiffOn, ?_, ?_, ⟨2, by norm_num, ?_⟩, ⟨-1, by norm_num, ?_⟩⟩
  · simp [transitionDatum]
  · simp [transitionDatum, Real.smoothTransition.zero_of_nonpos (by norm_num : (-10 : ℝ) ≤ 0)]
  · intro x _
    exact ⟨mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)⟩
  · norm_num [transitionDatum, Real.smoothTransition.one_of_one_le]

noncomputable def sineComparator (t z : ℝ) : ℝ :=
  Real.exp (-t / 2) * Real.sin z - Real.exp (-2 * t) * Real.sin (2 * z)

theorem sineComparator_zero (t : ℝ) : sineComparator t 0 = 0 := by simp [sineComparator]

theorem sineComparator_pi (t : ℝ) : sineComparator t Real.pi = 0 := by
  simp [sineComparator, Real.sin_two_mul]

theorem sineComparator_contDiff : ContDiff ℝ 2
    (fun p : ℝ × ℝ => sineComparator p.1 p.2) := by
  unfold sineComparator
  fun_prop

theorem sineComparator_heat (t z : ℝ) :
    deriv (fun s => sineComparator s z) t = (1 / 2) * deriv (deriv (sineComparator t)) z := by
  have hE₁ : HasDerivAt (fun s : ℝ => Real.exp (-s / 2)) ((-1 / 2) * Real.exp (-t / 2)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).neg.div_const (2 : ℝ)).exp)
  have hE₂ : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp)
  have htime := ((hE₁.mul_const (Real.sin z)).sub (hE₂.mul_const (Real.sin (2 * z)))).deriv
  have hspace (x : ℝ) : deriv (sineComparator t) x =
      Real.exp (-t / 2) * Real.cos x - Real.exp (-2 * t) * (2 * Real.cos (2 * x)) := by
    have hsin : HasDerivAt (fun y : ℝ => Real.sin (2 * y)) (2 * Real.cos (2 * x)) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul (2 : ℝ)).sin)
    exact (((Real.hasDerivAt_sin x).const_mul _).sub (hsin.const_mul _)).deriv
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * z) * 2) z := by
    simpa using (((hasDerivAt_id z).const_mul (2 : ℝ)).cos)
  have hsecond := (((Real.hasDerivAt_cos z).const_mul (Real.exp (-t / 2))).sub
    ((hcos.const_mul (2 : ℝ)).const_mul (Real.exp (-2 * t)))).deriv
  have hspace' : deriv (sineComparator t) =
      (fun x => Real.exp (-t / 2) * Real.cos x - Real.exp (-2 * t) * (2 * Real.cos (2 * x))) :=
    funext hspace
  change deriv (fun s => Real.exp (-s / 2) * Real.sin z - Real.exp (-2 * s) * Real.sin (2 * z)) t = _
  change deriv (fun s => Real.exp (-s / 2) * Real.sin z - Real.exp (-2 * s) * Real.sin (2 * z)) t = _ at htime
  change deriv (fun x => Real.exp (-t / 2) * Real.cos x - Real.exp (-2 * t) * (2 * Real.cos (2 * x))) z = _ at hsecond
  rw [htime, hspace', hsecond]
  ring

theorem sineComparator_initial_le {c z : ℝ} (hc : c ≤ 1 / 10) (hz : 0 ≤ z) :
    sineComparator 0 z ≤ transitionDatum (c - z) := by
  by_cases hx : c - z ≤ -1 / 10
  · have hf : transitionDatum (c - z) = 2 := by
      unfold transitionDatum
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    rw [hf]
    simp [sineComparator]
    linarith [Real.sin_le_one z, Real.neg_one_le_sin (2 * z)]
  · have hsmall : z ≤ 1 / 5 := by linarith
    have hπ : 3 < Real.pi := Real.pi_gt_three
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith)
    have hcos : 1 / 2 ≤ Real.cos z := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hz (by linarith) (by linarith)
    have hv : sineComparator 0 z ≤ 0 := by
      simp [sineComparator, Real.sin_two_mul]
      nlinarith [mul_nonneg hsin (show 0 ≤ 2 * Real.cos z - 1 by linarith)]
    exact hv.trans (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))

theorem sineComparator_uniform_linear_lower {t z : ℝ}
    (ht : t ∈ Icc (9999 / 10000 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) (1 / 60)) :
    ((Real.exp (-1 / 2) - 1 / 2) / 2) * z ≤ sineComparator t z := by
  have hgap : 0 < Real.exp (-1 / 2) - 1 / 2 := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hs : z / 2 ≤ Real.sin z := by
    by_cases hzero : z = 0
    · simp [hzero]
    have hp : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hzero)
    have hprod := mul_nonneg (sq_nonneg z) (show 0 ≤ 1 - z by linarith [hz.2])
    nlinarith [Real.sin_gt_sub_cube hp,
      mul_nonneg hz.1 (show 0 ≤ 1 - z by linarith [hz.2])]
  have hsin : 0 ≤ Real.sin z := (div_nonneg hz.1 (by norm_num)).trans hs
  have hE1 : Real.exp (-1 / 2) ≤ Real.exp (-t / 2) := Real.exp_le_exp.mpr (by linarith [ht.2])
  have hE2pos : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
  have hE2 : Real.exp (-2 * t) ≤ 1 / 4 := by
    have ht' : (19 / 10 : ℝ) ≤ 2 * t := by linarith [ht.1]
    have hr : (49 / 30 : ℝ) < Real.exp (19 / 30) := by
      linarith [Real.add_one_lt_exp (by norm_num : (19 / 30 : ℝ) ≠ 0)]
    have hs : (49 / 30 : ℝ)^3 ≤ (Real.exp (19 / 30))^3 :=
      pow_le_pow_left₀ (by norm_num) hr.le _
    have h_exp : 4 ≤ Real.exp (2 * t) := by
      apply le_trans _ (Real.exp_le_exp.mpr ht')
      rw [show (19 / 10 : ℝ) = (3 : ℕ) * (19 / 30 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (4 : ℝ) ≤ (49 / 30)^3).trans hs
    rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by simpa using h_exp)
  have hsin2 : Real.sin (2 * z) ≤ 2 * Real.sin z := by
    rw [Real.sin_two_mul]
    nlinarith [mul_nonneg hsin (sub_nonneg.mpr (Real.cos_le_one z))]
  calc
    _ = (Real.exp (-1 / 2) - 1 / 2) * (z / 2) := by ring
    _ ≤ (Real.exp (-1 / 2) - 1 / 2) * Real.sin z := mul_le_mul_of_nonneg_left hs hgap.le
    _ ≤ sineComparator t z := by
      unfold sineComparator
      have hmul1 := mul_le_mul_of_nonneg_right hE1 hsin
      have hmul2 := mul_le_mul_of_nonneg_left hsin2 hE2pos
      have hmul3 := mul_le_mul_of_nonneg_right hE2 hsin
      nlinarith

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

noncomputable def quarterTransport (t : ℝ) : ℝ := (1 / 4) * Real.rpow (1 - t) (-3 / 4)

theorem quarter_boundary_hasDerivAt {t : ℝ} (ht : t < 1) :
    HasDerivAt (boundary (1 / 4)) (-quarterTransport t) t := by
  have hbase : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  have h := hbase.rpow_const (p := (1 / 4 : ℝ)) (Or.inl (sub_pos.mpr ht).ne')
  convert h using 1
  · rfl
  · rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num]
    change -((1 / 4) * Real.rpow (1 - t) (-3 / 4)) =
      -1 * (1 / 4) * Real.rpow (1 - t) (-3 / 4)
    ring

theorem flat_heat_equation {α : ℝ} (hα : 0 ≤ α)
    {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsHeatSolution α f u)
    {a t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : 0 < z)
    (hb : HasDerivAt (boundary α) (-a) t) :
    let U := fun s y => u s (boundary α s - y)
    DifferentiableAt ℝ (fun s => U s z) t ∧
      deriv (fun s => U s z) t = (1 / 2) * deriv (deriv (U t)) z +
        a * deriv (U t) z := by
  let b := boundary α
  let p := (t, b t - z)
  let v := fun q : ℝ × ℝ => u q.1 q.2
  have hp : p ∈ interior α := ⟨ht.1, ht.2, sub_lt_self _ hz⟩
  have hbc : Continuous b :=
    (Real.continuous_rpow_const hα).comp (continuous_const.sub continuous_id)
  have hopen : IsOpen (interior α) := by
    convert ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
      (isOpen_lt continuous_snd (hbc.comp continuous_fst)) using 1
    ext q
    simp [interior, b, and_assoc]
  have hd : DifferentiableAt ℝ v p :=
    ((hu.2.1 p hp).contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
  let D := fderiv ℝ v p
  have hD : HasFDerivAt v D p := hd.hasFDerivAt
  have htPath : HasDerivAt (fun s => (s, p.2)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t p.2)
  have hxPath : HasDerivAt (fun y => (t, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 t).prodMk (hasDerivAt_id p.2)
  have huPath : HasDerivAt (fun s => (s, b s - z)) (1, -a) t :=
    (hasDerivAt_id t).prodMk (hb.sub_const z)
  have htD : deriv (fun s => u s p.2) t = D (1, 0) := by
    have hD' : HasFDerivAt v D ((fun s : ℝ => (s, p.2)) t) := hD
    exact (hD'.comp_hasDerivAt t htPath).deriv
  have hxD : deriv (u t) p.2 = D (0, 1) :=
    (hD.comp_hasDerivAt p.2 hxPath).deriv
  have huD : HasDerivAt (fun s => u s (b s - z)) (D (1, -a)) t := by
    have hD' : HasFDerivAt v D ((fun s : ℝ => (s, b s - z)) t) := hD
    exact hD'.comp_hasDerivAt t huPath
  have hsplit : D (1, -a) = D (1, 0) - a * D (0, 1) := by
    have heq : ((1 : ℝ), -a) = ((1 : ℝ), (0 : ℝ)) + (-a) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [heq, map_add, map_smul]
    simp [sub_eq_add_neg]
  have hfirst : deriv (fun y => u t (b t - y)) = fun y => -deriv (u t) (b t - y) := by
    funext y
    exact deriv_comp_const_sub _ _ _
  have hsecond : deriv (deriv (fun y => u t (b t - y))) z =
      deriv (deriv (u t)) (b t - z) := by
    rw [hfirst]
    change deriv (-(fun y => deriv (u t) (b t - y))) z = _
    rw [deriv.neg, deriv_comp_const_sub, neg_neg]
  refine ⟨huD.differentiableAt, ?_⟩
  change deriv (fun s => u s (b s - z)) t =
    (1 / 2) * deriv (deriv (fun y => u t (b t - y))) z +
      a * deriv (fun y => u t (b t - y)) z
  rw [huD.deriv, hsplit, ← htD, ← hxD, hsecond, hfirst]
  have hP := hu.2.2.2.2.2.2 p hp
  change deriv (fun s => u s (b t - z)) t =
    (1 / 2) * deriv (deriv (u t)) (b t - z) at hP
  change deriv (fun s => u s (b t - z)) t - a * deriv (u t) (b t - z) = _
  rw [hP]
  ring

end OMA.S_mo_307473.Work

end

section

/-!
# Algebraic core of the mo-307473 counterexample attempt

This file formalizes the purely algebraic sign estimate for the rational
boundary-layer barrier

    h(t,z) = a(t) z / (1 + a(t) z).

If `a > 0`, `z >= 0`, `a' * z <= a^2 / 2`, and `a' <= a^3 / 2`,
then the expression for `(d_t - (1/2)d_zz - a d_z) h` is nonpositive.

This file does NOT formalize the Brownian representation, PDE existence,
or the moving-strip comparison principle.
-/

namespace OMA.S_mo_307473.Work

/-- The numerator/denominator expression obtained by applying
`∂t - (1/2) ∂zz - a ∂z` to `h(t,z) = a(t)z/(1+a(t)z)`,
where `ap` stands for `a'(t)`. -/
noncomputable def rationalBarrierOperator (a ap z : ℝ) : ℝ :=
  z * (ap + a * ap * z - a ^ 3) / (1 + a * z) ^ 3

/-- Pure algebraic sign estimate for the rational barrier. -/
theorem rationalBarrierOperator_nonpos
    {a ap z : ℝ}
    (ha : 0 < a)
    (hz : 0 ≤ z)
    (h₁ : ap * z ≤ a ^ 2 / 2)
    (h₂ : ap ≤ a ^ 3 / 2) :
    rationalBarrierOperator a ap z ≤ 0 := by
  have hmul : a * (ap * z) ≤ a * (a ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left h₁ ha.le
  have hnum : ap + a * ap * z - a ^ 3 ≤ 0 := by
    nlinarith [hmul, h₂]
  unfold rationalBarrierOperator
  apply div_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos hz hnum
  · positivity

/-- The final exponent comparison reduces to the impossibility of bounding
`c` by `C * sqrt(tau)` uniformly for all sufficiently small positive `tau`.
This is a self-contained real-analysis lemma. -/
theorem no_uniform_sqrt_bound
    {c C δ : ℝ}
    (hc : 0 < c)
    (hC : 0 < C)
    (hδ : 0 < δ) :
    ¬ ∀ τ ∈ Set.Ioo (0 : ℝ) δ, c ≤ C * Real.sqrt τ := by
  intro h
  let τ : ℝ := min (δ / 2) ((c / (2 * C)) ^ 2)
  have hτpos : 0 < τ := by
    dsimp [τ]
    positivity
  have hτlt : τ < δ := by
    dsimp [τ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hτle : τ ≤ (c / (2 * C)) ^ 2 := by
    dsimp [τ]
    exact min_le_right _ _
  have hsq : (Real.sqrt τ) ^ 2 = τ :=
    Real.sq_sqrt hτpos.le
  have hratio : 0 < c / (2 * C) := by
    positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt τ ≤ c / (2 * C) := by
    by_contra hnot
    have hgt : c / (2 * C) < Real.sqrt τ := lt_of_not_ge hnot
    have hsum : 0 < Real.sqrt τ + c / (2 * C) := by positivity
    have hprod : 0 <
        (Real.sqrt τ - c / (2 * C)) * (Real.sqrt τ + c / (2 * C)) :=
      mul_pos (sub_pos.mpr hgt) hsum
    nlinarith [hsq, hτle, hprod]
  have hmain : c ≤ C * Real.sqrt τ :=
    h τ ⟨hτpos, hτlt⟩
  have hprod : C * Real.sqrt τ ≤ c / 2 := by
    calc
      C * Real.sqrt τ ≤ C * (c / (2 * C)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hC.le
      _ = c / 2 := by
        field_simp [ne_of_gt hC]
  linarith


/-- Convert the two proposed powers at `alpha = 1/4` into a square-root
bound. This is the exact exponent arithmetic needed after combining the
candidate lower bound `c * tau^(-3/4)` with the target upper bound
`C * tau^(-1/4)`. -/
theorem quarter_exponent_reduction
    {c C τ : ℝ}
    (hτ : 0 < τ)
    (h : c * Real.rpow τ (-3 / 4) ≤ C * Real.rpow τ (-1 / 4)) :
    c ≤ C * Real.sqrt τ := by
  have hpow1 : Real.rpow τ (-3 / 4) * Real.rpow τ (3 / 4) = 1 := by
    have h := Real.rpow_add hτ (-3 / 4 : ℝ) (3 / 4 : ℝ)
    rw [show (-3 / 4 : ℝ) + 3 / 4 = 0 by norm_num, Real.rpow_zero] at h
    exact h.symm
  have hpow2 : Real.rpow τ (-1 / 4) * Real.rpow τ (3 / 4) = Real.sqrt τ := by
    have h := Real.rpow_add hτ (-1 / 4 : ℝ) (3 / 4 : ℝ)
    rw [show (-1 / 4 : ℝ) + 3 / 4 = 1 / 2 by norm_num] at h
    rw [← Real.sqrt_eq_rpow] at h
    exact h.symm
  have hmul :=
    mul_le_mul_of_nonneg_right h (le_of_lt (Real.rpow_pos_of_pos hτ (3 / 4)))
  calc
    c = (c * Real.rpow τ (-3 / 4)) * Real.rpow τ (3 / 4) := by
      rw [mul_assoc, hpow1, mul_one]
    _ ≤ (C * Real.rpow τ (-1 / 4)) * Real.rpow τ (3 / 4) := hmul
    _ = C * Real.sqrt τ := by
      rw [mul_assoc, hpow2]

/-- There cannot be positive constants giving the proposed `alpha = 1/4`
upper bound and the stronger lower bound on any punctured terminal interval. -/
theorem no_uniform_quarter_rpow_bound
    {c C δ : ℝ}
    (hc : 0 < c)
    (hC : 0 < C)
    (hδ : 0 < δ) :
    ¬ ∀ τ ∈ Set.Ioo (0 : ℝ) (min δ 1),
      c * Real.rpow τ (-3 / 4) ≤ C * Real.rpow τ (-1 / 4) := by
  intro h
  have hδ' : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hsqrt : ∀ τ ∈ Set.Ioo (0 : ℝ) (min δ 1), c ≤ C * Real.sqrt τ := by
    intro τ hτ
    exact quarter_exponent_reduction hτ.1 (h τ hτ)
  exact (no_uniform_sqrt_bound hc hC hδ') hsqrt


/-- The same contradiction written in the original time variable `t`, with
`tau = 1 - t` and the target's restriction `t ∈ (0,1)`. -/
theorem no_target_quarter_bound
    {c C δ : ℝ}
    (hc : 0 < c)
    (hC : 0 < C)
    (hδ : 0 < δ) :
    ¬ ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 - t < δ →
      c * Real.rpow (1 - t) (-3 / 4) ≤
        C * Real.rpow (1 - t) (-1 / 4) := by
  intro h
  have hτbound : ∀ τ ∈ Set.Ioo (0 : ℝ) (min δ 1),
      c * Real.rpow τ (-3 / 4) ≤ C * Real.rpow τ (-1 / 4) := by
    intro τ hτ
    have hτδ : τ < δ := lt_of_lt_of_le hτ.2 (min_le_left _ _)
    have hτone : τ < 1 := lt_of_lt_of_le hτ.2 (min_le_right _ _)
    have ht : 1 - τ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hτone], by linarith [hτ.1]⟩
    have htime : 1 - (1 - τ) = τ := by ring
    have hcond : 1 - (1 - τ) < δ := by
      rw [htime]
      exact hτδ
    have htarget := h (1 - τ) ht hcond
    rw [htime] at htarget
    exact htarget
  exact (no_uniform_quarter_rpow_bound hc hC hδ) hτbound

end OMA.S_mo_307473.Work

end

section

open Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

noncomputable def rationalBarrier (a z : ℝ) : ℝ := a * z / (1 + a * z)

theorem rationalBarrier_hasDerivAt_space {a z : ℝ} (hz : 1 + a * z ≠ 0) :
    HasDerivAt (rationalBarrier a) (a / (1 + a * z)^2) z := by
  have hn : HasDerivAt (fun x : ℝ => a * x) a z := by
    simpa using (hasDerivAt_id z).const_mul a
  convert hn.div (hn.const_add 1) hz using 1
  all_goals first | rfl | ring

theorem rationalBarrier_hasDerivAt_time {a : ℝ → ℝ} {a' t z : ℝ}
    (ha : HasDerivAt a a' t) (hz : 1 + a t * z ≠ 0) :
    HasDerivAt (fun s => rationalBarrier (a s) z) (a' * z / (1 + a t * z)^2) t := by
  have hn := ha.mul_const z
  convert hn.div (hn.const_add 1) hz using 1
  all_goals first | rfl | ring

theorem rationalBarrier_hasDerivAt_second_space {a z : ℝ} (hz : 1 + a * z ≠ 0) :
    HasDerivAt (deriv (rationalBarrier a)) (-2 * a^2 / (1 + a * z)^3) z := by
  have hn : HasDerivAt (fun x : ℝ => 1 + a * x) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).const_add 1
  have hpow : HasDerivAt (fun x : ℝ => (1 + a * x)^2) (2 * (1 + a * z) * a) z := by
    convert hn.mul hn using 1
    all_goals first | rfl | (funext x; simp [pow_two]) | ring
  have hden : (1 + a * z)^2 ≠ 0 := pow_ne_zero _ hz
  have hsmooth : HasDerivAt (fun x : ℝ => a / (1 + a * x)^2)
      (-2 * a^2 / (1 + a * z)^3) z := by
    convert (hasDerivAt_const z a).div hpow hden using 1
    all_goals first | rfl | (field_simp [hz]; ring)
  apply hsmooth.congr_of_eventuallyEq
  have hnear : ∀ᶠ x : ℝ in 𝓝 z, 1 + a * x ≠ 0 :=
    hn.continuousAt.eventually (isOpen_ne.eventually_mem hz)
  filter_upwards [hnear] with x hx
  exact (rationalBarrier_hasDerivAt_space hx).deriv

/-- The scalar expression in `BarrierCore` is the actual differential
operator of the rational barrier. -/
theorem rationalBarrier_operator_eq {a : ℝ → ℝ} {a' t z : ℝ}
    (ha : HasDerivAt a a' t) (hz : 1 + a t * z ≠ 0) :
    deriv (fun s => rationalBarrier (a s) z) t -
      (1 / 2) * deriv (deriv (rationalBarrier (a t))) z -
      a t * deriv (rationalBarrier (a t)) z =
      rationalBarrierOperator (a t) a' z := by
  rw [(rationalBarrier_hasDerivAt_time ha hz).deriv,
    (rationalBarrier_hasDerivAt_second_space hz).deriv,
    (rationalBarrier_hasDerivAt_space hz).deriv]
  unfold rationalBarrierOperator
  field_simp
  ring

end OMA.S_mo_307473.Work

end

section

/-!
# Exact coefficient bounds for the alpha = 1/4 rational barrier.

Put `r = tau^(1/4)`.  Then
  a = (1/4) tau^(-3/4) = 1 / (4 r^3),
  a' = (3/16) tau^(-7/4) = 3 / (16 r^7),
and the shrinking strip is `0 <= z <= r/6`.

This file isolates the remaining coefficient arithmetic from the PDE
existence and comparison arguments.  It is standalone and does not import
the upstream OMA statement module.
-/

namespace OMA.S_mo_307473.Work

/-- If `r` is nonnegative and `r^4 = tau`, then `tau <= 10⁻⁴`
forces `r <= 1/10`.  This is the elementary bridge from the fourth-root
scale to the parameter range used below. -/
theorem fourth_root_bound_of_fourth_power
    {r tau : ℝ}
    (hr4 : r ^ 4 = tau)
    (htau : tau ≤ 1 / 10000) :
    r ≤ 1 / 10 := by
  by_contra hnot
  have hgt : 1 / 10 < r := lt_of_not_ge hnot
  have hprod :
      0 < (r - 1 / 10) * (r + 1 / 10) *
        (r ^ 2 + (1 / 10 : ℝ) ^ 2) := by
    positivity
  have hfactor :
      (r - 1 / 10) * (r + 1 / 10) *
        (r ^ 2 + (1 / 10 : ℝ) ^ 2) =
        r ^ 4 - (1 / 10 : ℝ) ^ 4 := by
    ring
  have hquarter : (1 / 10 : ℝ) ^ 4 = 1 / 10000 := by
    norm_num
  have htau' : tau ≤ (1 / 10 : ℝ) ^ 4 := by
    rw [hquarter]
    exact htau
  rw [hfactor, hr4] at hprod
  linarith

/-- The fourth root is the iterated square root. -/
theorem rpow_quarter_eq_nested_sqrt
    {tau : ℝ} (htau : 0 ≤ tau) :
    Real.rpow tau (1 / 4 : ℝ) = Real.sqrt (Real.sqrt tau) := by
  calc
    Real.rpow tau (1 / 4 : ℝ) =
        Real.rpow tau ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by
      congr 1
      norm_num
    _ = (Real.rpow tau (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_mul htau _ _
    _ = Real.sqrt (Real.sqrt tau) := by
      rw [Real.sqrt_eq_rpow (Real.sqrt tau), Real.sqrt_eq_rpow tau]
      rfl

/-- The fourth power of the iterated square root returns the original
nonnegative real. -/
theorem nested_sqrt_fourth_power
    {tau : ℝ} (htau : 0 ≤ tau) :
    (Real.sqrt (Real.sqrt tau)) ^ 4 = tau := by
  have hs₁ : (Real.sqrt tau) ^ 2 = tau := Real.sq_sqrt htau
  have hs₂ :
      (Real.sqrt (Real.sqrt tau)) ^ 2 = Real.sqrt tau :=
    Real.sq_sqrt (Real.sqrt_nonneg tau)
  calc
    (Real.sqrt (Real.sqrt tau)) ^ 4 =
        ((Real.sqrt (Real.sqrt tau)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt tau) ^ 2 := by rw [hs₂]
    _ = tau := hs₁

/-- The quarter power of any `tau <= 10⁻⁴` is at most `1/10`. -/
theorem rpow_quarter_le_one_tenth
    {tau : ℝ}
    (htau : 0 ≤ tau)
    (htau_small : tau ≤ 1 / 10000) :
    Real.rpow tau (1 / 4 : ℝ) ≤ 1 / 10 := by
  rw [rpow_quarter_eq_nested_sqrt htau]
  exact fourth_root_bound_of_fourth_power
    (nested_sqrt_fourth_power htau) htau_small

/-- On the terminal interval `r <= 1/10`, the two hypotheses needed by
`rationalBarrierOperator_nonpos` hold for the quarter-exponent coefficients. -/
theorem quarter_barrier_parameter_bounds
    {r z : ℝ}
    (hr : 0 < r)
    (hr_small : r ≤ 1 / 10)
    (_hz : 0 ≤ z)
    (hz_strip : z ≤ r / 6) :
    (3 / (16 * r ^ 7)) * z ≤
        ((1 / (4 * r ^ 3)) ^ 2) / 2 ∧
      3 / (16 * r ^ 7) ≤
        ((1 / (4 * r ^ 3)) ^ 3) / 2 := by
  constructor
  · have hcoef : 0 ≤ 3 / (16 * r ^ 7) := by positivity
    have hmul :=
      mul_le_mul_of_nonneg_left hz_strip hcoef
    have heq :
        (3 / (16 * r ^ 7)) * (r / 6) =
          ((1 / (4 * r ^ 3)) ^ 2) / 2 := by
      field_simp [ne_of_gt hr]
      ring
    calc
      (3 / (16 * r ^ 7)) * z
          ≤ (3 / (16 * r ^ 7)) * (r / 6) := hmul
      _ = ((1 / (4 * r ^ 3)) ^ 2) / 2 := heq
  · have hprod : 0 ≤ (1 / 10 - r) * (1 / 10 + r) :=
      mul_nonneg (sub_nonneg.mpr hr_small) (by positivity)
    have hr2 : r ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      nlinarith [hprod]
    have h24 : 24 * r ^ 2 ≤ 1 := by
      nlinarith [hr2]
    have hscaled :
        (24 * r ^ 2) * r ^ 7 ≤ 1 * r ^ 7 :=
      mul_le_mul_of_nonneg_right h24 (by positivity)
    have hfrac : 3 / (16 * r ^ 7) ≤ 1 / (128 * r ^ 9) := by
      rw [div_le_div_iff₀ (by positivity : 0 < 16 * r ^ 7)
        (by positivity : 0 < 128 * r ^ 9)]
      nlinarith [hscaled]
    have heq :
        1 / (128 * r ^ 9) =
          ((1 / (4 * r ^ 3)) ^ 3) / 2 := by
      field_simp [ne_of_gt hr]
      ring
    exact hfrac.trans_eq heq

/-- The two coefficient inequalities imply the rational-barrier operator
has the correct sign.  The expression is duplicated locally so this file
can be checked independently of the OMA statement package. -/
noncomputable def quarterRationalBarrierOperator
    (r z : ℝ) : ℝ :=
  z * ((3 / (16 * r ^ 7)) +
      (1 / (4 * r ^ 3)) * (3 / (16 * r ^ 7)) * z -
      (1 / (4 * r ^ 3)) ^ 3) /
    (1 + (1 / (4 * r ^ 3)) * z) ^ 3

theorem quarter_rational_barrier_operator_nonpos
    {r z : ℝ}
    (hr : 0 < r)
    (hr_small : r ≤ 1 / 10)
    (hz : 0 ≤ z)
    (hz_strip : z ≤ r / 6) :
    quarterRationalBarrierOperator r z ≤ 0 := by
  have hparams :=
    quarter_barrier_parameter_bounds hr hr_small hz hz_strip
  have ha : 0 < 1 / (4 * r ^ 3) := by positivity
  have hmul :
      (1 / (4 * r ^ 3)) *
        ((3 / (16 * r ^ 7)) * z)
        ≤ (1 / (4 * r ^ 3)) *
          (((1 / (4 * r ^ 3)) ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hparams.1 ha.le
  have hnum :
      (3 / (16 * r ^ 7)) +
        (1 / (4 * r ^ 3)) * (3 / (16 * r ^ 7)) * z -
        (1 / (4 * r ^ 3)) ^ 3 ≤ 0 := by
    nlinarith [hparams.2, hmul]
  unfold quarterRationalBarrierOperator
  apply div_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos hz hnum
  · positivity

end OMA.S_mo_307473.Work

end

section

namespace OMA.S_mo_307473.Work

theorem quarterTransport_hasDerivAt {t : ℝ} (ht : t < 1) :
    HasDerivAt quarterTransport ((3 / 16) * Real.rpow (1 - t) (-7 / 4)) t := by
  have hbase : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  have h := (hbase.rpow_const (p := (-3 / 4 : ℝ))
    (Or.inl (sub_pos.mpr ht).ne')).const_mul (1 / 4)
  convert h using 1
  all_goals first | rfl | (
    rw [show (-3 / 4 : ℝ) - 1 = -7 / 4 by norm_num]
    change (3 / 16) * Real.rpow (1 - t) (-7 / 4) =
      (1 / 4) * (-1 * (-3 / 4) * Real.rpow (1 - t) (-7 / 4))
    ring)

private theorem quarter_neg_power_QuarterRationalSubsolution {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    Real.rpow τ (-(1 / 4 * (n : ℝ))) = ((Real.rpow τ (1 / 4)) ^ n)⁻¹ := by
  change τ ^ (-(1 / 4 * (n : ℝ))) = ((τ ^ (1 / 4 : ℝ)) ^ n)⁻¹
  rw [Real.rpow_neg hτ, Real.rpow_mul hτ, Real.rpow_natCast]

/-- The actual parabolic operator of the quarter-power rational barrier
has the subsolution sign on the terminal shrinking strip. -/
theorem quarter_rational_subsolution {t z : ℝ}
    (ht : t < 1) (hnear : 1 - t ≤ 1 / 10000)
    (hz : 0 ≤ z) (hstrip : z ≤ boundary (1 / 4) t / 6) :
    deriv (fun s => rationalBarrier (quarterTransport s) z) t -
      (1 / 2) * deriv (deriv (rationalBarrier (quarterTransport t))) z -
      quarterTransport t * deriv (rationalBarrier (quarterTransport t)) z ≤ 0 := by
  let q := boundary (1 / 4) t
  have hτ : 0 < 1 - t := sub_pos.mpr ht
  have hq : 0 < q := Real.rpow_pos_of_pos hτ _
  have hqsmall : q ≤ 1 / 10 := rpow_quarter_le_one_tenth hτ.le hnear
  have hpos : 0 < quarterTransport t :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hτ _)
  rw [rationalBarrier_operator_eq (quarterTransport_hasDerivAt ht)
    (by positivity : 1 + quarterTransport t * z ≠ 0)]
  have ha : quarterTransport t = 1 / (4 * q ^ 3) := by
    have hp := quarter_neg_power_QuarterRationalSubsolution hτ.le 3
    rw [show -(1 / 4 * ((3 : ℕ) : ℝ)) = (-3 / 4 : ℝ) by norm_num] at hp
    unfold quarterTransport
    change Real.rpow (1 - t) (-3 / 4) = (q ^ 3)⁻¹ at hp
    rw [hp]
    field_simp
  have hap : (3 / 16) * Real.rpow (1 - t) (-7 / 4) = 3 / (16 * q ^ 7) := by
    have hp := quarter_neg_power_QuarterRationalSubsolution hτ.le 7
    rw [show -(1 / 4 * ((7 : ℕ) : ℝ)) = (-7 / 4 : ℝ) by norm_num] at hp
    change Real.rpow (1 - t) (-7 / 4) = (q ^ 7)⁻¹ at hp
    rw [hp]
    field_simp
  rw [ha, hap]
  exact quarter_rational_barrier_operator_nonpos hq hqsmall hz hstrip

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped UniformConvergence Topology NNReal ENNReal

namespace OMA.S_mo_307473.Work

/-- The odd extension of the drift multiplier on the positive half-line. -/
noncomputable def signedHeatDrift (a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 then a p.1 else if p.2 < 0 then -a p.1 else 0

theorem signedHeatDrift_measurable {a : ℝ → ℝ} (ha : Measurable a) :
    Measurable (signedHeatDrift a) := by
  unfold signedHeatDrift
  exact (ha.comp measurable_fst).ite (measurableSet_lt measurable_const measurable_snd)
    ((ha.comp measurable_fst).neg.ite (measurableSet_lt measurable_snd measurable_const)
      measurable_const)

theorem abs_signedHeatDrift_le {a : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ t, |a t| ≤ A) (p : ℝ × ℝ) : |signedHeatDrift a p| ≤ A := by
  unfold signedHeatDrift
  split
  · exact ha _
  · split
    · simpa only [abs_neg] using ha p.1
    · simpa only [abs_zero] using hA

private theorem measurable_uniformBall_closed_DuhamelGradientFixedPoint (B : ℝ) :
    IsClosed {w : (ℝ × ℝ) →ᵤ ℝ | Measurable (UniformFun.toFun w) ∧ ∀ p, |w p| ≤ B} := by
  apply isSeqClosed_iff_isClosed.mp
  intro v u hv hu
  have heval (p : ℝ × ℝ) : Tendsto (fun n => v n p) atTop (𝓝 (u p)) :=
    ((UniformFun.lipschitzWith_eval p).continuous.continuousAt.tendsto).comp hu
  constructor
  · exact measurable_of_tendsto_metrizable (fun n => (hv n).1) (tendsto_pi_nhds.mpr heval)
  · intro p
    have hn : Tendsto (fun n => |v n p|) atTop (𝓝 |u p|) :=
      continuous_abs.continuousAt.tendsto.comp (heval p)
    exact le_of_tendsto hn (Eventually.of_forall fun n => (hv n).2 p)

/-- Short-time Banach fixed point for the actual Gaussian-derivative
Volterra equation with signed drift, in bounded measurable functions. -/
theorem exists_duhamel_gradient_fixedPoint {T A M : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hsmall : A * ((4 / Real.sqrt (2 * Real.pi)) * Real.sqrt T) ≤ 1 / 2)
    {a : ℝ → ℝ} (ha : Measurable a) (hab : ∀ t, |a t| ≤ A)
    {b : ℝ × ℝ → ℝ} (hb : Measurable b) (hbb : ∀ p, |b p| ≤ M) :
    ∃ w : ℝ × ℝ → ℝ, Measurable w ∧ (∀ p, |w p| ≤ 2 * M) ∧
      ∀ p, w p = b p + heatGradientVolterra T (fun q => signedHeatDrift a q * w (q.1,|q.2|)) p := by
  let S : Set ((ℝ × ℝ) →ᵤ ℝ) :=
    {w | Measurable (UniformFun.toFun w) ∧ ∀ p, |w p| ≤ 2 * M}
  let F : ((ℝ × ℝ) →ᵤ ℝ) → ((ℝ × ℝ) →ᵤ ℝ) :=
    fun w => UniformFun.ofFun (fun p => b p +
      heatGradientVolterra T (fun q => signedHeatDrift a q * w (q.1,|q.2|)) p)
  let L := (4 / Real.sqrt (2 * Real.pi)) * Real.sqrt T
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hforceM (u : (ℝ × ℝ) →ᵤ ℝ) (hu : u ∈ S) :
      Measurable (fun q => signedHeatDrift a q * u (q.1,|q.2|)) :=
    (signedHeatDrift_measurable ha).mul (hu.1.comp
      (show Measurable (fun q : ℝ × ℝ => (q.1,|q.2|)) by fun_prop))
  have hforceB (u : (ℝ × ℝ) →ᵤ ℝ) (hu : u ∈ S) (p : ℝ × ℝ) :
      |signedHeatDrift a p * u (p.1,|p.2|)| ≤ A * (2 * M) := by
    rw [abs_mul]
    exact mul_le_mul (abs_signedHeatDrift_le hA hab p) (hu.2 (p.1,|p.2|)) (abs_nonneg _) hA
  have hmap : MapsTo F S S := by
    intro u hu
    refine ⟨hb.add (measurable_heatGradientVolterra T (hforceM u hu)), ?_⟩
    intro p
    change |b p + heatGradientVolterra T (fun q => signedHeatDrift a q * u (q.1,|q.2|)) p| ≤ 2 * M
    have hD := abs_heatGradientVolterra_le hT (hforceB u hu) p
    change |heatGradientVolterra T (fun q => signedHeatDrift a q * u (q.1,|q.2|)) p| ≤ (A * (2 * M)) * L at hD
    have hsmall' : A * L ≤ 1 / 2 := hsmall
    linarith [abs_add_le (b p) (heatGradientVolterra T (fun q => signedHeatDrift a q * u (q.1,|q.2|)) p),
      hbb p, mul_le_mul_of_nonneg_right hsmall' hM]
  have hfinite {u v : (ℝ × ℝ) →ᵤ ℝ} (hu : u ∈ S) (hv : v ∈ S) :
      edist u v ≠ ∞ := by
    have h : edist u v ≤ ENNReal.ofReal (4 * M) := by
      apply UniformFun.edist_le.mpr
      intro p
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      change |u p - v p| ≤ 4 * M
      have htri := abs_sub_le (u p) 0 (v p)
      rw [sub_zero, zero_sub, abs_neg] at htri
      linarith [hu.2 p, hv.2 p]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict F S S) := by
    refine ⟨by norm_num, ?_⟩
    intro u v
    have hfin := hfinite u.2 v.2
    let D := (edist (u : (ℝ × ℝ) →ᵤ ℝ) v).toReal
    have hD : 0 ≤ D := ENNReal.toReal_nonneg
    have hpoint (q : ℝ × ℝ) : |u.val q - v.val q| ≤ D := by
      have he := UniformFun.edist_eval_le (f := u.val) (g := v.val) (x := q)
      rw [edist_dist, Real.dist_eq] at he
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp he
    have hdiff (q : ℝ × ℝ) :
        |signedHeatDrift a q * u.val (q.1,|q.2|) - signedHeatDrift a q * v.val (q.1,|q.2|)| ≤ A * D := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (abs_signedHeatDrift_le hA hab q) (hpoint (q.1,|q.2|)) (abs_nonneg _) hA
    change edist (F u.val) (F v.val) ≤ (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) * edist u.val v.val
    have hrew : (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) * edist u.val v.val = ENNReal.ofReal (D / 2) := by
      rw [show D / 2 = (1 / 2 : ℝ) * D by ring, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_toReal hfin]
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        norm_cast
      rw [hhalf]
    rw [hrew]
    apply UniformFun.edist_le.mpr
    intro p
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    change |(b p + heatGradientVolterra T (fun q => signedHeatDrift a q * u.val (q.1,|q.2|)) p) -
      (b p + heatGradientVolterra T (fun q => signedHeatDrift a q * v.val (q.1,|q.2|)) p)| ≤ D / 2
    rw [add_sub_add_left_eq_sub, ← heatGradientVolterra_sub
      (hforceM u.val u.2) (hforceM v.val v.2) (hforceB u.val u.2) (hforceB v.val v.2)]
    have h := abs_heatGradientVolterra_le hT hdiff p
    change |heatGradientVolterra T
      (fun q => signedHeatDrift a q * u.val (q.1,|q.2|) - signedHeatDrift a q * v.val (q.1,|q.2|)) p| ≤ (A * D) * L at h
    have hsmall' : A * L ≤ 1 / 2 := hsmall
    nlinarith [mul_le_mul_of_nonneg_right hsmall' hD]
  let zero := UniformFun.ofFun (fun _ : ℝ × ℝ => (0 : ℝ))
  have hz : zero ∈ S := ⟨measurable_const, fun _ => by
    change |(0 : ℝ)| ≤ 2 * M
    rw [abs_zero]
    positivity⟩
  obtain ⟨w, hw, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' (measurable_uniformBall_closed_DuhamelGradientFixedPoint _).isComplete hmap hc hz
      (hfinite hz (hmap hz))
  exact ⟨UniformFun.toFun w, hw.1, hw.2, fun p =>
    (congrArg (fun v : (ℝ × ℝ) →ᵤ ℝ => v p) hfix).symm⟩

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

noncomputable def transitionOddProfile : ℝ → ℝ :=
  oddHeatExtension (fun x => transitionDatum (1 - x))

theorem transitionOddProfile_contDiff : ContDiff ℝ 2 transitionOddProfile := by
  have hs : ContDiff ℝ 2 (fun x : ℝ => transitionDatum (1 - x)) := by
    unfold transitionDatum
    fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_trichotomy x 0 with h | h | h
  · have hneg : ContDiffAt ℝ 2 (fun y => -transitionDatum (1 - -y)) x :=
      (hs.comp contDiff_id.neg).neg.contDiffAt
    apply hneg.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    change y < 0 at hy
    simp [transitionOddProfile, oddHeatExtension, hy, not_lt.mpr hy.le]
  · subst x
    have hz : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), transitionOddProfile y = 0 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with y hy
      unfold transitionOddProfile oddHeatExtension
      split
      · change 2 * Real.smoothTransition (-10 * (1 - y)) = 0
        rw [Real.smoothTransition.zero_of_nonpos (by linarith [hy.2]), mul_zero]
      · split
        · change -(2 * Real.smoothTransition (-10 * (1 - -y))) = 0
          rw [Real.smoothTransition.zero_of_nonpos (by linarith [hy.1]), mul_zero, neg_zero]
        · rfl
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hz
  · apply hs.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    change 0 < y at hy
    simp [transitionOddProfile, oddHeatExtension, hy]

theorem transitionOddProfile_deriv_bounded :
    ∃ M > 0, ∀ x : ℝ, |deriv transitionOddProfile x| ≤ M := by
  have hc : Continuous (deriv transitionOddProfile) :=
    transitionOddProfile_contDiff.continuous_deriv (by norm_num)
  have hcompact := (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)).image hc.abs
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : x ∈ Icc (-2 : ℝ) 2
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hderiv : deriv transitionOddProfile x = 0 := by
    by_cases hneg : x < -2
    · have hEq : transitionOddProfile =ᶠ[𝓝 x] fun _ => -2 := by
        filter_upwards [Iio_mem_nhds hneg] with y hy
        change y < -2 at hy
        have hy0 : y < 0 := hy.trans (by norm_num)
        rw [show transitionOddProfile y = -transitionDatum (1 - -y) by
          simp [transitionOddProfile, oddHeatExtension, hy0, not_lt.mpr hy0.le]]
        unfold transitionDatum
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        ring
      rw [hEq.deriv_eq, deriv_const]
    · have hpos : 2 < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hneg,h⟩
      have hEq : transitionOddProfile =ᶠ[𝓝 x] fun _ => 2 := by
        filter_upwards [Ioi_mem_nhds hpos] with y hy
        change 2 < y at hy
        have hy0 : 0 < y := (by norm_num : (0 : ℝ) < 2).trans hy
        rw [show transitionOddProfile y = transitionDatum (1 - y) by
          simp [transitionOddProfile, oddHeatExtension, hy0]]
        unfold transitionDatum
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        ring
      rw [hEq.deriv_eq, deriv_const]
  rw [hderiv, abs_zero]
  exact zero_le_one.trans (le_max_right _ _)

/-- Free evolution of the initial derivative, continued with its initial
value at heat age zero. -/
noncomputable def transitionFreeGradient (T : ℝ) (p : ℝ × ℝ) : ℝ :=
  let t := heatAgeClamp T p.1
  if 0 < t then ∫ x : ℝ, halfHeatGaussian t x * deriv transitionOddProfile (p.2 - x)
  else deriv transitionOddProfile p.2

theorem transitionFreeGradient_measurable (T : ℝ) : Measurable (transitionFreeGradient T) := by
  have ht : Measurable (fun p : ℝ × ℝ => heatAgeClamp T p.1) := by unfold heatAgeClamp; fun_prop
  have hf := (transitionOddProfile_contDiff.continuous_deriv (by norm_num)).measurable
  have hG : Measurable (fun p : (ℝ × ℝ) × ℝ => halfHeatGaussian (heatAgeClamp T p.1.1) p.2) := by
    have hbase : Measurable (fun p : ℝ × ℝ => halfHeatGaussian p.1 p.2) := by
      unfold halfHeatGaussian
      fun_prop
    exact hbase.comp ((ht.comp measurable_fst).prodMk measurable_snd)
  have hg : Measurable (fun p : (ℝ × ℝ) × ℝ => deriv transitionOddProfile (p.1.2 - p.2)) :=
    hf.comp (measurable_fst.snd.sub measurable_snd)
  exact (((hG.mul hg).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable).ite
    (measurableSet_lt measurable_const ht) (hf.comp measurable_snd)

theorem transitionFreeGradient_bound {M : ℝ} (h : ∀ x, |deriv transitionOddProfile x| ≤ M)
    (T : ℝ) (p : ℝ × ℝ) : |transitionFreeGradient T p| ≤ M := by
  dsimp only [transitionFreeGradient]
  split
  · rename_i ht
    let t := heatAgeClamp T p.1
    have hI : Integrable (halfHeatGaussian t) := by
      exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * t))).const_mul _
    have hbound := norm_integral_le_of_norm_le (μ := volume)
      (f := fun x : ℝ => halfHeatGaussian t x * deriv transitionOddProfile (p.2 - x))
      (hI.const_mul M) (Eventually.of_forall fun x => by
        have hG : 0 ≤ halfHeatGaussian t x := by unfold halfHeatGaussian; positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
        exact (mul_le_mul_of_nonneg_left (h _) hG).trans_eq (mul_comm _ _))
    rwa [Real.norm_eq_abs, integral_const_mul, integral_halfHeatGaussian ht, mul_one] at hbound
  · exact h p.2

/-- A positive initial time interval on which the quarter-drift gradient
equation has a bounded measurable fixed point for the explicit datum. -/
theorem exists_transition_duhamel_gradient :
    ∃ T ∈ Ioo (0 : ℝ) 1, ∃ M > 0, ∃ w : ℝ × ℝ → ℝ,
      Measurable w ∧ (∀ p, |w p| ≤ 2 * M) ∧
      ∀ p, w p = transitionFreeGradient T p +
        heatGradientVolterra T
          (fun q => signedHeatDrift (fun s => quarterTransport (heatAgeClamp T s)) q * w (q.1,|q.2|)) p := by
  let T : ℝ := 1 / 100
  have ht : 0 < T := by norm_num [T]
  have ht₁ : T < 1 := by norm_num [T]
  have haB (s : ℝ) : |quarterTransport (heatAgeClamp T s)| ≤ 1 := by
    let t := heatAgeClamp T s
    have h₀ : 0 ≤ t := le_max_left _ _
    have h₁ : t ≤ T := max_le ht.le (min_le_right _ _)
    have hτ : 0 < 1 - t := by linarith
    have hτ₁ : 1 - t ≤ 1 := by linarith
    have hτ₂ : (1 / 2 : ℝ) ≤ 1 - t := by dsimp [T] at h₁; linarith
    have hpos : 0 ≤ quarterTransport t :=
      mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hτ _).le
    rw [abs_of_nonneg hpos]
    change (1 / 4) * (1 - t) ^ (-3 / 4 : ℝ) ≤ 1
    have hb := Real.rpow_le_rpow_of_exponent_ge hτ hτ₁
      (by norm_num : (-1 : ℝ) ≤ -3 / 4)
    rw [Real.rpow_neg_one] at hb
    have hc : (1 - t)⁻¹ ≤ 2 := by
      apply inv_le_of_inv_le₀ (by norm_num)
      simpa using hτ₂
    linarith
  have ha : Measurable (fun s => quarterTransport (heatAgeClamp T s)) := by
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro s
    have hs : heatAgeClamp T s < 1 := (max_le ht.le (min_le_right _ _)).trans_lt ht₁
    have hc : Continuous (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
    exact (quarterTransport_hasDerivAt hs).continuousAt.comp hc.continuousAt
  have hsmall : (1 : ℝ) * ((4 / Real.sqrt (2 * Real.pi)) * Real.sqrt T) ≤ 1 / 2 := by
    have hπ : 3 < Real.pi := Real.pi_gt_three
    have hden : 2 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have hsqrt : Real.sqrt T ≤ 1 / 10 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num [T]
    have hf : 4 / Real.sqrt (2 * Real.pi) ≤ 2 := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).2
      linarith
    rw [one_mul]
    have hh := mul_le_mul hf hsqrt (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  obtain ⟨M,hM,hbound⟩ := transitionOddProfile_deriv_bounded
  obtain ⟨w,hw,hwb,hweq⟩ := exists_duhamel_gradient_fixedPoint ht.le
    (by norm_num : (0 : ℝ) ≤ 1) hM.le hsmall ha haB
    (transitionFreeGradient_measurable T) (transitionFreeGradient_bound hbound T)
  exact ⟨T,⟨ht,ht₁⟩,M,hM,w,hw,hwb,hweq⟩

end OMA.S_mo_307473.Work

end

section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

noncomputable def transitionDuhamelSource (T : ℝ) (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  signedHeatDrift (fun s => quarterTransport (heatAgeClamp T s)) q * w (q.1,|q.2|)

noncomputable def transitionFreeTemperature (T t z : ℝ) : ℝ :=
  let τ := heatAgeClamp T t
  if 0 < τ then heatConvolution transitionOddProfile τ z else transitionOddProfile z

noncomputable def transitionDuhamelTemperature (T : ℝ) (w : ℝ × ℝ → ℝ) (t z : ℝ) : ℝ :=
  transitionFreeTemperature T t z + duhamelResponse (transitionDuhamelSource T w)
    (heatAgeClamp T t) z

noncomputable def transitionDuhamelMoving (T : ℝ) (w : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  transitionDuhamelTemperature T w t (boundary (1 / 4) t - x)

private theorem oddHeatExtension_eq_self_TransitionDuhamelTemperature {g : ℝ → ℝ} (hg : Function.Odd g) :
    oddHeatExtension g = g := by
  funext x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [oddHeatExtension, hx, not_lt.mpr hx.le, hg x]
  · subst x
    have h := hg 0
    rw [neg_zero] at h
    have h0 : g 0 = 0 := by linarith
    simp [oddHeatExtension, h0]
  · simp [oddHeatExtension, hx]

private theorem odd_heatConvolution_TransitionDuhamelTemperature {g : ℝ → ℝ} (hg : Function.Odd g) (τ : ℝ) :
    Function.Odd (heatConvolution g τ) := by
  have hEq : heatConvolution g τ = halfHeatPropagator g τ := by
    funext x
    simp only [heatConvolution, halfHeatPropagator, oddHeatExtension_eq_self_TransitionDuhamelTemperature hg]
  rw [hEq]
  exact halfHeatPropagator_odd g τ

private theorem odd_zero_value_TransitionDuhamelTemperature {g : ℝ → ℝ} (hg : Function.Odd g) : g 0 = 0 := by
  have h := hg 0
  rw [neg_zero] at h
  linarith

theorem transitionDuhamelSource_odd (T s : ℝ) (w : ℝ × ℝ → ℝ) :
    Function.Odd (fun z => transitionDuhamelSource T w (s,z)) := by
  intro x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [transitionDuhamelSource, signedHeatDrift, hx, neg_pos.mpr hx, not_lt.mpr hx.le]
  · simp [transitionDuhamelSource, signedHeatDrift, hx]
  · simp [transitionDuhamelSource, signedHeatDrift, hx, neg_lt_zero.mpr hx, not_lt.mpr hx.le]

theorem transitionDuhamelTemperature_boundary_zero (T t : ℝ) (w : ℝ × ℝ → ℝ) :
    transitionDuhamelTemperature T w t 0 = 0 := by
  have hfree : transitionFreeTemperature T t 0 = 0 := by
    dsimp only [transitionFreeTemperature]
    split
    · exact odd_zero_value_TransitionDuhamelTemperature (odd_heatConvolution_TransitionDuhamelTemperature (oddHeatExtension_odd _) _)
    · exact odd_zero_value_TransitionDuhamelTemperature (oddHeatExtension_odd _)
  have hresponse : duhamelResponse (transitionDuhamelSource T w) (heatAgeClamp T t) 0 = 0 := by
    unfold duhamelResponse
    trans ∫ _ in (0 : ℝ)..(heatAgeClamp T t), (0 : ℝ)
    · apply intervalIntegral.integral_congr
      intro s _
      exact odd_zero_value_TransitionDuhamelTemperature (odd_heatConvolution_TransitionDuhamelTemperature (transitionDuhamelSource_odd T s w) _)
    · simp
  simp [transitionDuhamelTemperature, hfree, hresponse]

theorem transitionDuhamelMoving_initial (T : ℝ) (w : ℝ × ℝ → ℝ) {x : ℝ} (hx : x ≤ 1) :
    transitionDuhamelMoving T w 0 x = transitionDatum x := by
  have ht : heatAgeClamp T 0 = 0 := by
    unfold heatAgeClamp
    exact max_eq_left (min_le_left _ _)
  unfold transitionDuhamelMoving transitionDuhamelTemperature transitionFreeTemperature duhamelResponse
  simp only [ht, lt_irrefl, if_false, intervalIntegral.integral_same, add_zero]
  have hb : boundary (1 / 4) 0 = 1 := by simp [boundary]
  rw [hb]
  by_cases h : x < 1
  · unfold transitionOddProfile oddHeatExtension
    rw [if_pos (sub_pos.mpr h)]
    change transitionDatum (1 - (1 - x)) = transitionDatum x
    rw [sub_sub_cancel]
  · have heq := le_antisymm hx (le_of_not_gt h)
    subst x
    simp [transitionOddProfile, oddHeatExtension, transitionDatum,
      Real.smoothTransition.zero_of_nonpos (by norm_num : (-10 : ℝ) ≤ 0)]

theorem transitionFreeTemperature_hasDerivAt (T t z : ℝ) :
    HasDerivAt (transitionFreeTemperature T t) (transitionFreeGradient T (t,z)) z := by
  let τ := heatAgeClamp T t
  by_cases ht : 0 < τ
  · have hEq : transitionFreeTemperature T t = heatConvolution transitionOddProfile τ := by
      funext y
      simp only [transitionFreeTemperature, τ, if_pos ht]
    have hval : transitionFreeGradient T (t,z) =
        ∫ x : ℝ, halfHeatGaussian τ x * deriv transitionOddProfile (z-x) := by
      simp only [transitionFreeGradient, τ, if_pos ht]
    rw [hEq,hval]
    obtain ⟨M,hM,hbound⟩ := transitionOddProfile_deriv_bounded
    have hI : Integrable (halfHeatGaussian τ) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * τ))).const_mul _
    have hF (e : ℝ) : Measurable (fun x => halfHeatGaussian τ x * transitionOddProfile (e-x)) :=
      (show Measurable (halfHeatGaussian τ) by unfold halfHeatGaussian; fun_prop).mul
        (transitionOddProfile_contDiff.continuous.measurable.comp
          (show Measurable (fun x : ℝ => e-x) by fun_prop))
    have hderivCont := transitionOddProfile_contDiff.continuous_deriv (by norm_num)
    have hD : Measurable (fun x => halfHeatGaussian τ x * deriv transitionOddProfile (z-x)) :=
      (by unfold halfHeatGaussian; fun_prop)
    have hgB (x : ℝ) : |transitionOddProfile x| ≤ 2 := by
      unfold transitionOddProfile oddHeatExtension transitionDatum
      split
      · rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))]
        exact mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)
      · split
        · rw [abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))]
          exact mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)
        · norm_num
    have hInt : Integrable (fun x => halfHeatGaussian τ x * transitionOddProfile (z-x)) := by
      apply (hI.norm.const_mul (2 : ℝ)).mono' (hF z).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        simp only [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hgB _) (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hdom : ∀ᵐ x : ℝ, ∀ e ∈ (univ : Set ℝ),
        ‖halfHeatGaussian τ x * deriv transitionOddProfile (e-x)‖ ≤ M * ‖halfHeatGaussian τ x‖ :=
      Eventually.of_forall fun x e _ => by
        simp only [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hdiff : ∀ᵐ x : ℝ, ∀ e ∈ (univ : Set ℝ),
        HasDerivAt (fun y => halfHeatGaussian τ x * transitionOddProfile (y-x))
          (halfHeatGaussian τ x * deriv transitionOddProfile (e-x)) e :=
      Eventually.of_forall fun x e _ => by
        have hd := transitionOddProfile_contDiff.differentiable (by norm_num) (e-x)
        simpa [Function.comp_def] using
          (hd.hasDerivAt.comp e ((hasDerivAt_id e).sub_const x)).const_mul (halfHeatGaussian τ x)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
      (Eventually.of_forall fun e => (hF e).aestronglyMeasurable)
      hInt hD.aestronglyMeasurable hdom (hI.norm.const_mul M) hdiff).2
  · have hEq : transitionFreeTemperature T t = transitionOddProfile := by
      funext y
      simp only [transitionFreeTemperature, τ, if_neg ht]
    have hval : transitionFreeGradient T (t,z) = deriv transitionOddProfile z := by
      simp only [transitionFreeGradient, τ, if_neg ht]
    rw [hEq,hval]
    exact (transitionOddProfile_contDiff.differentiable (by norm_num) z).hasDerivAt

/-- The reconstructed short-time temperature has the fixed-point profile as
its spatial derivative, including at the Dirichlet boundary. -/
theorem transitionDuhamelTemperature_hasDerivAt {T M : ℝ} (hT : T < 1) (hT₀ : 0 ≤ T)
    (hM : 0 ≤ M) {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) (t z : ℝ) :
    HasDerivAt (transitionDuhamelTemperature T w t) (w (t,z)) z := by
  let a := fun s => quarterTransport (heatAgeClamp T s)
  have ha : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hs : heatAgeClamp T s < 1 := (max_le hT₀ (min_le_right _ _)).trans_lt hT
    have hc : Continuous (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
    exact (quarterTransport_hasDerivAt hs).continuousAt.comp hc.continuousAt
  have hcpt : IsCompact ((fun x => |quarterTransport x|) '' Icc (0 : ℝ) T) := by
    apply isCompact_Icc.image_of_continuousOn
    intro s hs
    exact (quarterTransport_hasDerivAt (hs.2.trans_lt hT)).continuousAt.abs.continuousWithinAt
  obtain ⟨A,hA⟩ := hcpt.bddAbove
  have hA' (s : ℝ) : |a s| ≤ A := hA
    ⟨heatAgeClamp T s,⟨le_max_left _ _,max_le hT₀ (min_le_right _ _)⟩,rfl⟩
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
  have hg : Measurable (transitionDuhamelSource T w) :=
    (signedHeatDrift_measurable ha.measurable).mul
      (hw.comp (show Measurable (fun q : ℝ × ℝ => (q.1,|q.2|)) by fun_prop))
  have hgB (q : ℝ × ℝ) : |transitionDuhamelSource T w q| ≤ A * M := by
    unfold transitionDuhamelSource
    rw [abs_mul]
    exact mul_le_mul (abs_signedHeatDrift_le hA₀ hA' q) (hwb _) (abs_nonneg _) hA₀
  have h := duhamelResponse_hasDerivAt hg (mul_nonneg hA₀ hM) hgB
    (show 0 ≤ heatAgeClamp T t from le_max_left _ _) z
  have hsum := (transitionFreeTemperature_hasDerivAt T t z).add h
  rw [hfix (t,z)]
  exact hsum

theorem transitionDuhamelMoving_boundary_hasDerivWithinAt {T M : ℝ}
    (hT : T < 1) (hT₀ : 0 ≤ T) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) (t : ℝ) :
    HasDerivWithinAt (transitionDuhamelMoving T w t) (-w (t,0))
      (Iic (boundary (1 / 4) t)) (boundary (1 / 4) t) := by
  let b := boundary (1 / 4) t
  have hinner : HasDerivAt (fun x : ℝ => b - x) (-1) b :=
    (hasDerivAt_id b).const_sub b
  have h := transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix t 0
  rw [← sub_self b] at h
  have hd : HasDerivAt (transitionDuhamelMoving T w t) (-w (t,0)) b := by
    change HasDerivAt (fun x => transitionDuhamelTemperature T w t (b - x)) (-w (t,0)) b
    simpa only [Function.comp_def, mul_neg_one, sub_self] using (h.comp b hinner)
  exact hd.hasDerivWithinAt
end OMA.S_mo_307473.Work

end

section

/-!
# The one-dimensional second derivative test in the necessary direction

If `f` has a local minimum at `x`, and `f` is continuous at `x`, then
`deriv (deriv f) x` cannot be negative.

The proof uses Mathlib's second derivative test in the sufficient direction:
a negative second derivative and zero first derivative imply a local maximum.
Together with the assumed local minimum, this forces `f` to be locally
constant. Equality of derivatives on an open neighborhood then forces the
second derivative to be zero, a contradiction.
-/

open scoped Topology

namespace OMA.S_mo_307473.Work

theorem second_deriv_nonneg_of_isLocalMin
    {f : ℝ → ℝ} {x : ℝ}
    (hmin : IsLocalMin f x)
    (hcont : ContinuousAt f x) :
    0 ≤ deriv (deriv f) x := by
  by_contra hnot
  have hneg : deriv (deriv f) x < 0 := lt_of_not_ge hnot
  have hfirst : deriv f x = 0 := hmin.deriv_eq_zero
  have hmax : IsLocalMax f x :=
    isLocalMax_of_deriv_deriv_neg hneg hfirst hcont
  have hconst : ∀ᶠ y in 𝓝 x, f y = f x := by
    filter_upwards [hmin, hmax] with y hymin hymax
    exact le_antisymm hymax hymin
  rcases eventually_nhds_iff.mp hconst with
    ⟨s, hsEq, hsOpen, hxS⟩
  have hEqOn : Set.EqOn f (fun _ : ℝ => f x) s := hsEq
  have hderivOn :
      Set.EqOn (deriv f) (deriv (fun _ : ℝ => f x)) s :=
    Set.EqOn.deriv hEqOn hsOpen
  have hderivEventually :
      (deriv f) =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [hsOpen.eventually_mem hxS] with y hy
    have h := hderivOn hy
    simpa using h
  have hsecondZero :
      deriv (deriv f) x =
        deriv (fun _ : ℝ => (0 : ℝ)) x :=
    Filter.EventuallyEq.deriv_eq hderivEventually
  have hzero : deriv (deriv f) x = 0 := by
    simpa using hsecondZero
  linarith

end OMA.S_mo_307473.Work

end

section

/-!
# Time-singular strictification for a one-dimensional parabolic operator

For
  P W = W_t - A W_yy + B W_y,
adding the time-only function `epsilon / (T-t)` leaves the spatial
derivatives unchanged and adds `epsilon / (T-t)^2` to the time derivative.
-/

namespace OMA.S_mo_307473.Work

noncomputable def parabolicOperator
    (W A B : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  deriv (fun s : ℝ => W s y) t
    - A t y * deriv (deriv (fun x : ℝ => W t x)) y
    + B t y * deriv (fun x : ℝ => W t x) y

theorem deriv_timePenalty
    (ε T t : ℝ) (hden : T - t ≠ 0) :
    deriv (fun s : ℝ => ε / (T - s)) t =
      ε / (T - t) ^ 2 := by
  have hT : DifferentiableAt ℝ (fun s : ℝ => T - s) t := by
    fun_prop
  have hderivT : deriv (fun s : ℝ => T - s) t = -1 := by
    simp
  rw [deriv_const_div ε hT hden, hderivT]
  ring

theorem parabolicOperator_add_timePenalty
    {W A B : ℝ → ℝ → ℝ} {ε T t y : ℝ}
    (hW : DifferentiableAt ℝ (fun s : ℝ => W s y) t)
    (hden : T - t ≠ 0) :
    parabolicOperator
      (fun s x => W s x + ε / (T - s)) A B t y
      =
    parabolicOperator W A B t y + ε / (T - t) ^ 2 := by
  have hT : DifferentiableAt ℝ (fun s : ℝ => T - s) t := by
    fun_prop
  have hconst : DifferentiableAt ℝ (fun _ : ℝ => ε) t :=
    differentiableAt_const (c := ε)
  have hpen : DifferentiableAt ℝ
      (fun s : ℝ => ε / (T - s)) t :=
    hconst.div hT hden
  have htime :
      deriv (fun s : ℝ => W s y + ε / (T - s)) t =
        deriv (fun s : ℝ => W s y) t +
          deriv (fun s : ℝ => ε / (T - s)) t := by
    exact deriv_add hW hpen
  have hspaceFun :
      deriv (fun x : ℝ => W t x + ε / (T - t)) =
        deriv (fun x : ℝ => W t x) := by
    funext x
    exact deriv_add_const (ε / (T - t))
  unfold parabolicOperator
  rw [htime, deriv_timePenalty ε T t hden, hspaceFun]
  ring

theorem exists_top_time_for_penalty
    {t T M ε : ℝ}
    (hM : 0 ≤ M)
    (_htT : t < T)
    (hε : 0 < ε)
    (hεsmall : ε < (T - t) * (M + 1)) :
    ∃ t₁ : ℝ, t < t₁ ∧ t₁ < T ∧
      M < ε / (T - t₁) := by
  have hMpos : 0 < M + 1 := by linarith
  let t₁ : ℝ := T - ε / (M + 1)
  have hgap_pos : 0 < ε / (M + 1) :=
    div_pos hε hMpos
  have hgap_lt : ε / (M + 1) < T - t :=
    (div_lt_iff₀ hMpos).2 hεsmall
  have ht₁ : t < t₁ := by
    dsimp [t₁]
    linarith
  have ht₁T : t₁ < T := by
    dsimp [t₁]
    linarith
  have hden : T - t₁ = ε / (M + 1) := by
    dsimp [t₁]
    ring
  have hpen : ε / (T - t₁) = M + 1 := by
    rw [hden]
    field_simp [ne_of_gt hε, ne_of_gt hMpos]
  exact ⟨t₁, ht₁, ht₁T, by rw [hpen]; linarith⟩

theorem parabolicOperator_add_timePenalty_pos
    {W A B : ℝ → ℝ → ℝ} {ε T t y : ℝ}
    (hε : 0 < ε)
    (htT : t < T)
    (hW : DifferentiableAt ℝ (fun s : ℝ => W s y) t)
    (hP : 0 ≤ parabolicOperator W A B t y) :
    0 <
      parabolicOperator
        (fun s x => W s x + ε / (T - s)) A B t y := by
  rw [parabolicOperator_add_timePenalty hW (ne_of_gt (sub_pos.mpr htT))]
  have hpen : 0 < ε / (T - t) ^ 2 := by
    positivity
  linarith

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

def movingStrip (r : ℝ → ℝ) (t₀ t₁ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc t₀ t₁ ∧ p.2 ∈ Icc 0 (r p.1)}

theorem isCompact_movingStrip {r : ℝ → ℝ} {t₀ t₁ : ℝ} (hr : Continuous r)
    (hrpos : ∀ t ∈ Icc t₀ t₁, 0 < r t) : IsCompact (movingStrip r t₀ t₁) := by
  let F := fun p : ℝ × ℝ => (p.1, r p.1 * p.2)
  have hF : Continuous F :=
    continuous_fst.prodMk ((hr.comp continuous_fst).mul continuous_snd)
  have himage : F '' (Icc t₀ t₁ ×ˢ Icc 0 1) = movingStrip r t₀ t₁ := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq, hy⟩, rfl⟩
      exact ⟨hq, mul_nonneg (hrpos q.1 hq).le hy.1,
        mul_le_of_le_one_right (hrpos q.1 hq).le hy.2⟩
    · intro hp
      have hpos := hrpos p.1 hp.1
      refine ⟨(p.1, p.2 / r p.1), ⟨hp.1, div_nonneg hp.2.1 hpos.le,
        (div_le_iff₀ hpos).2 (by simpa using hp.2.2)⟩, ?_⟩
      exact Prod.ext rfl (by dsimp [F]; field_simp)
  rw [← himage]
  exact (isCompact_Icc.prod isCompact_Icc).image hF

/-- Weak comparison on a strip with a positive time-dependent width. -/
theorem movingStrip_minimum {r : ℝ → ℝ} {t₀ T M : ℝ}
    (hr : Continuous r) (hrpos : ∀ t ∈ Icc t₀ T, 0 < r t)
    (hM : 0 ≤ M) (W A B : ℝ → ℝ → ℝ)
    (hcont : ∀ s ∈ Ioo t₀ T, ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2)
      (movingStrip r t₀ s))
    (hbound : ∀ t ∈ Icc t₀ T, ∀ z ∈ Icc 0 (r t), -M ≤ W t z)
    (hbottom : ∀ z ∈ Icc 0 (r t₀), 0 ≤ W t₀ z)
    (hleft : ∀ t ∈ Icc t₀ T, 0 ≤ W t 0)
    (hright : ∀ t ∈ Icc t₀ T, 0 ≤ W t (r t))
    (hA : ∀ t ∈ Ioo t₀ T, ∀ z ∈ Ioo 0 (r t), 0 < A t z)
    (hP : ∀ t ∈ Ioo t₀ T, ∀ z ∈ Ioo 0 (r t), 0 ≤ parabolicOperator W A B t z)
    (htime : ∀ t ∈ Ioo t₀ T, ∀ z ∈ Ioo 0 (r t),
      DifferentiableAt ℝ (fun s => W s z) t) :
    ∀ t ∈ Ioo t₀ T, ∀ z ∈ Ioo 0 (r t), 0 ≤ W t z := by
  intro t ht z hz
  by_contra! hneg
  let ε := min ((T - t) * (M + 1)) ((-W t z) * (T - t)) / 2
  have hgap : 0 < T - t := sub_pos.mpr ht.2
  have h₁ : 0 < (T - t) * (M + 1) := mul_pos hgap (by linarith)
  have h₂ : 0 < (-W t z) * (T - t) := mul_pos (neg_pos.mpr hneg) hgap
  have hε : 0 < ε := div_pos (lt_min h₁ h₂) (by norm_num)
  have hε₁ : ε < (T - t) * (M + 1) := by
    dsimp [ε]
    linarith [min_le_left ((T - t) * (M + 1)) ((-W t z) * (T - t))]
  have hε₂ : ε < (-W t z) * (T - t) := by
    dsimp [ε]
    linarith [min_le_right ((T - t) * (M + 1)) ((-W t z) * (T - t))]
  obtain ⟨s, hts, hsT, htop⟩ := exists_top_time_for_penalty hM ht.2 hε hε₁
  let D := movingStrip r t₀ s
  let V := fun a x => W a x + ε / (T - a)
  have hsub : Icc t₀ s ⊆ Icc t₀ T := Icc_subset_Icc le_rfl hsT.le
  have hpenpos (a : ℝ) (ha : a ∈ Icc t₀ s) : 0 < ε / (T - a) :=
    div_pos hε (sub_pos.mpr (ha.2.trans_lt hsT))
  have hvcont : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) D := by
    apply (hcont s ⟨ht.1.trans hts, hsT⟩).add
    apply continuousOn_const.div₀ (by fun_prop)
    intro p hp
    exact (sub_pos.mpr (hp.1.2.trans_lt hsT)).ne'
  have htz : (t,z) ∈ D := ⟨⟨ht.1.le, hts.le⟩, ⟨hz.1.le,hz.2.le⟩⟩
  have hval : V t z < 0 := by
    dsimp [V]
    linarith [(div_lt_iff₀ hgap).2 hε₂]
  obtain ⟨p, hp, hmin⟩ := (isCompact_movingStrip hr (fun a ha => hrpos a (hsub ha))).exists_isMinOn
    ⟨(t,z), htz⟩ hvcont
  have hpneg : V p.1 p.2 < 0 := (hmin htz).trans_lt hval
  have hpt : p.1 ∈ Ioo t₀ s := by
    refine ⟨lt_of_le_of_ne hp.1.1 ?_, lt_of_le_of_ne hp.1.2 ?_⟩
    · intro heq
      have hb : 0 ≤ W p.1 p.2 := by simpa [← heq] using hbottom p.2 (by simpa [heq] using hp.2)
      exact (not_lt_of_ge (add_nonneg hb (hpenpos _ hp.1).le)) hpneg
    · intro heq
      have hb := hbound p.1 (hsub hp.1) p.2 hp.2
      have htop' : M < ε / (T - p.1) := by simpa [heq] using htop
      dsimp [V] at hpneg
      linarith
  have hpz : p.2 ∈ Ioo 0 (r p.1) := by
    refine ⟨lt_of_le_of_ne hp.2.1 ?_, lt_of_le_of_ne hp.2.2 ?_⟩
    · intro heq
      have hb : 0 ≤ W p.1 p.2 := by simpa [← heq] using hleft p.1 (hsub hp.1)
      exact (not_lt_of_ge (add_nonneg hb (hpenpos _ hp.1).le)) hpneg
    · intro heq
      have hb : 0 ≤ W p.1 p.2 := by simpa [← heq] using hright p.1 (hsub hp.1)
      exact (not_lt_of_ge (add_nonneg hb (hpenpos _ hp.1).le)) hpneg
  have hpT : p.1 ∈ Ioo t₀ T := ⟨hpt.1,hpt.2.trans hsT⟩
  have hnear : D ∈ 𝓝 p := by
    have htnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo t₀ s :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds hpt.1 hpt.2)
    have hznear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds hpz.1)
    have hrnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < r q.1 - q.2 :=
      ((hr.comp continuous_fst).sub continuous_snd).continuousAt.eventually
        (Ioi_mem_nhds (sub_pos.mpr hpz.2))
    filter_upwards [htnear,hznear,hrnear] with q hq hzq hrq
    exact ⟨⟨hq.1.le,hq.2.le⟩, ⟨hzq.le,(sub_pos.mp hrq).le⟩⟩
  have hlocal : IsLocalMin (fun q : ℝ × ℝ => V q.1 q.2) p :=
    mem_of_superset hnear fun _ hq => hmin hq
  have htmin : IsLocalMin (fun a => V a p.2) p.1 := by
    exact (continuous_id.prodMk continuous_const).continuousAt.eventually hlocal
  have hzmin : IsLocalMin (fun x => V p.1 x) p.2 := by
    exact (continuous_const.prodMk continuous_id).continuousAt.eventually hlocal
  have hzcont : ContinuousAt (fun x => V p.1 x) p.2 :=
    (hvcont.continuousAt hnear).comp (continuous_const.prodMk continuous_id).continuousAt
  have hsecond := second_deriv_nonneg_of_isLocalMin hzmin hzcont
  have hstrict := parabolicOperator_add_timePenalty_pos hε hpT.2
    (htime _ hpT _ hpz) (hP _ hpT _ hpz)
  change 0 < parabolicOperator V A B p.1 p.2 at hstrict
  unfold parabolicOperator at hstrict
  rw [htmin.deriv_eq_zero, hzmin.deriv_eq_zero] at hstrict
  have hprod := mul_nonneg (hA _ hpT _ hpz).le hsecond
  linarith

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- Bounded drift and a lower bound at spatial infinity suffice for the
half-line maximum principle. A linear spatial penalty handles the far edge. -/
theorem bounded_halfLine_nonneg {T A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (a : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hcont : ∀ s ∈ Ioo (0 : ℝ) T, ∀ R > 0,
      ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (movingStrip (fun _ => R) 0 s))
    (hbound : ∀ s ∈ Icc 0 T, ∀ y ≥ 0, -M ≤ W s y)
    (hbottom : ∀ y ≥ 0, 0 ≤ W 0 y)
    (hleft : ∀ s ∈ Icc 0 T, 0 ≤ W s 0)
    (hdrift : ∀ s ∈ Ioo 0 T, a s ≤ A)
    (hoperator : ∀ s ∈ Ioo 0 T, ∀ y > 0,
      0 ≤ parabolicOperator W (fun _ _ => 1 / 2) (fun t _ => -a t) s y)
    (htime : ∀ s ∈ Ioo 0 T, ∀ y > 0, DifferentiableAt ℝ (fun e => W e y) s)
    (hspace : ∀ s ∈ Ioo 0 T, ∀ y > 0, DifferentiableAt ℝ (W s) y) :
    ∀ s ∈ Ioo 0 T, ∀ y ≥ 0, 0 ≤ W s y := by
  intro s hs y hy
  by_cases hy0 : y = 0
  · exact hy0 ▸ hleft s ⟨hs.1.le, hs.2.le⟩
  have hypos := lt_of_le_of_ne hy (Ne.symm hy0)
  by_contra! hneg
  let P := fun t z => z + (A + 1) * t + 1
  have hPpos {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) : 0 < P t z := by
    dsimp [P]
    positivity
  let ε := -W s y / (2 * P s y)
  have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (mul_pos (by norm_num) (hPpos hs.1.le hy))
  let R := y + (M + 1) / ε
  have hyR : y < R := lt_add_of_pos_right _ (div_pos (by linarith) hε)
  have hR : 0 < R := hypos.trans hyR
  let V := fun t z => W t z + ε * P t z
  have hdiffT (t z : ℝ) : HasDerivAt (fun e => ε * P e z) (ε * (A + 1)) t := by
    simpa [P] using ((((hasDerivAt_id t).const_mul (A + 1)).const_add z).add_const 1).const_mul ε
  have hdiffZ (t z : ℝ) : HasDerivAt (fun x => ε * P t x) ε z := by
    have h := ((hasDerivAt_id z).add_const ((A + 1) * t)).add_const 1
    simpa [P] using h.const_mul ε
  have hVoperator (t : ℝ) (ht : t ∈ Ioo 0 T) (z : ℝ) (hz : z ∈ Ioo 0 R) :
      0 ≤ parabolicOperator V (fun _ _ => 1 / 2) (fun e _ => -a e) t z := by
    have hfirst : deriv (V t) =ᶠ[𝓝 z] fun x => deriv (W t) x + ε := by
      filter_upwards [Ioi_mem_nhds hz.1] with x hx
      exact ((hspace t ht x hx).hasDerivAt.add (hdiffZ t x)).deriv
    have hsecond : deriv (deriv (V t)) z = deriv (deriv (W t)) z := by
      rw [hfirst.deriv_eq]
      exact deriv_add_const ε
    have htime' : deriv (fun e => V e z) t =
        deriv (fun e => W e z) t + ε * (A + 1) :=
      ((htime t ht z hz.1).hasDerivAt.add (hdiffT t z)).deriv
    unfold parabolicOperator
    rw [htime', hfirst.self_of_nhds, hsecond]
    have h0 := hoperator t ht z hz.1
    unfold parabolicOperator at h0
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr (hdrift t ht))]
  have hV : 0 ≤ V s y := by
    refine movingStrip_minimum (r := fun _ => R) continuous_const (fun _ _ => hR)
      (T := T) hM V (fun _ _ => 1 / 2) (fun t _ => -a t) ?_ ?_ ?_ ?_ ?_
      (fun _ _ _ _ => by norm_num) hVoperator ?_ s hs y ⟨hypos, hyR⟩
    · intro t ht
      have hpc : Continuous (fun p : ℝ × ℝ => ε * P p.1 p.2) := by dsimp [P]; fun_prop
      exact (hcont t ht R hR).add hpc.continuousOn
    · intro t ht z hz
      exact (hbound t ht z hz.1).trans (le_add_of_nonneg_right
        (mul_nonneg hε.le (hPpos ht.1 hz.1).le))
    · intro z hz
      exact add_nonneg (hbottom z hz.1) (mul_nonneg hε.le (hPpos le_rfl hz.1).le)
    · intro t ht
      exact add_nonneg (hleft t ht) (mul_nonneg hε.le (hPpos ht.1 le_rfl).le)
    · intro t ht
      have hsize : M + 1 ≤ ε * R := by
        dsimp [R]
        rw [mul_add, mul_div_cancel₀ _ hε.ne']
        linarith [mul_nonneg hε.le hy]
      have hRp : R ≤ P t R := by
        dsimp [P]
        linarith [mul_nonneg (by linarith : 0 ≤ A + 1) ht.1]
      have hm := hbound t ht R hR.le
      dsimp [V]
      linarith [mul_le_mul_of_nonneg_left hRp hε.le]
    · intro t ht z hz
      exact (htime t ht z hz.1).add (hdiffT t z).differentiableAt
  have heq : ε * P s y = -W s y / 2 := by
    dsimp [ε]
    field_simp [(hPpos hs.1.le hy).ne']
  dsimp [V] at hV
  linarith

end OMA.S_mo_307473.Work

end

section

/-!
# Uniform reflected half-line kernel bound for a moving terminal boundary

Let `t₀ = 9999/10000`, `t₀ ≤ t ≤ 1`, `0 ≤ c ≤ 1/10`,
and `z = (1/6)(1-t)^(1/4)`.  For plateau points
`y = c-r` with `27/20 ≤ r ≤ 3/2`, one has
`-3/2 ≤ y ≤ -5/4`, so the chosen initial bump equals one there.

This file formalizes the uniform Gaussian kernel estimate for all
`t ∈ [t₀,1]`, rather than only at the single time `t₀`.

It does not yet formalize the PDE comparison that places this fixed
half-line kernel below the moving-boundary solution.
-/

noncomputable section

namespace OMA.S_mo_307473.Work

/-- The lower endpoint of the time interval used in this file. -/
def variableKernelTime : ℝ := 9999 / 10000

lemma variableKernelTime_pos : 0 < variableKernelTime := by
  norm_num [variableKernelTime]

/-- Reflected Gaussian difference at arbitrary positive time. -/
def reflectedKernelAt (t r z : ℝ) : ℝ :=
  Real.exp (-((r - z) ^ 2) / (2 * t)) -
    Real.exp (-((r + z) ^ 2) / (2 * t))

/-- For every time between `t₀` and `1`, the reflected Gaussian difference
has a uniform linear lower bound in the distance `z` from the fixed
half-line boundary. -/
theorem reflectedKernelAt_pointwise_lower
    {t r z : ℝ}
    (ht₀ : variableKernelTime ≤ t)
    (ht₁ : t ≤ 1)
    (hr₁ : 27 / 20 ≤ r)
    (hr₂ : r ≤ 3 / 2)
    (hz₁ : 0 ≤ z)
    (hz₂ : z ≤ 1 / 60) :
    (27 / 10 : ℝ) * Real.exp (-(13 / 10 : ℝ)) * z
      ≤ reflectedKernelAt t r z := by
  have htpos : 0 < t := lt_of_lt_of_le variableKernelTime_pos ht₀
  have hrprod : 0 ≤ (3 / 2 - r) * (3 / 2 + r) := by
    apply mul_nonneg
    · exact sub_nonneg.mpr hr₂
    · linarith
  have hr_sq : r ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    nlinarith [hrprod]
  have hzprod : 0 ≤ (1 / 60 - z) * (1 / 60 + z) := by
    apply mul_nonneg
    · exact sub_nonneg.mpr hz₂
    · linarith
  have hz_sq : z ^ 2 ≤ (1 / 60 : ℝ) ^ 2 := by
    nlinarith [hzprod]
  have hden : 0 < 2 * t := by positivity
  have hexponent :
      (r ^ 2 + z ^ 2) / (2 * t) ≤ 13 / 10 := by
    rw [div_le_iff₀ hden]
    have ht₀' : (9999 / 10000 : ℝ) ≤ t := by
      simpa [variableKernelTime] using ht₀
    nlinarith [hr_sq, hz_sq, ht₀']
  have hratio : (27 / 20 : ℝ) ≤ r / t := by
    apply (le_div_iff₀ htpos).2
    calc
      (27 / 20 : ℝ) * t ≤ 27 / 20 :=
        (mul_le_mul_of_nonneg_left ht₁ (by norm_num : (0 : ℝ) ≤ 27 / 20)).trans_eq (by ring)
      _ ≤ r := hr₁
  let q : ℝ := r * z / t
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq_lower : (27 / 20 : ℝ) * z ≤ q := by
    dsimp [q]
    calc
      (27 / 20 : ℝ) * z ≤ (r / t) * z :=
        mul_le_mul_of_nonneg_right hratio hz₁
      _ = r * z / t := by ring
  have hfactor :
      reflectedKernelAt t r z =
        Real.exp (-((r ^ 2 + z ^ 2) / (2 * t))) *
          (Real.exp q - Real.exp (-q)) := by
    unfold reflectedKernelAt
    have hleft :
        -((r - z) ^ 2) / (2 * t) =
          -((r ^ 2 + z ^ 2) / (2 * t)) + q := by
      dsimp [q]
      field_simp [ne_of_gt htpos]; ring
    have hright :
        -((r + z) ^ 2) / (2 * t) =
          -((r ^ 2 + z ^ 2) / (2 * t)) - q := by
      dsimp [q]
      field_simp [ne_of_gt htpos]; ring
    rw [hleft, hright]
    rw [show -((r ^ 2 + z ^ 2) / (2 * t)) - q =
      -((r ^ 2 + z ^ 2) / (2 * t)) + (-q) by ring]
    rw [Real.exp_add, Real.exp_add]
    ring
  have hsinh : q ≤ Real.sinh q :=
    Real.self_le_sinh_iff.mpr hq_nonneg
  have hsinh_eq :
      Real.exp q - Real.exp (-q) = 2 * Real.sinh q := by
    rw [Real.sinh_eq]
    ring
  have hbracket :
      (27 / 10 : ℝ) * z ≤ 2 * Real.sinh q := by
    calc
      (27 / 10 : ℝ) * z = 2 * ((27 / 20 : ℝ) * z) := by ring
      _ ≤ 2 * q :=
        mul_le_mul_of_nonneg_left hq_lower (by norm_num)
      _ ≤ 2 * Real.sinh q :=
        mul_le_mul_of_nonneg_left hsinh (by norm_num)
  have hexp :
      Real.exp (-(13 / 10 : ℝ)) ≤
        Real.exp (-((r ^ 2 + z ^ 2) / (2 * t))) :=
    Real.exp_le_exp.mpr (by linarith [hexponent])
  calc
    (27 / 10 : ℝ) * Real.exp (-(13 / 10 : ℝ)) * z
        = Real.exp (-(13 / 10 : ℝ)) * ((27 / 10 : ℝ) * z) := by ring
    _ ≤ Real.exp (-(13 / 10 : ℝ)) * (2 * Real.sinh q) :=
      mul_le_mul_of_nonneg_left hbracket (Real.exp_pos _).le
    _ ≤ Real.exp (-((r ^ 2 + z ^ 2) / (2 * t))) *
          (2 * Real.sinh q) :=
      mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = Real.exp (-((r ^ 2 + z ^ 2) / (2 * t))) *
          (Real.exp q - Real.exp (-q)) := by rw [hsinh_eq]
    _ = reflectedKernelAt t r z := hfactor.symm

/-- The translated plateau interval remains inside the region where the
initial bump is identically one, uniformly for every boundary
`c ∈ [0,1/10]`. -/
theorem translated_plateau_interval
    {c r : ℝ}
    (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1 / 10)
    (hr₀ : 27 / 20 ≤ r)
    (hr₁ : r ≤ 3 / 2) :
    c - r ∈ Set.Icc (-3 / 2 : ℝ) (-5 / 4) := by
  constructor <;> nlinarith

/-- Integrating the uniform pointwise estimate over the translated
plateau-distance interval of length `3/20`. -/
theorem reflectedKernelAt_integral_lower
    {t z : ℝ}
    (ht₀ : variableKernelTime ≤ t)
    (ht₁ : t ≤ 1)
    (hz₀ : 0 ≤ z)
    (hz₁ : z ≤ 1 / 60) :
    (81 / 200 : ℝ) * Real.exp (-(13 / 10 : ℝ)) * z ≤
      ∫ r in (27 / 20 : ℝ)..(3 / 2), reflectedKernelAt t r z := by
  have hab : (27 / 20 : ℝ) ≤ 3 / 2 := by norm_num
  have hcont : Continuous (fun r : ℝ => reflectedKernelAt t r z) := by
    unfold reflectedKernelAt
    fun_prop
  have hconst :
      Continuous (fun _ : ℝ =>
        (27 / 10 : ℝ) * Real.exp (-(13 / 10 : ℝ)) * z) :=
    continuous_const
  have hmono :
      (∫ r in (27 / 20 : ℝ)..(3 / 2),
        (27 / 10 : ℝ) * Real.exp (-(13 / 10 : ℝ)) * z)
        ≤
      ∫ r in (27 / 20 : ℝ)..(3 / 2), reflectedKernelAt t r z :=
    intervalIntegral.integral_mono_on hab
      (hconst.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
      (by
        intro r hr
        exact reflectedKernelAt_pointwise_lower
          ht₀ ht₁ hr.1 hr.2 hz₀ hz₁)
  have hconst_integral :
      (∫ r in (27 / 20 : ℝ)..(3 / 2),
        (27 / 10 : ℝ) * Real.exp (-(13 / 10 : ℝ)) * z)
        =
      (81 / 200 : ℝ) * Real.exp (-(13 / 10 : ℝ)) * z := by
    calc
      _ = ((3 / 2 : ℝ) - 27 / 20) *
          ((27 / 10 : ℝ) * Real.exp (-(13 / 10 : ℝ)) * z) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ = (81 / 200 : ℝ) * Real.exp (-(13 / 10 : ℝ)) * z := by ring
  rw [← hconst_integral]
  exact hmono

/-- The normalized variable-time half-line kernel contribution. -/
noncomputable def variableHalfLineKernelContribution (t z : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * t)) *
    (∫ r in (27 / 20 : ℝ)..(3 / 2), reflectedKernelAt t r z)

/-- Uniform normalized lower bound for all `t ∈ [t₀,1]`. -/
theorem variableHalfLineKernelContribution_lower
    {t z : ℝ}
    (ht₀ : variableKernelTime ≤ t)
    (ht₁ : t ≤ 1)
    (hz₀ : 0 ≤ z)
    (hz₁ : z ≤ 1 / 60) :
    (1 / Real.sqrt (2 * Real.pi)) *
        ((81 / 200 : ℝ) * Real.exp (-(13 / 10 : ℝ))) * z
      ≤ variableHalfLineKernelContribution t z := by
  have hdenpos : 0 < 2 * Real.pi * t :=
    mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
      (lt_of_lt_of_le variableKernelTime_pos ht₀)
  have hdenle : 2 * Real.pi * t ≤ 2 * Real.pi := by
    simpa using mul_le_mul_of_nonneg_left ht₁ Real.two_pi_pos.le
  have hroot : Real.sqrt (2 * Real.pi * t) ≤
      Real.sqrt (2 * Real.pi) :=
    Real.sqrt_le_sqrt hdenle
  have hrecip :
      1 / Real.sqrt (2 * Real.pi) ≤
        1 / Real.sqrt (2 * Real.pi * t) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 hdenpos) hroot
  have hI :
      0 ≤ ∫ r in (27 / 20 : ℝ)..(3 / 2), reflectedKernelAt t r z := by
    have hlow := reflectedKernelAt_integral_lower ht₀ ht₁ hz₀ hz₁
    have hconst : 0 ≤
        (81 / 200 : ℝ) * Real.exp (-(13 / 10 : ℝ)) * z := by
      positivity
    exact le_trans hconst hlow
  unfold variableHalfLineKernelContribution
  calc
    (1 / Real.sqrt (2 * Real.pi)) *
        ((81 / 200 : ℝ) * Real.exp (-(13 / 10 : ℝ))) * z
        =
      (1 / Real.sqrt (2 * Real.pi)) *
        (((81 / 200 : ℝ) * Real.exp (-(13 / 10 : ℝ))) * z) := by ring
    _ ≤
      (1 / Real.sqrt (2 * Real.pi)) *
        (∫ r in (27 / 20 : ℝ)..(3 / 2), reflectedKernelAt t r z) :=
      mul_le_mul_of_nonneg_left
        (reflectedKernelAt_integral_lower ht₀ ht₁ hz₀ hz₁) (by positivity)
    _ ≤
      (1 / Real.sqrt (2 * Real.pi * t)) *
        (∫ r in (27 / 20 : ℝ)..(3 / 2), reflectedKernelAt t r z) :=
      mul_le_mul_of_nonneg_right hrecip hI

end OMA.S_mo_307473.Work

end

section

open Set
namespace OMA.S_mo_307473.Work

theorem quarter_boundary_initial_value :
    boundary (1 / 4) variableKernelTime = 1 / 10 := by
  change Real.rpow (1 - 9999 / 10000 : ℝ) (1 / 4) = _
  rw [show (1 - 9999 / 10000 : ℝ) = (1 / 10 : ℝ)^4 by norm_num]
  change (((1 / 10 : ℝ)^4) ^ (1 / 4 : ℝ)) = _
  rw [← Real.rpow_natCast (1 / 10 : ℝ) 4, ← Real.rpow_mul (by norm_num : 0 ≤ (1 / 10 : ℝ))]
  norm_num

theorem quarterTransport_eq_inv_cube {t : ℝ} (ht : t < 1) :
    quarterTransport t = 1 / (4 * boundary (1 / 4) t ^ 3) := by
  have hτ : 0 < 1 - t := sub_pos.mpr ht
  have hpow : Real.rpow (1 - t) (-3 / 4) = (boundary (1 / 4) t ^ 3)⁻¹ := by
    rw [show (-3 / 4 : ℝ) = -(1 / 4 * (3 : ℝ)) by norm_num]
    change (1 - t) ^ (-(1 / 4 * (3 : ℝ))) = (((1 - t) ^ (1 / 4 : ℝ)) ^ (3 : ℕ))⁻¹
    rw [Real.rpow_neg hτ.le, Real.rpow_mul hτ.le, Real.rpow_ofNat]
  unfold quarterTransport
  rw [hpow]
  field_simp

/-- A uniform linear lower estimate supplies both edges with a common amplitude. -/
theorem weighted_edges_of_linear_comparison {u : ℝ → ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hlinear : ∀ t ∈ Ico variableKernelTime 1, ∀ z ∈ Icc 0 (boundary (1 / 4) t / 6),
      d * z ≤ u t (boundary (1 / 4) t - z)) :
    ∃ K > 0,
      (∀ z ∈ Icc 0 (boundary (1 / 4) variableKernelTime / 6),
        K * boundary (1 / 4) variableKernelTime * rationalBarrier (quarterTransport variableKernelTime) z ≤
          u variableKernelTime (boundary (1 / 4) variableKernelTime - z)) ∧
      (∀ t ∈ Ico variableKernelTime 1,
        K * boundary (1 / 4) t * rationalBarrier (quarterTransport t) (boundary (1 / 4) t / 6) ≤
          u t (boundary (1 / 4) t - boundary (1 / 4) t / 6)) := by
  let K := d / 25
  have hK : 0 < K := div_pos hd (by norm_num)
  have ht₀ : variableKernelTime < 1 := by norm_num [variableKernelTime]
  refine ⟨K, hK, ?_, ?_⟩
  · intro z hz
    have ha : quarterTransport variableKernelTime = 250 := by
      rw [quarterTransport_eq_inv_cube ht₀, quarter_boundary_initial_value]
      norm_num
    have hh : rationalBarrier 250 z ≤ 250 * z := by
      have hnum : 0 ≤ 250 * z := mul_nonneg (by norm_num) hz.1
      unfold rationalBarrier
      apply (div_le_iff₀ (by linarith : 0 < 1 + 250 * z)).2
      nlinarith [sq_nonneg (250 * z)]
    apply le_trans _ (hlinear _ ⟨le_rfl, ht₀⟩ z hz)
    rw [ha, quarter_boundary_initial_value]
    calc
      _ ≤ K * (1 / 10) * (250 * z) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = d * z := by dsimp [K]; ring
  · intro t ht
    let q := boundary (1 / 4) t
    have hq : 0 < q := Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _
    have hz : (0 : ℝ) ≤ q / 6 := by positivity
    have ha : 0 < quarterTransport t :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
    have hnum := mul_nonneg ha.le hz
    have hh : rationalBarrier (quarterTransport t) (q / 6) ≤ 1 := by
      unfold rationalBarrier
      rw [div_le_iff₀ (by linarith : 0 < 1 + quarterTransport t * (q / 6))]
      linarith
    calc
      _ ≤ K * q := by
        exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hK.le hq.le)).trans_eq (mul_one _)
      _ ≤ d * (q / 6) := by
        have hprod := mul_nonneg hd.le hq.le
        dsimp [K]
        nlinarith
      _ ≤ _ := hlinear t ht (q / 6) ⟨hz, le_rfl⟩

/-- One uniform fixed-half-line kernel comparison supplies both edges for
the weighted rational barrier, with the same strictly positive amplitude. -/
theorem weighted_edges_of_kernel_comparison {u : ℝ → ℝ → ℝ}
    (hkernel : ∀ t ∈ Ico variableKernelTime 1, ∀ z ∈ Icc 0 (boundary (1 / 4) t / 6),
      variableHalfLineKernelContribution t z ≤ u t (boundary (1 / 4) t - z)) :
    ∃ K > 0,
      (∀ z ∈ Icc 0 (boundary (1 / 4) variableKernelTime / 6),
        K * boundary (1 / 4) variableKernelTime * rationalBarrier (quarterTransport variableKernelTime) z ≤
          u variableKernelTime (boundary (1 / 4) variableKernelTime - z)) ∧
      (∀ t ∈ Ico variableKernelTime 1,
        K * boundary (1 / 4) t * rationalBarrier (quarterTransport t) (boundary (1 / 4) t / 6) ≤
          u t (boundary (1 / 4) t - boundary (1 / 4) t / 6)) := by
  let d := (1 / Real.sqrt (2 * Real.pi)) * ((81 / 200 : ℝ) * Real.exp (-(13 / 10 : ℝ)))
  have hd : 0 < d := by dsimp [d]; positivity
  have hlinear (t : ℝ) (ht : t ∈ Ico variableKernelTime 1)
      (z : ℝ) (hz : z ∈ Icc 0 (boundary (1 / 4) t / 6)) :
      d * z ≤ u t (boundary (1 / 4) t - z) := by
    have hnear : 1 - t ≤ 1 / 10000 := by
      have h := ht.1
      unfold variableKernelTime at h
      linarith
    have hb : boundary (1 / 4) t ≤ 1 / 10 :=
      rpow_quarter_le_one_tenth (sub_nonneg.mpr ht.2.le) hnear
    have hzmax : z ≤ 1 / 60 := by linarith [hz.2]
    exact (variableHalfLineKernelContribution_lower ht.1 ht.2.le hz.1 hzmax).trans
      (hkernel t ht z hz)
  exact weighted_edges_of_linear_comparison hd hlinear

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

/-- An admissible quarter-exponent solution with the stronger terminal slope
lower bound refutes the exact upstream proposition. -/
theorem refute_main_of_quarter_lower_bound
    {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hf : IsInitialData f) (hu : IsHeatSolution (1 / 4) f u)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hlower : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < ε →
      c * Real.rpow (1 - t) (-3 / 4) ≤
        |derivWithin (u t) (Iic (boundary (1 / 4) t)) (boundary (1 / 4) t)|) :
    ¬ (∀ (α : ℝ), 0 < α → α < 1 / 2 →
      ∀ (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsInitialData f → IsHeatSolution α f u →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ →
          |derivWithin (u t) (Iic (boundary α t)) (boundary α t)| ≤
          C * Real.rpow (1 - t) (α - 1 / 2)) := by
  intro hmain
  obtain ⟨C, δ, hC, hδ, hupper⟩ :=
    hmain (1 / 4) (by norm_num) (by norm_num) f u hf hu
  apply no_target_quarter_bound hc hC (lt_min hε hδ)
  intro t ht ht_near
  have hbound := hupper t ht (ht_near.trans_le (min_le_right ε δ))
  rw [show (1 / 4 : ℝ) - 1 / 2 = -1 / 4 by norm_num] at hbound
  exact (hlower t ht (ht_near.trans_le (min_le_left ε δ))).trans hbound

end OMA.S_mo_307473.Work

end

section

/-!
# Reflection of the one-sided boundary derivative

For `U(z) = u(b-z)`, the right derivative of `U` at `z=0` is the negative
of the left derivative of `u` at `x=b`.

The derivative of `z ↦ b-z` is proved by rewriting it as
`z ↦ (-1)*z + b`, using `derivWithin_const_mul`, `derivWithin_add_const`,
and `derivWithin_id`.
-/

namespace OMA.S_mo_307473.Work

theorem derivWithin_reflection_eq_neg
    (f : ℝ → ℝ) (b : ℝ)
    (hf : DifferentiableWithinAt ℝ f (Set.Iic b) b) :
    derivWithin (fun z : ℝ => f (b - z)) (Set.Ici 0) 0 =
      -derivWithin f (Set.Iic b) b := by
  have hidDiff :
      DifferentiableWithinAt ℝ (fun z : ℝ => z) (Set.Ici 0) 0 :=
    differentiableWithinAt_id
  have hh :
      DifferentiableWithinAt ℝ (fun z : ℝ => b - z)
        (Set.Ici 0) 0 :=
    hidDiff.const_sub b
  have hmaps :
      Set.MapsTo (fun z : ℝ => b - z) (Set.Ici 0) (Set.Iic b) := by
    intro z hz
    simp only [Set.mem_Ici, Set.mem_Iic] at *
    linarith
  have hchain :
      derivWithin (fun z : ℝ => f (b - z)) (Set.Ici 0) 0 =
        derivWithin f (Set.Iic b) b *
          derivWithin (fun z : ℝ => b - z) (Set.Ici 0) 0 := by
    have hcomp := derivWithin_comp_of_eq
      (x := 0) (y := b) hf hh hmaps (by simp)
    simpa [Function.comp_def] using hcomp
  have hreflect :
      derivWithin (fun z : ℝ => b - z) (Set.Ici 0) 0 = -1 := by
    have hfun :
        (fun z : ℝ => b - z) =
          (fun z : ℝ => (-1) * z + b) := by
      funext z
      ring
    rw [hfun, derivWithin_add_const]
    rw [derivWithin_const_mul (-1) hidDiff]
    have hid : derivWithin (fun z : ℝ => z) (Set.Ici 0) 0 = 1 :=
      derivWithin_id 0 (Set.Ici 0) (uniqueDiffWithinAt_Ici 0)
    rw [hid]
    ring
  rw [hchain, hreflect]
  ring

theorem abs_derivWithin_reflection_eq
    (f : ℝ → ℝ) (b : ℝ)
    (hf : DifferentiableWithinAt ℝ f (Set.Iic b) b) :
    |derivWithin (fun z : ℝ => f (b - z)) (Set.Ici 0) 0| =
      |derivWithin f (Set.Iic b) b| := by
  rw [derivWithin_reflection_eq_neg f b hf]
  simp

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- A local rational barrier implies the required boundary slope. -/
theorem boundary_slope_of_rational_comparison
    {v : ℝ → ℝ} {b K a r : ℝ}
    (hv : DifferentiableWithinAt ℝ v (Iic b) b)
    (hzero : v b = 0) (hr : 0 < r)
    (hcomparison : ∀ z ∈ Icc (0 : ℝ) r, K * (a * z / (1 + a * z)) ≤ v (b - z)) :
    K * a ≤ |derivWithin v (Iic b) b| := by
  let U := fun z : ℝ => v (b - z)
  let H := fun z : ℝ => K * (a * z / (1 + a * z))
  have hU : DifferentiableWithinAt ℝ U (Ici 0) 0 := by
    have hmaps : MapsTo (fun z : ℝ => b - z) (Ici 0) (Iic b) := by
      intro z hz
      exact sub_le_self b hz
    have hreflect : DifferentiableWithinAt ℝ (fun z : ℝ => b - z) (Ici 0) 0 :=
      differentiableWithinAt_id.const_sub b
    have hvb : DifferentiableWithinAt ℝ v (Iic b) (b - 0) := by simpa using hv
    exact hvb.comp 0 hreflect hmaps
  have ha : HasDerivAt (fun z : ℝ => a * z) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
  have hH : HasDerivAt H (K * a) 0 := by
    simpa [H] using ((ha.div (ha.const_add 1) (by simp)).const_mul K)
  have hmin : IsLocalMinOn (U - H) (Ici 0) 0 := by
    show ∀ᶠ z in 𝓝[Ici (0 : ℝ)] 0, (U - H) 0 ≤ (U - H) z
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with z hz hzr
    have h := hcomparison z ⟨hz, hzr.le⟩
    simpa [U, H, hzero, sub_nonneg] using h
  have hdir : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    have hnear : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), z ∈ Ici (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (mem_Ioi.mp hz).le
    exact hnear.frequently
  have hnonneg : 0 ≤ derivWithin (U - H) (Ici 0) 0 := by
    simpa only [fderivWithin_derivWithin] using hmin.fderivWithin_nonneg hdir
  have hdiff := (hU.hasDerivWithinAt.sub hH.hasDerivWithinAt).derivWithin
    (uniqueDiffWithinAt_Ici 0)
  rw [hdiff] at hnonneg
  have hbound := (sub_nonneg.mp hnonneg).trans (le_abs_self _)
  exact hbound.trans_eq (abs_derivWithin_reflection_eq v b hv)

/-- Pointwise comparison with the quarter-exponent barrier suffices for the
exact upstream disproof proposition. -/
theorem refute_main_of_quarter_barrier_comparison
    {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hf : IsInitialData f) (hu : IsHeatSolution (1 / 4) f u)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hcomparison : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < ε →
      ∀ z ∈ Icc (0 : ℝ) (boundary (1 / 4) t / 6),
        K * (((1 / 4) * Real.rpow (1 - t) (-3 / 4)) * z /
          (1 + ((1 / 4) * Real.rpow (1 - t) (-3 / 4)) * z)) ≤
          u t (boundary (1 / 4) t - z)) :
    ¬ (∀ (α : ℝ), 0 < α → α < 1 / 2 →
      ∀ (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsInitialData f → IsHeatSolution α f u →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ →
          |derivWithin (u t) (Iic (boundary α t)) (boundary α t)| ≤
          C * Real.rpow (1 - t) (α - 1 / 2)) := by
  apply refute_main_of_quarter_lower_bound hf hu (c := K / 4) (by positivity) hε
  intro t ht htε
  have hr : 0 < boundary (1 / 4) t / 6 := by
    apply div_pos _ (by norm_num)
    exact Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _
  have hbound := boundary_slope_of_rational_comparison (hu.2.2.2.2.2.1 t ht)
    (hu.2.2.2.2.1 t ⟨ht.1.le, ht.2⟩) hr (hcomparison t ht htε)
  convert hbound using 1
  ring

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

/-- The moving-strip maximum principle supplies the pointwise comparison
needed by the boundary-gradient argument. -/
theorem refute_main_of_quarter_strip
    {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hf : IsInitialData f) (hu : IsHeatSolution (1 / 4) f u)
    {K t₀ M : ℝ} (hK : 0 < K) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ < 1) (hM : 0 ≤ M)
    (hstrip :
      let r := fun t => boundary (1 / 4) t / 6
      let a := fun t => (1 / 4) * Real.rpow (1 - t) (-3 / 4)
      let W := fun t z => u t (boundary (1 / 4) t - z) -
        K * (a t * z / (1 + a t * z))
      (∀ s ∈ Ioo t₀ 1, ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2)
        (movingStrip r t₀ s)) ∧
      (∀ t ∈ Ico t₀ 1, ∀ z ∈ Icc 0 (r t), -M ≤ W t z) ∧
      (∀ z ∈ Icc 0 (r t₀), 0 ≤ W t₀ z) ∧
      (∀ t ∈ Ico t₀ 1, 0 ≤ W t (r t)) ∧
      (∀ t ∈ Ioo t₀ 1, ∀ z ∈ Ioo 0 (r t),
        0 ≤ parabolicOperator W (fun _ _ => 1 / 2) (fun t _ => -a t) t z) ∧
      (∀ t ∈ Ioo t₀ 1, ∀ z ∈ Ioo 0 (r t),
        DifferentiableAt ℝ (fun s => W s z) t)) :
    ¬ (∀ (α : ℝ), 0 < α → α < 1 / 2 →
      ∀ (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsInitialData f → IsHeatSolution α f u →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ →
          |derivWithin (u t) (Iic (boundary α t)) (boundary α t)| ≤
          C * Real.rpow (1 - t) (α - 1 / 2)) := by
  let r := fun t => boundary (1 / 4) t / 6
  let a := fun t => (1 / 4) * Real.rpow (1 - t) (-3 / 4)
  let W := fun t z => u t (boundary (1 / 4) t - z) -
    K * (a t * z / (1 + a t * z))
  obtain ⟨hcont, hbound, hbottom, hright, hP, htime⟩ := hstrip
  have hr : Continuous r := by
    exact ((Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).comp
      (continuous_const.sub continuous_id)).div_const 6
  have hrpos {t : ℝ} (ht : t < 1) : 0 < r t :=
    div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) _) (by norm_num)
  have hleft {t : ℝ} (ht : t ∈ Ico t₀ 1) : 0 ≤ W t 0 := by
    have hu0 := hu.2.2.2.2.1 t ⟨ht₀.trans ht.1, ht.2⟩
    simp only [W, mul_zero, zero_div, sub_zero, hu0, le_refl]
  apply refute_main_of_quarter_barrier_comparison hf hu hK (sub_pos.mpr ht₁)
  intro t ht htnear z hz
  have ht₀t : t₀ < t := by linarith
  have htI : t ∈ Ico t₀ 1 := ⟨ht₀t.le, ht.2⟩
  apply sub_nonneg.mp
  change 0 ≤ W t z
  by_cases hz0 : z = 0
  · exact hz0 ▸ hleft htI
  by_cases hzr : z = r t
  · exact hzr ▸ hright t htI
  let T := (t + 1) / 2
  have htT : t < T := by dsimp [T]; linarith [ht.2]
  have hT : T < 1 := by dsimp [T]; linarith [ht.2]
  have hsub {s : ℝ} (hs : s ∈ Icc t₀ T) : s ∈ Ico t₀ 1 :=
    ⟨hs.1, hs.2.trans_lt hT⟩
  have hsub' {s : ℝ} (hs : s ∈ Ioo t₀ T) : s ∈ Ioo t₀ 1 :=
    ⟨hs.1, hs.2.trans hT⟩
  exact movingStrip_minimum hr (fun _ hs => hrpos (hsub hs).2) hM W
    (fun _ _ => 1 / 2) (fun s _ => -a s)
    (fun s hs => hcont s (hsub' hs))
    (fun s hs => hbound s (hsub hs)) hbottom
    (fun _ hs => hleft (hsub hs)) (fun s hs => hright s (hsub hs))
    (fun _ _ _ _ => by norm_num)
    (fun s hs => hP s (hsub' hs)) (fun s hs => htime s (hsub' hs))
    t ⟨ht₀t, htT⟩ z ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), lt_of_le_of_ne hz.2 hzr⟩

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- Only the initial and outer-edge comparisons are needed in addition to
a classical solution. The interior barrier inequality is derived here. -/
theorem refute_main_of_quarter_edge_comparison
    {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hf : IsInitialData f) (hu : IsHeatSolution (1 / 4) f u)
    {K : ℝ} (hK : 0 < K)
    (hbottom : ∀ z ∈ Icc (0 : ℝ) (boundary (1 / 4) (9999 / 10000) / 6),
      K * rationalBarrier (quarterTransport (9999 / 10000)) z ≤
        u (9999 / 10000) (boundary (1 / 4) (9999 / 10000) - z))
    (houter : ∀ t ∈ Ico (9999 / 10000 : ℝ) 1,
      K * rationalBarrier (quarterTransport t) (boundary (1 / 4) t / 6) ≤
        u t (boundary (1 / 4) t - boundary (1 / 4) t / 6)) :
    ¬ (∀ (α : ℝ), 0 < α → α < 1 / 2 →
      ∀ (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsInitialData f → IsHeatSolution α f u →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ →
          |derivWithin (u t) (Iic (boundary α t)) (boundary α t)| ≤
          C * Real.rpow (1 - t) (α - 1 / 2)) := by
  let t₀ : ℝ := 9999 / 10000
  let b := boundary (1 / 4)
  let r := fun t => b t / 6
  let a := quarterTransport
  let U := fun t z => u t (b t - z)
  let H := fun t z => rationalBarrier (a t) z
  let W := fun t z => U t z - K * H t z
  obtain ⟨M, hM, hbound⟩ := hu.2.2.1
  have hb : Continuous b :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).comp
      (continuous_const.sub continuous_id)
  have ht₀ : 0 ≤ t₀ := by norm_num [t₀]
  have ht₀pos : 0 < t₀ := by norm_num [t₀]
  have hapos {t : ℝ} (ht : t < 1) : 0 < a t :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)
  have hden {t z : ℝ} (ht : t < 1) (hz : 0 ≤ z) : 1 + a t * z ≠ 0 := by
    have ha := hapos ht
    positivity
  have hpde (t : ℝ) (ht : t ∈ Ioo t₀ 1) (z : ℝ) (hz : z ∈ Ioo 0 (r t)) :
      0 ≤ parabolicOperator W (fun _ _ => 1 / 2) (fun s _ => -a s) t z ∧
        DifferentiableAt ℝ (fun s => W s z) t := by
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht₀pos.trans ht.1, ht.2⟩
    have huP := flat_heat_equation (by norm_num) hu ht' hz.1 (quarter_boundary_hasDerivAt ht.2)
    change DifferentiableAt ℝ (fun s => U s z) t ∧
      deriv (fun s => U s z) t = (1 / 2) * deriv (deriv (U t)) z + a t * deriv (U t) z at huP
    have hhP := quarter_rational_subsolution ht.2 (by dsimp [t₀] at ht; linarith [ht.1])
      hz.1.le hz.2.le
    change deriv (fun s => H s z) t - (1 / 2) * deriv (deriv (H t)) z -
      a t * deriv (H t) z ≤ 0 at hhP
    have hhTime := (rationalBarrier_hasDerivAt_time (quarterTransport_hasDerivAt ht.2)
      (hden ht.2 hz.1.le)).differentiableAt
    have hUspace (y : ℝ) (hy : 0 < y) : ContDiffAt ℝ 2 (U t) y := by
      let p := (t, b t - y)
      have hp : p ∈ interior (1 / 4) := ⟨ht'.1, ht'.2, sub_lt_self _ hy⟩
      have ho : IsOpen (interior (1 / 4)) := by
        convert ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage
          (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
          (isOpen_lt continuous_snd (hb.comp continuous_fst)) using 1
        ext q
        simp [interior, b, and_assoc]
      have hpath : ContDiffAt ℝ 2 (fun x : ℝ => (t, b t - x)) y := by fun_prop
      change ContDiffAt ℝ 2 ((fun q : ℝ × ℝ => u q.1 q.2) ∘
        (fun x : ℝ => (t, b t - x))) y
      exact ((hu.2.1 p hp).contDiffAt (ho.mem_nhds hp)).comp y hpath
    have hspace : deriv (W t) =ᶠ[𝓝 z]
        (fun y => deriv (U t) y - K * deriv (H t) y) := by
      filter_upwards [Ioi_mem_nhds hz.1] with y hy
      have hUy := (hUspace y hy).differentiableAt (by norm_num)
      have hHy := (rationalBarrier_hasDerivAt_space (hden ht.2 hy.le)).differentiableAt
      change deriv (fun x => U t x - K * H t x) y = _
      have hEq : deriv (fun x => U t x - K * H t x) y =
          deriv (U t) y - deriv (fun x => K * H t x) y :=
        deriv_sub hUy (hHy.const_mul K)
      rw [hEq, deriv_const_mul_field]
    have hUd : DifferentiableAt ℝ (deriv (U t)) z :=
      ((hUspace z hz.1).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hHd := (rationalBarrier_hasDerivAt_second_space (hden ht.2 hz.1.le)).differentiableAt
    have hspace₂ : deriv (deriv (W t)) z = deriv (deriv (U t)) z -
        K * deriv (deriv (H t)) z := by
      have hEq : deriv (fun y => deriv (U t) y - K * deriv (H t) y) z =
          deriv (deriv (U t)) z - deriv (fun y => K * deriv (H t) y) z :=
        deriv_sub hUd (hHd.const_mul K)
      rw [hspace.deriv_eq, hEq, deriv_const_mul_field]
    refine ⟨?_, huP.1.sub (hhTime.const_mul K)⟩
    unfold parabolicOperator
    change 0 ≤ deriv (fun s => U s z - K * H s z) t -
      (1 / 2) * deriv (deriv (W t)) z + (-a t) * deriv (W t) z
    have hEq : deriv (fun s => U s z - K * H s z) t =
        deriv (fun s => U s z) t - deriv (fun s => K * H s z) t :=
      deriv_sub huP.1 (hhTime.const_mul K)
    rw [hEq, deriv_const_mul_field, hspace₂,
      hspace.self_of_nhds, huP.2]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hK.le hhP]
  apply refute_main_of_quarter_strip hf hu hK ht₀ (by norm_num [t₀])
    (M := M + K) (by positivity)
  change (∀ s ∈ Ioo t₀ 1, ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2)
    (movingStrip r t₀ s)) ∧ _
  refine ⟨?_, ?_, ?_, ?_, fun t ht z hz => (hpde t ht z hz).1,
    fun t ht z hz => (hpde t ht z hz).2⟩
  · intro s hs
    let D := movingStrip r t₀ s
    have hmap : Continuous (fun p : ℝ × ℝ => (p.1, b p.1 - p.2)) :=
      continuous_fst.prodMk ((hb.comp continuous_fst).sub continuous_snd)
    have hucont : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) D :=
      hu.1.comp hmap.continuousOn (fun p hp =>
        ⟨ht₀.trans hp.1.1, hp.1.2.trans_lt hs.2, sub_le_self _ hp.2.1⟩)
    have haCont : ContinuousOn (fun p : ℝ × ℝ => a p.1) D := by
      intro p hp
      exact (((quarterTransport_hasDerivAt (hp.1.2.trans_lt hs.2)).continuousAt).comp
        continuous_fst.continuousAt).continuousWithinAt
    have hnum : ContinuousOn (fun p : ℝ × ℝ => a p.1 * p.2) D :=
      haCont.mul continuous_snd.continuousOn
    have hhcont : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) D :=
      hnum.div₀ (continuousOn_const.add hnum)
        (fun p hp => hden (hp.1.2.trans_lt hs.2) hp.2.1)
    exact hucont.sub (continuousOn_const.mul hhcont)
  · intro t ht z hz
    have hp : (t, b t - z) ∈ parabolicDomain (1 / 4) :=
      ⟨ht₀.trans ht.1, ht.2, sub_le_self _ hz.1⟩
    have hU : -M ≤ U t z := (abs_le.mp (hbound _ hp)).1
    have ha := hapos ht.2
    have hdenpos : 0 < 1 + a t * z :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hz.1)
    have hH : H t z ≤ 1 := by
      change a t * z / (1 + a t * z) ≤ 1
      apply (div_le_iff₀ hdenpos).2
      linarith
    change -(M + K) ≤ U t z - K * H t z
    linarith [mul_le_mul_of_nonneg_left hH hK.le]
  · intro z hz
    exact sub_nonneg.mpr (hbottom z hz)
  · intro t ht
    exact sub_nonneg.mpr (houter t ht)

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- A decreasing time weight preserves the strip comparison for the explicit
quarter-exponent barrier, with numerical parameters fixed as in the kernel bound. -/
theorem weighted_quarter_comparison {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsHeatSolution (1 / 4) f u) {K : ℝ} (hK : 0 < K)
    (hbottom : ∀ z ∈ Icc 0 (boundary (1 / 4) (9999 / 10000) / 6),
      K * boundary (1 / 4) (9999 / 10000) *
          rationalBarrier (quarterTransport (9999 / 10000)) z ≤
        u (9999 / 10000) (boundary (1 / 4) (9999 / 10000) - z))
    (houter : ∀ t ∈ Ico (9999 / 10000 : ℝ) 1,
      K * boundary (1 / 4) t *
          rationalBarrier (quarterTransport t) (boundary (1 / 4) t / 6) ≤
        u t (boundary (1 / 4) t - boundary (1 / 4) t / 6)) :
    ∀ t ∈ Ioo (9999 / 10000 : ℝ) 1, ∀ z ∈ Icc 0 (boundary (1 / 4) t / 6),
      K * boundary (1 / 4) t * rationalBarrier (quarterTransport t) z ≤
        u t (boundary (1 / 4) t - z) := by
  let t₀ : ℝ := 9999 / 10000
  let b := boundary (1 / 4)
  let r := fun t => b t / 6
  let a := quarterTransport
  let U := fun t z => u t (b t - z)
  let H := fun t z => rationalBarrier (a t) z
  let k := fun t => K * b t
  let W := fun t z => U t z - k t * H t z
  obtain ⟨M, hM, hbound⟩ := hu.2.2.1
  have hb : Continuous b :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).comp
      (continuous_const.sub continuous_id)
  have ht₀ : 0 ≤ t₀ := by norm_num [t₀]
  have ht₀pos : 0 < t₀ := by norm_num [t₀]
  have hapos {t : ℝ} (ht : t < 1) : 0 < a t :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)
  have hden {t z : ℝ} (ht : t < 1) (hz : 0 ≤ z) : 1 + a t * z ≠ 0 := by
    have ha := hapos ht
    positivity
  have hqpos {t : ℝ} (ht : t < 1) : 0 < b t :=
    Real.rpow_pos_of_pos (sub_pos.mpr ht) _
  have hkpos {t : ℝ} (ht : t < 1) : 0 < k t := mul_pos hK (hqpos ht)
  have hr : Continuous r := hb.div_const 6
  have hleft {t : ℝ} (ht : t ∈ Ico t₀ 1) : 0 ≤ W t 0 := by
    have hu0 := hu.2.2.2.2.1 t ⟨ht₀.trans ht.1, ht.2⟩
    simp only [W, U, H, rationalBarrier, mul_zero, zero_div, sub_zero, b, hu0, le_refl]
  have hpde (t : ℝ) (ht : t ∈ Ioo t₀ 1) (z : ℝ) (hz : z ∈ Ioo 0 (r t)) :
      0 ≤ parabolicOperator W (fun _ _ => 1 / 2) (fun s _ => -a s) t z ∧
        DifferentiableAt ℝ (fun s => W s z) t := by
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht₀pos.trans ht.1, ht.2⟩
    have huP := flat_heat_equation (by norm_num) hu ht' hz.1 (quarter_boundary_hasDerivAt ht.2)
    change DifferentiableAt ℝ (fun s => U s z) t ∧
      deriv (fun s => U s z) t = (1 / 2) * deriv (deriv (U t)) z + a t * deriv (U t) z at huP
    have hhP := quarter_rational_subsolution ht.2 (by dsimp [t₀] at ht; linarith [ht.1])
      hz.1.le hz.2.le
    change deriv (fun s => H s z) t - (1 / 2) * deriv (deriv (H t)) z -
      a t * deriv (H t) z ≤ 0 at hhP
    have hhTime : DifferentiableAt ℝ (fun s => H s z) t :=
      (rationalBarrier_hasDerivAt_time (quarterTransport_hasDerivAt ht.2)
        (hden ht.2 hz.1.le)).differentiableAt
    have hkTime : HasDerivAt k (K * -a t) t :=
      (quarter_boundary_hasDerivAt ht.2).const_mul K
    have hhval : 0 ≤ H t z := by
      have ha := hapos ht.2
      have hnum := mul_nonneg ha.le hz.1.le
      exact div_nonneg hnum (by linarith)
    have hprodTime : deriv (fun s => k s * H s z) t =
        (K * -a t) * H t z + k t * deriv (fun s => H s z) t :=
      (hkTime.mul hhTime.hasDerivAt).deriv
    have hUspace (y : ℝ) (hy : 0 < y) : ContDiffAt ℝ 2 (U t) y := by
      let p := (t, b t - y)
      have hp : p ∈ interior (1 / 4) := ⟨ht'.1, ht'.2, sub_lt_self _ hy⟩
      have ho : IsOpen (interior (1 / 4)) := by
        convert ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage
          (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
          (isOpen_lt continuous_snd (hb.comp continuous_fst)) using 1
        ext q
        simp [interior, b, and_assoc]
      have hpath : ContDiffAt ℝ 2 (fun x : ℝ => (t, b t - x)) y := by fun_prop
      change ContDiffAt ℝ 2 ((fun q : ℝ × ℝ => u q.1 q.2) ∘
        (fun x : ℝ => (t, b t - x))) y
      exact ((hu.2.1 p hp).contDiffAt (ho.mem_nhds hp)).comp y hpath
    have hspace : deriv (W t) =ᶠ[𝓝 z]
        (fun y => deriv (U t) y - (k t) * deriv (H t) y) := by
      filter_upwards [Ioi_mem_nhds hz.1] with y hy
      have hUy := (hUspace y hy).differentiableAt (by norm_num)
      have hHy := (rationalBarrier_hasDerivAt_space (hden ht.2 hy.le)).differentiableAt
      change deriv (fun x => U t x - (k t) * H t x) y = _
      have hEq : deriv (fun x => U t x - (k t) * H t x) y =
          deriv (U t) y - deriv (fun x => (k t) * H t x) y :=
        deriv_sub hUy (hHy.const_mul (k t))
      rw [hEq, deriv_const_mul_field]
    have hUd : DifferentiableAt ℝ (deriv (U t)) z :=
      ((hUspace z hz.1).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hHd := (rationalBarrier_hasDerivAt_second_space (hden ht.2 hz.1.le)).differentiableAt
    have hspace₂ : deriv (deriv (W t)) z = deriv (deriv (U t)) z -
        (k t) * deriv (deriv (H t)) z := by
      have hEq : deriv (fun y => deriv (U t) y - (k t) * deriv (H t) y) z =
          deriv (deriv (U t)) z - deriv (fun y => (k t) * deriv (H t) y) z :=
        deriv_sub hUd (hHd.const_mul (k t))
      rw [hspace.deriv_eq, hEq, deriv_const_mul_field]
    refine ⟨?_, huP.1.sub (hkTime.differentiableAt.mul hhTime)⟩
    unfold parabolicOperator
    change 0 ≤ deriv (fun s => U s z - k s * H s z) t -
      (1 / 2) * deriv (deriv (W t)) z + (-a t) * deriv (W t) z
    have hEq : deriv (fun s => U s z - k s * H s z) t =
        deriv (fun s => U s z) t - deriv (fun s => k s * H s z) t :=
      deriv_sub huP.1 (hkTime.differentiableAt.mul hhTime)
    rw [hEq, hprodTime, hspace₂,
      hspace.self_of_nhds, huP.2]
    have hka : K * -a t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le (neg_nonpos.mpr (hapos ht.2).le)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (hkpos ht.2).le hhP,
      mul_nonpos_of_nonpos_of_nonneg hka hhval]
  have hcont (s : ℝ) (hs : s ∈ Ioo t₀ 1) :
      ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (movingStrip r t₀ s) := by
    let D := movingStrip r t₀ s
    have hmap : Continuous (fun p : ℝ × ℝ => (p.1, b p.1 - p.2)) :=
      continuous_fst.prodMk ((hb.comp continuous_fst).sub continuous_snd)
    have hucont : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) D :=
      hu.1.comp hmap.continuousOn (fun p hp =>
        ⟨ht₀.trans hp.1.1, hp.1.2.trans_lt hs.2, sub_le_self _ hp.2.1⟩)
    have haCont : ContinuousOn (fun p : ℝ × ℝ => a p.1) D := by
      intro p hp
      exact (((quarterTransport_hasDerivAt (hp.1.2.trans_lt hs.2)).continuousAt).comp
        continuous_fst.continuousAt).continuousWithinAt
    have hnum : ContinuousOn (fun p : ℝ × ℝ => a p.1 * p.2) D :=
      haCont.mul continuous_snd.continuousOn
    have hhcont : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) D :=
      hnum.div₀ (continuousOn_const.add hnum)
        (fun p hp => hden (hp.1.2.trans_lt hs.2) hp.2.1)
    exact hucont.sub (((hb.const_mul K).comp continuous_fst).continuousOn.mul hhcont)
  have hWbound (t : ℝ) (ht : t ∈ Ico t₀ 1) (z : ℝ) (hz : z ∈ Icc 0 (r t)) :
      -(M + K) ≤ W t z := by
    have hp : (t, b t - z) ∈ parabolicDomain (1 / 4) :=
      ⟨ht₀.trans ht.1, ht.2, sub_le_self _ hz.1⟩
    have hU : -M ≤ U t z := (abs_le.mp (hbound _ hp)).1
    have ha := hapos ht.2
    have hdenpos : 0 < 1 + a t * z :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hz.1)
    have hH : H t z ≤ 1 := by
      change a t * z / (1 + a t * z) ≤ 1
      apply (div_le_iff₀ hdenpos).2
      linarith
    have hqle : b t ≤ 1 := by
      have h := Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le)
        (show 1 - t ≤ 1 by linarith [ht₀.trans ht.1]) (by norm_num : 0 ≤ (1 / 4 : ℝ))
      simpa [b, boundary] using h
    have hkle : k t ≤ K := by
      exact mul_le_of_le_one_right hK.le hqle
    change -(M + K) ≤ U t z - k t * H t z
    linarith [mul_le_mul_of_nonneg_left hH (hkpos ht.2).le]
  intro t ht z hz
  have htI : t ∈ Ico t₀ 1 := ⟨ht.1.le, ht.2⟩
  apply sub_nonneg.mp
  change 0 ≤ W t z
  by_cases hz0 : z = 0
  · exact hz0 ▸ hleft htI
  by_cases hzr : z = r t
  · subst z
    exact sub_nonneg.mpr (houter _ htI)
  let T := (t + 1) / 2
  have htT : t < T := by dsimp [T]; linarith [ht.2]
  have hT : T < 1 := by dsimp [T]; linarith [ht.2]
  have hsub {s : ℝ} (hs : s ∈ Icc t₀ T) : s ∈ Ico t₀ 1 :=
    ⟨hs.1, hs.2.trans_lt hT⟩
  have hsub' {s : ℝ} (hs : s ∈ Ioo t₀ T) : s ∈ Ioo t₀ 1 :=
    ⟨hs.1, hs.2.trans hT⟩
  exact movingStrip_minimum hr
    (fun s hs => div_pos (hqpos (hsub hs).2) (by norm_num))
    (show 0 ≤ M + K by positivity) W (fun _ _ => 1 / 2) (fun s _ => -a s)
    (fun s hs => hcont s (hsub' hs))
    (fun s hs => hWbound s (hsub hs)) (fun y hy => sub_nonneg.mpr (hbottom y hy))
    (fun _ hs => hleft (hsub hs)) (fun s hs => sub_nonneg.mpr (houter s (hsub hs)))
    (fun _ _ _ _ => by norm_num)
    (fun s hs x hx => (hpde s (hsub' hs) x hx).1)
    (fun s hs x hx => (hpde s (hsub' hs) x hx).2)
    t ⟨ht.1, htT⟩ z ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), lt_of_le_of_ne hz.2 hzr⟩

end OMA.S_mo_307473.Work

end

section

open Set
namespace OMA.S_mo_307473.Work

private theorem weighted_slope_coefficient_WeightedQuarterGradient {t K : ℝ} (ht : t < 1) :
    K * boundary (1 / 4) t * quarterTransport t =
      (K / 4) * Real.rpow (1 - t) (-1 / 2) := by
  change K * (1 - t) ^ (1 / 4 : ℝ) *
    ((1 / 4) * (1 - t) ^ (-3 / 4 : ℝ)) =
    (K / 4) * (1 - t) ^ (-1 / 2 : ℝ)
  rw [show (-1 / 2 : ℝ) = (1 / 4 : ℝ) + (-3 / 4 : ℝ) by norm_num,
    Real.rpow_add (sub_pos.mpr ht)]
  ring

/-- The weighted barrier gives the stronger explicit gradient bound once a
linear pointwise comparison has been proved for the classical solution. -/
theorem weighted_gradient_of_linear_comparison {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsHeatSolution (1 / 4) f u) {d : ℝ} (hd : 0 < d)
    (hlinear : ∀ t ∈ Ico variableKernelTime 1, ∀ z ∈ Icc 0 (boundary (1 / 4) t / 6),
      d * z ≤ u t (boundary (1 / 4) t - z)) :
    ∃ c > 0, ∀ t ∈ Ioo variableKernelTime 1,
      c * Real.rpow (1 - t) (-1 / 2) ≤
        |derivWithin (u t) (Iic (boundary (1 / 4) t)) (boundary (1 / 4) t)| := by
  obtain ⟨K, hK, hbottom, houter⟩ := weighted_edges_of_linear_comparison hd hlinear
  refine ⟨K / 4, by positivity, ?_⟩
  intro t ht
  have ht₀ : 0 < variableKernelTime := variableKernelTime_pos
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht₀.trans ht.1, ht.2⟩
  have hr : 0 < boundary (1 / 4) t / 6 :=
    div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _) (by norm_num)
  have hbound := boundary_slope_of_rational_comparison (hu.2.2.2.2.2.1 t ht')
    (hu.2.2.2.2.1 t ⟨ht'.1.le, ht'.2⟩) hr
    (weighted_quarter_comparison hu hK hbottom houter t ht)
  rwa [← weighted_slope_coefficient_WeightedQuarterGradient ht.2 (K := K)]

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- Compare a nonnegative moving-boundary solution with the explicit
Dirichlet solution on the fixed interval [b(t)-π,b(t)]. -/
theorem sineComparator_le_moving {u : ℝ → ℝ → ℝ}
    (hu : IsHeatSolution (1 / 4) transitionDatum u)
    (hnonneg : ∀ p ∈ parabolicDomain (1 / 4), 0 ≤ u p.1 p.2)
    {t z : ℝ} (ht : t ∈ Ico variableKernelTime 1) (hz : z ∈ Ioo (0 : ℝ) Real.pi) :
    sineComparator t z ≤ u t (boundary (1 / 4) t - z) := by
  let b := boundary (1 / 4)
  let c := b t
  let U := fun s y => u s (c - y)
  let W := fun s y => U s y - sineComparator s y
  let r := fun _ : ℝ => Real.pi
  have htpos : 0 < t := variableKernelTime_pos.trans_le ht.1
  have hc : c ≤ 1 / 10 := by
    have h := ht.1
    unfold variableKernelTime at h
    exact rpow_quarter_le_one_tenth (sub_nonneg.mpr ht.2.le) (by linarith)
  have hb : Continuous b :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).comp
      (continuous_const.sub continuous_id)
  have ho : IsOpen (interior (1 / 4)) := by
    convert ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage
      (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
      (isOpen_lt continuous_snd (hb.comp continuous_fst)) using 1
    ext q
    simp [interior, b, and_assoc]
  have hc_le (s : ℝ) (hs : s ≤ t) : c ≤ b s :=
    Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le) (by linarith) (by norm_num)
  have hdomain (s : ℝ) (hs : s ∈ Icc 0 t) (y : ℝ) (hy : 0 ≤ y) :
      (s, c - y) ∈ parabolicDomain (1 / 4) :=
    ⟨hs.1, hs.2.trans_lt ht.2, (sub_le_self _ hy).trans (hc_le s hs.2)⟩
  have hcont (T : ℝ) (hT : T ≤ t) : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2)
      (movingStrip r 0 T) := by
    have hm : Continuous (fun p : ℝ × ℝ => (p.1, c - p.2)) :=
      continuous_fst.prodMk (continuous_const.sub continuous_snd)
    have hucont : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (movingStrip r 0 T) :=
      hu.1.comp hm.continuousOn (fun p hp => hdomain p.1 ⟨hp.1.1, hp.1.2.trans hT⟩ p.2 hp.2.1)
    exact hucont.sub sineComparator_contDiff.continuous.continuousOn
  obtain ⟨M, hM, hbound⟩ := hu.2.2.1
  have hWbound (s : ℝ) (hs : s ∈ Icc 0 t) (y : ℝ) (hy : y ∈ Icc 0 (r s)) :
      -(M + 2) ≤ W s y := by
    have hbnd := (abs_le.mp (hbound _ (hdomain s hs y hy.1))).1
    have hE₁ : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have hE₂ : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have h₁ := mul_le_mul_of_nonneg_left (Real.sin_le_one y) (Real.exp_pos (-s / 2)).le
    have h₂ := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (2 * y)) (Real.exp_pos (-2 * s)).le
    change -(M + 2) ≤ u s (c - y) - sineComparator s y
    unfold sineComparator
    linarith
  have hbottom (y : ℝ) (hy : y ∈ Icc 0 (r 0)) : 0 ≤ W 0 y := by
    apply sub_nonneg.mpr
    change sineComparator 0 y ≤ u 0 (c - y)
    rw [hu.2.2.2.1 _ (by linarith [hy.1])]
    exact sineComparator_initial_le hc hy.1
  have hP (s : ℝ) (hs : s ∈ Ioo 0 t) (y : ℝ) (hy : y ∈ Ioo 0 (r s)) :
      0 ≤ parabolicOperator W (fun _ _ => 1 / 2) (fun _ _ => 0) s y ∧
      DifferentiableAt ℝ (fun e => W e y) s := by
    have hp {x : ℝ} (hx : 0 < x) : (s,c - x) ∈ interior (1 / 4) :=
      ⟨hs.1, hs.2.trans ht.2, (sub_lt_self _ hx).trans_le (hc_le _ hs.2.le)⟩
    have hUtime : DifferentiableAt ℝ (fun e => U e y) s := by
      have hcd := (hu.2.1 _ (hp hy.1)).contDiffAt (ho.mem_nhds (hp hy.1))
      have hpath : DifferentiableAt ℝ (fun e : ℝ => (e,c - y)) s := by fun_prop
      exact (hcd.differentiableAt (by norm_num)).comp s hpath
    have hUspace {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 (U s) x := by
      change ContDiffAt ℝ 2 ((fun q : ℝ × ℝ => u q.1 q.2) ∘ (fun e : ℝ => (s,c - e))) x
      exact ((hu.2.1 _ (hp hx)).contDiffAt (ho.mem_nhds (hp hx))).comp x (by fun_prop)
    have hVtime : DifferentiableAt ℝ (fun e => sineComparator e y) s := by
      unfold sineComparator
      fun_prop
    have hVspace : ContDiff ℝ 2 (sineComparator s) :=
      sineComparator_contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun e : ℝ => (s,e)))
    have hfirst : deriv (W s) =ᶠ[𝓝 y] (fun x => deriv (U s) x - deriv (sineComparator s) x) := by
      filter_upwards [Ioi_mem_nhds hy.1] with x hx
      exact deriv_sub ((hUspace hx).differentiableAt (by norm_num))
        (hVspace.differentiable (by norm_num) x)
    have hsecond : deriv (deriv (W s)) y =
        deriv (deriv (U s)) y - deriv (deriv (sineComparator s)) y := by
      rw [hfirst.deriv_eq]
      exact deriv_sub (((hUspace hy.1).derivWithin (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) (hVspace.differentiable_deriv_two y)
    have hreflect : deriv (U s) = fun x => -deriv (u s) (c - x) :=
      funext fun x => deriv_comp_const_sub _ _ _
    have hreflect₂ : deriv (deriv (U s)) y = deriv (deriv (u s)) (c-y) := by
      rw [hreflect]
      change deriv (-(fun x => deriv (u s) (c - x))) y = _
      rw [deriv.neg, deriv_comp_const_sub, neg_neg]
    have htimeEq : deriv (fun e => W e y) s =
        deriv (fun e => U e y) s - deriv (fun e => sineComparator e y) s :=
      deriv_sub hUtime hVtime
    refine ⟨?_, hUtime.sub hVtime⟩
    unfold parabolicOperator
    rw [htimeEq, hsecond, hreflect₂, sineComparator_heat]
    have hheat := hu.2.2.2.2.2.2 _ (hp hy.1)
    change deriv (fun e => U e y) s = _ at hheat
    rw [hheat]
    ring_nf
    exact le_rfl
  have hinner : ∀ s ∈ Ioo 0 t, 0 ≤ W s z :=
    fun s hs => movingStrip_minimum continuous_const (fun _ _ => Real.pi_pos)
      (show 0 ≤ M + 2 by positivity) W (fun _ _ => 1 / 2) (fun _ _ => 0)
      (fun T hT => hcont T hT.2.le) hWbound hbottom
      (fun e he => by simpa [W, U, sineComparator_zero] using hnonneg _ (hdomain e he 0 le_rfl))
      (fun e he => by
        have h := hnonneg _ (hdomain e he Real.pi Real.pi_pos.le)
        simpa [W, U, r, sineComparator_pi] using h)
      (fun _ _ _ _ => by norm_num)
      (fun e he x hx => (hP e he x hx).1) (fun e he x hx => (hP e he x hx).2) s hs z hz
  have hpath : MapsTo (fun s : ℝ => (s,z)) (Icc 0 t) (movingStrip r 0 t) :=
    fun s hs => ⟨hs, hz.1.le, hz.2.le⟩
  have hslice : ContinuousOn (fun s => W s z) (Icc 0 t) :=
    (hcont t le_rfl).comp (continuous_id.prodMk continuous_const).continuousOn hpath
  have hclosure : t ∈ closure (Ioo 0 t) := by
    rw [closure_Ioo htpos.ne]
    exact ⟨htpos.le,le_rfl⟩
  apply sub_nonneg.mp
  change 0 ≤ W t z
  exact ContinuousWithinAt.closure_le hclosure continuousWithinAt_const
    ((hslice t ⟨htpos.le,le_rfl⟩).mono Ioo_subset_Icc_self) hinner

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

/-- With a nonnegative classical solution for the explicit datum, both edge
estimates follow from sine-mode comparison and the full proposition is false. -/
theorem refute_main_of_nonnegative_transition_solution
    {u : ℝ → ℝ → ℝ} (hu : IsHeatSolution (1 / 4) transitionDatum u)
    (hpos : ∀ p ∈ parabolicDomain (1 / 4), 0 ≤ u p.1 p.2) :
    ¬ (∀ (α : ℝ), 0 < α → α < 1 / 2 →
      ∀ (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsInitialData f → IsHeatSolution α f u →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ →
          |derivWithin (u t) (Iic (boundary α t)) (boundary α t)| ≤
          C * Real.rpow (1 - t) (α - 1 / 2)) := by
  have hd : 0 < (Real.exp (-1 / 2) - 1 / 2) / 2 := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hlinear (t : ℝ) (ht : t ∈ Ico variableKernelTime 1)
      (z : ℝ) (hz : z ∈ Icc 0 (boundary (1 / 4) t / 6)) :
      ((Real.exp (-1 / 2) - 1 / 2) / 2) * z ≤ u t (boundary (1 / 4) t - z) := by
    by_cases hz0 : z = 0
    · subst z
      simpa using hpos (t, boundary (1 / 4) t)
        ⟨variableKernelTime_pos.le.trans ht.1, ht.2, le_rfl⟩
    have hnear : 1 - t ≤ 1 / 10000 := by
      have h := ht.1
      unfold variableKernelTime at h
      linarith
    have hq := rpow_quarter_le_one_tenth (sub_nonneg.mpr ht.2.le) hnear
    have hzmax : z ≤ 1 / 60 := by
      change boundary (1 / 4) t ≤ 1 / 10 at hq
      linarith [hz.2]
    exact (sineComparator_uniform_linear_lower ⟨ht.1, ht.2.le⟩ ⟨hz.1, hzmax⟩).trans
      (sineComparator_le_moving hu hpos ht
        ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), by linarith [Real.pi_gt_three]⟩)
  obtain ⟨c, hc, hgrad⟩ := weighted_gradient_of_linear_comparison hu hd hlinear
  intro hmain
  obtain ⟨C, δ, hC, hδ, hupper⟩ :=
    hmain (1 / 4) (by norm_num) (by norm_num) transitionDatum u transitionDatum_isInitialData hu
  let η : ℝ := min δ (1 / 10000)
  have hη : 0 < η := lt_min hδ (by norm_num)
  apply no_uniform_sqrt_bound (c := c^2) (C := C^2) (δ := η) (by positivity) (by positivity) hη
  intro τ hτ
  have hτδ : τ < δ := hτ.2.trans_le (min_le_left _ _)
  have hτnear : τ < 1 / 10000 := hτ.2.trans_le (min_le_right _ _)
  have ht : 1 - τ ∈ Ioo variableKernelTime 1 := by
    constructor
    · unfold variableKernelTime
      linarith
    · linarith [hτ.1]
  have ht' : 1 - τ ∈ Ioo (0 : ℝ) 1 := ⟨variableKernelTime_pos.trans ht.1, ht.2⟩
  have heq : 1 - (1 - τ) = τ := by ring
  have hlo := hgrad (1 - τ) ht
  have hup := hupper (1 - τ) ht' (by rwa [heq])
  rw [heq] at hlo hup
  rw [show (1 / 4 : ℝ) - 1 / 2 = -1 / 4 by norm_num] at hup
  have hmul : (c * Real.rpow τ (-1 / 2)) * Real.rpow τ (1 / 2) ≤
      (C * Real.rpow τ (-1 / 4)) * Real.rpow τ (1 / 2) :=
    mul_le_mul_of_nonneg_right (hlo.trans hup) (Real.rpow_pos_of_pos hτ.1 (1 / 2 : ℝ)).le
  have hpow₁ : Real.rpow τ (-1 / 2) * Real.rpow τ (1 / 2) = 1 := by
    change τ ^ (-1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) = _
    rw [← Real.rpow_add hτ.1, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
  have hpow₂ : Real.rpow τ (-1 / 4) * Real.rpow τ (1 / 2) = Real.rpow τ (1 / 4) := by
    change τ ^ (-1 / 4 : ℝ) * τ ^ (1 / 2 : ℝ) = τ ^ (1 / 4 : ℝ)
    rw [← Real.rpow_add hτ.1, show (-1 / 4 : ℝ) + 1 / 2 = 1 / 4 by norm_num]
  rw [mul_assoc, mul_assoc, hpow₁, hpow₂, mul_one] at hmul
  have hsquare := pow_le_pow_left₀ hc.le hmul 2
  have hroot : (Real.rpow τ (1 / 4))^2 = Real.sqrt τ := by
    rw [Real.sqrt_eq_rpow]
    change ((τ ^ (1 / 4 : ℝ))^2) = τ ^ (1 / 2 : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le]
    norm_num
  rwa [mul_pow, hroot] at hsquare

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- Local properties provided by a classical solution below a finite time cutoff. -/
structure ClassicalHeatSlab (α : ℝ) (f : ℝ → ℝ) (M T : ℝ)
    (v : ℝ → ℝ → ℝ) : Prop where
  continuousAt : ∀ p ∈ parabolicDomain α, p.1 < T →
    ContinuousWithinAt (fun q : ℝ × ℝ => v q.1 q.2) (parabolicDomain α) p
  smoothAt : ∀ p ∈ interior α, p.1 < T →
    ContDiffWithinAt ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2) (interior α) p
  bounded : ∀ p ∈ parabolicDomain α, p.1 < T → |v p.1 p.2| ≤ M
  initial : ∀ x ≤ 1, v 0 x = f x
  boundaryZero : ∀ t ∈ Ico (0 : ℝ) 1, t < T → v t (boundary α t) = 0
  boundaryDiff : ∀ t ∈ Ioo (0 : ℝ) 1, t < T →
    DifferentiableWithinAt ℝ (v t) (Iic (boundary α t)) (boundary α t)
  equation : ∀ p ∈ interior α, p.1 < T →
    deriv (fun t => v t p.2) p.1 = (1 / 2) * deriv (deriv (v p.1)) p.2

/-- Compatible bounded classical solutions below finite cutoffs glue to an
admissible solution on the full time interval of the original problem. -/
theorem exists_heatSolution_of_compatible_slabs {α M : ℝ} {f : ℝ → ℝ}
    (hM : 0 < M) (v : ℝ → ℝ → ℝ → ℝ)
    (hslab : ∀ T ∈ Ioo (0 : ℝ) 1, ClassicalHeatSlab α f M T (v T))
    (hcompat : ∀ S ∈ Ioo (0 : ℝ) 1, ∀ T ∈ Ioo (0 : ℝ) 1, S ≤ T →
      ∀ t ∈ Ico (0 : ℝ) S, v S t = v T t) :
    ∃ u, IsHeatSolution α f u ∧
      ∀ T ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) T, u t = v T t := by
  let cutoff := fun t : ℝ => (t + 1) / 2
  let u := fun t => v (cutoff t) t
  have hcutoff (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      cutoff t ∈ Ioo (0 : ℝ) 1 ∧ t < cutoff t := by
    exact ⟨⟨by dsimp [cutoff]; linarith [ht.1], by dsimp [cutoff]; linarith [ht.2]⟩,
      by dsimp [cutoff]; linarith [ht.2]⟩
  have hagree (T : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) : u t = v T t := by
    have hc := hcutoff t ⟨ht.1, ht.2.trans hT.2⟩
    rcases le_total (cutoff t) T with h | h
    · exact hcompat _ hc.1 _ hT h t ⟨ht.1, hc.2⟩
    · exact (hcompat _ hT _ hc.1 h t ht).symm
  have hlocal (T : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1) (s : Set (ℝ × ℝ))
      (hs : ∀ q ∈ s, 0 ≤ q.1) (p : ℝ × ℝ) (hp : p.1 < T) :
      (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝[s] p] (fun q => v T q.1 q.2) := by
    have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < T :=
      continuous_fst.continuousAt.eventually (Iio_mem_nhds hp)
    filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with q hq hqT
    exact congrFun (hagree T hT q.1 ⟨hs q hq, hqT⟩) q.2
  refine ⟨u, ⟨?_, ?_, ⟨M, hM, ?_⟩, ?_, ?_, ?_, ?_⟩, hagree⟩
  · intro p hp
    have hc := hcutoff p.1 ⟨hp.1, hp.2.1⟩
    exact ((hslab _ hc.1).continuousAt p hp hc.2).congr_of_eventuallyEq_of_mem
      (hlocal _ hc.1 _ (fun _ hq => hq.1) p hc.2) hp
  · intro p hp
    have hc := hcutoff p.1 ⟨hp.1.le, hp.2.1⟩
    exact ((hslab _ hc.1).smoothAt p hp hc.2).congr_of_eventuallyEq_of_mem
      (hlocal _ hc.1 _ (fun _ hq => hq.1.le) p hc.2) hp
  · intro p hp
    have hc := hcutoff p.1 ⟨hp.1, hp.2.1⟩
    exact (hslab _ hc.1).bounded p hp hc.2
  · intro x hx
    exact (hslab _ (hcutoff 0 ⟨le_rfl, zero_lt_one⟩).1).initial x hx
  · intro t ht
    have hc := hcutoff t ht
    exact (hslab _ hc.1).boundaryZero t ht hc.2
  · intro t ht
    have hc := hcutoff t ⟨ht.1.le, ht.2⟩
    exact (hslab _ hc.1).boundaryDiff t ht hc.2
  · intro p hp
    have hc := hcutoff p.1 ⟨hp.1.le, hp.2.1⟩
    have htime : (fun t => u t p.2) =ᶠ[𝓝 p.1] (fun t => v (cutoff p.1) t p.2) := by
      filter_upwards [Ioo_mem_nhds hp.1 hc.2] with t ht
      exact congrFun (hagree _ hc.1 t ⟨ht.1.le, ht.2⟩) p.2
    change deriv (fun t => u t p.2) p.1 =
      (1 / 2) * deriv (deriv (v (cutoff p.1) p.1)) p.2
    rw [htime.deriv_eq]
    exact (hslab _ hc.1).equation p hp hc.2

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

/-- The maximum principle removes positivity as an independent hypothesis
for any bounded classical solution with admissible nonnegative initial data. -/
theorem quarter_heatSolution_nonneg {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hf : IsInitialData f) (hu : IsHeatSolution (1 / 4) f u) :
    ∀ p ∈ parabolicDomain (1 / 4), 0 ≤ u p.1 p.2 := by
  intro p hp
  let b := boundary (1 / 4)
  let U := fun t z => u t (b t - z)
  have hfpos : ∀ x ≤ 1, 0 ≤ f x := by
    obtain ⟨_, _, h⟩ := hf.2.2.2.1
    exact fun x hx => (h x hx).1
  by_cases hp0 : p.1 = 0
  · have hx : p.2 ≤ 1 := by
      have hx' := hp.2.2
      rw [hp0] at hx'
      simpa [boundary] using hx'
    rw [hp0, hu.2.2.2.1 _ hx]
    exact hfpos _ hx
  have ht : 0 < p.1 := lt_of_le_of_ne hp.1 (Ne.symm hp0)
  let T := (p.1 + 1) / 2
  have hpT : p.1 < T := by dsimp [T]; linarith [hp.2.1]
  have hT : T < 1 := by dsimp [T]; linarith [hp.2.1]
  have hb : Continuous b :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).comp
      (continuous_const.sub continuous_id)
  have hOpen : IsOpen (interior (1 / 4)) := by
    convert ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage
      (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
      (isOpen_lt continuous_snd (hb.comp continuous_fst)) using 1
    ext q
    simp [interior, b, and_assoc]
  have hdomain (t : ℝ) (ht : t ∈ Icc 0 T) (z : ℝ) (hz : 0 ≤ z) :
      (t, b t - z) ∈ parabolicDomain (1 / 4) :=
    ⟨ht.1, ht.2.trans_lt hT, sub_le_self _ hz⟩
  obtain ⟨M, hM, hbound⟩ := hu.2.2.1
  let A := quarterTransport T
  have hA : 0 ≤ A :=
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (sub_pos.mpr hT) _)).le
  have hnonneg := bounded_halfLine_nonneg (T := T) hA hM.le quarterTransport U
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h := hnonneg p.1 ⟨ht, hpT⟩ (b p.1 - p.2) (sub_nonneg.mpr hp.2.2)
    dsimp [U] at h
    simpa using h
  · intro s hs R _
    have hm : Continuous (fun q : ℝ × ℝ => (q.1, b q.1 - q.2)) :=
      continuous_fst.prodMk ((hb.comp continuous_fst).sub continuous_snd)
    exact hu.1.comp hm.continuousOn
      (fun q hq => hdomain q.1 ⟨hq.1.1,hq.1.2.trans hs.2.le⟩ q.2 hq.2.1)
  · intro t htime z hz
    exact (abs_le.mp (hbound _ (hdomain t htime z hz))).1
  · intro z hz
    change 0 ≤ u 0 (b 0 - z)
    have h₀ : b 0 = 1 := by simp [b, boundary]
    have hx : b 0 - z ≤ 1 := by linarith
    rw [hu.2.2.2.1 _ hx]
    exact hfpos _ hx
  · intro t htime
    change 0 ≤ u t (b t - 0)
    rw [sub_zero, hu.2.2.2.2.1 t ⟨htime.1,htime.2.trans_lt hT⟩]
  · intro t htime
    have hτ : 0 < 1 - T := sub_pos.mpr hT
    have hτ' : 1 - T ≤ 1 - t := by linarith [htime.2]
    unfold quarterTransport A
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow_of_nonpos hτ hτ' (by norm_num)
  · intro t htime z hz
    have htime' : t ∈ Ioo (0 : ℝ) 1 := ⟨htime.1,htime.2.trans hT⟩
    have h := (flat_heat_equation (by norm_num) hu htime' hz
      (quarter_boundary_hasDerivAt htime'.2)).2
    change deriv (fun s => U s z) t =
      (1 / 2) * deriv (deriv (U t)) z + quarterTransport t * deriv (U t) z at h
    unfold parabolicOperator
    rw [h]
    ring_nf
    exact le_rfl
  · intro t htime z hz
    have htime' : t ∈ Ioo (0 : ℝ) 1 := ⟨htime.1,htime.2.trans hT⟩
    exact (flat_heat_equation (by norm_num) hu htime' hz
      (quarter_boundary_hasDerivAt htime'.2)).1
  · intro t htime z hz
    let q := (t, b t - z)
    have hq : q ∈ interior (1 / 4) :=
      ⟨htime.1, htime.2.trans hT, sub_lt_self _ hz⟩
    have hd := ((hu.2.1 _ hq).contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by norm_num)
    change DifferentiableAt ℝ ((fun x : ℝ × ℝ => u x.1 x.2) ∘ (fun y : ℝ => (t,b t - y))) z
    exact hd.comp z (by fun_prop)

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

/-- Classical existence for the explicit datum is sufficient for the
upstream disproof, with both edge estimates supplied by the sine comparator. -/
theorem refute_main_of_transition_classical_existence
    (hexists : ∃ u, IsHeatSolution (1 / 4) transitionDatum u) :
    ¬ (∀ (α : ℝ), 0 < α → α < 1 / 2 →
      ∀ (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsInitialData f → IsHeatSolution α f u →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ →
          |derivWithin (u t) (Iic (boundary α t)) (boundary α t)| ≤
          C * Real.rpow (1 - t) (α - 1 / 2)) := by
  obtain ⟨u, hu⟩ := hexists
  exact refute_main_of_nonnegative_transition_solution hu
    (quarter_heatSolution_nonneg transitionDatum_isInitialData hu)

/-- Finite, compatible classical slabs suffice. The remaining construction
problem is stated separately from the counterexample argument. -/
theorem refute_main_of_transition_classical_slabs {M : ℝ} (hM : 0 < M)
    (v : ℝ → ℝ → ℝ → ℝ)
    (hslab : ∀ T ∈ Ioo (0 : ℝ) 1,
      ClassicalHeatSlab (1 / 4) transitionDatum M T (v T))
    (hcompat : ∀ S ∈ Ioo (0 : ℝ) 1, ∀ T ∈ Ioo (0 : ℝ) 1, S ≤ T →
      ∀ t ∈ Ico (0 : ℝ) S, v S t = v T t) :
    ¬ (∀ (α : ℝ), 0 < α → α < 1 / 2 →
      ∀ (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsInitialData f → IsHeatSolution α f u →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ →
          |derivWithin (u t) (Iic (boundary α t)) (boundary α t)| ≤
          C * Real.rpow (1 - t) (α - 1 / 2)) := by
  obtain ⟨u, hu, _⟩ := exists_heatSolution_of_compatible_slabs hM v hslab hcompat
  exact refute_main_of_transition_classical_existence ⟨u, hu⟩

end OMA.S_mo_307473.Work

end

section

open MeasureTheory Set
open scoped Interval

namespace OMA.S_mo_307473.Work

theorem abs_duhamelResponse_le {g : ℝ × ℝ → ℝ} {M t : ℝ}
    (hM : 0 ≤ M) (hgM : ∀ p, |g p| ≤ M) (ht : 0 ≤ t) (z : ℝ) :
    |duhamelResponse g t z| ≤ M * t := by
  have h := norm_integral_le_of_norm_le
    (μ := volume.restrict (Ioc 0 t))
    (f := fun s : ℝ => heatConvolution (fun y => g (s,y)) (t-s) z)
    (integrableOn_const (C := M) (measure_Ioc_lt_top.ne)) <|
    (ae_restrict_mem measurableSet_Ioc).mono (fun s hs => by
      rw [Real.norm_eq_abs]
      exact abs_heatConvolution_le hM (fun y => hgM (s,y)) (sub_nonneg.mpr hs.2) z)
  rw [Real.norm_eq_abs, ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t M] at h
  exact h

theorem transitionOddProfile_abs_le (x : ℝ) : |transitionOddProfile x| ≤ 2 := by
  unfold transitionOddProfile oddHeatExtension transitionDatum
  split
  · rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))]
    exact mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)
  · split
    · rw [abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))]
      exact mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)
    · norm_num

theorem transitionDuhamelMoving_bounded {T M : ℝ} (hT : T < 1) (hT₀ : 0 ≤ T) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hwb : ∀ p, |w p| ≤ M) :
    ∃ B > 0, ∀ t x, |transitionDuhamelMoving T w t x| ≤ B := by
  let a := fun s => quarterTransport (heatAgeClamp T s)
  have hcpt : IsCompact ((fun x => |quarterTransport x|) '' Icc (0 : ℝ) T) := by
    apply isCompact_Icc.image_of_continuousOn
    intro s hs
    exact (quarterTransport_hasDerivAt (hs.2.trans_lt hT)).continuousAt.abs.continuousWithinAt
  obtain ⟨A,hA⟩ := hcpt.bddAbove
  have hA' (s : ℝ) : |a s| ≤ A := hA
    ⟨heatAgeClamp T s,⟨le_max_left _ _,max_le hT₀ (min_le_right _ _)⟩,rfl⟩
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
  have hgB (q : ℝ × ℝ) : |transitionDuhamelSource T w q| ≤ A * M := by
    unfold transitionDuhamelSource
    rw [abs_mul]
    exact mul_le_mul (abs_signedHeatDrift_le hA₀ hA' q) (hwb _) (abs_nonneg _) hA₀
  refine ⟨2 + (A*M)*T, by positivity, ?_⟩
  intro t x
  let z := boundary (1 / 4) t - x
  have ht : 0 ≤ heatAgeClamp T t := le_max_left _ _
  have hfree : |transitionFreeTemperature T t z| ≤ 2 := by
    dsimp only [transitionFreeTemperature]
    split
    · exact abs_heatConvolution_le (by norm_num) transitionOddProfile_abs_le ht z
    · exact transitionOddProfile_abs_le z
  have hresp := abs_duhamelResponse_le (mul_nonneg hA₀ hM) hgB ht z
  have hresp' := hresp.trans
    (mul_le_mul_of_nonneg_left (max_le hT₀ (min_le_right _ _)) (mul_nonneg hA₀ hM))
  exact (abs_add_le _ _).trans (add_le_add hfree hresp')

/-- The short-time Duhamel construction gives the initial datum, boundedness,
zero lateral trace, and the actual one-sided derivative at that trace.
The interior heat equation and the joint C² requirement are separate goals. -/
theorem exists_shortTime_duhamel_boundary_data :
    ∃ T ∈ Ioo (0 : ℝ) 1, ∃ u : ℝ → ℝ → ℝ,
      (∃ B > 0, ∀ t x, |u t x| ≤ B) ∧
      (∀ x ≤ 1, u 0 x = transitionDatum x) ∧
      (∀ t ∈ Icc 0 T, u t (boundary (1 / 4) t) = 0) ∧
      (∀ t ∈ Icc 0 T,
        DifferentiableWithinAt ℝ (u t) (Iic (boundary (1 / 4) t)) (boundary (1 / 4) t)) := by
  obtain ⟨T,hT,M,hM,w,hw,hwb,hfix⟩ := exists_transition_duhamel_gradient
  refine ⟨T,hT,transitionDuhamelMoving T w,
    transitionDuhamelMoving_bounded hT.2 hT.1.le (by positivity) hwb,
    fun _ hx => transitionDuhamelMoving_initial T w hx, ?_, ?_⟩
  · intro t _
    unfold transitionDuhamelMoving
    rw [sub_self, transitionDuhamelTemperature_boundary_zero]
  · intro t _
    exact (transitionDuhamelMoving_boundary_hasDerivWithinAt hT.2 hT.1.le (by positivity)
      hw hwb hfix t).differentiableWithinAt

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace OMA.S_mo_307473.Work

theorem gaussian_first_abs_moment {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, halfHeatGaussian t x * |x|) = (2 / Real.sqrt (2 * Real.pi)) * Real.sqrt t := by
  have hEq : (fun x : ℝ => halfHeatGaussian t x * |x|) =
      fun x => t * |deriv (halfHeatGaussian t) x| := by
    funext x
    have hG : 0 ≤ halfHeatGaussian t x := by unfold halfHeatGaussian; positivity
    rw [(halfHeatGaussian_hasDerivAt t x).deriv, abs_mul, abs_neg, abs_div, abs_of_pos ht,
      abs_of_nonneg hG]
    field_simp
  rw [hEq, integral_const_mul, integral_abs_deriv_halfHeatGaussian ht,
    Real.sqrt_mul Real.two_pi_pos.le]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  field_simp
  nlinarith [Real.sq_sqrt ht.le]

theorem abs_heatConvolution_sub_le {g : ℝ → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g)
    {t : ℝ} (ht : 0 < t) (z : ℝ) :
    |heatConvolution g t z - g z| ≤
      (M : ℝ) * ((2 / Real.sqrt (2 * Real.pi)) * Real.sqrt t) := by
  have hI : Integrable (halfHeatGaussian t) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2*t))).const_mul _
  have hmoment : Integrable (fun x : ℝ => halfHeatGaussian t x * |x|) := by
    have h := (integrable_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (2*t))).norm.const_mul
      ((Real.sqrt (2 * Real.pi * t))⁻¹)
    convert h using 1
    funext x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    unfold halfHeatGaussian
    ring
  let D := fun x => halfHeatGaussian t x * (g (z-x) - g z)
  have hmeas : Measurable D := by
    have hg' := hg.continuous.measurable.comp (show Measurable (fun x : ℝ => z-x) by fun_prop)
    exact (show Measurable (halfHeatGaussian t) by unfold halfHeatGaussian; fun_prop).mul
      (hg'.sub measurable_const)
  have hbound : ∀ x : ℝ, ‖D x‖ ≤ (M : ℝ) * (halfHeatGaussian t x * |x|) := by
    intro x
    have hG : 0 ≤ halfHeatGaussian t x := by unfold halfHeatGaussian; positivity
    have h := hg.dist_le_mul (z-x) z
    rw [Real.dist_eq, Real.dist_eq, show z-x-z = -x by ring, abs_neg] at h
    dsimp [D]
    rw [abs_mul, abs_of_nonneg hG]
    exact (mul_le_mul_of_nonneg_left h hG).trans_eq (by ring)
  have hDi := (hmoment.const_mul (M : ℝ)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall hbound)
  have hconst := hI.mul_const (g z)
  have hconv : Integrable (fun x => halfHeatGaussian t x * g (z-x)) := by
    have heq : (fun x => halfHeatGaussian t x * g (z-x)) =
        fun x => D x + halfHeatGaussian t x * g z := by
      funext x
      dsimp [D]
      ring
    rw [heq]
    exact hDi.add hconst
  have hEq : (∫ x : ℝ, D x) = heatConvolution g t z - g z := by
    unfold D heatConvolution
    simp_rw [mul_sub]
    rw [integral_sub hconv hconst, integral_mul_const, integral_halfHeatGaussian ht, one_mul]
  have h := norm_integral_le_of_norm_le (hmoment.const_mul (M : ℝ)) (Eventually.of_forall hbound)
  simpa only [Real.norm_eq_abs, hEq, integral_const_mul, gaussian_first_abs_moment ht] using h

theorem transitionFreeTemperature_continuous_time (T z : ℝ) :
    Continuous (fun t => transitionFreeTemperature T t z) := by
  obtain ⟨M, hM, hbound⟩ := transitionOddProfile_deriv_bounded
  let K : ℝ≥0 := ⟨M,hM.le⟩
  have hLip : LipschitzWith K transitionOddProfile :=
    lipschitzWith_of_nnnorm_deriv_le (transitionOddProfile_contDiff.differentiable (by norm_num))
      (fun x => by exact_mod_cast hbound x)
  have hc : Continuous (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : 0 < heatAgeClamp T t
  · have hpos : ∀ᶠ s in 𝓝 t, heatAgeClamp T s ∈ Ioi (0 : ℝ) :=
      hc.continuousAt.eventually (Ioi_mem_nhds ht)
    have hh := continuousAt_heatConvolution_age transitionOddProfile_contDiff.continuous.measurable
      (by norm_num : (0 : ℝ) ≤ 2) transitionOddProfile_abs_le ht z
    have hhc : ContinuousAt (fun s => heatConvolution transitionOddProfile (heatAgeClamp T s) z) t :=
      hh.comp hc.continuousAt
    apply hhc.congr_of_eventuallyEq
    filter_upwards [hpos] with s hs
    exact if_pos (mem_Ioi.mp hs)
  · have htzero : heatAgeClamp T t = 0 :=
      le_antisymm (le_of_not_gt ht) (le_max_left _ _)
    have hval : transitionFreeTemperature T t z = transitionOddProfile z := if_neg ht
    rw [ContinuousAt, hval, tendsto_iff_norm_sub_tendsto_zero]
    have hb (s : ℝ) : ‖transitionFreeTemperature T s z - transitionOddProfile z‖ ≤
        (K : ℝ) * ((2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (heatAgeClamp T s)) := by
      rw [Real.norm_eq_abs]
      by_cases hs : 0 < heatAgeClamp T s
      · rw [show transitionFreeTemperature T s z =
          heatConvolution transitionOddProfile (heatAgeClamp T s) z from if_pos hs]
        exact abs_heatConvolution_sub_le hLip hs z
      · rw [show transitionFreeTemperature T s z = transitionOddProfile z from if_neg hs,
          sub_self, abs_zero]
        positivity
    have hcont : ContinuousAt (fun s : ℝ =>
        (K : ℝ) * ((2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (heatAgeClamp T s))) t := by fun_prop
    have hlim : Tendsto (fun s : ℝ =>
        (K : ℝ) * ((2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (heatAgeClamp T s))) (𝓝 t) (𝓝 0) := by
      simpa only [htzero, Real.sqrt_zero, mul_zero] using hcont.tendsto
    exact squeeze_zero (fun _ => norm_nonneg _) hb hlim

end OMA.S_mo_307473.Work

end

section

open Set MeasureTheory
open scoped NNReal Topology

namespace OMA.S_mo_307473.Work

private theorem continuous_of_time_and_uniformSpaceLip_TransitionDuhamelContinuity
    {U : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (htime : ∀ z, Continuous (fun t => U t z))
    (hspace : ∀ t, LipschitzWith K (U t)) :
    Continuous (fun p : ℝ × ℝ => U p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp (htime p.2).continuousAt (ε / 2) (by positivity)
  let d := min δ (ε / (2 * ((K : ℝ) + 1)))
  have hd : 0 < d := lt_min hδ (by positivity)
  refine ⟨d,hd,?_⟩
  intro q hq
  have hq₁ : dist q.1 p.1 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hq₂ : dist q.2 p.2 ≤ dist q p := by rw [Prod.dist_eq]; exact le_max_right _ _
  have htm := hδ' (hq₁.trans_lt (hq.trans_le (min_le_left _ _)))
  have hz := hq₂.trans_lt (hq.trans_le (min_le_right δ (ε / (2 * ((K : ℝ) + 1)))))
  have hsp : dist (U q.1 q.2) (U q.1 p.2) < ε / 2 := by
    have hdist := (hspace q.1).dist_le_mul q.2 p.2
    have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
    have hpos : 0 < 2 * ((K : ℝ) + 1) := by positivity
    have hh := (lt_div_iff₀ hpos).mp hz
    nlinarith [dist_nonneg (x := q.2) (y := p.2)]
  exact (dist_triangle _ (U q.1 p.2) _).trans_lt (by linarith)

theorem transitionDuhamelTemperature_continuous {T M : ℝ}
    (hT : T < 1) (hT₀ : 0 ≤ T) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    Continuous (fun p : ℝ × ℝ => transitionDuhamelTemperature T w p.1 p.2) := by
  let K : ℝ≥0 := ⟨M,hM⟩
  apply continuous_of_time_and_uniformSpaceLip_TransitionDuhamelContinuity (K := K)
  · intro z
    let a := fun s => quarterTransport (heatAgeClamp T s)
    have hcl : Continuous (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
    have hm (s : ℝ) : heatAgeClamp T s ∈ Icc 0 T :=
      ⟨le_max_left _ _,max_le hT₀ (min_le_right _ _)⟩
    have ha : Continuous a := continuous_iff_continuousAt.mpr fun s =>
      (quarterTransport_hasDerivAt ((hm s).2.trans_lt hT)).continuousAt.comp hcl.continuousAt
    have hcpt : IsCompact ((fun x => |quarterTransport x|) '' Icc (0 : ℝ) T) := by
      apply isCompact_Icc.image_of_continuousOn
      intro s hs
      exact (quarterTransport_hasDerivAt (hs.2.trans_lt hT)).continuousAt.abs.continuousWithinAt
    obtain ⟨A,hA⟩ := hcpt.bddAbove
    have hA' (s : ℝ) : |a s| ≤ A := hA ⟨_,hm s,rfl⟩
    have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
    have hg : Measurable (transitionDuhamelSource T w) :=
      (signedHeatDrift_measurable ha.measurable).mul
        (hw.comp (show Measurable (fun q : ℝ × ℝ => (q.1,|q.2|)) by fun_prop))
    have hgB (q : ℝ × ℝ) : |transitionDuhamelSource T w q| ≤ A * M := by
      unfold transitionDuhamelSource
      rw [abs_mul]
      exact mul_le_mul (abs_signedHeatDrift_le hA₀ hA' q) (hwb _) (abs_nonneg _) hA₀
    exact (transitionFreeTemperature_continuous_time T z).add
      ((duhamelResponse_continuousOn_time hg (mul_nonneg hA₀ hM) hgB T z).comp_continuous hcl hm)
  · intro t
    have hd (z : ℝ) := transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix t z
    apply lipschitzWith_of_nnnorm_deriv_le (fun z => (hd z).differentiableAt)
    intro z
    rw [(hd z).deriv]
    exact_mod_cast hwb (t,z)

/-- A jointly continuous bounded short-time temperature with the exact
initial and lateral boundary values and an actual one-sided derivative. -/
theorem exists_shortTime_duhamel_continuous_boundary_data :
    ∃ T ∈ Ioo (0 : ℝ) 1, ∃ u : ℝ → ℝ → ℝ,
      Continuous (fun p : ℝ × ℝ => u p.1 p.2) ∧
      (∃ B > 0, ∀ t x, |u t x| ≤ B) ∧
      (∀ x ≤ 1, u 0 x = transitionDatum x) ∧
      (∀ t ∈ Icc 0 T, u t (boundary (1 / 4) t) = 0) ∧
      (∀ t ∈ Icc 0 T,
        DifferentiableWithinAt ℝ (u t) (Iic (boundary (1 / 4) t)) (boundary (1 / 4) t)) := by
  obtain ⟨T,hT,M,hM,w,hw,hwb,hfix⟩ := exists_transition_duhamel_gradient
  have hstate := transitionDuhamelTemperature_continuous hT.2 hT.1.le (by positivity) hw hwb hfix
  have hb : Continuous (boundary (1 / 4)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).comp
      (continuous_const.sub continuous_id)
  have hcoord : Continuous (fun p : ℝ × ℝ => (p.1, boundary (1 / 4) p.1 - p.2)) :=
    continuous_fst.prodMk ((hb.comp continuous_fst).sub continuous_snd)
  refine ⟨T,hT,transitionDuhamelMoving T w,hstate.comp hcoord,
    transitionDuhamelMoving_bounded hT.2 hT.1.le (by positivity) hwb,
    fun _ hx => transitionDuhamelMoving_initial T w hx, ?_, ?_⟩
  · intro t _
    unfold transitionDuhamelMoving
    rw [sub_self, transitionDuhamelTemperature_boundary_zero]
  · intro t _
    exact (transitionDuhamelMoving_boundary_hasDerivWithinAt hT.2 hT.1.le (by positivity)
      hw hwb hfix t).differentiableWithinAt

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

noncomputable def halfHeatCurvature (t x : ℝ) : ℝ :=
  (x^2 / t^2 - 1 / t) * halfHeatGaussian t x

theorem halfHeatGaussian_hasDerivAt_second (t x : ℝ) :
    HasDerivAt (deriv (halfHeatGaussian t)) (halfHeatCurvature t x) x := by
  have hfirst : deriv (halfHeatGaussian t) = fun y => -(y/t) * halfHeatGaussian t y :=
    funext fun y => (halfHeatGaussian_hasDerivAt t y).deriv
  rw [hfirst]
  have hlin : HasDerivAt (fun y : ℝ => -(y/t)) (-(1/t)) x :=
    ((hasDerivAt_id x).div_const t).neg
  convert hlin.mul (halfHeatGaussian_hasDerivAt t x) using 1
  all_goals first | rfl | (unfold halfHeatCurvature; rw [← div_pow]; ring)

theorem halfHeatGaussian_hasDerivAt_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => halfHeatGaussian s x) ((1/2) * halfHeatCurvature t x) t := by
  let a : ℝ := 2 * Real.pi
  have ha : 0 < a := Real.two_pi_pos
  have hs := (Real.sqrt_pos.2 (mul_pos ha ht)).ne'
  have hAt : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hN := (hAt.sqrt (mul_pos ha ht).ne').inv hs
  have h2t : HasDerivAt (fun s : ℝ => 2*s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hE := (((h2t.inv (by positivity : (2:ℝ)*t ≠ 0)).neg).mul_const (x^2)).exp
  have hcoef :
      -(a / (2 * Real.sqrt (a*t))) / (Real.sqrt (a*t))^2 =
       -(1 / (2*t)) * (Real.sqrt (a*t))⁻¹ := by
    field_simp [ht.ne',hs]
    nlinarith [Real.sq_sqrt (mul_nonneg ha.le ht.le)]
  rw [hcoef] at hN
  have hE' : HasDerivAt (fun s : ℝ => Real.exp (-(1/(2*s))*x^2))
      (Real.exp (-(1/(2*t))*x^2) * (x^2/(2*t^2))) t := by
    have hEq : (fun s : ℝ => Real.exp (-(1/(2*s))*x^2)) =
        (fun s => Real.exp ((-(2*s)⁻¹)*x^2)) := by
      funext s
      rw [one_div]
    rw [hEq]
    change HasDerivAt (fun s : ℝ => Real.exp ((-(2*s)⁻¹)*x^2))
      (Real.exp ((-(2*t)⁻¹)*x^2) * (-(-2 / (2*t)^2) * x^2)) t at hE
    rw [one_div]
    have hec : -(-2 / (2*t)^2) * x^2 = x^2 / (2*t^2) := by
      field_simp [ht.ne']
    rw [hec] at hE
    exact hE
  have hh := hN.mul hE'
  have hEq : (fun s : ℝ => halfHeatGaussian s x) =
      (fun s => (Real.sqrt (a*s))⁻¹) * (fun s => Real.exp (-(1/(2*s))*x^2)) := rfl
  rw [hEq]
  convert hh using 1
  all_goals try rfl
  change (1/2) * halfHeatCurvature t x =
    (-(1/(2*t)) * (Real.sqrt (a*t))⁻¹) * Real.exp (-(1/(2*t))*x^2) +
      (Real.sqrt (a*t))⁻¹ * (Real.exp (-(1/(2*t))*x^2) * (x^2/(2*t^2)))
  unfold halfHeatCurvature halfHeatGaussian a
  have hZ : Real.sqrt (2 * Real.pi * t) ≠ 0 := hs
  field_simp [ht.ne',hZ]
  ring
theorem halfHeatGaussian_heat {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => halfHeatGaussian s x) t =
      (1/2) * deriv (deriv (halfHeatGaussian t)) x := by
  rw [(halfHeatGaussian_hasDerivAt_time ht x).deriv,
    (halfHeatGaussian_hasDerivAt_second t x).deriv]

theorem halfHeatGaussian_contDiffOn_positiveAge :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => halfHeatGaussian p.1 p.2)
      {p | 0 < p.1} := by
  intro p hp
  have ht : 0 < p.1 := hp
  have hsq : Real.sqrt (2 * Real.pi * p.1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => halfHeatGaussian q.1 q.2) p := by
    unfold halfHeatGaussian
    fun_prop (disch := positivity)
  exact h.contDiffWithinAt

end OMA.S_mo_307473.Work

end

section

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

noncomputable def curvatureMajorant (l u x : ℝ) : ℝ :=
  ((Real.sqrt (2*Real.pi*l))⁻¹ * (2/l^2 + 1/l) * Real.exp (1/(2*u))) *
    ((x^2+1) * Real.exp (-(1/(4*u)) * x^2))

theorem integrable_curvatureMajorant {l u : ℝ} (hu : 0 < u) :
    Integrable (curvatureMajorant l u) := by
  have hp : 0 < 1/(4*u) := by positivity
  have h₁ : Integrable (fun x : ℝ => x^2 * Real.exp (-(1/(4*u)) * x^2)) := by
    simpa only [Real.rpow_ofNat, sq_abs] using
      (integrable_rpow_mul_exp_neg_mul_sq hp (s := (2 : ℝ)) (by norm_num))
  have h₂ := integrable_exp_neg_mul_sq hp
  have hi : Integrable (fun x : ℝ => (x^2+1) * Real.exp (-(1/(4*u)) * x^2)) := by
    simp_rw [add_mul, one_mul]
    exact h₁.add h₂
  exact hi.const_mul _

theorem abs_halfHeatCurvature_shift_le {l t u d : ℝ}
    (hl : 0 < l) (hlt : l ≤ t) (htu : t ≤ u) (hd : |d| ≤ 1) (x : ℝ) :
    |halfHeatCurvature t (x+d)| ≤ curvatureMajorant l u x := by
  have ht : 0 < t := hl.trans_le hlt
  have hu : 0 < u := ht.trans_le htu
  have hd2 : d^2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg d]
  have hdiff : x^2/2 - 1 ≤ (x+d)^2 := by
    nlinarith [sq_nonneg (x+2*d)]
  have hsum : (x+d)^2 ≤ 2*(x^2+1) := by
    nlinarith [sq_nonneg (x-d)]
  have hCt : (Real.sqrt (2*Real.pi*t))⁻¹ ≤ (Real.sqrt (2*Real.pi*l))⁻¹ := by
    apply inv_anti₀ (Real.sqrt_pos.2 (by positivity))
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlt Real.two_pi_pos.le)
  have hexp : Real.exp (-(1/(2*t))*(x+d)^2) ≤
      Real.exp (1/(2*u)) * Real.exp (-(1/(4*u))*x^2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hC : 1/(2*u) ≤ 1/(2*t) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hE₁ := mul_le_mul_of_nonneg_right (neg_le_neg hC) (sq_nonneg (x+d))
    have hE₂ := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 1/(2*u))
    have hident : (1/(2*u)) * (x^2/2 - 1) = (1/(4*u))*x^2 - 1/(2*u) := by ring
    rw [hident] at hE₂
    linarith
  have hG₀ : 0 ≤ halfHeatGaussian t (x+d) := by unfold halfHeatGaussian; positivity
  have hG : halfHeatGaussian t (x+d) ≤
      (Real.sqrt (2*Real.pi*l))⁻¹ *
       (Real.exp (1/(2*u)) * Real.exp (-(1/(4*u))*x^2)) :=
    mul_le_mul hCt hexp (Real.exp_pos _).le (by positivity)
  have hq₁ : (x+d)^2/t^2 ≤ 2*(x^2+1)/l^2 := by
    have hlt' : l^2 ≤ t^2 := pow_le_pow_left₀ hl.le hlt _
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hlt').trans
      (div_le_div_of_nonneg_right hsum (by positivity))
  have hq₂ : 1/t ≤ (x^2+1)/l := by
    calc
      _ ≤ 1/l := one_div_le_one_div_of_le hl hlt
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) hl.le
  have hpoly : |(x+d)^2/t^2 - 1/t| ≤ (2/l^2 + 1/l)*(x^2+1) := by
    calc
      _ ≤ |(x+d)^2/t^2| + |1/t| := abs_sub _ _
      _ = (x+d)^2/t^2 + 1/t := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 2*(x^2+1)/l^2 + (x^2+1)/l := add_le_add hq₁ hq₂
      _ = _ := by ring
  unfold halfHeatCurvature curvatureMajorant
  rw [abs_mul, abs_of_nonneg hG₀]
  exact (mul_le_mul hpoly hG hG₀ (by positivity)).trans_eq (by ring)

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

theorem measurable_halfHeatCurvature :
    Measurable (fun p : ℝ × ℝ => halfHeatCurvature p.1 p.2) := by
  unfold halfHeatCurvature halfHeatGaussian
  fun_prop

noncomputable def heatCurvatureConvolution (g : ℝ → ℝ) (t z : ℝ) : ℝ :=
  ∫ x : ℝ, halfHeatCurvature t x * g (z-x)

theorem heatConvolution_hasDerivAt_time {g : ℝ → ℝ} (hg : Measurable g)
    {M t : ℝ} (_hM : 0 ≤ M) (hB : ∀ x, |g x| ≤ M) (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => heatConvolution g s z) ((1/2) * heatCurvatureConvolution g t z) t := by
  let F := fun s x : ℝ => halfHeatGaussian s x * g (z-x)
  let D := fun s x : ℝ => ((1/2) * halfHeatCurvature s x) * g (z-x)
  let E := fun x : ℝ => (M/2) * curvatureMajorant (t/2) (2*t) x
  have hg' : Measurable (fun x : ℝ => g (z-x)) :=
    hg.comp (measurable_const.sub measurable_id)
  have hF (s : ℝ) : Measurable (F s) :=
    (show Measurable (halfHeatGaussian s) by unfold halfHeatGaussian; fun_prop).mul hg'
  have hD : Measurable (D t) := by
    have hc := measurable_halfHeatCurvature.comp
      (show Measurable (fun x : ℝ => (t,x)) by fun_prop)
    exact (measurable_const.mul hc).mul hg'
  have hI : Integrable (halfHeatGaussian t) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*t))).const_mul _
  have hFInt : Integrable (F t) := by
    refine (hI.norm.const_mul M).mono' (hF t).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      simp only [F, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hE : Integrable E :=
    (integrable_curvatureMajorant (l := t/2) (u := 2*t) (by positivity)).const_mul _
  have hDbd : ∀ᵐ x : ℝ, ∀ s ∈ Ioo (t/2) (2*t), ‖D s x‖ ≤ E x := by
    exact Eventually.of_forall fun x s hs => by
      have hc := abs_halfHeatCurvature_shift_le (d := 0) (by positivity : 0 < t/2)
        hs.1.le hs.2.le (by norm_num) x
      rw [add_zero] at hc
      have hc' := mul_le_mul hc (hB (z-x)) (abs_nonneg _) ((abs_nonneg _).trans hc)
      dsimp [D,E]
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
      nlinarith only [hc']
  have hfd : ∀ᵐ x : ℝ, ∀ s ∈ Ioo (t/2) (2*t), HasDerivAt (F · x) (D s x) s :=
    Eventually.of_forall fun x s hs =>
      (halfHeatGaussian_hasDerivAt_time ((by positivity : 0 < t/2).trans hs.1) x).mul_const _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (show t/2 < t by linarith) (show t < 2*t by linarith))
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) hFInt hD.aestronglyMeasurable
    hDbd hE hfd).2
  have hEq : (∫ x : ℝ, D t x) = (1/2) * heatCurvatureConvolution g t z := by
    unfold D heatCurvatureConvolution
    simp_rw [mul_assoc, integral_const_mul]
  rw [hEq] at h
  exact h

theorem heatConvolution_hasDerivAt_second {g : ℝ → ℝ} (hg : Measurable g)
    {M t : ℝ} (hM : 0 ≤ M) (hB : ∀ x, |g x| ≤ M) (ht : 0 < t) (z : ℝ) :
    HasDerivAt (deriv (heatConvolution g t)) (heatCurvatureConvolution g t z) z := by
  let F := fun e x : ℝ => deriv (halfHeatGaussian t) (x+(e-z)) * g (z-x)
  let D := fun e x : ℝ => halfHeatCurvature t (x+(e-z)) * g (z-x)
  let E := fun x : ℝ => M * curvatureMajorant t t x
  have hg' : Measurable (fun x : ℝ => g (z-x)) :=
    hg.comp (measurable_const.sub measurable_id)
  have hF (e : ℝ) : Measurable (F e) :=
    (measurable_heatGaussianDeriv.comp
      (show Measurable (fun x : ℝ => (t,x+(e-z))) by fun_prop)).mul hg'
  have hD : Measurable (D z) :=
    (measurable_halfHeatCurvature.comp
      (show Measurable (fun x : ℝ => (t,x+(z-z))) by fun_prop)).mul hg'
  have hI := integrable_heatGaussianDeriv ht.le
  have hFInt : Integrable (F z) := by
    refine (hI.norm.const_mul M).mono' (hF z).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      simp only [F, sub_self, add_zero, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hE : Integrable E := (integrable_curvatureMajorant (l := t) ht).const_mul _
  have hbd : ∀ᵐ x : ℝ, ∀ e ∈ Metric.ball z 1, ‖D e x‖ ≤ E x := by
    exact Eventually.of_forall fun x e he => by
      have hd : |e-z| ≤ 1 := (show |e-z| < 1 by simpa [Real.dist_eq] using Metric.mem_ball.mp he).le
      have hC := abs_halfHeatCurvature_shift_le ht le_rfl le_rfl hd x
      simp only [D,E, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hC (hB _) (abs_nonneg _)
        ((abs_nonneg _).trans hC)).trans_eq (mul_comm _ _)
  have hfd : ∀ᵐ x : ℝ, ∀ e ∈ Metric.ball z 1, HasDerivAt (F · x) (D e x) e :=
    Eventually.of_forall fun x e _ => by
      have hi : HasDerivAt (fun y : ℝ => x+(y-z)) 1 e :=
        ((hasDerivAt_id e).sub_const z).const_add x
      simpa only [F,D,Function.comp_def,mul_one] using
        (((halfHeatGaussian_hasDerivAt_second t (x+(e-z))).comp e hi).mul_const (g (z-x)))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun e => (hF e).aestronglyMeasurable)
    hFInt hD.aestronglyMeasurable hbd hE hfd).2
  have hEq : (fun e => ∫ x : ℝ, F e x) = deriv (heatConvolution g t) := by
    funext e
    rw [(heatConvolution_hasDerivAt hg hM hB ht e).deriv]
    let f := fun x : ℝ => deriv (halfHeatGaussian t) x * g (e-x)
    have hshift := integral_add_right_eq_self f (e-z) (μ := volume)
    have hfun : (fun x : ℝ => f (x+(e-z))) = F e := by
      funext x
      have he : e - (x + (e-z)) = z-x := by ring
      simp [f,F,he]
    rw [hfun] at hshift
    exact hshift
  rw [hEq] at h
  simpa [D,heatCurvatureConvolution] using h

/-- At positive heat age the Gaussian convolution of a bounded measurable
profile satisfies the heat equation pointwise. -/
theorem heatConvolution_heat {g : ℝ → ℝ} (hg : Measurable g)
    {M t : ℝ} (hM : 0 ≤ M) (hB : ∀ x, |g x| ≤ M) (ht : 0 < t) (z : ℝ) :
    deriv (fun s => heatConvolution g s z) t =
      (1/2) * deriv (deriv (heatConvolution g t)) z := by
  rw [(heatConvolution_hasDerivAt_time hg hM hB ht z).deriv,
    (heatConvolution_hasDerivAt_second hg hM hB ht z).deriv]

/-- Cancellation of the second derivative kernel is essential at heat age
zero, because the L¹ norm of the uncancelled kernel is not time-integrable. -/
theorem integral_halfHeatCurvature {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, halfHeatCurvature t x) = 0 := by
  have h := heatConvolution_hasDerivAt_time (g := fun _ => 1) measurable_const
    (M := 1) zero_le_one (by simp) ht 0
  have hconst : (fun s => heatConvolution (fun _ => 1) s 0) =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    unfold heatConvolution
    simp [integral_halfHeatGaussian (mem_Ioi.mp hs)]
  have hd := h.deriv
  rw [hconst.deriv_eq, deriv_const] at hd
  unfold heatCurvatureConvolution at hd
  simp only [mul_one] at hd
  linarith

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace OMA.S_mo_307473.Work

theorem integrable_halfHeatCurvature {t : ℝ} (ht : 0 < t) :
    Integrable (halfHeatCurvature t) := by
  apply (integrable_curvatureMajorant (l := t) ht).mono'
  · exact (measurable_halfHeatCurvature.comp
      (show Measurable (fun x : ℝ => (t,x)) by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, add_zero] using
        abs_halfHeatCurvature_shift_le (d := 0) ht le_rfl le_rfl (by norm_num) x

/-- The L¹ bound for the second spatial derivative follows from its zero mass
and the pointwise lower estimate G'' ≥ -G/t. -/
theorem integral_abs_halfHeatCurvature_le {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, |halfHeatCurvature t x|) ≤ 2/t := by
  have hI := integrable_halfHeatCurvature ht
  have hG : Integrable (halfHeatGaussian t) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*t))).const_mul _
  have hpoint (x : ℝ) : |halfHeatCurvature t x| ≤
      halfHeatCurvature t x + (2/t) * halfHeatGaussian t x := by
    have hG₀ : 0 ≤ halfHeatGaussian t x := by unfold halfHeatGaussian; positivity
    by_cases h : 0 ≤ halfHeatCurvature t x
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_neg (lt_of_not_ge h)]
      unfold halfHeatCurvature
      have hp : 0 ≤ (x^2/t^2) * halfHeatGaussian t x := by positivity
      have heq : (2/t) * halfHeatGaussian t x =
          2 * ((1/t) * halfHeatGaussian t x) := by ring
      rw [heq]
      linarith
  have h := integral_mono hI.abs (hI.add (hG.const_mul (2/t))) hpoint
  have heq : (∫ x : ℝ, (halfHeatCurvature t + fun y => (2/t)*halfHeatGaussian t y) x) =
      (∫ x : ℝ, halfHeatCurvature t x) + ∫ x : ℝ, (2/t)*halfHeatGaussian t x :=
    integral_add hI (hG.const_mul _)
  rw [heq, integral_const_mul,
    integral_halfHeatGaussian ht, integral_halfHeatCurvature ht, mul_one, zero_add] at h
  exact h

theorem abs_heatCurvatureConvolution_le {g : ℝ → ℝ} {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) (hB : ∀ x, |g x| ≤ M) (z : ℝ) :
    |heatCurvatureConvolution g t z| ≤ M * (2/t) := by
  have hI := integrable_halfHeatCurvature ht
  have h := norm_integral_le_of_norm_le (f := fun x => halfHeatCurvature t x * g (z-x))
    (hI.abs.const_mul M) <| Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  rw [Real.norm_eq_abs, integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (integral_abs_halfHeatCurvature_le ht) hM)

/-- Away from age zero the differentiated convolution is spatially Lipschitz,
with the exact order required for interpolation with its L-infinity bound. -/
theorem heatConvolution_gradient_lipschitz {g : ℝ → ℝ} (hg : Measurable g)
    {M t : ℝ} (hM : 0 ≤ M) (hB : ∀ x, |g x| ≤ M) (ht : 0 < t) :
    LipschitzWith (Real.toNNReal (M * (2/t))) (deriv (heatConvolution g t)) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun x => (heatConvolution_hasDerivAt_second hg hM hB ht x).differentiableAt)
  intro z
  rw [(heatConvolution_hasDerivAt_second hg hM hB ht z).deriv]
  have h := abs_heatCurvatureConvolution_le ht hM hB z
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (by positivity)]
  exact h

/-- The short-time singularity of the second derivative is removed by
subtracting the source value at the evaluation point. -/
theorem heatCurvatureConvolution_cancel {g : ℝ → ℝ} (hg : Measurable g)
    {M t : ℝ} (hB : ∀ x, |g x| ≤ M) (ht : 0 < t) (z : ℝ) :
    heatCurvatureConvolution g t z =
      ∫ x : ℝ, halfHeatCurvature t x * (g (z-x) - g z) := by
  have hI := integrable_halfHeatCurvature ht
  have hIg : Integrable (fun x : ℝ => halfHeatCurvature t x * g (z-x)) := by
    have hm := (measurable_halfHeatCurvature.comp
      (show Measurable (fun x : ℝ => (t,x)) by fun_prop)).mul
      (hg.comp (show Measurable (fun x : ℝ => z-x) by fun_prop))
    exact (hI.abs.const_mul M).mono' hm.aestronglyMeasurable <|
      Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  symm
  simp_rw [mul_sub]
  rw [integral_sub hIg (hI.mul_const _), integral_mul_const, integral_halfHeatCurvature ht,
    zero_mul, sub_zero]
  rfl

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval NNReal

namespace OMA.S_mo_307473.Work

/-- Interpolation between the L¹ bounds on G' and G'' gives an age-integrable
spatial Hölder bound for the differentiated heat convolution. -/
theorem heatGradientConvolution_space_halfHolder {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {M τ : ℝ} (hM : 0 ≤ M) (hB : ∀ p, |g p| ≤ M) (hτ : 0 ≤ τ)
    (s z y : ℝ) :
    |heatGradientConvolution g τ s z - heatGradientConvolution g τ s y| ≤
      (2*M) * Real.sqrt |z-y| * τ ^ (-3/4 : ℝ) := by
  by_cases hzero : τ = 0
  · subst τ
    have h : deriv (halfHeatGaussian 0) = fun _ => 0 := by
      funext x
      rw [(halfHeatGaussian_hasDerivAt 0 x).deriv]
      simp
    simp [heatGradientConvolution,h,Real.zero_rpow (by norm_num : (-3/4:ℝ) ≠ 0)]
  have ht := lt_of_le_of_ne hτ (Ne.symm hzero)
  let f := fun x => g (s,x)
  have hf : Measurable f := hg.comp (show Measurable (fun x : ℝ => (s,x)) by fun_prop)
  have hfb : ∀ x, |f x| ≤ M := fun x => hB (s,x)
  have hf' (x : ℝ) : deriv (heatConvolution f τ) x = heatGradientConvolution g τ s x :=
    (heatConvolution_hasDerivAt hf hM hfb ht x).deriv
  have hLip := (heatConvolution_gradient_lipschitz hf hM hfb ht).dist_le_mul z y
  rw [Real.dist_eq,Real.dist_eq,hf',hf',Real.coe_toNNReal _ (by positivity)] at hLip
  have hI := integral_abs_deriv_halfHeatGaussian ht
  have hπ : 2 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have hmass : (∫ x : ℝ, |deriv (halfHeatGaussian τ) x|) ≤ (Real.sqrt τ)⁻¹ := by
    rw [hI,Real.sqrt_mul Real.two_pi_pos.le,mul_inv,← mul_assoc]
    have h2 : 2 * (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (Real.sqrt_pos.2 Real.two_pi_pos)).2 hπ
    exact mul_le_of_le_one_left (by positivity) h2
  have hnorm (x : ℝ) : |heatGradientConvolution g τ s x| ≤ M * (Real.sqrt τ)⁻¹ :=
    (abs_heatGradientConvolution_le hB hτ s x).trans (mul_le_mul_of_nonneg_left hmass hM)
  let D := |heatGradientConvolution g τ s z - heatGradientConvolution g τ s y|
  have hD : 0 ≤ D := abs_nonneg _
  have h₁ : D ≤ (2*M) * (Real.sqrt τ)⁻¹ := by
    have h := abs_sub_le (heatGradientConvolution g τ s z) 0 (heatGradientConvolution g τ s y)
    rw [sub_zero,zero_sub,abs_neg] at h
    linarith [hnorm z,hnorm y]
  have h₂ : D ≤ M * (2/τ) * |z-y| := hLip
  have hsquare : D*D ≤ ((2*M) * (Real.sqrt τ)⁻¹) * (M * (2/τ) * |z-y|) :=
    mul_le_mul h₁ h₂ hD (by positivity)
  have hscale : (τ ^ (-3/4 : ℝ))^2 = (Real.sqrt τ)⁻¹ * τ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ, ← Real.rpow_neg_one τ,
      ← Real.rpow_add ht]
    congr 1
    norm_num
  have hrhs : 0 ≤ (2*M) * Real.sqrt |z-y| * τ ^ (-3/4 : ℝ) := by positivity
  have hrhsSq : ((2*M) * Real.sqrt |z-y| * τ ^ (-3/4 : ℝ))^2 =
      ((2*M) * (Real.sqrt τ)⁻¹) * (M * (2/τ) * |z-y|) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (abs_nonneg _),hscale]
    ring
  change D ≤ _
  by_contra! h
  have hlt := (sq_lt_sq₀ hrhs hD).mpr h
  nlinarith [hsquare,hrhsSq]

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Interval

namespace OMA.S_mo_307473.Work

/-- The temporal convolution of the spatial half-Hölder bound is finite:
∫₀ᵗ (t-s)^(-3/4) ds = 4 t^(1/4). -/
theorem integral_heatAge_neg_three_quarters (t : ℝ) :
    (∫ s in (0 : ℝ)..t, (t-s)^(-3/4 : ℝ)) = 4 * t^(1/4 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^(-3/4 : ℝ)) t,
    sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -3/4)),
    show (-3/4 : ℝ)+1 = 1/4 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
  ring

theorem heatGradientVolterra_space_halfHolder {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ p, |g p| ≤ M) (T t z y : ℝ) :
    |heatGradientVolterra T g (t,z) - heatGradientVolterra T g (t,y)| ≤
      (2*M) * Real.sqrt |z-y| * (4 * (heatAgeClamp T t)^(1/4 : ℝ)) := by
  let τ := heatAgeClamp T t
  have hτ : 0 ≤ τ := le_max_left _ _
  let C := (2*M) * Real.sqrt |z-y|
  let F := fun s => heatGradientConvolution g (τ-s) s z - heatGradientConvolution g (τ-s) s y
  have hI := (intervalIntegral.intervalIntegrable_rpow'
    (a := τ-τ) (b := τ-0) (by norm_num : (-1 : ℝ) < -3/4)).comp_sub_left τ
  have hI' : IntervalIntegrable (fun s : ℝ => (τ-s)^(-3/4 : ℝ)) volume 0 τ := by
    simpa using hI.symm
  have hi : IntegrableOn (fun s => C * (τ-s)^(-3/4 : ℝ)) (Ioc 0 τ) :=
    (hI'.const_mul C).1
  have h := norm_integral_le_of_norm_le (f := F) hi <| (ae_restrict_mem measurableSet_Ioc).mono
    fun s hs => by
      simpa only [F,C,Real.norm_eq_abs] using
        heatGradientConvolution_space_halfHolder hg hM hB (sub_nonneg.mpr hs.2) s z y
  change |(∫ s in 0..τ, heatGradientConvolution g (τ-s) s z) -
      (∫ s in 0..τ, heatGradientConvolution g (τ-s) s y)| ≤
    C * (4 * τ^(1/4 : ℝ))
  rw [← intervalIntegral.integral_sub (heatGradientConvolution_intervalIntegrable hg hB hτ z)
    (heatGradientConvolution_intervalIntegrable hg hB hτ y)]
  change |∫ s in 0..τ, F s| ≤ _
  rw [intervalIntegral.integral_of_le hτ]
  have hEq : (∫ s in Ioc 0 τ, (τ-s)^(-3/4 : ℝ)) = 4 * τ^(1/4 : ℝ) := by
    rw [← intervalIntegral.integral_of_le hτ]
    exact integral_heatAge_neg_three_quarters τ
  simpa only [Real.norm_eq_abs, integral_const_mul, hEq] using h

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace OMA.S_mo_307473.Work

/-- On compact positive time slabs the actual fixed-point gradient has a
uniform spatial half-Hölder modulus. -/
theorem transitionGradient_space_halfHolder {T M η : ℝ}
    (hT : T < 1) (hη : 0 < η) (hηT : η ≤ T) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    ∃ C ≥ 0, ∀ t ∈ Icc η T, ∀ z y, |w (t,z) - w (t,y)| ≤ C * Real.sqrt |z-y| := by
  let a := fun s => quarterTransport (heatAgeClamp T s)
  have hT₀ : 0 ≤ T := hη.le.trans hηT
  have hc : Continuous (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun s =>
    (quarterTransport_hasDerivAt (show heatAgeClamp T s < 1 from
      (max_le hT₀ (min_le_right s T)).trans_lt hT)).continuousAt.comp
      (f := heatAgeClamp T) (x := s) hc.continuousAt
  have hcpt : IsCompact ((fun x => |quarterTransport x|) '' Icc (0 : ℝ) T) := by
    apply isCompact_Icc.image_of_continuousOn
    intro s hs
    exact (quarterTransport_hasDerivAt (hs.2.trans_lt hT)).continuousAt.abs.continuousWithinAt
  obtain ⟨A,hA⟩ := hcpt.bddAbove
  have hA' (s : ℝ) : |a s| ≤ A :=
    hA ⟨heatAgeClamp T s, ⟨le_max_left _ _,max_le hT₀ (min_le_right _ _)⟩, rfl⟩
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
  have hg : Measurable (transitionDuhamelSource T w) :=
    (signedHeatDrift_measurable ha.measurable).mul
      (hw.comp (show Measurable (fun q : ℝ × ℝ => (q.1,|q.2|)) by fun_prop))
  have hgB (q : ℝ × ℝ) : |transitionDuhamelSource T w q| ≤ A * M := by
    unfold transitionDuhamelSource
    rw [abs_mul]
    exact mul_le_mul (abs_signedHeatDrift_le hA₀ hA' q) (hwb _) (abs_nonneg _) hA₀
  obtain ⟨B,hB,hfB⟩ := transitionOddProfile_deriv_bounded
  let L := B * (2 * (Real.sqrt (2 * Real.pi * η))⁻¹)
  let C₁ := 2*(A*M)*(4*T^(1/4 : ℝ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨L + C₁ + 2*M, by positivity, ?_⟩
  intro t ht z y
  have ht₀ := hη.trans_le ht.1
  have hcl : heatAgeClamp T t = t := by
    unfold heatAgeClamp
    rw [min_eq_left ht.2,max_eq_right ht₀.le]
  have hfree (x : ℝ) : transitionFreeGradient T (t,x) =
      heatConvolution (deriv transitionOddProfile) t x := by
    simp [transitionFreeGradient,hcl,ht₀,heatConvolution]
  have hgf : Measurable (deriv transitionOddProfile) :=
    (transitionOddProfile_contDiff.continuous_deriv (by norm_num)).measurable
  have hdf (x : ℝ) := heatConvolution_hasDerivAt hgf hB.le hfB ht₀ x
  have hLip : LipschitzWith (Real.toNNReal L) (heatConvolution (deriv transitionOddProfile) t) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hdf x).differentiableAt)
    intro x
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hL, (hdf x).deriv]
    change |heatGradientConvolution (fun q => deriv transitionOddProfile q.2) t 0 x| ≤ L
    have h := abs_heatGradientConvolution_le (g := fun q => deriv transitionOddProfile q.2)
      (fun q => hfB q.2) ht₀.le 0 x
    rw [integral_abs_deriv_halfHeatGaussian ht₀] at h
    apply h.trans
    unfold L
    have hi : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ (Real.sqrt (2 * Real.pi * η))⁻¹ := by
      apply inv_anti₀ (Real.sqrt_pos.2 (by positivity))
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.1 Real.two_pi_pos.le)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by norm_num)) hB.le
  by_cases hdist : |z-y| ≤ 1
  · have hs : |z-y| ≤ Real.sqrt |z-y| := by
      rw [Real.le_sqrt (abs_nonneg _) (abs_nonneg _)]
      nlinarith [mul_nonneg (abs_nonneg (z-y)) (sub_nonneg.mpr hdist)]
    have hf := hLip.dist_le_mul z y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hL,← hfree z,← hfree y] at hf
    have hf' := hf.trans (mul_le_mul_of_nonneg_left hs hL)
    have hV := heatGradientVolterra_space_halfHolder hg (mul_nonneg hA₀ hM) hgB T t z y
    rw [hcl] at hV
    have htPow : t^(1/4 : ℝ) ≤ T^(1/4 : ℝ) :=
      Real.rpow_le_rpow ht₀.le ht.2 (by norm_num)
    have hV' : |heatGradientVolterra T (transitionDuhamelSource T w) (t,z) -
        heatGradientVolterra T (transitionDuhamelSource T w) (t,y)| ≤ C₁ * Real.sqrt |z-y| := by
      apply hV.trans
      calc
        _ ≤ (2*(A*M)) * Real.sqrt |z-y| * (4*T^(1/4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htPow (by norm_num))
            (by positivity)
        _ = _ := by dsimp [C₁]; ring
    rw [hfix (t,z),hfix (t,y),add_sub_add_comm]
    have h := abs_add_le
      (transitionFreeGradient T (t,z) - transitionFreeGradient T (t,y))
      (heatGradientVolterra T (transitionDuhamelSource T w) (t,z) -
        heatGradientVolterra T (transitionDuhamelSource T w) (t,y))
    nlinarith [mul_nonneg hM (Real.sqrt_nonneg |z-y|)]
  · have hs : 1 ≤ Real.sqrt |z-y| := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_of_not_ge hdist)
    have h := abs_sub_le (w (t,z)) 0 (w (t,y))
    rw [sub_zero,zero_sub,abs_neg] at h
    have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*M by positivity)
    nlinarith [hwb (t,z),hwb (t,y), mul_nonneg hL (Real.sqrt_nonneg |z-y|),
      mul_nonneg hC₁ (Real.sqrt_nonneg |z-y|)]

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- A uniform spatial modulus lets continuous spatial difference quotients
recover joint continuity of the derivative on a time slab. -/
theorem continuousOn_gradient_of_halfHolder {U : ℝ → ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    {S : Set ℝ} (hU : Continuous (fun p : ℝ × ℝ => U p.1 p.2))
    (hd : ∀ t ∈ S, ∀ z, HasDerivAt (U t) (w (t,z)) z)
    {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ t ∈ S, ∀ x y, |w (t,x)-w (t,y)| ≤ C * Real.sqrt |x-y|) :
    ContinuousOn w (S ×ˢ (univ : Set ℝ)) := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let r := ε/(3*(C+1))
  have hr : 0 < r := by dsimp [r]; positivity
  let d := r^2
  have hd₀ : 0 < d := sq_pos_of_pos hr
  let Q := fun q : ℝ × ℝ => (U q.1 (q.2+d)-U q.1 q.2)/d
  have hshift : Continuous (fun q : ℝ × ℝ => (q.1,q.2+d)) := by fun_prop
  have hQ : Continuous Q := ((hU.comp hshift).sub hU).div_const d
  have herr (q : ℝ × ℝ) (hq : q.1 ∈ S) : dist (w q) (Q q) < ε/3 := by
    have hUc : Continuous (U q.1) := hU.comp (show Continuous (fun x : ℝ => (q.1,x)) by fun_prop)
    obtain ⟨c,hc,hqeq⟩ := exists_hasDerivAt_eq_slope (U q.1) (fun z => w (q.1,z))
      (show q.2 < q.2+d by linarith) hUc.continuousOn (fun z _ => hd q.1 hq z)
    rw [add_sub_cancel_left] at hqeq
    have hqe : w (q.1,c) = Q q := hqeq
    rw [← hqe,Real.dist_eq]
    have hsmall : |q.2-c| ≤ d := by
      rw [abs_of_neg (sub_neg.mpr hc.1)]
      linarith [hc.2]
    have hh := (hH q.1 hq q.2 c).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hsmall) hC)
    rw [show Real.sqrt d = r from Real.sqrt_sq hr.le] at hh
    have hrEq : 3*(C+1)*r = ε := by
      dsimp [r]
      field_simp [show C+1 ≠ 0 by positivity]
    exact hh.trans_lt (by nlinarith)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hQ.continuousAt (ε/3) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro q hq hdist
  have h₁ := herr q hq.1
  have h₂ := hδ' hdist
  have h₃ := herr p hp.1
  rw [dist_comm] at h₃
  exact (dist_triangle _ (Q q) _).trans_lt (by
    have h₄ := dist_triangle (Q q) (Q p) (w p)
    linarith)

theorem transitionGradient_continuousAt {T M t z : ℝ} (hT : T < 1)
    (ht : t ∈ Ioo (0 : ℝ) T) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    ContinuousAt w (t,z) := by
  have ht₀ : 0 < t := ht.1
  have hT₀ : 0 ≤ T := ht₀.le.trans ht.2.le
  obtain ⟨C,hC,hH⟩ := transitionGradient_space_halfHolder hT (half_pos ht₀)
    (show t/2 ≤ T by linarith [ht.2]) hM hw hwb hfix
  have h := continuousOn_gradient_of_halfHolder
    (transitionDuhamelTemperature_continuous hT hT₀ hM hw hwb hfix)
    (fun s _ y => transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix s y)
    hC hH
  have hmem : Icc (t/2) T ×ˢ (univ : Set ℝ) ∈ 𝓝 (t,z) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) ht.2) univ_mem
  exact (h (t,z) (mem_of_mem_nhds hmem)).continuousAt hmem

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

theorem halfHeatGaussian_scale {t : ℝ} (ht : 0 < t) (x : ℝ) :
    halfHeatGaussian t (Real.sqrt t * x) = (Real.sqrt t)⁻¹ * halfHeatGaussian 1 x := by
  unfold halfHeatGaussian
  have he : -(1/(2*t))*(Real.sqrt t*x)^2 = -(1/(2*1))*x^2 := by
    rw [mul_pow,Real.sq_sqrt ht.le]
    field_simp [ht.ne']
  rw [he,Real.sqrt_mul Real.two_pi_pos.le,mul_inv,mul_one]
  ring

theorem halfHeatCurvature_scale {t : ℝ} (ht : 0 < t) (x : ℝ) :
    halfHeatCurvature t (Real.sqrt t * x) = ((Real.sqrt t)^3)⁻¹ * halfHeatCurvature 1 x := by
  unfold halfHeatCurvature
  rw [halfHeatGaussian_scale ht,mul_pow,Real.sq_sqrt ht.le]
  have hr : (Real.sqrt t)^3 = Real.sqrt t * t := by
    calc
      _ = Real.sqrt t * (Real.sqrt t)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ht.le]
  rw [hr]
  field_simp [ht.ne',(Real.sqrt_pos.2 ht).ne']

noncomputable def heatCurvatureHalfMoment (t x : ℝ) : ℝ :=
  Real.sqrt |x| * |halfHeatCurvature t x|

theorem integrable_heatCurvatureHalfMoment {t : ℝ} (ht : 0 < t) :
    Integrable (heatCurvatureHalfMoment t) := by
  let C := (Real.sqrt (2*Real.pi*t))⁻¹ * (2/t^2 + 1/t) * Real.exp (1/(2*t))
  let B := fun x : ℝ => C * ((|x|+1) * (x^2+1) * Real.exp (-(1/(4*t))*x^2))
  have hb : 0 < 1/(4*t) := by positivity
  have hp (n : ℕ) : Integrable (fun x : ℝ => |x|^n * Real.exp (-(1/(4*t))*x^2)) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ)) ((by norm_num : (-1:ℝ) < 0).trans_le (Nat.cast_nonneg n))).abs
    simpa only [Real.rpow_natCast,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)] using h
  have hB : Integrable B := by
    have hEq : B = fun x =>
        C * ((|x|^3 * Real.exp (-(1/(4*t))*x^2) +
          |x|^2 * Real.exp (-(1/(4*t))*x^2)) +
          (|x|^1 * Real.exp (-(1/(4*t))*x^2) +
           |x|^0 * Real.exp (-(1/(4*t))*x^2))) := by
      funext x
      dsimp [B]
      rw [← sq_abs x]
      ring
    rw [hEq]
    exact (((hp 3).add (hp 2)).add ((hp 1).add (hp 0))).const_mul _
  apply hB.mono'
  · have hcurv : Measurable (halfHeatCurvature t) :=
      measurable_halfHeatCurvature.comp (show Measurable (fun x : ℝ => (t,x)) by fun_prop)
    exact ((Real.continuous_sqrt.comp continuous_abs).measurable.mul
      (continuous_abs.measurable.comp hcurv)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by
      have hs : Real.sqrt |x| ≤ |x|+1 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [abs_nonneg x,sq_nonneg |x|]
      have hc := abs_halfHeatCurvature_shift_le (d := 0) ht le_rfl le_rfl (by norm_num) x
      rw [add_zero] at hc
      unfold heatCurvatureHalfMoment
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have h := mul_le_mul hs hc (abs_nonneg _) (by positivity : 0 ≤ |x| + 1)
      exact h.trans_eq (by unfold B C curvatureMajorant; ring)

noncomputable def heatCurvatureMomentConstant : ℝ :=
  ∫ x : ℝ, heatCurvatureHalfMoment 1 x

theorem heatCurvatureMomentConstant_nonneg : 0 ≤ heatCurvatureMomentConstant :=
  integral_nonneg fun _ => by unfold heatCurvatureHalfMoment; positivity

/-- The half-Hölder cancellation turns the nonintegrable spatial kernel
norm into an exact heat-age exponent −3/4. -/
theorem integral_heatCurvatureHalfMoment {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, heatCurvatureHalfMoment t x) =
      t ^ (-3/4 : ℝ) * heatCurvatureMomentConstant := by
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.2 ht
  have scale (x : ℝ) : heatCurvatureHalfMoment t (r*x) =
      r ^ (-5/2 : ℝ) * heatCurvatureHalfMoment 1 x := by
    unfold heatCurvatureHalfMoment
    rw [halfHeatCurvature_scale ht,abs_mul,abs_mul,abs_of_pos hr,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)),Real.sqrt_mul hr.le]
    change r.sqrt * Real.sqrt |x| * ((r^3)⁻¹ * |halfHeatCurvature 1 x|) = _
    have hfac : r.sqrt * (r^3)⁻¹ = r ^ (-5/2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le,
        ← Real.rpow_add hr]
      congr 1
      norm_num
    rw [← hfac]
    ring
  have h := Measure.integral_comp_mul_left (heatCurvatureHalfMoment t) r
  simp only [scale, integral_const_mul, abs_of_pos (inv_pos.mpr hr), smul_eq_mul] at h
  have hfac : r * r ^ (-5/2 : ℝ) = t ^ (-3/4 : ℝ) := by
    have h₁ : r * r ^ (-5/2 : ℝ) = r ^ (-3/2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr]
      congr 1
      norm_num
    rw [h₁]
    change (Real.sqrt t) ^ (-3/2 : ℝ) = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1
    norm_num
  unfold heatCurvatureMomentConstant
  rw [← hfac, mul_assoc,h,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

theorem abs_heatCurvatureConvolution_le_of_centered_halfHolder {g : ℝ → ℝ}
    (hg : Measurable g) {M L t : ℝ} (hB : ∀ x, |g x| ≤ M) (_hL : 0 ≤ L)
    (ht : 0 < t) {z : ℝ} (hholder : ∀ x, |g (z-x)-g z| ≤ L * Real.sqrt |x|) :
    |heatCurvatureConvolution g t z| ≤
      L * (t ^ (-3/4 : ℝ) * heatCurvatureMomentConstant) := by
  rw [heatCurvatureConvolution_cancel hg hB ht]
  have h := norm_integral_le_of_norm_le
    (f := fun x => halfHeatCurvature t x * (g (z-x)-g z))
    ((integrable_heatCurvatureHalfMoment ht).const_mul L)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hholder x) (abs_nonneg _)).trans_eq
        (by unfold heatCurvatureHalfMoment; ring))
  simpa only [Real.norm_eq_abs,integral_const_mul,integral_heatCurvatureHalfMoment ht] using h

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

theorem heatConvolution_eq_scaled {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (z : ℝ) :
    heatConvolution f r z = ∫ x : ℝ, halfHeatGaussian 1 x * f (z - Real.sqrt r * x) := by
  let F := fun x : ℝ => halfHeatGaussian r x * f (z-x)
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have h := Measure.integral_comp_mul_left F (Real.sqrt r)
  simp only [F, halfHeatGaussian_scale hr, mul_assoc, integral_const_mul,
    abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at h
  exact mul_left_cancel₀ (inv_ne_zero hs.ne') h.symm

set_option maxHeartbeats 800000 in
/-- Zero-age limit with a varying source slice. Continuity is needed only
at the endpoint in question. -/
theorem tendsto_heatConvolution_source_zero {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {M s z : ℝ} (_hM : 0 ≤ M) (hb : ∀ p, |g p| ≤ M)
    (hc : ContinuousAt g (s,z)) :
    Tendsto (fun p : ℝ × ℝ =>
      heatConvolution (fun y => g (p.2,y)) p.1 z)
      (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ),s)) (𝓝 (g (s,z))) := by
  let K := fun x : ℝ => halfHeatGaussian 1 x
  let L := 𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ),s)
  let F := fun (p : ℝ × ℝ) x => K x * g (p.2,z - Real.sqrt p.1*x)
  have hK : Measurable K := by unfold K halfHeatGaussian; fun_prop
  have hi : Integrable K := (integrable_exp_neg_mul_sq (by norm_num : 0 < 1/(2*(1:ℝ)))).const_mul _
  have hlim : Tendsto (fun p => ∫ x, F p x) L (𝓝 (∫ x, K x * g (s,z))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun x => M * |K x|)
    · exact Eventually.of_forall fun p =>
        (hK.mul (hg.comp (show Measurable (fun x : ℝ => (p.2,z - Real.sqrt p.1*x)) by fun_prop))).aestronglyMeasurable
    · exact Eventually.of_forall fun p => Eventually.of_forall fun x => by
        simp only [Real.norm_eq_abs, F, abs_mul]
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    · exact hi.abs.const_mul M
    · exact Eventually.of_forall fun x => by
        have harg : Continuous (fun p : ℝ × ℝ => (p.2,z - Real.sqrt p.1*x)) := by fun_prop
        have hh : Tendsto (fun p : ℝ × ℝ => (p.2,z - Real.sqrt p.1*x)) L (𝓝 (s,z)) := by
          simpa using (harg.continuousAt (x := ((0 : ℝ),s))).tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_const_nhds.mul (hc.tendsto.comp hh)
  have hmass : (∫ x, K x * g (s,z)) = g (s,z) := by
    rw [integral_mul_const, integral_halfHeatGaussian (by norm_num : (0:ℝ)<1), one_mul]
  rw [hmass] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (heatConvolution_eq_scaled (f := fun y => g (p.2,y)) (show 0 < p.1 from hp.1) z).symm

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1200000 in
/-- The added or removed interval in a Duhamel time difference quotient
contributes the source value. For decreasing time the heat age is measured
from the original observation time, so it is positive on the removed strip. -/
theorem duhamel_movingEndpoint_hasDerivAt {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {M t z : ℝ} (hM : 0 ≤ M) (hb : ∀ p, |g p| ≤ M)
    (hc : ContinuousAt g (t,z)) :
    HasDerivAt
      (fun u => ∫ s in t..u,
        heatConvolution (fun x => g (s,x)) (max t u-s) z)
      (g (t,z)) t := by
  let F := fun u s : ℝ => heatConvolution (fun x => g (s,x)) (max t u-s) z
  have hm (u : ℝ) : Measurable (F u) := (measurable_heatConvolution hg).comp
    (show Measurable (fun s : ℝ => (max t u-s,s,z)) by fun_prop)
  have hi (u : ℝ) : IntervalIntegrable (F u) volume t u := by
    apply (intervalIntegrable_const (c := M)).mono_fun (hm u).aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_uIoc).mono fun s hs => by
      change ‖F u s‖ ≤ ‖M‖
      simp only [Real.norm_eq_abs, abs_of_nonneg hM]
      exact abs_heatConvolution_le hM (fun y => hb (s,y)) (sub_nonneg.mpr hs.2) z
  rw [hasDerivAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hlim := tendsto_heatConvolution_source_zero hg hM hb hc
  have hclose := (Metric.tendsto_nhds.1 hlim) (ε/2) (half_pos hε)
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hclose
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ), self_mem_nhdsWithin] with u hu hne
  have hne' : u-t ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
  have hu' : |u-t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
  have hbound : ∀ᵐ s : ℝ, s ∈ Ι t u → ‖F u s - g (t,z)‖ ≤ ε/2 := by
    have hae : ∀ᵐ s : ℝ ∂volume, s ≠ max t u := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [hae] with s hs hs'
    change min t u < s ∧ s ≤ max t u at hs'
    have hage : 0 < max t u-s := sub_pos.mpr (lt_of_le_of_ne hs'.2 hs)
    have hx : |max t u-s| < δ := by
      rw [abs_of_pos hage]
      by_cases htu : t ≤ u
      · rw [max_eq_right htu, min_eq_left htu] at hs'
        rw [max_eq_right htu]
        rw [abs_of_nonneg (sub_nonneg.mpr htu)] at hu'
        linarith [hs'.1]
      · have hut := le_of_not_ge htu
        rw [max_eq_left hut, min_eq_right hut] at hs'
        rw [max_eq_left hut]
        rw [abs_of_nonpos (sub_nonpos.mpr hut)] at hu'
        linarith [hs'.1]
    have hy : |s-t| < δ := by
      by_cases htu : t ≤ u
      · rw [max_eq_right htu, min_eq_left htu] at hs'
        rw [abs_of_nonneg (sub_nonneg.mpr htu)] at hu'
        rw [abs_of_nonneg (sub_nonneg.mpr hs'.1.le)]
        linarith [hs'.2]
      · have hut := le_of_not_ge htu
        rw [max_eq_left hut, min_eq_right hut] at hs'
        rw [abs_of_nonpos (sub_nonpos.mpr hut)] at hu'
        rw [abs_of_nonpos (sub_nonpos.mpr hs'.2)]
        linarith [hs'.1]
    have hpair : (max t u-s,s) ∈ Metric.ball ((0 : ℝ),t) δ := by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hx hy
    have hh := hsub (show (max t u-s,s) ∈ V ∩ (Ioi 0 ×ˢ univ) from ⟨hball hpair,⟨hage,mem_univ s⟩⟩)
    exact le_of_lt (by simpa [F, Real.dist_eq, Real.norm_eq_abs] using hh)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound
  have heq : (∫ s in t..u, F u s - g (t,z)) =
      (∫ s in t..u, F u s) - (u-t)*g (t,z) := by
    rw [intervalIntegral.integral_sub (hi u) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [heq, Real.norm_eq_abs] at hnorm
  simp only [slope_def_field, intervalIntegral.integral_same, sub_zero, Real.dist_eq]
  change |(∫ s in t..u, F u s)/(u-t) - g (t,z)| < ε
  have he : (∫ s in t..u, F u s)/(u-t) - g (t,z) =
      ((∫ s in t..u, F u s) - (u-t)*g (t,z))/(u-t) := by field_simp [hne']
  rw [he, abs_div]
  exact ((div_le_iff₀ (abs_pos.mpr hne')).2 (by simpa only [mul_comm] using hnorm)).trans_lt (half_lt_self hε)

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- The odd source is continuous in the interior of either half-line. -/
theorem transitionDuhamelSource_continuousAt {T M t z : ℝ} (hT : T < 1)
    (ht : t ∈ Ioo (0 : ℝ) T) (hz : z ≠ 0) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    ContinuousAt (transitionDuhamelSource T w) (t,z) := by
  let a := fun s => quarterTransport (heatAgeClamp T s)
  have hT₀ : 0 ≤ T := ht.1.le.trans ht.2.le
  have hc : Continuous (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun s =>
    (quarterTransport_hasDerivAt (show heatAgeClamp T s < 1 from
      (max_le hT₀ (min_le_right s T)).trans_lt hT)).continuousAt.comp
      (f := heatAgeClamp T) (x := s) hc.continuousAt
  have hwa := transitionGradient_continuousAt (z := |z|) hT ht hM hw hwb hfix
  have hproj : Continuous (fun p : ℝ × ℝ => (p.1,|p.2|)) := by fun_prop
  have hh : ContinuousAt (fun p : ℝ × ℝ => w (p.1,|p.2|)) (t,z) :=
    hwa.comp (f := fun p : ℝ × ℝ => (p.1,|p.2|)) (x := (t,z)) hproj.continuousAt
  have hA : Continuous (fun p : ℝ × ℝ => a p.1) := ha.comp continuous_fst
  rcases lt_or_gt_of_ne hz with hn | hp
  · apply (hA.neg.continuousAt.mul hh).congr_of_eventuallyEq
    have hneigh : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,z), p.2 ∈ Iio (0 : ℝ) :=
      continuous_snd.continuousAt (x := (t,z)) (Iio_mem_nhds hn)
    filter_upwards [hneigh] with p h
    have h' : p.2 < 0 := h
    simp [transitionDuhamelSource,signedHeatDrift,a,h',not_lt.mpr h'.le]
  · apply (hA.continuousAt.mul hh).congr_of_eventuallyEq
    have hneigh : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,z), p.2 ∈ Ioi (0 : ℝ) :=
      continuous_snd.continuousAt (x := (t,z)) (Ioi_mem_nhds hp)
    filter_upwards [hneigh] with p h
    have h' : 0 < p.2 := h
    simp [transitionDuhamelSource,signedHeatDrift,a,h']

theorem transitionDuhamelSource_bounded_measurable {T M : ℝ} (hT : T < 1)
    (hT₀ : 0 ≤ T) (hM : 0 ≤ M) {w : ℝ × ℝ → ℝ} (hw : Measurable w)
    (hwb : ∀ p, |w p| ≤ M) :
    Measurable (transitionDuhamelSource T w) ∧
      ∃ B ≥ 0, ∀ p, |transitionDuhamelSource T w p| ≤ B := by
  let a := fun s => quarterTransport (heatAgeClamp T s)
  have hcl : Continuous (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
  have hm (s : ℝ) : heatAgeClamp T s ∈ Icc 0 T :=
    ⟨le_max_left _ _,max_le hT₀ (min_le_right _ _)⟩
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun s =>
    (quarterTransport_hasDerivAt ((hm s).2.trans_lt hT)).continuousAt.comp
      (f := heatAgeClamp T) (x := s) hcl.continuousAt
  have hcpt : IsCompact ((fun x => |quarterTransport x|) '' Icc (0 : ℝ) T) := by
    apply isCompact_Icc.image_of_continuousOn
    intro s hs
    exact (quarterTransport_hasDerivAt (hs.2.trans_lt hT)).continuousAt.abs.continuousWithinAt
  obtain ⟨A,hA⟩ := hcpt.bddAbove
  have hA' (s : ℝ) : |a s| ≤ A := hA ⟨_,hm s,rfl⟩
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
  refine ⟨(signedHeatDrift_measurable ha.measurable).mul
    (hw.comp (show Measurable (fun q : ℝ × ℝ => (q.1,|q.2|)) by fun_prop)),A*M,
    mul_nonneg hA₀ hM,fun q => ?_⟩
  unfold transitionDuhamelSource
  rw [abs_mul]
  exact mul_le_mul (abs_signedHeatDrift_le hA₀ hA' q) (hwb _) (abs_nonneg _) hA₀

theorem transitionDuhamel_movingEndpoint_hasDerivAt {T M t z : ℝ} (hT : T < 1)
    (ht : t ∈ Ioo (0 : ℝ) T) (hz : 0 < z) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    HasDerivAt (fun u => ∫ s in t..u,
      heatConvolution (fun x => transitionDuhamelSource T w (s,x)) (max t u-s) z)
      (quarterTransport t * w (t,z)) t := by
  let g := transitionDuhamelSource T w
  obtain ⟨hg,B,hB,hgb⟩ :=
    transitionDuhamelSource_bounded_measurable hT (ht.1.le.trans ht.2.le) hM hw hwb
  have h := duhamel_movingEndpoint_hasDerivAt hg hB hgb
    (transitionDuhamelSource_continuousAt hT ht hz.ne' hM hw hwb hfix)
  have hcl : heatAgeClamp T t = t := by
    unfold heatAgeClamp
    rw [min_eq_left ht.2.le,max_eq_right ht.1.le]
  simpa [g,transitionDuhamelSource,signedHeatDrift,hz,hcl,abs_of_pos hz] using h

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

theorem measurable_heatCurvatureConvolution {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun p : ℝ × ℝ × ℝ =>
      heatCurvatureConvolution (fun y => g (p.2.1,y)) p.1 p.2.2) := by
  have h₁ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.1,p.2)) := by fun_prop
  have h₂ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.2.1,p.1.2.2-p.2)) := by fun_prop
  exact ((measurable_halfHeatCurvature.comp h₁).mul
    (hg.comp h₂)).stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 1600000 in
/-- Once cancellation provides a time-integrable local majorant for the
curvature convolution, the actual Duhamel response has a second spatial derivative. -/

theorem duhamelResponse_hasDerivAt_second_of_dominated {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {M t z : ℝ} (hM : 0 ≤ M) (hB : ∀ p, |g p| ≤ M)
    (ht : 0 ≤ t) {N : Set ℝ} (hN : N ∈ 𝓝 z) {B : ℝ → ℝ}
    (hI : IntervalIntegrable B volume 0 t)
    (hdom : ∀ᵐ s : ℝ, s ∈ Ι (0 : ℝ) t → ∀ y ∈ N,
      |heatCurvatureConvolution (fun x => g (s,x)) (t-s) y| ≤ B s) :
    HasDerivAt (deriv (duhamelResponse g t))
      (∫ s in (0 : ℝ)..t, heatCurvatureConvolution (fun x => g (s,x)) (t-s) z) z := by
  let F := fun y s => heatGradientConvolution g (t-s) s y
  let D := fun y s => heatCurvatureConvolution (fun x => g (s,x)) (t-s) y
  have hmF (y : ℝ) : Measurable (F y) :=
    (measurable_heatGradientConvolution hg).comp
      (show Measurable (fun s : ℝ => (t-s,s,y)) by fun_prop)
  have hmD (y : ℝ) : Measurable (D y) :=
    (measurable_heatCurvatureConvolution hg).comp
      (show Measurable (fun s : ℝ => (t-s,s,y)) by fun_prop)
  have hd : ∀ᵐ s : ℝ, s ∈ Ι (0 : ℝ) t → ∀ y ∈ N,
      HasDerivAt (fun x => F x s) (D y s) y := by
    exact Eventually.of_forall fun s hs y _ => by
      rw [uIoc_of_le ht] at hs
      by_cases heq : s = t
      · subst s
        have hz : deriv (halfHeatGaussian 0) = fun _ => 0 := by
          funext x
          rw [(halfHeatGaussian_hasDerivAt 0 x).deriv]
          simp
        have hG : halfHeatGaussian 0 = fun _ => 0 := by
          funext x
          simp [halfHeatGaussian]
        simpa [F,D,heatGradientConvolution,heatCurvatureConvolution,halfHeatCurvature,hG,hz]
          using (hasDerivAt_const y (0 : ℝ))
      have hage := sub_pos.mpr (lt_of_le_of_ne hs.2 heq)
      have hsmeas : Measurable (fun x : ℝ => g (s,x)) :=
        hg.comp (show Measurable (fun x : ℝ => (s,x)) by fun_prop)
      have hEq : (fun x => F x s) = deriv (heatConvolution (fun x => g (s,x)) (t-s)) := by
        funext x
        exact (heatConvolution_hasDerivAt hsmeas hM (fun q => hB (s,q)) hage x).deriv.symm
      rw [hEq]
      exact heatConvolution_hasDerivAt_second hsmeas hM (fun q => hB (s,q)) hage y
  have hDom : ∀ᵐ s : ℝ, s ∈ Ι (0 : ℝ) t → ∀ y ∈ N, ‖D y s‖ ≤ B s := by
    simpa only [D,Real.norm_eq_abs] using hdom
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hN
    (Eventually.of_forall fun y => (hmF y).aestronglyMeasurable)
    (heatGradientConvolution_intervalIntegrable hg hB ht z)
    (hmD z).aestronglyMeasurable hDom hI hd).2
  have hEq : (fun y => ∫ s in (0 : ℝ)..t, F y s) = deriv (duhamelResponse g t) := by
    funext y
    exact (duhamelResponse_hasDerivAt hg hM hB ht y).deriv.symm
  rw [hEq] at h
  exact h

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1600000 in
/-- Spatial second differentiability of the actual short-time Duhamel
temperature at positive interior points. The bound near heat age zero
uses the real fixed point's spatial modulus; the boundary jump is separated. -/
theorem transitionDuhamelTemperature_hasDerivAt_spaceGradient {T M : ℝ}
    (hT : T < 1) (hM : 0 ≤ M) {w : ℝ × ℝ → ℝ} (hw : Measurable w)
    (hwb : ∀ p, |w p| ≤ M) (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p)
    {t z : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (hz : 0 < z) :
    HasDerivAt (deriv (transitionDuhamelTemperature T w t))
      (heatGradientConvolution (fun p => deriv transitionOddProfile p.2) t 0 z +
        ∫ s in (0 : ℝ)..t, heatCurvatureConvolution (fun x => transitionDuhamelSource T w (s,x)) (t-s) z) z := by
  have htpos : 0 < t := ht.1
  let η := t/2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηT : η ≤ T := by dsimp [η]; linarith [ht.1,ht.2]
  have hT₀ : 0 ≤ T := ht.1.le.trans ht.2
  obtain ⟨C,hC,hholder⟩ := transitionGradient_space_halfHolder hT hη hηT hM hw hwb hfix
  let a := fun s => quarterTransport (heatAgeClamp T s)
  let g := transitionDuhamelSource T w
  have hc : Continuous (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun s =>
    (quarterTransport_hasDerivAt (show heatAgeClamp T s < 1 from (max_le hT₀ (min_le_right s T)).trans_lt hT)).continuousAt.comp (f := heatAgeClamp T) (x := s)
      hc.continuousAt
  have hcpt : IsCompact ((fun x => |quarterTransport x|) '' Icc (0 : ℝ) T) := by
    apply isCompact_Icc.image_of_continuousOn
    intro s hs
    exact (quarterTransport_hasDerivAt (hs.2.trans_lt hT)).continuousAt.abs.continuousWithinAt
  obtain ⟨A,hA⟩ := hcpt.bddAbove
  have hA' (s : ℝ) : |a s| ≤ A :=
    hA ⟨heatAgeClamp T s,⟨le_max_left _ _,max_le hT₀ (min_le_right _ _)⟩,rfl⟩
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
  let B := A*M
  have hB : 0 ≤ B := mul_nonneg hA₀ hM
  have hg : Measurable g :=
    (signedHeatDrift_measurable ha.measurable).mul
      (hw.comp (show Measurable (fun q : ℝ × ℝ => (q.1,|q.2|)) by fun_prop))
  have hgB (q : ℝ × ℝ) : |g q| ≤ B := by
    unfold g transitionDuhamelSource
    rw [abs_mul]
    exact mul_le_mul (abs_signedHeatDrift_le hA₀ hA' q) (hwb _) (abs_nonneg _) hA₀
  let L := A*C + 2*B / Real.sqrt (z/2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hsource (s : ℝ) (hs : s ∈ Icc η T) (y : ℝ) (hy : z/2 < y) (x : ℝ) :
      |g (s,y-x) - g (s,y)| ≤ L * Real.sqrt |x| := by
    have hy₀ : 0 < y := (by positivity : 0 < z/2).trans hy
    by_cases hx : 0 < y-x
    · have h := hholder s hs (y-x) y
      rw [show y-x-y = -x by ring,abs_neg] at h
      have hEq : g (s,y-x)-g (s,y) = a s * (w (s,y-x) - w (s,y)) := by
        unfold g transitionDuhamelSource signedHeatDrift
        simp only [hx,hy₀,if_true,abs_of_pos]
        ring
      rw [hEq,abs_mul]
      have h' := mul_le_mul (hA' s) h (abs_nonneg _) hA₀
      dsimp [L]
      nlinarith [mul_nonneg (div_nonneg (by positivity : 0 ≤ 2*B)
        (Real.sqrt_nonneg (z/2))) (Real.sqrt_nonneg |x|)]
    · have hx' : z/2 ≤ |x| := by
        have hx₁ := le_of_not_gt hx
        linarith [le_abs_self x]
      have hroot := Real.sqrt_le_sqrt hx'
      have hroot₀ : 0 < Real.sqrt (z/2) := Real.sqrt_pos.2 (by positivity)
      have htri := abs_sub_le (g (s,y-x)) 0 (g (s,y))
      rw [sub_zero,zero_sub,abs_neg] at htri
      have hterm : 2*B ≤ (2*B / Real.sqrt (z/2)) * Real.sqrt |x| := by
        have hmul := mul_le_mul_of_nonneg_left hroot (div_nonneg (by positivity : 0 ≤ 2*B) hroot₀.le)
        have hcancel : (2*B / Real.sqrt (z/2)) * Real.sqrt (z/2) = 2*B :=
          div_mul_cancel₀ _ hroot₀.ne'
        rwa [hcancel] at hmul
      dsimp [L]
      nlinarith [hgB (s,y-x),hgB (s,y),mul_nonneg (mul_nonneg hA₀ hC) (Real.sqrt_nonneg |x|)]
  let bound := fun s => B*(4/t) + (L*heatCurvatureMomentConstant)*(t-s)^(-3/4 : ℝ)
  have hI : IntervalIntegrable bound volume 0 t := by
    have hi := (intervalIntegral.intervalIntegrable_rpow'
      (a := t-t) (b := t-0) (by norm_num : (-1 : ℝ) < -3/4)).comp_sub_left t
    have hi' : IntervalIntegrable (fun s : ℝ => (t-s)^(-3/4 : ℝ)) volume 0 t := by
      simpa using hi.symm
    exact (intervalIntegrable_const).add (hi'.const_mul _)
  have hdom : ∀ᵐ s : ℝ, s ∈ Ι (0 : ℝ) t → ∀ y ∈ Ioi (z/2),
      |heatCurvatureConvolution (fun x => g (s,x)) (t-s) y| ≤ bound s := by
    exact Eventually.of_forall fun s hs y hy => by
      rw [uIoc_of_le ht.1.le] at hs
      by_cases hst : s = t
      · subst s
        have hz0 : halfHeatCurvature 0 = fun _ => 0 := by
          funext x
          simp [halfHeatCurvature,halfHeatGaussian]
        simp only [sub_self,heatCurvatureConvolution,hz0,zero_mul,integral_zero,abs_zero]
        unfold bound
        rw [sub_self,Real.zero_rpow (by norm_num),mul_zero,add_zero]
        exact mul_nonneg hB (div_nonneg (by norm_num) htpos.le)
      have hage := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
      have hsmeas : Measurable (fun x : ℝ => g (s,x)) :=
        hg.comp (show Measurable (fun x : ℝ => (s,x)) by fun_prop)
      by_cases hlate : η ≤ s
      · have h := abs_heatCurvatureConvolution_le_of_centered_halfHolder hsmeas
          (fun x => hgB (s,x)) hL hage
          (hsource s ⟨hlate,hs.2.trans ht.2⟩ y hy)
        unfold bound
        apply h.trans
        have hpos : 0 ≤ B*(4/t) := mul_nonneg hB (div_nonneg (by norm_num) htpos.le)
        -- Both occurrences of rpow below have a real exponent.
        change L * ((t-s)^(-3/4 : ℝ) * heatCurvatureMomentConstant) ≤
          B*(4/t) + (L*heatCurvatureMomentConstant)*(t-s)^(-3/4 : ℝ)
        linarith
      · have h := abs_heatCurvatureConvolution_le hage hB (fun x => hgB (s,x)) y
        have h2 : 2 / (t-s) ≤ 4 / t := by
          have hc : 1/(t-s) ≤ 1/(t/2) := one_div_le_one_div_of_le
            (by positivity) (by dsimp [η] at hlate; linarith)
          calc
            2 / (t-s) = 2 * (1/(t-s)) := by ring
            _ ≤ 2 * (1/(t/2)) := mul_le_mul_of_nonneg_left hc (by norm_num)
            _ = 4 / t := by ring
        refine h.trans ((mul_le_mul_of_nonneg_left h2 hB).trans ?_)
        unfold bound
        exact le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg hL heatCurvatureMomentConstant_nonneg) (Real.rpow_nonneg hage.le _))
  have hresp := duhamelResponse_hasDerivAt_second_of_dominated hg hB
    (M := B) (fun p => hgB p) ht.1.le (Ioi_mem_nhds (by linarith : z/2 < z)) hI hdom
  have hcl : heatAgeClamp T t = t := by
    unfold heatAgeClamp
    rw [min_eq_left ht.2,max_eq_right ht.1.le]
  obtain ⟨M₀,hM₀,hB₀⟩ := transitionOddProfile_deriv_bounded
  have hf' : Continuous (deriv transitionOddProfile) :=
    transitionOddProfile_contDiff.continuous_deriv (by norm_num)
  have hfree (x : ℝ) : transitionFreeGradient T (t,x) =
      heatConvolution (deriv transitionOddProfile) t x := by
    simp [transitionFreeGradient,hcl,ht.1,heatConvolution]
  have hf := heatConvolution_hasDerivAt hf'.measurable hM₀.le hB₀ ht.1 z
  have hder : deriv (transitionDuhamelTemperature T w t) =
      fun x => heatConvolution (deriv transitionOddProfile) t x +
        deriv (duhamelResponse g t) x := by
    funext x
    have h := (transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix t x).deriv
    rw [h,hfix (t,x),hfree x]
    have hr := (duhamelResponse_hasDerivAt hg hB (fun p => hgB p) ht.1.le x).deriv
    rw [hr]
    unfold heatGradientVolterra
    rw [hcl]
  rw [hder]
  exact hf.add hresp

theorem transitionDuhamelTemperature_hasSecondSpaceDeriv {T M : ℝ}
    (hT : T < 1) (hM : 0 ≤ M) {w : ℝ × ℝ → ℝ} (hw : Measurable w)
    (hwb : ∀ p, |w p| ≤ M) (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p)
    {t z : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (hz : 0 < z) :
    DifferentiableAt ℝ (deriv (transitionDuhamelTemperature T w t)) z :=
  (transitionDuhamelTemperature_hasDerivAt_spaceGradient hT hM hw hwb hfix ht hz).differentiableAt

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

/-- Integrating the heat-age derivative back to zero recovers the source
value, provided the curvature convolution is integrable there. -/
theorem heatConvolution_eq_add_integral_curvature {f : ℝ → ℝ}
    (hf : Measurable f) {M r z : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M)
    (hc : ContinuousAt f z) (hr : 0 < r)
    (hi : IntervalIntegrable (fun a => heatCurvatureConvolution f a z) volume 0 r) :
    heatConvolution f r z = f z +
      (1/2) * ∫ a in (0 : ℝ)..r, heatCurvatureConvolution f a z := by
  let g : ℝ × ℝ → ℝ := fun p => f p.2
  have hg : Measurable g := hf.comp measurable_snd
  have hcg : ContinuousAt g ((0 : ℝ),z) := hc.comp (f := Prod.snd) (x := (0,z))
    continuous_snd.continuousAt
  have hz := tendsto_heatConvolution_source_zero hg hM (fun p => hb p.2) hcg
  have hpath : Tendsto (fun a : ℝ => (a, (0 : ℝ))) (𝓝[>] (0 : ℝ))
      (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ),0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(show Continuous (fun a : ℝ => (a, (0 : ℝ))) by fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, (show ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a ∈ Ioi 0 from self_mem_nhdsWithin).mono fun a ha => ⟨ha,mem_univ _⟩⟩
  have hz' : Tendsto (fun a => heatConvolution f a z) (𝓝[>] (0 : ℝ)) (𝓝 (f z)) :=
    hz.comp hpath
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr
    (fun a ha => heatConvolution_hasDerivAt_time hf hM hb ha.1 z)
    (hi.const_mul (1/2)) hz'
    ((heatConvolution_hasDerivAt_time hf hM hb hr z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_const_mul] at he
  linarith

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

/-- Reorder integrals over the causal time triangle. -/
theorem integral_timeTriangle_swap {K : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hi : Integrable (fun p : ℝ × ℝ => (Ioi p.1).indicator (K p.1) p.2)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t)))) :
    (∫ s in (0 : ℝ)..t, ∫ v in s..t, K s v) =
      ∫ v in (0 : ℝ)..t, ∫ s in (0 : ℝ)..v, K s v := by
  simp only [intervalIntegral.integral_of_le ht]
  calc
    _ = ∫ s in Ioc (0 : ℝ) t, ∫ v in Ioc (0 : ℝ) t, (Ioi s).indicator (K s) v := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      dsimp only
      have he : Ioc (0 : ℝ) t ∩ Ioi s = Ioc s t := by
        ext v
        simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.1.trans h.1,h.2⟩,h.1⟩⟩
      rw [intervalIntegral.integral_of_le hs.2, setIntegral_indicator measurableSet_Ioi, he]
    _ = ∫ v in Ioc (0 : ℝ) t, ∫ s in Ioc (0 : ℝ) t, (Ioi s).indicator (K s) v :=
      integral_integral_swap hi
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      change (∫ s in Ioc (0 : ℝ) t, (Iio v).indicator (fun s => K s v) s) =
        ∫ s in (0 : ℝ)..v, K s v
      have he : Ioc (0 : ℝ) t ∩ Iio v = Ioo 0 v := by
        ext s
        simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hv.2⟩,h.2⟩⟩
      rw [setIntegral_indicator measurableSet_Iio, he, intervalIntegral.integral_of_le hv.1.le,
        integral_Ioc_eq_integral_Ioo]

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

noncomputable def duhamelCurvatureHistory (g : ℝ × ℝ → ℝ) (t z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, heatCurvatureConvolution (fun x => g (s,x)) (t-s) z

set_option maxHeartbeats 1200000 in
theorem measurable_duhamelCurvatureHistory {g : ℝ × ℝ → ℝ} (hg : Measurable g) (z : ℝ) :
    Measurable (fun v => duhamelCurvatureHistory g v z) := by
  let F := fun p : ℝ × ℝ => heatCurvatureConvolution (fun x => g (p.2,x)) (p.1-p.2) z
  have hF : Measurable F := (measurable_heatCurvatureConvolution hg).comp
    (show Measurable (fun p : ℝ × ℝ => (p.1-p.2,p.2,z)) by fun_prop)
  have h₁ : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have h₂ : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ 0} :=
    (measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  have hm₁ := (hF.indicator h₁).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) |>.measurable
  have hm₂ := (hF.indicator h₂).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) |>.measurable
  convert hm₁.sub hm₂ using 1
  funext v
  rw [duhamelCurvatureHistory, intervalIntegral, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  rfl

set_option maxHeartbeats 1200000 in
/-- The time derivative of the full response, including the source term.
The hypotheses isolate time-diagonal integrability and continuity of the
curvature history from the differentiation of the moving endpoint. -/
theorem duhamelResponse_hasDerivAt_time_of_history {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {M t z : ℝ} (hM : 0 ≤ M) (hB : ∀ p, |g p| ≤ M) (ht : 0 < t)
    (hz : ContinuousAt (fun s => g (s,z)) t)
    (hcont : ContinuousAt (fun v => duhamelCurvatureHistory g v z) t)
    (hI : IntervalIntegrable (fun v => duhamelCurvatureHistory g v z) volume 0 t)
    (htri : ∀ᶠ u in 𝓝 t,
      Integrable (fun p : ℝ × ℝ => (Ioi p.1).indicator
        (fun v => heatCurvatureConvolution (fun x => g (p.1,x)) (v-p.1) z) p.2)
        ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))))
    (hslice : ∀ᶠ u in 𝓝 t, ∀ s ∈ Ioo (0 : ℝ) u,
      ContinuousAt (fun x => g (s,x)) z ∧
      IntervalIntegrable (fun a => heatCurvatureConvolution (fun x => g (s,x)) a z)
        volume 0 (u-s)) :
    HasDerivAt (fun u => duhamelResponse g u z)
      (g (t,z) + (1/2)*duhamelCurvatureHistory g t z) t := by
  let G := fun s => g (s,z)
  have hmg : Measurable G := hg.comp (by fun_prop)
  have hiG : IntervalIntegrable G volume 0 t := by
    apply (intervalIntegrable_const (c := M)).mono_fun hmg.aestronglyMeasurable
    exact Eventually.of_forall fun s => by simpa [G,Real.norm_eq_abs,abs_of_nonneg hM] using hB (s,z)
  have hh := intervalIntegral.integral_hasDerivAt_right hI
    (measurable_duhamelCurvatureHistory hg z).stronglyMeasurable.stronglyMeasurableAtFilter hcont
  have hd := intervalIntegral.integral_hasDerivAt_right hiG
    hmg.stronglyMeasurable.stronglyMeasurableAtFilter hz
  refine (hd.add (hh.const_mul (1/2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht,htri,hslice] with u hu htu hsu
  have hu₀ : 0 ≤ u := hu.le
  let K := fun s v => heatCurvatureConvolution (fun x => g (s,x)) (v-s) z
  have hswap := integral_timeTriangle_swap (K := K) hu₀ htu
  have hsplit : (∫ s in (0 : ℝ)..u, ∫ v in s..u, K s v) =
      ∫ s in (0 : ℝ)..u, duhamelCurvatureHistory g s z := hswap
  have hInt : IntervalIntegrable (fun s => ∫ v in s..u, K s v) volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀]
    apply htu.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change (∫ v in Ioc (0 : ℝ) u, (Ioi s).indicator (K s) v) = ∫ v in s..u, K s v
    have he : Ioc (0 : ℝ) u ∩ Ioi s = Ioc s u := by
      ext v
      simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.1.trans h.1,h.2⟩,h.1⟩⟩
    rw [intervalIntegral.integral_of_le hs.2, setIntegral_indicator measurableSet_Ioi,he]
  have hiGu : IntervalIntegrable G volume 0 u := by
    apply (intervalIntegrable_const (c := M)).mono_fun hmg.aestronglyMeasurable
    exact Eventually.of_forall fun s => by simpa [G,Real.norm_eq_abs,abs_of_nonneg hM] using hB (s,z)
  change duhamelResponse g u z = (∫ s in (0 : ℝ)..u, G s) +
    (1/2) * ∫ s in (0 : ℝ)..u, duhamelCurvatureHistory g s z
  rw [← hsplit, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hiGu (hInt.const_mul (1/2)),duhamelResponse]
  rw [intervalIntegral.integral_of_le hu₀,intervalIntegral.integral_of_le hu₀,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have he := heatConvolution_eq_add_integral_curvature
    (hg.comp (show Measurable (fun x : ℝ => (s,x)) by fun_prop)) hM
    (fun x => hB (s,x)) (hsu s hs).1 (sub_pos.mpr hs.2) (hsu s hs).2
  have heq : (∫ v in s..u, K s v) =
      ∫ a in (0 : ℝ)..u-s, heatCurvatureConvolution (fun x => g (s,x)) a z := by
    unfold K
    rw [intervalIntegral.integral_comp_sub_right (fun a => heatCurvatureConvolution (fun x => g (s,x)) a z) s, sub_self]
  change heatConvolution (fun x => g (s,x)) (u-s) z = G s + (1/2) * ∫ v in s..u, K s v
  rw [heq]
  exact he

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1200000 in
theorem transitionDuhamelTemperature_heat_of_history {T M t z : ℝ}
    (hT : T < 1) (ht : t ∈ Ioo (0 : ℝ) T) (hz : 0 < z) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p)
    (hcont : ContinuousAt (fun v => duhamelCurvatureHistory (transitionDuhamelSource T w) v z) t)
    (hI : IntervalIntegrable (fun v => duhamelCurvatureHistory (transitionDuhamelSource T w) v z)
      volume 0 t)
    (htri : ∀ᶠ u in 𝓝 t,
      Integrable (fun p : ℝ × ℝ => (Ioi p.1).indicator
        (fun v => heatCurvatureConvolution (fun x => transitionDuhamelSource T w (p.1,x)) (v-p.1) z) p.2)
        ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))))
    (hslice : ∀ᶠ u in 𝓝 t, ∀ s ∈ Ioo (0 : ℝ) u,
      IntervalIntegrable (fun a => heatCurvatureConvolution (fun x => transitionDuhamelSource T w (s,x)) a z)
        volume 0 (u-s)) :
    HasDerivAt (fun u => transitionDuhamelTemperature T w u z)
      ((1/2) * deriv (deriv (transitionDuhamelTemperature T w t)) z +
        quarterTransport t * deriv (transitionDuhamelTemperature T w t) z) t := by
  let g := transitionDuhamelSource T w
  have hT₀ : 0 ≤ T := ht.1.le.trans ht.2.le
  obtain ⟨hg,B,hB,hgb⟩ := transitionDuhamelSource_bounded_measurable hT hT₀ hM hw hwb
  have hcontg (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) : ContinuousAt g (s,z) :=
    transitionDuhamelSource_continuousAt hT hs hz.ne' hM hw hwb hfix
  have hcslice : ∀ᶠ u in 𝓝 t, ∀ s ∈ Ioo (0 : ℝ) u,
      ContinuousAt (fun x => g (s,x)) z ∧
      IntervalIntegrable (fun a => heatCurvatureConvolution (fun x => g (s,x)) a z)
        volume 0 (u-s) := by
    filter_upwards [Iio_mem_nhds ht.2,hslice] with u hu hsu s hs
    exact ⟨(hcontg s ⟨hs.1,hs.2.trans hu⟩).comp
      (f := fun x : ℝ => (s,x)) (x := z)
      (show Continuous (fun x : ℝ => (s,x)) by fun_prop).continuousAt, hsu s hs⟩
  have hgtime : ContinuousAt (fun s => g (s,z)) t := (hcontg t ht).comp
    (f := fun s : ℝ => (s,z)) (x := t)
    (show Continuous (fun s : ℝ => (s,z)) by fun_prop).continuousAt
  have hresp := duhamelResponse_hasDerivAt_time_of_history hg hB hgb ht.1 hgtime hcont hI htri hcslice
  have hprof := transitionOddProfile_contDiff.continuous.measurable
  have hfree := heatConvolution_hasDerivAt_time hprof (by norm_num : (0:ℝ) ≤ 2)
    transitionOddProfile_abs_le ht.1 z
  have hcl (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) : heatAgeClamp T s = s := by
    unfold heatAgeClamp
    rw [min_eq_left hs.2.le,max_eq_right hs.1.le]
  have hfreex (y : ℝ) : deriv (heatConvolution transitionOddProfile t) y =
      heatConvolution (deriv transitionOddProfile) t y := by
    have he : transitionFreeTemperature T t = heatConvolution transitionOddProfile t := by
      funext x
      simp [transitionFreeTemperature,hcl t ht,ht.1]
    rw [← he,(transitionFreeTemperature_hasDerivAt T t y).deriv]
    simp [transitionFreeGradient,hcl t ht,ht.1,heatConvolution]
  have hfree2 : heatCurvatureConvolution transitionOddProfile t z =
      heatGradientConvolution (fun p => deriv transitionOddProfile p.2) t 0 z := by
    rw [← (heatConvolution_hasDerivAt_second hprof (by norm_num : (0:ℝ) ≤ 2)
      transitionOddProfile_abs_le ht.1 z).deriv,
      show deriv (heatConvolution transitionOddProfile t) =
        heatConvolution (deriv transitionOddProfile) t from funext hfreex]
    obtain ⟨A,hA,hAb⟩ := transitionOddProfile_deriv_bounded
    exact (heatConvolution_hasDerivAt
      (transitionOddProfile_contDiff.continuous_deriv (by norm_num)).measurable
      hA.le hAb ht.1 z).deriv
  have hsource : g (t,z) = quarterTransport t * deriv (transitionDuhamelTemperature T w t) z := by
    rw [(transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix t z).deriv]
    simp [g,transitionDuhamelSource,signedHeatDrift,hcl t ht,hz,abs_of_pos hz]
  have hspace := (transitionDuhamelTemperature_hasDerivAt_spaceGradient hT hM hw hwb hfix
    ⟨ht.1,ht.2.le⟩ hz).deriv
  have htotal := hfree.add hresp
  have hvalue : (1/2) * heatCurvatureConvolution transitionOddProfile t z +
      (g (t,z) + (1/2)*duhamelCurvatureHistory g t z) =
      (1/2) * deriv (deriv (transitionDuhamelTemperature T w t)) z +
        quarterTransport t * deriv (transitionDuhamelTemperature T w t) z := by
    rw [hfree2,hsource,hspace]
    unfold duhamelCurvatureHistory g
    ring
  rw [hvalue] at htotal
  apply htotal.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  simp [transitionDuhamelTemperature,transitionFreeTemperature,hcl u hu,hu.1]

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology NNReal

namespace OMA.S_mo_307473.Work

theorem transitionOddProfile_secondDeriv_bounded :
    ∃ M > 0, ∀ x : ℝ, |deriv (deriv transitionOddProfile) x| ≤ M := by
  have hc : Continuous (deriv (deriv transitionOddProfile)) :=
    ((ContDiff.deriv' (n := 1) (by simpa only [one_add_one_eq_two] using transitionOddProfile_contDiff))).continuous_deriv (by norm_num)
  have hcompact := (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)).image hc.abs
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : x ∈ Icc (-2 : ℝ) 2
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hderiv : deriv (deriv transitionOddProfile) x = 0 := by
    by_cases hneg : x < -2
    · have hEq : transitionOddProfile =ᶠ[𝓝 x] fun _ => -2 := by
        filter_upwards [Iio_mem_nhds hneg] with y hy
        change y < -2 at hy
        have hy0 : y < 0 := hy.trans (by norm_num)
        rw [show transitionOddProfile y = -transitionDatum (1 - -y) by
          simp [transitionOddProfile, oddHeatExtension, hy0, not_lt.mpr hy0.le]]
        unfold transitionDatum
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        ring
      rw [hEq.deriv.deriv_eq]
      simp
    · have hpos : 2 < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hneg,h⟩
      have hEq : transitionOddProfile =ᶠ[𝓝 x] fun _ => 2 := by
        filter_upwards [Ioi_mem_nhds hpos] with y hy
        change 2 < y at hy
        have hy0 : 0 < y := (by norm_num : (0 : ℝ) < 2).trans hy
        rw [show transitionOddProfile y = transitionDatum (1 - y) by
          simp [transitionOddProfile, oddHeatExtension, hy0]]
        unfold transitionDatum
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        ring
      rw [hEq.deriv.deriv_eq]
      simp
  rw [hderiv, abs_zero]
  exact zero_le_one.trans (le_max_right _ _)

theorem transitionOddProfile_deriv_lipschitz :
    ∃ L : ℝ≥0, LipschitzWith L (deriv transitionOddProfile) := by
  obtain ⟨M,hM,hb⟩ := transitionOddProfile_secondDeriv_bounded
  have hc : ContDiff ℝ 1 (deriv transitionOddProfile) :=
    ContDiff.deriv' (by simpa only [one_add_one_eq_two] using transitionOddProfile_contDiff)
  refine ⟨⟨M,hM.le⟩,lipschitzWith_of_nnnorm_deriv_le (hc.differentiable (by norm_num)) ?_⟩
  intro x
  exact_mod_cast hb x

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace OMA.S_mo_307473.Work

theorem heatConvolution_lipschitz_of_lipschitz {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {M r : ℝ} (hb : ∀ x, |f x| ≤ M) (hr : 0 < r) :
    LipschitzWith L (heatConvolution f r) := by
  let K := halfHeatGaussian r
  have hm : Measurable K := by unfold K halfHeatGaussian; fun_prop
  have hK : Integrable K := (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*r))).const_mul _
  have hKn (x : ℝ) : 0 ≤ K x := by unfold K halfHeatGaussian; positivity
  have hi (q : ℝ) : Integrable (fun x => K x * f (q-x)) := by
    apply (hK.abs.const_mul M).mono'
      (hm.mul (hf.continuous.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖K x * f (q-x)‖ ≤ M * |K x|
      simp only [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, heatConvolution,heatConvolution,← integral_sub (hi x) (hi y),Real.dist_eq]
  let c := (L : ℝ) * |x-y|
  have h := norm_integral_le_of_norm_le (f := fun v => K v * f (x-v)-K v * f (y-v))
    (hK.const_mul c) (Eventually.of_forall fun v => by
      rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hKn v)]
      have hh := hf.dist_le_mul (x-v) (y-v)
      rw [Real.dist_eq,Real.dist_eq,show x-v-(y-v)=x-y by ring] at hh
      exact (mul_le_mul_of_nonneg_left hh (hKn v)).trans_eq (mul_comm _ _))
  simpa only [Real.norm_eq_abs,integral_const_mul, K,integral_halfHeatGaussian hr,mul_one,c] using h

theorem transitionFreeGradient_lipschitz_space :
    ∃ L : ℝ≥0, ∀ T t : ℝ, LipschitzWith L (fun z => transitionFreeGradient T (t,z)) := by
  obtain ⟨L,hL⟩ := transitionOddProfile_deriv_lipschitz
  obtain ⟨M,_,hB⟩ := transitionOddProfile_deriv_bounded
  refine ⟨L,fun T t => ?_⟩
  by_cases ha : 0 < heatAgeClamp T t
  · have h := heatConvolution_lipschitz_of_lipschitz hL hB ha
    have he : (fun z => transitionFreeGradient T (t,z)) =
        heatConvolution (deriv transitionOddProfile) (heatAgeClamp T t) := by
      funext z
      exact if_pos ha
    rw [he]
    exact h
  · simpa only [transitionFreeGradient,if_neg ha] using hL

set_option maxHeartbeats 1400000 in
/-- The fixed point has a uniform spatial modulus even at initial time. -/
theorem transitionGradient_uniform_space_halfHolder {T M : ℝ}
    (hT : T < 1) (hT₀ : 0 ≤ T) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    ∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ z y, |w (t,z) - w (t,y)| ≤ C * Real.sqrt |z-y| := by
  let a := fun s => quarterTransport (heatAgeClamp T s)
  have hc : Continuous (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun s =>
    (quarterTransport_hasDerivAt (show heatAgeClamp T s < 1 from
      (max_le hT₀ (min_le_right s T)).trans_lt hT)).continuousAt.comp
      (f := heatAgeClamp T) (x := s) hc.continuousAt
  have hcpt : IsCompact ((fun x => |quarterTransport x|) '' Icc (0 : ℝ) T) := by
    apply isCompact_Icc.image_of_continuousOn
    intro s hs
    exact (quarterTransport_hasDerivAt (hs.2.trans_lt hT)).continuousAt.abs.continuousWithinAt
  obtain ⟨A,hA⟩ := hcpt.bddAbove
  have hA' (s : ℝ) : |a s| ≤ A :=
    hA ⟨heatAgeClamp T s, ⟨le_max_left _ _,max_le hT₀ (min_le_right _ _)⟩, rfl⟩
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
  have hg : Measurable (transitionDuhamelSource T w) :=
    (signedHeatDrift_measurable ha.measurable).mul
      (hw.comp (show Measurable (fun q : ℝ × ℝ => (q.1,|q.2|)) by fun_prop))
  have hgB (q : ℝ × ℝ) : |transitionDuhamelSource T w q| ≤ A * M := by
    unfold transitionDuhamelSource
    rw [abs_mul]
    exact mul_le_mul (abs_signedHeatDrift_le hA₀ hA' q) (hwb _) (abs_nonneg _) hA₀
  obtain ⟨L,hfree₀⟩ := transitionFreeGradient_lipschitz_space
  have hfree := hfree₀ T
  let C₁ := 2*(A*M)*(4*T^(1/4 : ℝ))
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨(L : ℝ) + C₁ + 2*M, by positivity, ?_⟩
  intro t ht z y
  have hcl : heatAgeClamp T t = t := by
    unfold heatAgeClamp
    rw [min_eq_left ht.2,max_eq_right ht.1]
  by_cases hdist : |z-y| ≤ 1
  · have hs : |z-y| ≤ Real.sqrt |z-y| := by
      rw [Real.le_sqrt (abs_nonneg _) (abs_nonneg _)]
      nlinarith [mul_nonneg (abs_nonneg (z-y)) (sub_nonneg.mpr hdist)]
    have hf := (hfree t).dist_le_mul z y
    rw [Real.dist_eq,Real.dist_eq] at hf
    have hf' := hf.trans (mul_le_mul_of_nonneg_left hs hL)
    have hV := heatGradientVolterra_space_halfHolder hg (mul_nonneg hA₀ hM) hgB T t z y
    rw [hcl] at hV
    have htPow : t^(1/4 : ℝ) ≤ T^(1/4 : ℝ) :=
      Real.rpow_le_rpow ht.1 ht.2 (by norm_num)
    have hV' : |heatGradientVolterra T (transitionDuhamelSource T w) (t,z) -
        heatGradientVolterra T (transitionDuhamelSource T w) (t,y)| ≤ C₁ * Real.sqrt |z-y| := by
      apply hV.trans
      calc
        _ ≤ (2*(A*M)) * Real.sqrt |z-y| * (4*T^(1/4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htPow (by norm_num))
            (by positivity)
        _ = _ := by dsimp [C₁]; ring
    rw [hfix (t,z),hfix (t,y),add_sub_add_comm]
    have h := abs_add_le
      (transitionFreeGradient T (t,z) - transitionFreeGradient T (t,y))
      (heatGradientVolterra T (transitionDuhamelSource T w) (t,z) -
        heatGradientVolterra T (transitionDuhamelSource T w) (t,y))
    nlinarith [mul_nonneg hM (Real.sqrt_nonneg |z-y|)]
  · have hs : 1 ≤ Real.sqrt |z-y| := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_of_not_ge hdist)
    have h := abs_sub_le (w (t,z)) 0 (w (t,y))
    rw [sub_zero,zero_sub,abs_neg] at h
    have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*M by positivity)
    nlinarith [hwb (t,z),hwb (t,y), mul_nonneg hL (Real.sqrt_nonneg |z-y|),
      mul_nonneg hC₁ (Real.sqrt_nonneg |z-y|)]

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1200000 in
theorem transitionDuhamelSource_centered_halfHolder {T M z : ℝ}
    (hT : T < 1) (hT₀ : 0 ≤ T) (hz : 0 < z)
    (hM : 0 ≤ M) {w : ℝ × ℝ → ℝ} (hw : Measurable w)
    (hwb : ∀ p, |w p| ≤ M) (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    ∃ L ≥ 0, ∀ s ∈ Icc (0 : ℝ) T, ∀ y > z/2, ∀ x : ℝ,
      |transitionDuhamelSource T w (s,y-x) - transitionDuhamelSource T w (s,y)|
        ≤ L * Real.sqrt |x| := by
  obtain ⟨C,hC,hholder⟩ := transitionGradient_uniform_space_halfHolder hT hT₀ hM hw hwb hfix
  let a := fun s => quarterTransport (heatAgeClamp T s)
  let g := transitionDuhamelSource T w
  have hcpt : IsCompact ((fun x => |quarterTransport x|) '' Icc (0 : ℝ) T) := by
    apply isCompact_Icc.image_of_continuousOn
    intro s hs
    exact (quarterTransport_hasDerivAt (hs.2.trans_lt hT)).continuousAt.abs.continuousWithinAt
  obtain ⟨A,hA⟩ := hcpt.bddAbove
  have hA' (s : ℝ) : |a s| ≤ A :=
    hA ⟨heatAgeClamp T s,⟨le_max_left _ _,max_le hT₀ (min_le_right _ _)⟩,rfl⟩
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' 0)
  let B := A*M
  have hB : 0 ≤ B := mul_nonneg hA₀ hM
  have hgB (q : ℝ × ℝ) : |g q| ≤ B := by
    unfold g transitionDuhamelSource
    rw [abs_mul]
    exact mul_le_mul (abs_signedHeatDrift_le hA₀ hA' q) (hwb _) (abs_nonneg _) hA₀
  let L := A*C + 2*B / Real.sqrt (z/2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hsource (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (y : ℝ) (hy : z/2 < y) (x : ℝ) :
      |g (s,y-x) - g (s,y)| ≤ L * Real.sqrt |x| := by
    have hy₀ : 0 < y := (by positivity : 0 < z/2).trans hy
    by_cases hx : 0 < y-x
    · have h := hholder s hs (y-x) y
      rw [show y-x-y = -x by ring,abs_neg] at h
      have hEq : g (s,y-x)-g (s,y) = a s * (w (s,y-x) - w (s,y)) := by
        unfold g transitionDuhamelSource signedHeatDrift
        simp only [hx,hy₀,if_true,abs_of_pos]
        ring
      rw [hEq,abs_mul]
      have h' := mul_le_mul (hA' s) h (abs_nonneg _) hA₀
      dsimp [L]
      nlinarith [mul_nonneg (div_nonneg (by positivity : 0 ≤ 2*B)
        (Real.sqrt_nonneg (z/2))) (Real.sqrt_nonneg |x|)]
    · have hx' : z/2 ≤ |x| := by
        have hx₁ := le_of_not_gt hx
        linarith [le_abs_self x]
      have hroot := Real.sqrt_le_sqrt hx'
      have hroot₀ : 0 < Real.sqrt (z/2) := Real.sqrt_pos.2 (by positivity)
      have htri := abs_sub_le (g (s,y-x)) 0 (g (s,y))
      rw [sub_zero,zero_sub,abs_neg] at htri
      have hterm : 2*B ≤ (2*B / Real.sqrt (z/2)) * Real.sqrt |x| := by
        have hmul := mul_le_mul_of_nonneg_left hroot (div_nonneg (by positivity : 0 ≤ 2*B) hroot₀.le)
        have hcancel : (2*B / Real.sqrt (z/2)) * Real.sqrt (z/2) = 2*B :=
          div_mul_cancel₀ _ hroot₀.ne'
        rwa [hcancel] at hmul
      dsimp [L]
      nlinarith [hgB (s,y-x),hgB (s,y),mul_nonneg (mul_nonneg hA₀ hC) (Real.sqrt_nonneg |x|)]
  exact ⟨L,hL,hsource⟩

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1000000 in
/-- In heat-age coordinates the singular majorant is independent of the
observation time. Only the values of the source slice are translated. -/
theorem continuousAt_causalAgeIntegral {K : ℝ × ℝ → ℝ} (hm : Measurable K)
    {t T : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hc : ∀ r > 0, ContinuousOn (fun s => K (r,s)) (Ioo (0 : ℝ) T))
    {B : ℝ → ℝ} (hB : IntegrableOn B (Ioc 0 T)) (hBn : ∀ r ∈ Ioc 0 T, 0 ≤ B r)
    (hb : ∀ᶠ u in 𝓝 t, ∀ r ∈ Ioo (0 : ℝ) u, ‖K (r,u-r)‖ ≤ B r) :
    ContinuousAt (fun u => ∫ r in (0 : ℝ)..u, K (r,u-r)) t := by
  let F := fun u => (Ioo (0 : ℝ) u).indicator (fun r => K (r,u-r))
  have hEq : (fun u => ∫ r in (0 : ℝ)..u, K (r,u-r)) =ᶠ[𝓝 t]
      fun u => ∫ r in Ioc (0 : ℝ) T, F u r := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
    unfold F
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (show Ioo (0 : ℝ) u ⊆ Ioc 0 T from fun r hr => ⟨hr.1,hr.2.le.trans hu.2.le⟩)]
  apply ContinuousAt.congr_of_eventuallyEq _ hEq
  apply continuousAt_of_dominated (bound := B)
  · exact Eventually.of_forall fun u =>
      ((hm.comp (show Measurable (fun r : ℝ => (r,u-r)) by fun_prop)).indicator
        measurableSet_Ioo).aestronglyMeasurable
  · filter_upwards [hb] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    by_cases hx : r ∈ Ioo (0 : ℝ) u
    · unfold F
      rw [indicator_of_mem hx]
      exact hu r hx
    · unfold F
      rw [indicator_of_notMem hx,norm_zero]
      exact hBn r hr
  · exact hB
  · have hne : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) T)), r ≠ t := by
      rw [ae_iff]
      rw [show {x : ℝ | ¬ x ≠ t} = {t} by ext x; simp]
      exact measure_singleton t
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hne] with r hr hrt
    rcases lt_or_gt_of_ne hrt with h | h
    · have htime : t-r ∈ Ioo (0 : ℝ) T := ⟨sub_pos.mpr h,by linarith [ht.2,hr.1]⟩
      have hC := (hc r hr.1 (t-r) htime).continuousAt (Ioo_mem_nhds htime.1 htime.2)
      have hShift : Continuous (fun u : ℝ => u-r) := continuous_id.sub continuous_const
      have hcomp : ContinuousAt (fun u : ℝ => K (r,u-r)) t :=
        hC.comp (f := fun u => u-r) (x := t) hShift.continuousAt
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact indicator_of_mem (show r ∈ Ioo (0 : ℝ) u from ⟨hr.1,hu⟩) _
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with u hu
      exact indicator_of_notMem (show r ∉ Ioo (0 : ℝ) u from fun hh => (not_lt_of_ge hu.le) hh.2) _

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- At fixed positive age the curvature convolution preserves continuity
of the source in time, even when the source has one spatial jump. -/
theorem heatCurvatureConvolution_continuousAt_sourceTime
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) {M r t z : ℝ}
    (hB : ∀ p, |g p| ≤ M) (hr : 0 < r)
    (hc : ∀ x ≠ 0, ContinuousAt (fun s => g (s,x)) t) :
    ContinuousAt (fun s => heatCurvatureConvolution (fun x => g (s,x)) r z) t := by
  let K := halfHeatCurvature r
  have hK : Measurable K := measurable_halfHeatCurvature.comp (show Measurable (fun x : ℝ => (r,x)) by fun_prop)
  have hI : Integrable K := integrable_halfHeatCurvature hr
  unfold heatCurvatureConvolution
  apply continuousAt_of_dominated (bound := fun x => M * |K x|)
  · exact Eventually.of_forall fun s =>
      (hK.mul (hg.comp (show Measurable (fun x : ℝ => (s,z-x)) by fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  · exact hI.abs.const_mul M
  · have hne : ∀ᵐ x : ℝ ∂volume, x ≠ z := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx
    exact continuousAt_const.mul (hc (z-x) (sub_ne_zero.mpr hx.symm))

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

theorem intervalIntegrable_neg_three_quarters (r : ℝ) :
    IntervalIntegrable (fun a : ℝ => a ^ (-3/4 : ℝ)) volume 0 r :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

theorem integral_neg_three_quarters (r : ℝ) :
    (∫ a in (0 : ℝ)..r, a ^ (-3/4 : ℝ)) = 4*r^(1/4 : ℝ) := by
  have h := integral_heatAge_neg_three_quarters r
  rw [intervalIntegral.integral_comp_sub_left (fun a : ℝ => a^(-3/4 : ℝ)) r,
    sub_self,sub_zero] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem integral_timeTriangle_bound {K : ℝ → ℝ → ℝ} {A T : ℝ}
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2)) (hA : 0 ≤ A)
    (hb : ∀ s v : ℝ, 0 < s → s < v → v ≤ T → |K s v| ≤ A*(v-s)^(-3/4 : ℝ)) :
    ∀ u ∈ Icc (0 : ℝ) T,
      Integrable (fun p : ℝ × ℝ => (Ioi p.1).indicator (K p.1) p.2)
        ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))) := by
  intro u hu
  let μ := volume.restrict (Ioc (0 : ℝ) u)
  let F := fun p : ℝ × ℝ => (Ioi p.1).indicator (K p.1) p.2
  have hF : Measurable F := hK.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hshift (s : ℝ) : IntervalIntegrable (fun v : ℝ => A*(v-s)^(-3/4 : ℝ)) volume s u := by
    simpa using (((intervalIntegrable_neg_three_quarters (u-s)).comp_sub_right s).const_mul A)
  have hEq (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) u) :
      Ioc (0 : ℝ) u ∩ Ioi s = Ioc s u := by
    ext v
    simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.1.trans h.1,h.2⟩,h.1⟩⟩
  have hsect (s : ℝ) : Measurable (K s) :=
    hK.comp (show Measurable (fun v : ℝ => (s,v)) by fun_prop)
  apply (integrable_prod_iff hF.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with s hs
    change IntegrableOn ((Ioi s).indicator (K s)) (Ioc 0 u)
    rw [integrableOn_indicator_iff measurableSet_Ioi, inter_comm (Ioi s), hEq s hs]
    apply (hshift s).1.mono' (hsect s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with v hv
    simpa only [Real.norm_eq_abs] using hb s v hs.1 hv.1 (hv.2.trans hu.2)
  · apply (integrableOn_const (C := A*(4*u^(1/4 : ℝ))) measure_Ioc_lt_top.ne).mono'
      (hF.norm.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with s hs
    have hind : (fun v => ‖F (s,v)‖) = (Ioi s).indicator (fun v => ‖K s v‖) := by
      funext v
      by_cases hv : v ∈ Ioi s <;> simp [F,hv]
    rw [hind,setIntegral_indicator measurableSet_Ioi,hEq s hs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hle : (∫ v in Ioc s u, ‖K s v‖) ≤ ∫ v in Ioc s u, A*(v-s)^(-3/4 : ℝ) := by
      have hi := (hshift s).1
      have hj : IntegrableOn (K s) (Ioc s u) := by
        apply hi.mono' (hsect s).aestronglyMeasurable
        filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with v hv
        simpa only [Real.norm_eq_abs] using hb s v hs.1 hv.1 (hv.2.trans hu.2)
      apply integral_mono_ae hj.norm hi
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with v hv
      simpa only [Real.norm_eq_abs] using hb s v hs.1 hv.1 (hv.2.trans hu.2)
    apply hle.trans
    rw [← intervalIntegral.integral_of_le hs.2,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun a : ℝ => a^(-3/4 : ℝ)) s,sub_self,integral_neg_three_quarters]
    have hh : (u-s)^(1/4 : ℝ) ≤ u^(1/4 : ℝ) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hs.2) (by linarith [hs.1]) (by norm_num)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) hA

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1600000 in
/-- The short-time Duhamel fixed point satisfies the drifted heat equation
pointwise at positive interior points. -/
theorem transitionDuhamelTemperature_hasDerivAt_heat {T M t z : ℝ}
    (hT : T < 1) (ht : t ∈ Ioo (0 : ℝ) T) (hz : 0 < z) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    HasDerivAt (fun u => transitionDuhamelTemperature T w u z)
      ((1/2) * deriv (deriv (transitionDuhamelTemperature T w t)) z +
        quarterTransport t * deriv (transitionDuhamelTemperature T w t) z) t := by
  let g := transitionDuhamelSource T w
  have hT₀ : 0 ≤ T := ht.1.le.trans ht.2.le
  obtain ⟨hg,B,hB,hgb⟩ := transitionDuhamelSource_bounded_measurable hT hT₀ hM hw hwb
  obtain ⟨L,hL,hholder⟩ := transitionDuhamelSource_centered_halfHolder hT hT₀ hz hM hw hwb hfix
  let C := L * heatCurvatureMomentConstant
  have hC : 0 ≤ C := mul_nonneg hL heatCurvatureMomentConstant_nonneg
  let K := fun p : ℝ × ℝ => heatCurvatureConvolution (fun x => g (p.2,x)) p.1 z
  have hm : Measurable K := (measurable_heatCurvatureConvolution hg).comp
    (show Measurable (fun p : ℝ × ℝ => (p.1,p.2,z)) by fun_prop)
  have hb (r s : ℝ) (hr : 0 < r) (hs : s ∈ Icc (0 : ℝ) T) :
      |K (r,s)| ≤ C*r^(-3/4 : ℝ) := by
    have h := abs_heatCurvatureConvolution_le_of_centered_halfHolder
      (hg.comp (show Measurable (fun x : ℝ => (s,x)) by fun_prop)) (fun x => hgb (s,x)) hL
      hr (hholder s hs z (by linarith))
    exact h.trans_eq (by unfold C; ring)
  have hc (r : ℝ) (hr : 0 < r) : ContinuousOn (fun s => K (r,s)) (Ioo (0 : ℝ) T) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    apply heatCurvatureConvolution_continuousAt_sourceTime hg hgb hr
    intro x hx
    exact (transitionDuhamelSource_continuousAt hT hs hx hM hw hwb hfix).comp
      (f := fun a : ℝ => (a,x)) (x := s)
      (show Continuous (fun a : ℝ => (a,x)) by fun_prop).continuousAt
  have hage (v : ℝ) : duhamelCurvatureHistory g v z =
      ∫ a in (0 : ℝ)..v, K (a,v-a) := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := v)
      (fun a => K (a,v-a)) v
    simpa only [duhamelCurvatureHistory,K,sub_self,sub_zero,sub_sub_cancel] using h
  have hnowrap (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (r : ℝ) (hr : 0 ≤ r) :
      IntervalIntegrable (fun a => K (a,s)) volume 0 r := by
    apply ((intervalIntegrable_neg_three_quarters r).const_mul C).mono_fun'
      (hm.comp (show Measurable (fun a : ℝ => (a,s)) by fun_prop)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc (μ := volume)] with a ha
    rw [uIoc_of_le hr] at ha
    simpa only [Real.norm_eq_abs,Function.comp_apply] using hb a s ha.1 hs
  apply transitionDuhamelTemperature_heat_of_history hT ht hz hM hw hwb hfix
  · change ContinuousAt (fun v => duhamelCurvatureHistory g v z) t
    simp_rw [hage]
    apply continuousAt_causalAgeIntegral hm ht hc
      ((intervalIntegrable_neg_three_quarters T).const_mul C).1
    · intro a ha
      exact mul_nonneg hC (Real.rpow_nonneg ha.1.le _)
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with v hv a ha
      simpa only [Real.norm_eq_abs] using hb a (v-a) ha.1
        ⟨(sub_pos.mpr ha.2).le,(sub_le_self v ha.1.le).trans hv.2.le⟩
  · apply (intervalIntegrable_const (c := C*(4*T^(1/4 : ℝ)))).mono_fun'
      (measurable_duhamelCurvatureHistory hg z).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc (μ := volume)] with v hv
    rw [uIoc_of_le ht.1.le] at hv
    have hv' : v ∈ Icc (0 : ℝ) T := ⟨hv.1.le,hv.2.trans ht.2.le⟩
    change ‖duhamelCurvatureHistory g v z‖ ≤ C*(4*T^(1/4 : ℝ))
    rw [hage,intervalIntegral.integral_of_le hv.1.le]
    have hh := norm_integral_le_of_norm_le (f := fun a => K (a,v-a)) ((intervalIntegrable_neg_three_quarters v).const_mul C).1
      ((ae_restrict_mem measurableSet_Ioc).mono fun a (ha : a ∈ Ioc 0 v) => by
        simpa only [Real.norm_eq_abs] using hb a (v-a) ha.1
          ⟨sub_nonneg.mpr ha.2,(sub_le_self v ha.1.le).trans hv'.2⟩)
    apply hh.trans
    rw [← intervalIntegral.integral_of_le hv.1.le,intervalIntegral.integral_const_mul,
      integral_neg_three_quarters]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hv.1.le hv'.2 (by norm_num : 0 ≤ (1/4 : ℝ))) (by norm_num)) hC
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    apply integral_timeTriangle_bound (K := fun s v => K (v-s,s)) (A := C) (T := T) ?_ hC ?_ u ⟨hu.1.le,hu.2.le⟩
    · exact hm.comp (show Measurable (fun p : ℝ × ℝ => (p.2-p.1,p.1)) by fun_prop)
    · exact fun s v hs hsv hv => hb (v-s) s (sub_pos.mpr hsv) ⟨hs.le,hsv.le.trans hv⟩
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu s hs
    exact hnowrap s ⟨hs.1.le,hs.2.le.trans hu.2.le⟩ (u-s) (sub_nonneg.mpr hs.2.le)

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

theorem heatCurvatureConvolution_continuousAt_sourcePair
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) {M r t z : ℝ}
    (hB : ∀ p, |g p| ≤ M) (hr : 0 < r)
    (hc : ∀ x ≠ 0, ContinuousAt g (t,x)) :
    ContinuousAt (fun p : ℝ × ℝ => heatCurvatureConvolution (fun x => g (p.1,x)) r p.2) (t,z) := by
  let K := halfHeatCurvature r
  have hK : Measurable K := measurable_halfHeatCurvature.comp
    (show Measurable (fun x : ℝ => (r,x)) by fun_prop)
  have hI : Integrable K := integrable_halfHeatCurvature hr
  unfold heatCurvatureConvolution
  apply continuousAt_of_dominated (bound := fun x => M * |K x|)
  · exact Eventually.of_forall fun p =>
      (hK.mul (hg.comp (show Measurable (fun x : ℝ => (p.1,p.2-x)) by fun_prop))).aestronglyMeasurable
  · exact Eventually.of_forall fun p => Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  · exact hI.abs.const_mul M
  · have hne : ∀ᵐ x : ℝ ∂volume, x ≠ z := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hp : Continuous (fun p : ℝ × ℝ => (p.1,p.2-x)) := by fun_prop
    have hh : ContinuousAt (fun p : ℝ × ℝ => g (p.1,p.2-x)) (t,z) :=
      (hc (z-x) (sub_ne_zero.mpr hx.symm)).comp (f := fun p : ℝ × ℝ => (p.1,p.2-x)) (x := (t,z)) hp.continuousAt
    exact continuousAt_const.mul hh

theorem heatCurvatureConvolution_continuousAt_positiveAge
    {f : ℝ → ℝ} (hf : Continuous f) {M r z : ℝ} (hB : ∀ x, |f x| ≤ M)
    (hr : 0 < r) :
    ContinuousAt (fun p : ℝ × ℝ => heatCurvatureConvolution f p.1 p.2) (r,z) := by
  unfold heatCurvatureConvolution
  apply continuousAt_of_dominated (bound := fun x => M * curvatureMajorant (r/2) (2*r) x)
  · exact Eventually.of_forall fun p =>
      ((measurable_halfHeatCurvature.comp (show Measurable (fun x : ℝ => (p.1,x)) by fun_prop)).mul
        (hf.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · have hneigh : ∀ᶠ p : ℝ × ℝ in 𝓝 (r,z), p.1 ∈ Ioo (r/2) (2*r) :=
      continuous_fst.continuousAt (x := (r,z)) (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hneigh] with p hp
    exact Eventually.of_forall fun x => by
      have h := abs_halfHeatCurvature_shift_le (d := 0) (half_pos hr) hp.1.le hp.2.le (by norm_num) x
      rw [add_zero] at h
      rw [Real.norm_eq_abs,abs_mul,mul_comm M]
      exact mul_le_mul h (hB _) (abs_nonneg _) ((abs_nonneg _).trans h)
  · exact (integrable_curvatureMajorant (l := r/2) (u := 2*r) (by positivity)).const_mul M
  · exact Eventually.of_forall fun x => by
      have hG : ContinuousAt (fun a => halfHeatGaussian a x) r :=
        (halfHeatGaussian_hasDerivAt_time hr x).continuousAt
      have h₁ : ContinuousAt (fun a : ℝ => x^2/a^2 - 1/a) r :=
        (continuousAt_const.div (continuous_id.pow 2).continuousAt (pow_ne_zero _ hr.ne')).sub
          (continuousAt_const.div continuous_id.continuousAt hr.ne')
      have hK : ContinuousAt (fun a => halfHeatCurvature a x) r := h₁.mul hG
      have hp : Continuous (fun p : ℝ × ℝ => p.2-x) := by fun_prop
      have hF : ContinuousAt (fun p : ℝ × ℝ => f (p.2-x)) (r,z) :=
        hf.continuousAt.comp (f := fun p : ℝ × ℝ => p.2-x) (x := (r,z)) hp.continuousAt
      exact (hK.comp (f := Prod.fst) (x := (r,z)) continuous_fst.continuousAt).mul hF

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1000000 in
theorem continuousAt_causalAgeIntegral_joint {K : ℝ × ℝ × ℝ → ℝ} (hm : Measurable K)
    {t T z : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hc : ∀ r > 0, ContinuousOn (fun q : ℝ × ℝ => K (r,q.1,q.2)) (Ioo (0 : ℝ) T ×ˢ univ))
    {B : ℝ → ℝ} (hB : IntegrableOn B (Ioc 0 T)) (hBn : ∀ r ∈ Ioc 0 T, 0 ≤ B r)
    (hb : ∀ᶠ q : ℝ × ℝ in 𝓝 (t,z), ∀ r ∈ Ioo (0 : ℝ) q.1, ‖K (r,q.1-r,q.2)‖ ≤ B r) :
    ContinuousAt (fun q : ℝ × ℝ => ∫ r in (0 : ℝ)..q.1, K (r,q.1-r,q.2)) (t,z) := by
  let F := fun (q : ℝ × ℝ) => (Ioo (0 : ℝ) q.1).indicator (fun r => K (r,q.1-r,q.2))
  have hdom : ∀ᶠ q : ℝ × ℝ in 𝓝 (t,z), q.1 ∈ Ioo (0 : ℝ) T :=
    continuous_fst.continuousAt (x := (t,z)) (Ioo_mem_nhds ht.1 ht.2)
  have hEq : (fun q : ℝ × ℝ => ∫ r in (0 : ℝ)..q.1, K (r,q.1-r,q.2)) =ᶠ[𝓝 (t,z)]
      fun p => ∫ r in Ioc (0 : ℝ) T, F p r := by
    filter_upwards [hdom] with p hp
    rw [intervalIntegral.integral_of_le hp.1.le, integral_Ioc_eq_integral_Ioo]
    unfold F
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (show Ioo (0 : ℝ) p.1 ⊆ Ioc 0 T from fun r hr => ⟨hr.1,hr.2.le.trans hp.2.le⟩)]
  apply ContinuousAt.congr_of_eventuallyEq _ hEq
  apply continuousAt_of_dominated (bound := B)
  · exact Eventually.of_forall fun p =>
      ((hm.comp (show Measurable (fun r : ℝ => (r,p.1-r,p.2)) by fun_prop)).indicator
        measurableSet_Ioo).aestronglyMeasurable
  · filter_upwards [hb] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    by_cases hx : r ∈ Ioo (0 : ℝ) p.1
    · unfold F
      rw [indicator_of_mem hx]
      exact hp r hx
    · unfold F
      rw [indicator_of_notMem hx,norm_zero]
      exact hBn r hr
  · exact hB
  · have hne : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) T)), r ≠ t := by
      rw [ae_iff]
      rw [show {x : ℝ | ¬ x ≠ t} = {t} by ext x; simp]
      exact measure_singleton t
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hne] with r hr hrt
    rcases lt_or_gt_of_ne hrt with h | h
    · have htime : t-r ∈ Ioo (0 : ℝ) T := ⟨sub_pos.mpr h,by linarith [ht.2,hr.1]⟩
      have hn : Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ) ∈ 𝓝 (t-r,z) :=
        prod_mem_nhds (Ioo_mem_nhds htime.1 htime.2) univ_mem
      have hC := (hc r hr.1 (t-r,z) ⟨htime,mem_univ z⟩).continuousAt hn
      have hs : Continuous (fun q : ℝ × ℝ => (q.1-r,q.2)) := by fun_prop
      have hcomp : ContinuousAt (fun q : ℝ × ℝ => K (r,q.1-r,q.2)) (t,z) :=
        hC.comp (f := fun q : ℝ × ℝ => (q.1-r,q.2)) (x := (t,z)) hs.continuousAt
      apply hcomp.congr_of_eventuallyEq
      have hh : ∀ᶠ q : ℝ × ℝ in 𝓝 (t,z), q.1 ∈ Ioi r :=
        continuous_fst.continuousAt (x := (t,z)) (Ioi_mem_nhds h)
      filter_upwards [hh] with q hq
      exact indicator_of_mem (show r ∈ Ioo (0 : ℝ) q.1 from ⟨hr.1,hq⟩) _
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      have hh : ∀ᶠ q : ℝ × ℝ in 𝓝 (t,z), q.1 ∈ Iio r :=
        continuous_fst.continuousAt (x := (t,z)) (Iio_mem_nhds h)
      filter_upwards [hh] with q hq
      exact indicator_of_notMem (show r ∉ Ioo (0 : ℝ) q.1 from fun hh => (not_lt_of_ge hq.le) hh.2) _

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1100000 in
theorem transitionDuhamelCurvatureHistory_continuousAt {T M t z : ℝ}
    (hT : T < 1) (ht : t ∈ Ioo (0 : ℝ) T) (hz : 0 < z) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    ContinuousAt (fun p : ℝ × ℝ => duhamelCurvatureHistory (transitionDuhamelSource T w) p.1 p.2)
      (t,z) := by
  let g := transitionDuhamelSource T w
  have hT₀ : 0 ≤ T := ht.1.le.trans ht.2.le
  obtain ⟨hg,B,_,hgb⟩ := transitionDuhamelSource_bounded_measurable hT hT₀ hM hw hwb
  obtain ⟨L,hL,hholder⟩ := transitionDuhamelSource_centered_halfHolder hT hT₀ hz hM hw hwb hfix
  let C := L * heatCurvatureMomentConstant
  have hC : 0 ≤ C := mul_nonneg hL heatCurvatureMomentConstant_nonneg
  let K := fun p : ℝ × ℝ × ℝ => heatCurvatureConvolution (fun x => g (p.2.1,x)) p.1 p.2.2
  have hm : Measurable K := measurable_heatCurvatureConvolution hg
  have hc (a : ℝ) (ha : 0 < a) : ContinuousOn (fun p : ℝ × ℝ => K (a,p.1,p.2))
      (Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ)) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    exact heatCurvatureConvolution_continuousAt_sourcePair hg hgb ha
      (fun y hy => transitionDuhamelSource_continuousAt hT hp.1 hy hM hw hwb hfix)
  have hage : (fun p : ℝ × ℝ => duhamelCurvatureHistory g p.1 p.2) =
      fun p => ∫ a in (0 : ℝ)..p.1, K (a,p.1-a,p.2) := by
    funext p
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := p.1)
      (fun a => K (a,p.1-a,p.2)) p.1
    simpa only [duhamelCurvatureHistory,K,sub_self,sub_zero,sub_sub_cancel] using h
  change ContinuousAt (fun p : ℝ × ℝ => duhamelCurvatureHistory g p.1 p.2) (t,z)
  rw [hage]
  apply continuousAt_causalAgeIntegral_joint hm ht hc
    ((intervalIntegrable_neg_three_quarters T).const_mul C).1
  · intro a ha
    exact mul_nonneg hC (Real.rpow_nonneg ha.1.le _)
  · have hn : Ioo (0 : ℝ) T ×ˢ Ioi (z/2) ∈ 𝓝 (t,z) :=
      prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioi_mem_nhds (by linarith))
    filter_upwards [hn] with p hp a ha
    have hs : p.1-a ∈ Icc (0 : ℝ) T :=
      ⟨(sub_pos.mpr ha.2).le,(sub_le_self _ ha.1.le).trans hp.1.2.le⟩
    have h := abs_heatCurvatureConvolution_le_of_centered_halfHolder
      (hg.comp (show Measurable (fun x : ℝ => (p.1-a,x)) by fun_prop))
      (fun x => hgb (p.1-a,x)) hL ha.1 (hholder (p.1-a) hs p.2 hp.2)
    rw [Real.norm_eq_abs]
    exact h.trans_eq (by unfold C; ring)

set_option maxHeartbeats 1200000 in
theorem transitionDuhamelTemperature_secondSpace_continuousAt {T M t z : ℝ}
    (hT : T < 1) (ht : t ∈ Ioo (0 : ℝ) T) (hz : 0 < z) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    ContinuousAt (fun p : ℝ × ℝ => deriv (deriv (transitionDuhamelTemperature T w p.1)) p.2)
      (t,z) := by
  let g := transitionDuhamelSource T w
  have hprof := transitionOddProfile_contDiff.continuous.measurable
  have hbase := heatCurvatureConvolution_continuousAt_positiveAge
    transitionOddProfile_contDiff.continuous transitionOddProfile_abs_le ht.1 (z := z)
  have hhist := transitionDuhamelCurvatureHistory_continuousAt hT ht hz hM hw hwb hfix
  apply (hbase.add hhist).congr_of_eventuallyEq
  have hn : Ioo (0 : ℝ) T ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (t,z) :=
    prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioi_mem_nhds hz)
  filter_upwards [hn] with p hp
  have hp₁ : p.1 ∈ Ioo (0 : ℝ) T := hp.1
  have hp₂ : 0 < p.2 := hp.2
  have hcl : heatAgeClamp T p.1 = p.1 := by
    unfold heatAgeClamp
    rw [min_eq_left hp₁.2.le,max_eq_right hp₁.1.le]
  have he : deriv (heatConvolution transitionOddProfile p.1) =
      heatConvolution (deriv transitionOddProfile) p.1 := by
    funext y
    have hfree : transitionFreeTemperature T p.1 = heatConvolution transitionOddProfile p.1 := by
      funext x
      simp [transitionFreeTemperature,hcl,hp₁.1]
    rw [← hfree,(transitionFreeTemperature_hasDerivAt T p.1 y).deriv]
    simp [transitionFreeGradient,hcl,hp₁.1,heatConvolution]
  have hfree2 : heatCurvatureConvolution transitionOddProfile p.1 p.2 =
      heatGradientConvolution (fun q => deriv transitionOddProfile q.2) p.1 0 p.2 := by
    rw [← (heatConvolution_hasDerivAt_second hprof (by norm_num : (0:ℝ) ≤ 2)
      transitionOddProfile_abs_le hp₁.1 p.2).deriv,he]
    obtain ⟨A,hA,hAb⟩ := transitionOddProfile_deriv_bounded
    exact (heatConvolution_hasDerivAt
      (transitionOddProfile_contDiff.continuous_deriv (by norm_num)).measurable
      hA.le hAb hp₁.1 p.2).deriv
  change deriv (deriv (transitionDuhamelTemperature T w p.1)) p.2 =
    heatCurvatureConvolution transitionOddProfile p.1 p.2 + duhamelCurvatureHistory g p.1 p.2
  rw [(transitionDuhamelTemperature_hasDerivAt_spaceGradient hT hM hw hwb hfix
    ⟨hp₁.1,hp₁.2.le⟩ hp₂).deriv, hfree2]; rfl

theorem transitionDuhamelTemperature_timeDeriv_continuousAt {T M t z : ℝ}
    (hT : T < 1) (ht : t ∈ Ioo (0 : ℝ) T) (hz : 0 < z) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    ContinuousAt (fun p : ℝ × ℝ => deriv (fun s => transitionDuhamelTemperature T w s p.2) p.1)
      (t,z) := by
  have h₂ := transitionDuhamelTemperature_secondSpace_continuousAt hT ht hz hM hw hwb hfix
  have h₁ := transitionGradient_continuousAt (z := z) hT ht hM hw hwb hfix
  have ha : ContinuousAt (fun p : ℝ × ℝ => quarterTransport p.1) (t,z) :=
    (quarterTransport_hasDerivAt (ht.2.trans hT)).continuousAt.comp
      (f := Prod.fst) (x := (t,z)) continuous_fst.continuousAt
  apply ((h₂.const_mul (1/2)).add (ha.mul h₁)).congr_of_eventuallyEq
  have hn : Ioo (0 : ℝ) T ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (t,z) :=
    prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioi_mem_nhds hz)
  filter_upwards [hn] with p hp
  change deriv (fun s => transitionDuhamelTemperature T w s p.2) p.1 =
    (1/2) * deriv (deriv (transitionDuhamelTemperature T w p.1)) p.2 + quarterTransport p.1 * w p
  rw [(transitionDuhamelTemperature_hasDerivAt_heat hT hp.1 hp.2 hM hw hwb hfix).deriv,
    (transitionDuhamelTemperature_hasDerivAt hT (ht.1.le.trans ht.2.le) hM hw hwb hfix p.1 p.2).deriv]

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1200000 in
/-- Differentiate along a moving spatial coordinate using continuity of
the spatial derivative at the point and the fixed-coordinate time derivative. -/
theorem hasDerivAt_along_spacePath
    {U : ℝ → ℝ → ℝ} {w : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t k ℓ M : ℝ}
    (hw : Measurable w) (_hM : 0 ≤ M) (hB : ∀ p, |w p| ≤ M)
    (hd : ∀ s y, HasDerivAt (U s) (w (s,y)) y)
    (hc : ContinuousAt w (t,b t)) (hb : HasDerivAt b k t)
    (ht : HasDerivAt (fun s => U s (b t)) ℓ t) :
    HasDerivAt (fun s => U s (b s)) (ℓ + k*w (t,b t)) t := by
  let d := fun s => b s-b t
  let A := fun s => ∫ q in (0 : ℝ)..1, w (s,d s*q+b t)
  have hA : ContinuousAt A t := by
    unfold A
    simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    apply continuousAt_of_dominated (bound := fun _ => M)
    · exact Eventually.of_forall fun s =>
        (hw.comp (show Measurable (fun q : ℝ => (s,d s*q+b t)) by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun s => Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hB (s,d s*q+b t)
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · exact Eventually.of_forall fun q => by
        have harg : ContinuousAt (fun s : ℝ => (s,d s*q+b t)) t :=
          continuous_id.continuousAt.prodMk
            (((hb.continuousAt.sub continuousAt_const).mul continuousAt_const).add continuousAt_const)
        have he : (t,d t*q+b t) = (t,b t) := by simp [d]
        have hcc : ContinuousAt w (t,d t*q+b t) := by rwa [he]
        exact hcc.comp (f := fun s : ℝ => (s,d s*q+b t)) (x := t) harg
  have hAt : A t = w (t,b t) := by
    simp [A,d,intervalIntegral.integral_const]
  have he (s : ℝ) : U s (b s) = U s (b t) + d s*A s := by
    have hi : IntervalIntegrable (fun y => w (s,y)) volume (b t) (b s) := by
      apply (intervalIntegrable_const (c := M)).mono_fun'
        (hw.comp (show Measurable (fun y : ℝ => (s,y)) by fun_prop)).aestronglyMeasurable
      exact .of_forall fun y => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hB (s,y)
    have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd s y) hi
    have hEq := intervalIntegral.smul_integral_comp_mul_add (fun y => w (s,y))
      (a := (0 : ℝ)) (b := 1) (d s) (b t)
    simp only [mul_zero,zero_add,mul_one,smul_eq_mul] at hEq
    have hds : d s + b t = b s := by unfold d; ring
    rw [hds,hi'] at hEq
    change d s*A s = _ at hEq
    linarith
  have hprod : HasDerivAt (fun s => d s*A s) (k*w (t,b t)) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hBs := hasDerivAt_iff_tendsto_slope.mp hb
    have hAs := hA.tendsto.mono_left (show 𝓝[{t}ᶜ] t ≤ 𝓝 t from nhdsWithin_le_nhds)
    rw [hAt] at hAs
    refine (hBs.mul hAs).congr' ?_
    exact Eventually.of_forall fun s => by
      simp only [slope_def_field,d,sub_self,zero_mul,sub_zero]
      ring
  have hf := ht.add hprod
  exact hf.congr_of_eventuallyEq (Eventually.of_forall he)

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1200000 in
/-- In the original coordinates the transport term cancels the velocity
of the moving boundary. -/
theorem transitionDuhamelMoving_heat {T M t x : ℝ}
    (hT : T < 1) (ht : t ∈ Ioo (0 : ℝ) T) (hx : x < boundary (1/4) t) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    HasDerivAt (fun s => transitionDuhamelMoving T w s x)
      ((1/2) * deriv (deriv (transitionDuhamelMoving T w t)) x) t := by
  let b := fun s => boundary (1/4) s - x
  let U := transitionDuhamelTemperature T w
  have hT₀ : 0 ≤ T := ht.1.le.trans ht.2.le
  have hz : 0 < b t := sub_pos.mpr hx
  have hb : HasDerivAt b (-quarterTransport t) t :=
    (quarter_boundary_hasDerivAt (ht.2.trans hT)).sub_const x
  have hd (s y : ℝ) : HasDerivAt (U s) (w (s,y)) y :=
    transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix s y
  have htime := transitionDuhamelTemperature_hasDerivAt_heat hT ht hz hM hw hwb hfix
  have hpath := hasDerivAt_along_spacePath hw hM hwb hd
    (transitionGradient_continuousAt (z := b t) hT ht hM hw hwb hfix) hb htime
  have hfirst : deriv (transitionDuhamelMoving T w t) =
      fun y => -deriv (U t) (boundary (1/4) t-y) :=
    funext fun _ => deriv_comp_const_sub _ _ _
  have hsecond : deriv (deriv (transitionDuhamelMoving T w t)) x =
      deriv (deriv (U t)) (b t) := by
    rw [hfirst]
    change deriv (-(fun y => deriv (U t) (boundary (1/4) t-y))) x = _
    rw [deriv.neg,deriv_comp_const_sub,neg_neg]
  rw [hsecond]
  change HasDerivAt (fun s => U s (b s)) ((1/2) * deriv (deriv (U t)) (b t)) t
  have hcancel : ((1/2) * deriv (deriv (U t)) (b t) +
      quarterTransport t * deriv (U t) (b t)) + -quarterTransport t * w (t,b t) =
      (1/2) * deriv (deriv (U t)) (b t) := by
    rw [(hd t (b t)).deriv]
    ring
  change HasDerivAt (fun s => U s (b s)) _ t at hpath
  rw [← hcancel]
  exact hpath

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

theorem transitionDuhamelMoving_parabolicContinuity {T M t x : ℝ}
    (hT : T < 1) (ht : t ∈ Ioo (0 : ℝ) T) (hx : x < boundary (1/4) t) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    let u := transitionDuhamelMoving T w
    ContinuousAt (fun p : ℝ × ℝ => deriv (u p.1) p.2) (t,x) ∧
    ContinuousAt (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) (t,x) ∧
    ContinuousAt (fun p : ℝ × ℝ => deriv (fun s => u s p.2) p.1) (t,x) := by
  let U := transitionDuhamelTemperature T w
  let u := transitionDuhamelMoving T w
  let b := boundary (1/4)
  let P := fun p : ℝ × ℝ => (p.1,b p.1-p.2)
  change ContinuousAt (fun p : ℝ × ℝ => deriv (u p.1) p.2) (t,x) ∧
    ContinuousAt (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) (t,x) ∧
    ContinuousAt (fun p : ℝ × ℝ => deriv (fun s => u s p.2) p.1) (t,x)
  have hb : Continuous b := (Real.continuous_rpow_const (by norm_num : 0 ≤ (1/4 : ℝ))).comp
    (continuous_const.sub continuous_id)
  have hP : Continuous P := continuous_fst.prodMk ((hb.comp continuous_fst).sub continuous_snd)
  have hz : 0 < b t-x := sub_pos.mpr hx
  have hT₀ : 0 ≤ T := ht.1.le.trans ht.2.le
  have hfirst (s : ℝ) : deriv (u s) = fun y => -deriv (U s) (b s-y) :=
    funext fun _ => deriv_comp_const_sub _ _ _
  have hfirst' : (fun p : ℝ × ℝ => deriv (u p.1) p.2) = fun p => -w (P p) := by
    funext p
    rw [hfirst]
    exact congrArg Neg.neg
      (transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix p.1 (b p.1-p.2)).deriv
  have hsecond (s y : ℝ) : deriv (deriv (u s)) y = deriv (deriv (U s)) (b s-y) := by
    rw [hfirst]
    change deriv (-(fun q => deriv (U s) (b s-q))) y = _
    rw [deriv.neg,deriv_comp_const_sub,neg_neg]
  have h₂ : ContinuousAt (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) (t,x) := by
    simp_rw [hsecond]
    exact (transitionDuhamelTemperature_secondSpace_continuousAt hT ht hz hM hw hwb hfix).comp
      (f := P) (x := (t,x)) hP.continuousAt
  refine ⟨?_,h₂,?_⟩
  · rw [hfirst']
    exact ((transitionGradient_continuousAt (z := b t-x) hT ht hM hw hwb hfix).comp
      (f := P) (x := (t,x)) hP.continuousAt).neg
  · apply (h₂.const_mul (1/2)).congr_of_eventuallyEq
    have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x), P p ∈ Ioo (0 : ℝ) T ×ˢ Ioi (0 : ℝ) :=
      hP.continuousAt (prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioi_mem_nhds hz))
    filter_upwards [hn] with p hp
    exact (transitionDuhamelMoving_heat hT hp.1 (sub_pos.mp hp.2) hM hw hwb hfix).deriv

end OMA.S_mo_307473.Work

end

section

open Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- Spatial localization of the heat equation. The new source vanishes
where the cutoff is locally constant. -/
theorem heatEquation_spatialCutoff_local {u : ℝ → ℝ → ℝ} {χ : ℝ → ℝ} {t x : ℝ}
    (hχ : ContDiff ℝ 2 χ)
    (hx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u t) y)
    (hxx : DifferentiableAt ℝ (deriv (u t)) x)
    (ht : HasDerivAt (fun s => u s x) ((1/2)*deriv (deriv (u t)) x) t) :
    HasDerivAt (fun s => χ x * u s x)
      ((1/2)*deriv (deriv (fun y => χ y * u t y)) x -
        deriv χ x * deriv (u t) x - (1/2)*deriv (deriv χ) x*u t x) t := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hχdd : Differentiable ℝ (deriv χ) :=
    (ContDiff.deriv' (n := 1) (by simpa only [one_add_one_eq_two] using hχ)).differentiable (by norm_num)
  have he : deriv (fun y => χ y * u t y) =ᶠ[𝓝 x]
      (fun y => deriv χ y*u t y) + fun y => χ y*deriv (u t) y := by
    filter_upwards [hx] with y hy
    exact ((hχd y).hasDerivAt.mul hy.hasDerivAt).deriv
  have hspace := (hχdd x).hasDerivAt.mul hx.self_of_nhds.hasDerivAt
  have hspace' := (hχd x).hasDerivAt.mul hxx.hasDerivAt
  have h2 := (hspace.add hspace').deriv
  change deriv ((fun y => deriv χ y*u t y) + fun y => χ y*deriv (u t) y) x = _ at h2
  rw [he.deriv_eq,h2]
  have heq : (1/2) * (deriv (deriv χ) x * u t x + deriv χ x * deriv (u t) x +
      (deriv χ x * deriv (u t) x + χ x * deriv (deriv (u t)) x)) -
      deriv χ x * deriv (u t) x - (1/2)*deriv (deriv χ) x*u t x =
      χ x * ((1/2)*deriv (deriv (u t)) x) := by ring
  rw [heq]
  exact ht.const_mul (χ x)

/-- Spatial localization of the heat equation. The new source vanishes
where the cutoff is locally constant. -/
theorem heatEquation_spatialCutoff {u : ℝ → ℝ → ℝ} {χ : ℝ → ℝ} {t x : ℝ}
    (hχ : ContDiff ℝ 2 χ)
    (hx : ∀ y, DifferentiableAt ℝ (u t) y)
    (hxx : DifferentiableAt ℝ (deriv (u t)) x)
    (ht : HasDerivAt (fun s => u s x) ((1/2)*deriv (deriv (u t)) x) t) :
    HasDerivAt (fun s => χ x * u s x)
      ((1/2)*deriv (deriv (fun y => χ y * u t y)) x -
        deriv χ x * deriv (u t) x - (1/2)*deriv (deriv χ) x*u t x) t := by
  exact heatEquation_spatialCutoff_local hχ (Eventually.of_forall hx) hxx ht

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

noncomputable def heatLocalCutoff (a b c d x : ℝ) : ℝ :=
  Real.smoothTransition ((x-a)/(b-a)) * Real.smoothTransition ((d-x)/(d-c))

theorem heatLocalCutoff_contDiff {n : ℕ∞} (a b c d : ℝ) :
    ContDiff ℝ n (heatLocalCutoff a b c d) := by
  unfold heatLocalCutoff
  fun_prop

theorem heatLocalCutoff_eq_one {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ∈ Icc b c) : heatLocalCutoff a b c d x = 1 := by
  have h₁ : 1 ≤ (x-a)/(b-a) := (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hx.1])
  have h₂ : 1 ≤ (d-x)/(d-c) := (le_div_iff₀ (sub_pos.mpr hcd)).mpr (by linarith [hx.2])
  simp [heatLocalCutoff,Real.smoothTransition.one_of_one_le h₁,Real.smoothTransition.one_of_one_le h₂]

theorem heatLocalCutoff_tsupport_subset {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    tsupport (heatLocalCutoff a b c d) ⊆ Icc a d := by
  apply isClosed_Icc.closure_subset_iff.mpr
  intro x hx
  by_contra! hx'
  have h₀ : heatLocalCutoff a b c d x = 0 := by
    rcases not_and_or.mp (show ¬ (a ≤ x ∧ x ≤ d) from hx') with hl | hr
    · have h : (x-a)/(b-a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hl)) (sub_pos.mpr hab).le
      simp [heatLocalCutoff,Real.smoothTransition.zero_of_nonpos h]
    · have h : (d-x)/(d-c) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hr)) (sub_pos.mpr hcd).le
      simp [heatLocalCutoff,Real.smoothTransition.zero_of_nonpos h]
  exact hx h₀

theorem heatLocalCutoff_hasCompactSupport {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    HasCompactSupport (heatLocalCutoff a b c d) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (heatLocalCutoff_tsupport_subset hab hcd)

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- The interior regularity supplied by the mild solution, before smoothing. -/
structure HeatInteriorFields (u : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) S
  dx : ∀ p ∈ S, DifferentiableAt ℝ (u p.1) p.2
  continuousDx : ContinuousOn (fun p : ℝ × ℝ => deriv (u p.1) p.2) S
  dxx : ∀ p ∈ S, DifferentiableAt ℝ (deriv (u p.1)) p.2
  continuousDxx : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) S
  dt : ∀ p ∈ S, HasDerivAt (fun t => u t p.2) ((1/2)*deriv (deriv (u p.1)) p.2) p.1

theorem heatInteriorFields_of_jointC1 {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} (ho : IsOpen S)
    (h : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2) S)
    (hxx : ∀ p ∈ S, DifferentiableAt ℝ (deriv (u p.1)) p.2)
    (hc : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) S)
    (ht : ∀ p ∈ S, HasDerivAt (fun t => u t p.2) ((1/2)*deriv (deriv (u p.1)) p.2) p.1) :
    HeatInteriorFields u S := by
  let U := fun p : ℝ × ℝ => u p.1 p.2
  have hd (p : ℝ × ℝ) (hp : p ∈ S) : HasDerivAt (u p.1) (fderiv ℝ U p (0,1)) p.2 := by
    have hD : HasFDerivAt U (fderiv ℝ U p) (p.1,p.2) :=
      ((h p hp).contDiffAt (ho.mem_nhds hp)).differentiableAt (by norm_num) |>.hasFDerivAt
    exact hD.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  refine ⟨h.continuousOn,fun p hp => (hd p hp).differentiableAt,?_,hxx,hc,ht⟩
  have hD : ContinuousOn (fun p => fderiv ℝ U p (0,1)) S :=
    (h.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const
  exact hD.congr fun p hp => (hd p hp).deriv

variable {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {χ : ℝ → ℝ} {s : ℝ}

theorem HeatInteriorFields.slice (h : HeatInteriorFields u S) (ho : IsOpen S) :
    ContDiffOn ℝ 2 (u s) {x | (s,x) ∈ S} := by
  let V := {x : ℝ | (s,x) ∈ S}
  have H : Continuous (fun x : ℝ => (s,x)) := continuous_const.prodMk continuous_id
  have hv : IsOpen V := ho.preimage H
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hv).2
  refine ⟨fun x hx => (h.dx (s,x) hx).differentiableWithinAt,by simp,?_⟩
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hv).2
  refine ⟨fun x hx => (h.dxx (s,x) hx).differentiableWithinAt,by simp,?_⟩
  exact contDiffOn_zero.mpr (h.continuousDxx.comp H.continuousOn (fun _ hx => hx))

theorem HeatInteriorFields.cutoffSlice (h : HeatInteriorFields u S) (ho : IsOpen S)
    (hc : ContDiff ℝ 2 χ) (hsub : ∀ x ∈ tsupport χ, (s,x) ∈ S) :
    ContDiff ℝ 2 (fun x => χ x * u s x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · have hv := ho.preimage (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (s,y)))
    exact hc.contDiffAt.mul ((h.slice ho x (hsub x hx)).contDiffAt (hv.mem_nhds (hsub x hx)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

noncomputable def heatCutoffError (χ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(deriv χ p.2 * deriv (u p.1) p.2) - (1/2)*deriv (deriv χ) p.2*u p.1 p.2

theorem heatCutoffError_zero {x k : ℝ} (he : χ =ᶠ[𝓝 x] fun _ => k) :
    heatCutoffError χ u (s,x) = 0 := by
  simp [heatCutoffError,he.deriv_eq,he.deriv.deriv_eq,deriv_const']

theorem HeatInteriorFields.cutoffEquation (h : HeatInteriorFields u S) (ho : IsOpen S)
    (hc : ContDiff ℝ 2 χ) (hsub : ∀ x ∈ tsupport χ, (s,x) ∈ S) (x : ℝ) :
    χ x * ((1/2)*deriv (deriv (u s)) x) -
      (1/2)*deriv (deriv (fun y => χ y * u s y)) x = heatCutoffError χ u (s,x) := by
  by_cases hx : x ∈ tsupport χ
  · have hp := hsub x hx
    have hv := ho.preimage (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (s,y)))
    have hn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (u s) y :=
      by
        filter_upwards [hv.mem_nhds hp] with y hy
        exact h.dx (s,y) hy
    have he := (heatEquation_spatialCutoff_local hc hn (h.dxx (s,x) hp) (h.dt (s,x) hp)).unique
      ((h.dt (s,x) hp).const_mul (χ x))
    unfold heatCutoffError
    dsimp only at he ⊢
    linarith
  · have he := notMem_tsupport_iff_eventuallyEq.mp hx
    have he' : (fun y => χ y * u s y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [he] with y hy
      simp [show χ y = 0 from hy]
    rw [heatCutoffError_zero he,he'.deriv.deriv_eq,image_eq_zero_of_notMem_tsupport hx]
    simp [deriv_const']

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory

namespace OMA.S_mo_307473.Work

/-- Transfer two Gaussian derivatives to a compactly supported spatial
profile. The identity is used for the localized heat evolution. -/
theorem heatCurvatureConvolution_eq_convolution_derivDeriv_compact
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hcompact : HasCompactSupport f)
    {r : ℝ} (_hr : 0 < r) (z : ℝ) :
    (∫ x : ℝ, halfHeatCurvature r x * f (z-x)) =
      ∫ x : ℝ, halfHeatGaussian r x * deriv (deriv f) (z-x) := by
  let K := halfHeatGaussian r
  let F := fun x : ℝ => f (z-x)
  have hF : ContDiff ℝ 2 F := by unfold F; fun_prop
  have hFc : HasCompactSupport F := by
    let e : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addRight z)
    have he : F = f ∘ e := by funext x; change f (z-x) = f (-x+z); congr 1; ring
    rw [he]
    exact hcompact.comp_homeomorph e
  have hKd (x : ℝ) : HasDerivAt K (deriv K x) x :=
    ((halfHeatGaussian_hasDerivAt r x).differentiableAt).hasDerivAt
  have hKdd (x : ℝ) : HasDerivAt (deriv K) (halfHeatCurvature r x) x :=
    halfHeatGaussian_hasDerivAt_second r x
  have hFd : ContDiff ℝ 1 (deriv F) :=
    ContDiff.deriv' (by simpa only [one_add_one_eq_two] using hF)
  have hKc : Continuous K := by
    apply Differentiable.continuous (𝕜 := ℝ)
    exact fun x => (hKd x).differentiableAt
  have hKdc : Continuous (deriv K) := by
    apply Differentiable.continuous (𝕜 := ℝ)
    exact fun x => (hKdd x).differentiableAt
  have hKddc : Continuous (halfHeatCurvature r) := by
    unfold halfHeatCurvature
    exact (((continuous_id.pow 2).div_const _).sub continuous_const).mul hKc
  have hFddc : Continuous (deriv (deriv F)) := hFd.continuous_deriv (by norm_num)
  have hfirst := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := K) (v := deriv F) (u' := deriv K) (v' := deriv (deriv F))
    (fun x _ => hKd x) (fun x _ => (hFd.differentiable (by norm_num) x).hasDerivAt)
    ((hKc.mul hFddc).integrable_of_hasCompactSupport hFc.deriv.deriv.mul_left)
    ((hKdc.mul hFd.continuous).integrable_of_hasCompactSupport hFc.deriv.mul_left)
    ((hKc.mul hFd.continuous).integrable_of_hasCompactSupport hFc.deriv.mul_left)
  have hsecond := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := deriv K) (v := F) (u' := halfHeatCurvature r) (v' := deriv F)
    (fun x _ => hKdd x) (fun x _ => (hF.differentiable (by norm_num) x).hasDerivAt)
    ((hKdc.mul hFd.continuous).integrable_of_hasCompactSupport hFc.deriv.mul_left)
    ((hKddc.mul hF.continuous).integrable_of_hasCompactSupport hFc.mul_left)
    ((hKdc.mul hF.continuous).integrable_of_hasCompactSupport hFc.mul_left)
  have he : deriv F = fun x => -deriv f (z-x) := funext fun x => deriv_comp_const_sub _ _ _
  have he' (x : ℝ) : deriv (deriv F) x = deriv (deriv f) (z-x) := by
    rw [he]
    change deriv (-(fun y => deriv f (z-y))) x = _
    rw [deriv.neg,deriv_comp_const_sub,neg_neg]
  simp_rw [he'] at hfirst
  rw [hfirst,hsecond,neg_neg]

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1400000 in
/-- Differentiate heat propagation from a varying initial time, with a
time-dependent compactly supported spatial profile. -/
theorem heatConvolution_hasDerivAt_varyingSource
    {u ut : ℝ → ℝ → ℝ} {s t x B D : ℝ} (hst : s < t)
    (_hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hm : ∀ v, Measurable (u v)) (hmt : Measurable (ut s))
    (hb : ∀ v y, |u v y| ≤ B) (hbt : ∀ v y, |ut v y| ≤ D)
    (hdt : ∀ᶠ v in 𝓝 s, ∀ y, HasDerivAt (fun a => u a y) (ut v y) v) :
    HasDerivAt (fun v => heatConvolution (u v) (t-v) x)
      (heatConvolution (ut s) (t-s) x -
        (1/2)*heatCurvatureConvolution (u s) (t-s) x) s := by
  let r := t-s
  have hr : 0 < r := sub_pos.mpr hst
  let F := fun v y : ℝ => halfHeatGaussian (t-v) y * u v (x-y)
  let F' := fun v y : ℝ => (-(1/2) * halfHeatCurvature (t-v) y)*u v (x-y) +
    halfHeatGaussian (t-v) y * ut v (x-y)
  let P := fun y : ℝ => (Real.sqrt (2*Real.pi*(r/2)))⁻¹ *
    Real.exp (-(1/(4*r))*y^2)
  let Q := fun y : ℝ => (B/2)*curvatureMajorant (r/2) (2*r) y + D*P y
  have hP : Integrable P :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(4*r))).const_mul _
  have hQ : Integrable Q :=
    ((integrable_curvatureMajorant (l := r/2) (u := 2*r) (by positivity)).const_mul _).add
      (hP.const_mul _)
  have hG (a y : ℝ) (ha : a ∈ Icc (r/2) (2*r)) : 0 ≤ halfHeatGaussian a y ∧ halfHeatGaussian a y ≤ P y := by
    have hap : 0 < a := (half_pos hr).trans_le ha.1
    constructor
    · unfold halfHeatGaussian; positivity
    · have hc : (Real.sqrt (2*Real.pi*a))⁻¹ ≤ (Real.sqrt (2*Real.pi*(r/2)))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 (by positivity))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha.1 Real.two_pi_pos.le))
      have hi : 1/(4*r) ≤ 1/(2*a) := one_div_le_one_div_of_le (by positivity) (by linarith [ha.2])
      have he : Real.exp (-(1/(2*a))*y^2) ≤ Real.exp (-(1/(4*r))*y^2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hi) (sq_nonneg _))
      exact mul_le_mul hc he (Real.exp_pos _).le (by positivity)
  have hmf (v : ℝ) : Measurable (F v) :=
    (show Measurable (halfHeatGaussian (t-v)) by unfold halfHeatGaussian; fun_prop).mul
      ((hm v).comp (measurable_const.sub measurable_id))
  have hmd : Measurable (F' s) := by
    have hC := measurable_halfHeatCurvature.comp
      (show Measurable (fun y : ℝ => (t-s,y)) by fun_prop)
    have hGm : Measurable (halfHeatGaussian (t-s)) := by unfold halfHeatGaussian; fun_prop
    exact ((measurable_const.mul hC).mul ((hm s).comp (measurable_const.sub measurable_id))).add
      (hGm.mul (hmt.comp (measurable_const.sub measurable_id)))
  have hxI : t-s ∈ Icc (r/2) (2*r) := by change r/2 ≤ r ∧ r ≤ 2*r; constructor <;> linarith
  have hI : Integrable (F s) := by
    apply (hP.const_mul B).mono' (hmf s).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      have h := hG (t-s) y hxI
      change ‖halfHeatGaussian (t-s) y * u s (x-y)‖ ≤ B*P y
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1]
      exact (mul_le_mul h.2 (hb s _) (abs_nonneg _) (h.1.trans h.2)).trans_eq (mul_comm _ _)
  let N := {v : ℝ | ∀ y, HasDerivAt (fun a => u a y) (ut v y) v}
  have hN : N ∈ 𝓝 s := hdt
  let V := N ∩ Ioo (s-r/2) (s+r/2)
  have hV : V ∈ 𝓝 s := inter_mem hN (Ioo_mem_nhds (by linarith) (by linarith))
  have hAge (v : ℝ) (hv : v ∈ V) : t-v ∈ Icc (r/2) (2*r) := by
    have hh : v ∈ Ioo (s-r/2) (s+r/2) := hv.2
    change s-r/2 < v ∧ v < s+r/2 at hh
    constructor <;> dsimp [r] at hh ⊢ <;> linarith [hh.1,hh.2]
  have hdom : ∀ᵐ y : ℝ, ∀ v ∈ V, ‖F' v y‖ ≤ Q y := by
    exact Eventually.of_forall fun y v hv => by
      have ha := hAge v hv
      have hc := abs_halfHeatCurvature_shift_le (d := 0) (half_pos hr) ha.1 ha.2 (by norm_num) y
      rw [add_zero] at hc
      have hg := hG (t-v) y ha
      have h₁ := mul_le_mul hc (hb v (x-y)) (abs_nonneg _) ((abs_nonneg _).trans hc)
      have h₂ := mul_le_mul hg.2 (hbt v (x-y)) (abs_nonneg _) (hg.1.trans hg.2)
      have htri := abs_add_le (-(1/2)*halfHeatCurvature (t-v) y*u v (x-y))
        (halfHeatGaussian (t-v) y*ut v (x-y))
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hg.1,show |-(1/2:ℝ)| = 1/2 by norm_num] at htri
      change |(-(1/2)*halfHeatCurvature (t-v) y)*u v (x-y) +
        halfHeatGaussian (t-v) y*ut v (x-y)| ≤ _
      unfold Q
      nlinarith
  have hd : ∀ᵐ y : ℝ, ∀ v ∈ V, HasDerivAt (fun a => F a y) (F' v y) v := by
    exact Eventually.of_forall fun y v hv => by
      have ha : 0 < t-v := (half_pos hr).trans_le (hAge v hv).1
      have he := (halfHeatGaussian_hasDerivAt_time ha y).comp v
        ((hasDerivAt_id v).const_sub t)
      have he' : HasDerivAt (fun a => halfHeatGaussian (t-a) y)
          (-(1/2)*halfHeatCurvature (t-v) y) v := by
        have heq : (1/2)*halfHeatCurvature (t-v) y * (-1) =
            -(1/2)*halfHeatCurvature (t-v) y := by ring
        rw [← heq]
        exact he
      exact he'.mul (hv.1 (x-y))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV
    (Eventually.of_forall fun v => (hmf v).aestronglyMeasurable) hI hmd.aestronglyMeasurable
    hdom hQ hd).2
  have hcurv : Integrable (fun y => (-(1/2)*halfHeatCurvature (t-s) y)*u s (x-y)) := by
    have hm' : Measurable (fun y : ℝ => (-(1/2)*halfHeatCurvature (t-s) y)*u s (x-y)) :=
      (measurable_const.mul (measurable_halfHeatCurvature.comp
      (show Measurable (fun y : ℝ => (t-s,y)) by fun_prop))).mul
        ((hm s).comp (measurable_const.sub measurable_id))
    have hk : Integrable (halfHeatCurvature (t-s)) := integrable_halfHeatCurvature (sub_pos.mpr hst)
    apply (hk.abs.const_mul (B/2)).mono' hm'.aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      change ‖(-(1/2)*halfHeatCurvature (t-s) y)*u s (x-y)‖ ≤ (B/2)*|halfHeatCurvature (t-s) y|
      simp only [Real.norm_eq_abs,abs_mul,show |-(1/2:ℝ)| = 1/2 by norm_num]
      have hh := mul_le_mul_of_nonneg_left (hb s (x-y))
        (show 0 ≤ (1/2)*|halfHeatCurvature (t-s) y| by positivity)
      exact hh.trans_eq (by ring)
  have hi' : Integrable (fun y => halfHeatGaussian (t-s) y*ut s (x-y)) := by
    apply (hP.const_mul D).mono'
      ((show Measurable (halfHeatGaussian (t-s)) by unfold halfHeatGaussian; fun_prop).mul
        (hmt.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      have hg := hG (t-s) y hxI
      change ‖halfHeatGaussian (t-s) y * ut s (x-y)‖ ≤ D*P y
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hg.1]
      exact (mul_le_mul hg.2 (hbt s _) (abs_nonneg _) (hg.1.trans hg.2)).trans_eq (mul_comm _ _)
  have hval : (∫ y, F' s y) = heatConvolution (ut s) (t-s) x -
      (1/2)*heatCurvatureConvolution (u s) (t-s) x := by
    unfold F' heatConvolution heatCurvatureConvolution
    rw [integral_add hcurv hi']
    have he : (fun y => (-(1/2)*halfHeatCurvature (t-s) y)*u s (x-y)) =
        fun y => -(1/2)*(halfHeatCurvature (t-s) y*u s (x-y)) := by funext y; ring
    rw [he,integral_const_mul]
    ring
  rwa [hval] at h

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1200000 in
/-- Duhamel representation of a localized solution with bounded time
derivative and compact spatial support. -/
theorem heatLocalized_deduced_Duhamel {u ut f : ℝ × ℝ → ℝ}
    {a t z B D E : ℝ} (hat : a < t)
    (hu : Measurable u) (hut : Measurable ut) (hf : Measurable f)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hb : ∀ p, |u p| ≤ B) (hd : ∀ p, |ut p| ≤ D) (he : ∀ p, |f p| ≤ E)
    (hc : ContinuousAt u (t,z))
    (hsmooth : ∀ s ∈ Ico a t, ContDiff ℝ 2 (fun x => u (s,x)))
    (hsupport : ∀ s ∈ Ico a t, HasCompactSupport (fun x => u (s,x)))
    (hdt : ∀ s ∈ Ico a t, ∀ᶠ v in 𝓝 s, ∀ y, HasDerivAt (fun a => u (a,y)) (ut (v,y)) v)
    (hEq : ∀ s ∈ Ico a t, ∀ y,
      ut (s,y) - (1/2)*deriv (deriv (fun x => u (s,x))) y = f (s,y)) :
    u (t,z) = heatConvolution (fun x => u (a,x)) (t-a) z +
      ∫ s in a..t, heatConvolution (fun x => f (s,x)) (t-s) z := by
  let F := fun s => heatConvolution (fun x => u (s,x)) (t-s) z
  let G := fun s => heatConvolution (fun x => f (s,x)) (t-s) z
  have hmeas (s : ℝ) (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun x : ℝ => g (s,x)) := hg.comp (by fun_prop)
  have hdF (s : ℝ) (hs : s ∈ Ico a t) : HasDerivAt F (G s) s := by
    have hh := heatConvolution_hasDerivAt_varyingSource (x := z) hs.2 hB hD
      (fun v => hmeas v u hu) (hmeas s ut hut)
      (fun v y => hb (v,y)) (fun v y => hd (v,y)) (hdt s hs)
    have hcurv := heatCurvatureConvolution_eq_convolution_derivDeriv_compact
      (hsmooth s hs) (hsupport s hs) (sub_pos.mpr hs.2) z
    change HasDerivAt F (heatConvolution (fun x => ut (s,x)) (t-s) z -
      (1/2)*heatCurvatureConvolution (fun x => u (s,x)) (t-s) z) s at hh
    have hiG : Integrable (halfHeatGaussian (t-s)) :=
      (integrable_exp_neg_mul_sq (one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hs.2)))).const_mul _
    have hmul {q : ℝ → ℝ} (hq : Measurable q) {N : ℝ} (hN : ∀ x, |q x| ≤ N) :
        Integrable (fun x => halfHeatGaussian (t-s) x * q (z-x)) := by
      apply (hiG.abs.const_mul N).mono'
        ((show Measurable (halfHeatGaussian (t-s)) by unfold halfHeatGaussian; fun_prop).mul
          (hq.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        change ‖halfHeatGaussian (t-s) x * q (z-x)‖ ≤ N*|halfHeatGaussian (t-s) x|
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_mul_of_nonneg_left (hN _) (abs_nonneg _)).trans_eq (mul_comm _ _)
    have heq : (1/2)*heatCurvatureConvolution (fun x => u (s,x)) (t-s) z =
        ∫ x : ℝ, halfHeatGaussian (t-s) x * (ut (s,z-x)-f (s,z-x)) := by
      unfold heatCurvatureConvolution
      rw [hcurv,← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        have hh' := hEq s hs (z-x)
        linear_combination -halfHeatGaussian (t-s) x * hh'
    rw [heq] at hh
    have hsplit : (fun x => halfHeatGaussian (t-s) x * (ut (s,z-x)-f (s,z-x))) =
        fun x => halfHeatGaussian (t-s) x * ut (s,z-x) -
          halfHeatGaussian (t-s) x * f (s,z-x) := by funext x; ring
    rw [hsplit,integral_sub (hmul (hmeas s ut hut) (fun x => hd (s,x)))
      (hmul (hmeas s f hf) (fun x => he (s,x)))] at hh
    change HasDerivAt F (heatConvolution (fun x => ut (s,x)) (t-s) z -
      (heatConvolution (fun x => ut (s,x)) (t-s) z - G s)) s at hh
    simpa only [sub_sub_cancel] using hh
  have hGm : Measurable G := (measurable_heatConvolution hf).comp
    (show Measurable (fun s : ℝ => (t-s,s,z)) by fun_prop)
  have hi : IntervalIntegrable G volume a t := by
    apply (intervalIntegrable_const (c := E)).mono_fun' hGm.aestronglyMeasurable
    rw [uIoc_of_le hat.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [G,Real.norm_eq_abs] using
      abs_heatConvolution_le hE (fun x => he (s,x)) (sub_nonneg.mpr hs.2) z
  have hzero := tendsto_heatConvolution_source_zero hu hB hb hc
  have hp : Tendsto (fun s : ℝ => (t-s,s)) (𝓝[<] t)
      (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)] ((0 : ℝ),t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hcp : Continuous (fun s : ℝ => (t-s,s)) := by fun_prop
      simpa using (hcp.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [show ∀ᶠ s : ℝ in 𝓝[<] t, s ∈ Iio t from self_mem_nhdsWithin] with s hs
      exact ⟨show 0 < t-s from sub_pos.mpr hs,mem_univ s⟩
  have htlim : Tendsto F (𝓝[<] t) (𝓝 (u (t,z))) := hzero.comp hp
  have halim : Tendsto F (𝓝[>] a) (𝓝 (F a)) :=
    (hdF a ⟨le_rfl,hat⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hat
    (fun s hs => hdF s ⟨hs.1.le,hs.2⟩) hi halim htlim
  change (∫ s in a..t, G s) = u (t,z) - F a at h
  linarith

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

noncomputable def heatTimeWindow (I : Set ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact if p.1 ∈ I then F p else 0

theorem heatTimeWindow_eq {I : Set ℝ} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p.1 ∈ I) :
    heatTimeWindow I F p = F p := by simp [heatTimeWindow,h]

theorem heatTimeWindow_zero {I : Set ℝ} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p.1 ∉ I) :
    heatTimeWindow I F p = 0 := by simp [heatTimeWindow,h]

/-- Restriction in time of a spatially supported field continuous on a compact rectangle. -/
theorem heatTimeWindow_data {I X : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hI : IsCompact I) (hX : IsCompact X) (hc : ContinuousOn F (I ×ˢ X))
    (hz : ∀ p : ℝ × ℝ, p.2 ∉ X → F p = 0) :
    Measurable (heatTimeWindow I F) ∧ Integrable (heatTimeWindow I F) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ p, |heatTimeWindow I F p| ≤ B := by
  classical
  let K := I ×ˢ X
  have hk : IsCompact K := hI.prod hX
  have hm := hk.isClosed.measurableSet
  have he : heatTimeWindow I F = K.indicator F := by
    funext p
    by_cases ht : p.1 ∈ I
    · by_cases hx : p.2 ∈ X
      · exact (heatTimeWindow_eq ht).trans (indicator_of_mem (show p ∈ K from ⟨ht,hx⟩) _).symm
      · have hp : p ∉ K := fun h => hx h.2
        simp [heatTimeWindow,ht,indicator_of_notMem hp,hz p hx]
    · have hp : p ∉ K := fun h => ht h.1
      simp [heatTimeWindow,ht,indicator_of_notMem hp]
  rw [he]
  refine ⟨?_, 
    (integrable_indicator_iff hm).mpr (hc.integrableOn_compact hk),?_⟩
  · rw [← piecewise_eq_indicator]
    exact hc.measurable_piecewise continuousOn_const hm
  obtain ⟨B,hB⟩ := hk.bddAbove_image hc.abs
  refine ⟨max B 0,le_max_right _ _,fun p => ?_⟩
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp]
    exact (hB (mem_image_of_mem _ hp)).trans (le_max_left _ _)
  · simp [indicator_of_notMem hp]

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

theorem heatCutoffError_continuousOn {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {χ : ℝ → ℝ} (h : HeatInteriorFields u S) (hc : ContDiff ℝ 2 χ) :
    ContinuousOn (heatCutoffError χ u) S := by
  have hd : ContDiff ℝ 1 (deriv χ) := ContDiff.deriv' (n := 1) hc
  have hdd : Continuous (deriv (deriv χ)) := contDiff_one_iff_deriv.mp hd |>.2
  exact ((hd.continuous.comp continuous_snd).continuousOn.mul h.continuousDx).neg.sub
    ((continuousOn_const.mul (hdd.comp continuous_snd).continuousOn).mul h.continuous)

theorem heatCutoffSource_data {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} {χ : ℝ → ℝ}
    {I X : Set ℝ} (h : HeatInteriorFields u S) (hc : ContDiff ℝ 2 χ)
    (hI : IsCompact I) (hX : IsCompact X) (hχ : tsupport χ ⊆ X) (hbox : I ×ˢ X ⊆ S) :
    let f := heatTimeWindow I (heatCutoffError χ u)
    Measurable f ∧ Integrable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ p, |f p| ≤ B := by
  apply heatTimeWindow_data hI hX ((heatCutoffError_continuousOn h hc).mono hbox)
  exact fun p hp => heatCutoffError_zero (notMem_tsupport_iff_eventuallyEq.mp (fun hy => hp (hχ hy)))

/-- On every smaller time interval the actual localized solution has its
whole-line Duhamel representation with the spatial commutator as source. -/
theorem HeatInteriorFields.localRepresentation {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {X : Set ℝ} {χ : ℝ → ℝ} {l a t b z : ℝ} (h : HeatInteriorFields u S) (ho : IsOpen S)
    (hc : ContDiff ℝ 2 χ) (hX : IsCompact X) (hχ : tsupport χ ⊆ X)
    (hbox : Icc l b ×ˢ X ⊆ S) (hla : l < a) (hat : a < t) (htb : t < b) (hz : z ∈ X) :
    χ z * u t z = heatConvolution (fun y => χ y * u a y) (t-a) z +
      ∫ s in a..t, heatConvolution (fun y => heatTimeWindow (Icc a b)
        (heatCutoffError χ u) (s,y)) (t-s) z := by
  let V := fun p : ℝ × ℝ => χ p.2 * u p.1 p.2
  let D := fun p : ℝ × ℝ => χ p.2 * ((1/2)*deriv (deriv (u p.1)) p.2)
  let I := Icc l b
  let v := heatTimeWindow I V
  let d := heatTimeWindow I D
  let f := heatTimeWindow (Icc a b) (heatCutoffError χ u)
  have hC : ContinuousOn V S := (hc.continuous.comp continuous_snd).continuousOn.mul h.continuous
  have hD : ContinuousOn D S := (hc.continuous.comp continuous_snd).continuousOn.mul
    (continuousOn_const.mul h.continuousDxx)
  have hzχ (x : ℝ) (hx : x ∉ X) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy => hx (hχ hy)
  obtain ⟨hvm,_,B,hB,hvB⟩ := heatTimeWindow_data isCompact_Icc hX (hC.mono hbox)
    (fun p hp => by simp [V,hzχ p.2 hp])
  obtain ⟨hdm,_,D₀,hD₀,hdD⟩ := heatTimeWindow_data isCompact_Icc hX (hD.mono hbox)
    (fun p hp => by simp [D,hzχ p.2 hp])
  have hsmall : Icc a b ×ˢ X ⊆ S := fun p hp => hbox ⟨⟨hla.le.trans hp.1.1,hp.1.2⟩,hp.2⟩
  obtain ⟨hfm,_,E,hE,hfE⟩ := heatCutoffSource_data h hc isCompact_Icc hX hχ hsmall
  have hslice {s : ℝ} (hs : s ∈ I) : (fun y => v (s,y)) = fun y => χ y * u s y :=
    funext fun _ => heatTimeWindow_eq hs
  have hsub {s : ℝ} (hs : s ∈ I) (y : ℝ) (hy : y ∈ tsupport χ) : (s,y) ∈ S :=
    hbox ⟨hs,hχ hy⟩
  have hsI {s : ℝ} (hs : s ∈ Ico a t) : s ∈ Ioo l b := ⟨hla.trans_le hs.1,hs.2.trans htb⟩
  have htI : t ∈ Ioo l b := ⟨hla.trans hat,htb⟩
  have hcont : ContinuousAt v (t,z) := by
    apply (hC.continuousAt (ho.mem_nhds (hbox ⟨⟨htI.1.le,htI.2.le⟩,hz⟩))).congr_of_eventuallyEq
    have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,z), p.1 ∈ Ioo l b :=
      continuous_fst.continuousAt (isOpen_Ioo.mem_nhds htI)
    filter_upwards [hn] with p hp
    exact (heatTimeWindow_eq ⟨hp.1.le,hp.2.le⟩ : v p = V p)
  have hdt (w : ℝ) (hw : w ∈ Ioo l b) (y : ℝ) :
      HasDerivAt (fun r => v (r,y)) (d (w,y)) w := by
    have hw' : w ∈ I := ⟨hw.1.le,hw.2.le⟩
    have he : (fun r => v (r,y)) =ᶠ[𝓝 w] (fun r => χ y * u r y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hw] with r hr
      exact heatTimeWindow_eq (show r ∈ I from ⟨hr.1.le,hr.2.le⟩)
    change HasDerivAt _ (heatTimeWindow I D (w,y)) w
    rw [heatTimeWindow_eq hw']
    apply HasDerivAt.congr_of_eventuallyEq _ he
    by_cases hy : y ∈ tsupport χ
    · exact (h.dt (w,y) (hsub hw' y hy)).const_mul _
    · simp [D,image_eq_zero_of_notMem_tsupport hy,hasDerivAt_const]
  have hh := heatLocalized_deduced_Duhamel (u := v) (ut := d) (f := f) hat
    hvm hdm hfm hB hD₀ hE hvB hdD hfE hcont
    (fun s hs => by
      have hi := hsI hs
      rw [hslice ⟨hi.1.le,hi.2.le⟩]
      exact h.cutoffSlice ho hc (hsub ⟨hi.1.le,hi.2.le⟩))
    (fun s hs => by
      have hi := hsI hs
      rw [hslice ⟨hi.1.le,hi.2.le⟩]
      have hsup : HasCompactSupport χ := hX.of_isClosed_subset (isClosed_tsupport χ) hχ
      exact hsup.mul_right)
    (fun s hs => by
      filter_upwards [isOpen_Ioo.mem_nhds (hsI hs)] with w hw
      exact hdt w hw)
    (fun s hs y => by
      have hi := hsI hs
      have hi' : s ∈ I := ⟨hi.1.le,hi.2.le⟩
      change heatTimeWindow I D (s,y) - _ = heatTimeWindow (Icc a b) _ (s,y)
      rw [heatTimeWindow_eq hi',hslice hi',heatTimeWindow_eq (show s ∈ Icc a b from ⟨hs.1,hi.2.le⟩)]
      exact h.cutoffEquation ho hc (hsub hi') y)
  rw [hslice (show a ∈ I from ⟨hla.le,(hat.trans htb).le⟩)] at hh
  exact (heatTimeWindow_eq (show t ∈ I from ⟨htI.1.le,htb.le⟩) : v (t,z) = V (t,z)).symm.trans hh

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Convolution

namespace OMA.S_mo_307473.Work

theorem heatConvolution_eq_source_coordinate (f : ℝ → ℝ) (r z : ℝ) :
    heatConvolution f r z = ∫ y : ℝ, f y * halfHeatGaussian r (z-y) := by
  let H := fun y : ℝ => f y * halfHeatGaussian r (z-y)
  have h : (∫ y : ℝ, H (z-y)) = ∫ y : ℝ, H y := by
    simpa only [sub_eq_add_neg] using
      ((integral_neg_eq_self (fun y : ℝ => H (z+y)) volume).trans
        (integral_add_left_eq_self (f := H) z))
  simpa only [heatConvolution,H,sub_sub_cancel,mul_comm] using h

set_option maxHeartbeats 1400000 in
/-- Positive-age propagation of a compact initial profile is jointly C². -/
theorem heatConvolution_contDiffAt_two_compact {f : ℝ → ℝ}
    (hf : LocallyIntegrable f) (hc : HasCompactSupport f) {r z : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => heatConvolution f p.1 p.2) (r,z) := by
  have hcpt : IsCompact ((fun x : ℝ => |x|) '' tsupport f) := hc.image continuous_abs
  obtain ⟨L,hL⟩ := hcpt.bddAbove
  let A := |z|+|L|+2
  let χ := heatLocalCutoff (-A-1) (-A) A (A+1)
  let K := fun v y : ℝ => χ y * halfHeatGaussian v y
  have hχ : ContDiff ℝ 2 χ := heatLocalCutoff_contDiff _ _ _ _
  have hχs : tsupport χ ⊆ Icc (-A-1) (A+1) :=
    heatLocalCutoff_tsupport_subset (by linarith) (by linarith)
  have hK : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => K p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) :=
    (hχ.comp contDiff_snd).contDiffOn.mul
      (halfHeatGaussian_contDiffOn_positiveAge.mono (fun _ hp => hp.1))
  have hconv := contDiffOn_convolution_right_with_param (μ := (volume : Measure ℝ))
    (ContinuousLinearMap.mul ℝ ℝ) (s := Ioi (0 : ℝ)) isOpen_Ioi
    (k := Icc (-A-1) (A+1)) isCompact_Icc
    (g := K) (fun v y _ hy => by
      have hy' : y ∉ Function.support χ := fun h => hy (hχs (subset_closure h))
      simp [K,Function.notMem_support.mp hy']) hf hK
  have hn : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (r,z) :=
    prod_mem_nhds (Ioi_mem_nhds hr) univ_mem
  have hsmooth : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => ∫ y : ℝ, f y * K p.1 (p.2-y)) (r,z) :=
    (hconv (r,z) ⟨hr,mem_univ z⟩).contDiffAt hn
  apply hsmooth.congr_of_eventuallyEq
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (r,z), p.2 ∈ Metric.ball z 1 :=
    continuous_snd.continuousAt (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [he] with p hp
  rw [heatConvolution_eq_source_coordinate]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : f y = 0
    · simp [hy]
    · have hLs : |y| ≤ L := hL ⟨y,subset_closure hy,rfl⟩
      have hz' : |p.2-z| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hp
      have h₁ := abs_sub_le p.2 z (0 : ℝ)
      rw [sub_zero,sub_zero] at h₁
      have h₂ := abs_sub_le p.2 0 y
      rw [sub_zero,zero_sub,abs_neg] at h₂
      have hχ1 : χ (p.2-y) = 1 :=
        heatLocalCutoff_eq_one (by linarith) (by linarith)
          (abs_le.mp (show |p.2-y| ≤ A by unfold A; linarith [le_abs_self L]))
      simp [K,hχ1]

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- With a positive spatial separation, every inverse-age power times
the Gaussian is bounded by a function tending to zero at zero age. -/
theorem halfHeatGaussian_offDiagonal_uniform {d : ℝ} (hd : 0 < d) (m : ℝ) :
    ∃ B : ℝ → ℝ, Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ r > 0, ∀ x : ℝ, d ≤ |x| → r^(-m) * |halfHeatGaussian r x| ≤ B r := by
  let C := (Real.sqrt (2*Real.pi))⁻¹
  let B := fun r : ℝ => C * ((r⁻¹)^(m+1/2) * Real.exp (-(d^2/2)*r⁻¹))
  refine ⟨B,?_,?_⟩
  · have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m+1/2) (d^2/2)
      (by positivity)).comp tendsto_inv_nhdsGT_zero
    simpa only [B,Function.comp_apply,mul_zero] using tendsto_const_nhds.mul h
  · intro r hr x hx
    have hG : 0 ≤ halfHeatGaussian r x := by unfold halfHeatGaussian; positivity
    have hsq : d^2 ≤ x^2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hd.le hx 2
    have he : -(1/(2*r))*x^2 ≤ -(d^2/2)*r⁻¹ := by
      calc
        _ = -(x^2/2)*r⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hr.le)
    have hf : r^(-m) * (Real.sqrt r)⁻¹ = (r⁻¹)^(m+1/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, Real.inv_rpow hr.le,
        ← Real.rpow_neg hr.le]
      congr 1
      ring
    rw [abs_of_nonneg hG]
    unfold halfHeatGaussian B
    rw [Real.sqrt_mul Real.two_pi_pos.le,mul_inv]
    calc
      _ = C * ((r^(-m) * (Real.sqrt r)⁻¹) * Real.exp (-(1/(2*r))*x^2)) := by unfold C; ring
      _ ≤ _ := by
        rw [hf]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _))
          (by unfold C; positivity)

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

noncomputable def heatAgeFlatPower (p r : ℝ) : ℝ := r^p * expNegInvGlue r

theorem heatAgeFlatPower_zero_of_nonpos (p : ℝ) {r : ℝ} (hr : r ≤ 0) :
    heatAgeFlatPower p r = 0 := by
  simp [heatAgeFlatPower,expNegInvGlue.zero_of_nonpos hr]

theorem tendsto_heatAgeFlatPower_zero (p : ℝ) :
    Tendsto (heatAgeFlatPower p) (𝓝 0) (𝓝 0) := by
  unfold heatAgeFlatPower
  simp only [expNegInvGlue,mul_ite,mul_zero]
  refine tendsto_const_nhds.if ?_
  simp only [not_le]
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p) 1 zero_lt_one).comp
    tendsto_inv_nhdsGT_zero).congr' ?_
  refine mem_of_superset self_mem_nhdsWithin fun r hr => ?_
  have hr₀ : 0 < r := hr
  change (r⁻¹)^(-p) * Real.exp (-1*r⁻¹) = r^p * Real.exp (-r⁻¹)
  rw [Real.inv_rpow hr₀.le,← Real.rpow_neg hr₀.le,neg_neg,neg_mul,one_mul]

theorem hasDerivAt_heatAgeFlatPower (p r : ℝ) :
    HasDerivAt (heatAgeFlatPower p)
      (p * heatAgeFlatPower (p-1) r + heatAgeFlatPower (p-2) r) r := by
  rcases lt_trichotomy r 0 with hn | rfl | hp
  · rw [heatAgeFlatPower_zero_of_nonpos _ hn.le, heatAgeFlatPower_zero_of_nonpos _ hn.le,
      mul_zero,add_zero]
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hn] with y hy
    exact heatAgeFlatPower_zero_of_nonpos p (mem_Iio.mp hy).le
  · simp only [heatAgeFlatPower_zero_of_nonpos _ le_rfl,mul_zero,add_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_heatAgeFlatPower_zero (p-1)).mono_left nhdsWithin_le_nhds).congr ?_
    intro x
    rw [slope_def_field,heatAgeFlatPower_zero_of_nonpos _ le_rfl,sub_zero,sub_zero]
    by_cases hx : 0 < x
    · unfold heatAgeFlatPower
      have heq : x^p/x = x^(p-1) := (Real.rpow_sub_one hx.ne' p).symm
      rw [← heq]
      ring
    · rw [heatAgeFlatPower_zero_of_nonpos _ (le_of_not_gt hx),
          heatAgeFlatPower_zero_of_nonpos _ (le_of_not_gt hx),zero_div]
  · have h₁ : HasDerivAt (fun x : ℝ => x^p) (p*r^(p-1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hp.ne')
    have h₂ := ((hasDerivAt_inv hp.ne').neg).exp
    have hh := h₁.mul h₂
    have he : p * heatAgeFlatPower (p-1) r + heatAgeFlatPower (p-2) r =
        p*r^(p-1)*Real.exp (-r⁻¹) + r^p*(Real.exp (-r⁻¹)*(-( -(r^2)⁻¹))) := by
      simp only [heatAgeFlatPower,expNegInvGlue,hp.not_ge,if_false,neg_neg]
      have heq : r^p * (r^2)⁻¹ = r^(p-2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]
        norm_num [sub_eq_add_neg]
      rw [← heq]
      ring
    rw [he]
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hp] with x hx
    have hx' : 0 < x := hx
    simp [heatAgeFlatPower,expNegInvGlue,hx'.not_ge]

theorem contDiff_heatAgeFlatPower {n : ℕ∞} (p : ℝ) :
    ContDiff ℝ n (heatAgeFlatPower p) := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) n
  induction m generalizing p with
  | zero =>
    apply contDiff_zero.mpr
    apply Differentiable.continuous (𝕜 := ℝ)
    exact fun r => (hasDerivAt_heatAgeFlatPower p r).differentiableAt
  | succ m ih =>
    rw [show ((m+1 : ℕ) : WithTop ℕ∞) = m+1 from rfl]
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun r => (hasDerivAt_heatAgeFlatPower p r).differentiableAt,by simp,?_⟩
    have h : deriv (heatAgeFlatPower p) = fun r =>
        p * heatAgeFlatPower (p-1) r + heatAgeFlatPower (p-2) r :=
      funext fun r => (hasDerivAt_heatAgeFlatPower p r).deriv
    rw [h]
    exact (contDiff_const.mul (ih (p-1))).add (ih (p-2))

end OMA.S_mo_307473.Work

end

section

open Set Filter
open scoped Topology

namespace OMA.S_mo_307473.Work

noncomputable def causalHalfHeatGaussian (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then halfHeatGaussian p.1 p.2 else 0

set_option maxHeartbeats 900000 in
/-- The causal Gaussian is smooth across heat age zero wherever the spatial
argument stays away from zero. -/
theorem causalHalfHeatGaussian_contDiffAt_offDiagonal {n : ℕ∞} {r x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ n causalHalfHeatGaussian (r,x) := by
  let a := fun y : ℝ => y^2/2
  let C := (Real.sqrt (2*Real.pi))⁻¹
  let F := fun q : ℝ × ℝ => C * (a q.2)^(-1/2 : ℝ) *
    heatAgeFlatPower (-1/2) (q.1/a q.2)
  have ha : 0 < a x := by unfold a; positivity
  have hF : ContDiffAt ℝ n F (r,x) := by
    unfold F
    have ha' : ContDiffAt ℝ n (fun p : ℝ × ℝ => a p.2) (r,x) := by unfold a; fun_prop
    have hpow : ContDiffAt ℝ n (fun p : ℝ × ℝ => (a p.2)^(-1/2 : ℝ)) (r,x) :=
      ha'.rpow_const_of_ne ha.ne'
    have harg : ContDiffAt ℝ n (fun p : ℝ × ℝ => p.1/a p.2) (r,x) :=
      (show ContDiffAt ℝ n (Prod.fst : ℝ × ℝ → ℝ) (r,x) by fun_prop).div ha' ha.ne'
    have hs : ContDiffAt ℝ n (fun p : ℝ × ℝ => heatAgeFlatPower (-1/2) (p.1/a p.2)) (r,x) :=
      (contDiff_heatAgeFlatPower (-1/2)).contDiffAt.comp (r,x) harg
    exact (contDiffAt_const.mul hpow).mul hs
  apply hF.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually_ne (x := (r,x)) (y := (0 : ℝ)) hx] with q hq
  have ha' : 0 < a q.2 := by unfold a; positivity
  by_cases hh : 0 < q.1
  · have hdiv : 0 < q.1/a q.2 := div_pos hh ha'
    have hexp : -(q.1/a q.2)⁻¹ = -(1/(2*q.1))*q.2^2 := by
      rw [inv_div]
      unfold a
      ring
    have hp : (a q.2)^(-1/2 : ℝ) * (q.1/a q.2)^(-1/2 : ℝ) = (Real.sqrt q.1)⁻¹ := by
      rw [Real.div_rpow hh.le ha'.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hh.le]
      field_simp [(Real.rpow_pos_of_pos ha' (-1/2 : ℝ)).ne']
    unfold F causalHalfHeatGaussian halfHeatGaussian heatAgeFlatPower
    rw [if_pos hh,expNegInvGlue,if_neg (not_le.mpr hdiv),hexp,Real.sqrt_mul Real.two_pi_pos.le,mul_inv]
    unfold C
    rw [← hp]
    ring
  · have hdiv : q.1/a q.2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) ha'.le
    simp [F,causalHalfHeatGaussian,hh,heatAgeFlatPower_zero_of_nonpos _ hdiv]

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Convolution

namespace OMA.S_mo_307473.Work

/-- A compact kernel cutoff supported away from the spatial diagonal
smooths even a merely locally integrable space-time source. -/
theorem causalHeatKernel_cutoff_convolution_contDiff {n : ℕ∞}
    {φ f : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ n φ) (hφc : HasCompactSupport φ)
    (hsep : ∀ p ∈ tsupport φ, p.2 ≠ 0) (hf : LocallyIntegrable f) :
    ContDiff ℝ n (fun p : ℝ × ℝ =>
      ∫ q : ℝ × ℝ, f q * (φ (p-q) * causalHalfHeatGaussian (p-q))) := by
  let K := fun p : ℝ × ℝ => φ p * causalHalfHeatGaussian p
  have hKc : HasCompactSupport K := hφc.mul_right
  have hK : ContDiff ℝ n K := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ tsupport φ
    · exact hφ.contDiffAt.mul (causalHalfHeatGaussian_contDiffAt_offDiagonal (hsep p hp))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp] with q hq
      have hq' : q ∉ Function.support φ := fun h => hq (subset_closure h)
      have he : φ q = 0 := Function.notMem_support.mp hq'
      simp [K,he]
  exact hKc.contDiff_convolution_right (L := ContinuousLinearMap.mul ℝ ℝ) hf hK

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

/-- A compact smooth envelope equal to one on a bounded range of heat ages
and spatial differences with positive separation. -/
theorem exists_causalKernelEnvelope {n : ℕ∞} {A d R : ℝ}
    (_hA : 0 ≤ A) (hd : 0 < d) (_hR : 0 ≤ R) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ n φ ∧ HasCompactSupport φ ∧
      (∀ p ∈ tsupport φ, p.2 ≠ 0) ∧
      ∀ p : ℝ × ℝ, |p.1| ≤ A → d ≤ |p.2| → |p.2| ≤ R → φ p = 1 := by
  let f := heatLocalCutoff (-A-1) (-A) A (A+1)
  let g := heatLocalCutoff (d^2/2) (d^2) (R^2) (R^2+1)
  let φ := fun p : ℝ × ℝ => f p.1 * g (p.2^2)
  have hf : ContDiff ℝ n f := heatLocalCutoff_contDiff _ _ _ _
  have hg : ContDiff ℝ n g := heatLocalCutoff_contDiff _ _ _ _
  have hφ : ContDiff ℝ n φ := by
    unfold φ
    exact (hf.comp contDiff_fst).mul (hg.comp (contDiff_snd.pow 2))
  have hfs : tsupport f ⊆ Icc (-A-1) (A+1) :=
    heatLocalCutoff_tsupport_subset (by linarith) (by linarith)
  have hgs : tsupport g ⊆ Icc (d^2/2) (R^2+1) :=
    heatLocalCutoff_tsupport_subset (by nlinarith [sq_pos_of_pos hd]) (by linarith)
  let K := Icc (-A-1) (A+1) ×ˢ Icc (-Real.sqrt (R^2+1)) (Real.sqrt (R^2+1))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hts : tsupport φ ⊆
      {p : ℝ × ℝ | p.1 ∈ Icc (-A-1) (A+1) ∧ p.2^2 ∈ Icc (d^2/2) (R^2+1)} := by
    let S := {p : ℝ × ℝ | p.1 ∈ Icc (-A-1) (A+1) ∧ p.2^2 ∈ Icc (d^2/2) (R^2+1)}
    have hc : IsClosed S := (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_Icc.preimage (continuous_snd.pow 2))
    apply hc.closure_subset_iff.mpr
    intro p hp
    have hne : f p.1 * g (p.2^2) ≠ 0 := hp
    exact ⟨hfs (subset_closure (left_ne_zero_of_mul hne)),
      hgs (subset_closure (right_ne_zero_of_mul hne))⟩
  refine ⟨φ,hφ,hK.of_isClosed_subset isClosed_closure ?_,?_,?_⟩
  · intro p hp
    have hs := hts hp
    have hx : |p.2| ≤ Real.sqrt (R^2+1) := by
      rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
      exact hs.2.2
    exact ⟨hs.1,abs_le.mp hx⟩
  · intro p hp hn
    have hs := (hts hp).2.1
    rw [hn,zero_pow (by norm_num)] at hs
    nlinarith [sq_pos_of_pos hd]
  · intro p hp hd' hR'
    have hg₁ : p.2^2 ∈ Icc (d^2) (R^2) := by
      rw [← sq_abs p.2]
      exact ⟨pow_le_pow_left₀ hd.le hd' 2,pow_le_pow_left₀ (abs_nonneg _) hR' 2⟩
    have h₁ : f p.1 = 1 := heatLocalCutoff_eq_one (by linarith) (by linarith) (abs_le.mp hp)
    have h₂ : g (p.2^2) = 1 := heatLocalCutoff_eq_one (by nlinarith [sq_pos_of_pos hd])
      (by linarith) hg₁
    simp [φ,h₁,h₂]

/-- The representation integral is smooth near any point that remains
spatially separated from its bounded source support. -/
theorem causalHeatSource_contDiffAt_of_separation {n : ℕ∞} {f : ℝ × ℝ → ℝ}
    {p₀ : ℝ × ℝ} {A d R : ℝ} (hA : 0 ≤ A) (hd : 0 < d) (hR : 0 ≤ R)
    (hf : LocallyIntegrable f)
    (hsep : ∀ᶠ p in 𝓝 p₀, ∀ q, f q ≠ 0 →
      |(p-q).1| ≤ A ∧ d ≤ |(p-q).2| ∧ |(p-q).2| ≤ R) :
    ContDiffAt ℝ n (fun p => ∫ q : ℝ × ℝ, f q * causalHalfHeatGaussian (p-q)) p₀ := by
  obtain ⟨φ,hφ,hφc,hφs,hφ1⟩ := exists_causalKernelEnvelope (n := n) hA hd hR
  apply (causalHeatKernel_cutoff_convolution_contDiff hφ hφc hφs hf).contDiffAt.congr_of_eventuallyEq
  filter_upwards [hsep] with p hp
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    by_cases hq : f q = 0
    · simp [hq]
    · obtain ⟨h1,h2,h3⟩ := hp q hq
      dsimp only
      rw [hφ1 _ h1 h2 h3,one_mul]

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval Convolution

namespace OMA.S_mo_307473.Work

theorem causalHeatSource_eq_timeIntegral {f : ℝ × ℝ → ℝ} {a t z : ℝ}
    (hat : a ≤ t) (hs : ∀ s < a, ∀ y, f (s,y) = 0)
    (hI : Integrable (fun q : ℝ × ℝ => f q * causalHalfHeatGaussian ((t,z)-q))) :
    (∫ q : ℝ × ℝ, f q * causalHalfHeatGaussian ((t,z)-q)) =
      ∫ s in a..t, heatConvolution (fun y => f (s,y)) (t-s) z := by
  rw [Measure.volume_eq_prod ℝ ℝ] at hI ⊢
  rw [integral_prod _ hI,intervalIntegral.integral_of_le hat,integral_Ioc_eq_integral_Ioo]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne a] with s hsa
  by_cases hst : s ∈ Ioo a t
  · rw [indicator_of_mem hst,heatConvolution_eq_source_coordinate]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp [causalHalfHeatGaussian,sub_pos.mpr hst.2]
  · rw [indicator_of_notMem hst]
    rcases not_and_or.mp (show ¬ (a < s ∧ s < t) from hst) with h | h
    · simp [hs s ((le_of_not_gt h).lt_of_ne hsa)]
    · simp [causalHalfHeatGaussian,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt h))]
 
/-- Joint regularity from a Duhamel representation whose source is
uniformly separated from the observation point in space. -/
theorem heatDuhamel_contDiffAt_two_of_separation
    {u f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {a t z A d R : ℝ} (hat : a < t)
    (hA : 0 ≤ A) (hd : 0 < d) (hR : 0 ≤ R)
    (hg : LocallyIntegrable g) (hgc : HasCompactSupport g)
    (hf : LocallyIntegrable f) (hs : ∀ s < a, ∀ y, f (s,y) = 0)
    (hsep : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,z), ∀ q, f q ≠ 0 →
      |(p-q).1| ≤ A ∧ d ≤ |(p-q).2| ∧ |(p-q).2| ≤ R)
    (hrep : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,z),
      u p = heatConvolution g (p.1-a) p.2 +
        ∫ s in a..p.1, heatConvolution (fun y => f (s,y)) (p.1-s) p.2) :
    ContDiffAt ℝ 2 u (t,z) := by
  have hshift : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (p.1-a,p.2)) (t,z) := by fun_prop
  have hfree : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => heatConvolution g (p.1-a) p.2) (t,z) :=
    by
      change ContDiffAt ℝ 2 ((fun p : ℝ × ℝ => heatConvolution g p.1 p.2) ∘
        (fun p : ℝ × ℝ => (p.1-a,p.2))) (t,z)
      exact (heatConvolution_contDiffAt_two_compact (z := z) hg hgc (sub_pos.mpr hat)).comp (t,z) hshift
  have hresponse := causalHeatSource_contDiffAt_of_separation (n := 2) hA hd hR hf hsep
  apply (hfree.add hresponse).congr_of_eventuallyEq
  have htime : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,z), p.1 ∈ Ioi a :=
    continuous_fst.continuousAt (Ioi_mem_nhds hat)
  obtain ⟨φ,hφ,hφc,hφs,hφ1⟩ := exists_causalKernelEnvelope (n := 2) hA hd hR
  let K := fun v : ℝ × ℝ => φ v * causalHalfHeatGaussian v
  have hK : Continuous K := by
    apply continuous_iff_continuousAt.mpr
    intro v
    by_cases hv : v ∈ tsupport φ
    · exact hφ.continuous.continuousAt.mul
        (causalHalfHeatGaussian_contDiffAt_offDiagonal (n := 2) (hφs v hv)).continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hv] with w hw
      simp [K,image_eq_zero_of_notMem_tsupport hw]
  have hKc : HasCompactSupport K := hφc.mul_right
  filter_upwards [htime,hsep,hrep] with p hpt hps hpr
  have hconv : Integrable (fun q : ℝ × ℝ => f q * K (p-q)) :=
    hKc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hK p
  have hpi : Integrable (fun q : ℝ × ℝ => f q * causalHalfHeatGaussian (p-q)) := by
    apply hconv.congr
    exact Eventually.of_forall fun q => by
      by_cases hq : f q = 0
      · simp [hq]
      · obtain ⟨h1,h2,h3⟩ := hps q hq
        simp [K,hφ1 _ h1 h2 h3]
  change u p = heatConvolution g (p.1-a) p.2 +
    ∫ q : ℝ × ℝ, f q * causalHalfHeatGaussian (p-q)
  rw [hpr,← causalHeatSource_eq_timeIntegral (mem_Ioi.mp hpt).le hs hpi]

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

/-- Interior joint space-time regularity for the heat equation. -/
theorem HeatInteriorFields.jointC2 {u : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (h : HeatInteriorFields u S) (ho : IsOpen S) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) S := by
  rintro ⟨t,z⟩ hp
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  let r := ε/4
  have hr : 0 < r := by dsimp [r]; positivity
  have h2r : 2*r < ε := by dsimp [r]; linarith
  let X := Icc (z-2*r) (z+2*r)
  let χ := heatLocalCutoff (z-2*r) (z-r) (z+r) (z+2*r)
  let a := t-r
  let b := t+2*r
  let l := t-2*r
  have hla : l < a := by dsimp [l,a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hbox : Icc l b ×ˢ X ⊆ S := by
    intro p hp'
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    have hh : t-2*r ≤ p.1 ∧ p.1 ≤ t+2*r := hp'.1
    have hx : z-2*r ≤ p.2 ∧ p.2 ≤ z+2*r := hp'.2
    constructor <;> apply abs_lt.mpr <;> constructor <;> dsimp only <;> linarith [hh.1,hh.2,hx.1,hx.2]
  have hχ : tsupport χ ⊆ X := heatLocalCutoff_tsupport_subset (by linarith) (by linarith)
  have hχc : ContDiff ℝ 2 χ := heatLocalCutoff_contDiff _ _ _ _
  have hone (x : ℝ) (hx : x ∈ Ioo (z-r) (z+r)) : χ x = 1 :=
    heatLocalCutoff_eq_one (by linarith) (by linarith) ⟨hx.1.le,hx.2.le⟩
  have hzero (s y : ℝ) (hy : y ∈ Ioo (z-r) (z+r)) :
      heatCutoffError χ u (s,y) = 0 := by
    apply heatCutoffError_zero (k := 1)
    filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
    exact hone x hx
  let f := heatTimeWindow (Icc a b) (heatCutoffError χ u)
  let g := fun x => χ x * u a x
  have hsmall : Icc a b ×ˢ X ⊆ S := fun p hq => hbox ⟨⟨hla.le.trans hq.1.1,hq.1.2⟩,hq.2⟩
  have hfi : Integrable f := (heatCutoffSource_data h hχc isCompact_Icc isCompact_Icc hχ hsmall).2.1
  have hχsup : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hχ
  have hgc : HasCompactSupport g := hχsup.mul_right
  have hg : ContDiff ℝ 2 g := h.cutoffSlice ho hχc
    (fun x hx => hbox ⟨⟨hla.le,(hat.trans htb).le⟩,hχ hx⟩)
  have hsource (q : ℝ × ℝ) (hq : f q ≠ 0) :
      q.1 ∈ Icc a b ∧ q.2 ∈ X ∧ q.2 ∉ Ioo (z-r) (z+r) := by
    have hqT : q.1 ∈ Icc a b := by
      by_contra hn
      exact hq (heatTimeWindow_zero hn)
    have he : heatCutoffError χ u q ≠ 0 := by simpa only [f,heatTimeWindow_eq hqT] using hq
    refine ⟨hqT,?_,fun hy => he (hzero q.1 q.2 hy)⟩
    by_contra hn
    exact he (heatCutoffError_zero (notMem_tsupport_iff_eventuallyEq.mp (fun hy => hn (hχ hy))))
  have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,z),
      p ∈ Ioo (t-r/2) (t+r/2) ×ˢ Ioo (z-r/2) (z+r/2) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  apply heatDuhamel_contDiffAt_two_of_separation (g := g) (f := f) (a := a)
    (A := 3*r) (d := r/2) (R := 3*r) hat (by positivity) (by positivity) (by positivity)
    hg.continuous.locallyIntegrable hgc hfi.locallyIntegrable
  · intro s hs y
    exact heatTimeWindow_zero (fun hi : s ∈ Icc a b => hs.not_ge hi.1)
  · filter_upwards [hn] with p hnear
    intro q hq
    obtain ⟨hT,hX,hgap⟩ := hsource q hq
    have h₁ := hnear.1
    have h₂ := hnear.2
    change t-r/2 < p.1 ∧ p.1 < t+r/2 at h₁
    change z-r/2 < p.2 ∧ p.2 < z+r/2 at h₂
    change t-r ≤ q.1 ∧ q.1 ≤ t+2*r at hT
    change z-2*r ≤ q.2 ∧ q.2 ≤ z+2*r at hX
    change |p.1-q.1| ≤ 3*r ∧ r/2 ≤ |p.2-q.2| ∧ |p.2-q.2| ≤ 3*r
    refine ⟨abs_le.mpr ⟨by linarith [h₁.1,hT.2],by linarith [h₁.2,hT.1]⟩,?_,
      abs_le.mpr ⟨by linarith [h₂.1,hX.2],by linarith [h₂.2,hX.1]⟩⟩
    rcases not_and_or.mp (show ¬ (z-r < q.2 ∧ q.2 < z+r) from hgap) with hL | hR
    · linarith [le_abs_self (p.2-q.2),h₂.1]
    · linarith [neg_le_abs (p.2-q.2),h₂.2]
  · filter_upwards [hn] with p hnear
    have h₁ := hnear.1
    have h₂ := hnear.2
    have ht' : a < p.1 := by dsimp [a]; linarith [h₁.1]
    have htb' : p.1 < b := by dsimp [b]; linarith [h₁.2]
    have hx' : p.2 ∈ Ioo (z-r) (z+r) := ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
    have hxX : p.2 ∈ X := ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
    have he := h.localRepresentation ho hχc isCompact_Icc hχ hbox hla ht' htb' hxX
    simpa only [hone p.2 hx',one_mul] using he

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Interval

namespace OMA.S_mo_307473.Work

noncomputable def heatGradientWeight (T rate : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(rate * heatAgeClamp T p.1))

noncomputable def weightedHeatGradientVolterra (T rate : ℝ) (g : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  heatGradientWeight T rate p *
    heatGradientVolterra T (fun q => (heatGradientWeight T rate q)⁻¹ * g q) p

theorem heatGradientWeight_continuous (T rate : ℝ) : Continuous (heatGradientWeight T rate) := by
  unfold heatGradientWeight heatAgeClamp
  fun_prop

theorem heatGradientWeight_inv_le {T rate : ℝ} (hT : 0 ≤ T) (hrate : 0 ≤ rate) (q : ℝ × ℝ) :
    (heatGradientWeight T rate q)⁻¹ ≤ Real.exp (rate*T) := by
  rw [heatGradientWeight, Real.exp_neg, inv_inv]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le hT (min_le_right _ _)) hrate)

private theorem gradient_mass_eq_rpow_DuhamelExponentialKernel {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, |deriv (halfHeatGaussian r) x|) =
      (2 / Real.sqrt (2 * Real.pi)) * r ^ (-1 / 2 : ℝ) := by
  rw [integral_abs_deriv_halfHeatGaussian hr, Real.sqrt_mul Real.two_pi_pos.le,
    mul_inv, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
  ring

private theorem integrableOn_exp_age_DuhamelExponentialKernel {rate : ℝ} (hrate : 0 < rate) :
    IntegrableOn (fun r : ℝ => r ^ (-1 / 2 : ℝ) * Real.exp (-(rate*r))) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun r : ℝ => Real.exp (-r) * r ^ ((1 / 2 : ℝ)-1)) (0 : ℝ) hrate).2
      (by simpa using Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1/2))
  refine (h.const_mul (rate ^ (1/2 : ℝ))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr₀ : 0 ≤ r := (mem_Ioi.mp hr).le
  simp only [show ((1/2 : ℝ)-1) = -1/2 by norm_num, Real.mul_rpow hrate.le hr₀]
  have he : rate^(1/2 : ℝ) * rate^(-1/2 : ℝ) = 1 := by
    rw [← Real.rpow_add hrate, show (1/2 : ℝ) + -1/2 = 0 by norm_num, Real.rpow_zero]
  calc
    _ = (rate^(1/2 : ℝ) * rate^(-1/2 : ℝ)) * (r^(-1/2 : ℝ) * Real.exp (-(rate*r))) := by ring
    _ = _ := by rw [he,one_mul]

theorem weighted_heatAge_integral_le {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (t-s)^(-1/2 : ℝ) * Real.exp (-(rate*(t-s)))) ≤
      (1 / rate) ^ (1/2 : ℝ) * Real.sqrt Real.pi := by
  rw [intervalIntegral.integral_comp_sub_left
    (fun r : ℝ => r^(-1/2 : ℝ) * Real.exp (-(rate*r))) t, sub_self, sub_zero,
    intervalIntegral.integral_of_le ht, ← Real.Gamma_one_half_eq,
    ← Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1/2) hrate]
  rw [show ((1/2 : ℝ)-1) = -1/2 by norm_num]
  exact setIntegral_mono_set (integrableOn_exp_age_DuhamelExponentialKernel hrate)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_pos _).le)
    (Eventually.of_forall Ioc_subset_Ioi_self)

theorem weightedHeatGradientVolterra_measurable {T rate : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) : Measurable (weightedHeatGradientVolterra T rate g) := by
  have hw := (heatGradientWeight_continuous T rate).measurable
  exact hw.mul (measurable_heatGradientVolterra T (hw.inv.mul hg))

set_option maxHeartbeats 1000000 in
theorem abs_weightedHeatGradientVolterra_le {T rate B : ℝ} (hT : 0 ≤ T) (hrate : 0 < rate)
    (hB : 0 ≤ B) {g : ℝ × ℝ → ℝ} (hb : ∀ p, |g p| ≤ B) (p : ℝ × ℝ) :
    |weightedHeatGradientVolterra T rate g p| ≤
      B * ((2 / Real.sqrt (2 * Real.pi)) * ((1/rate)^(1/2 : ℝ) * Real.sqrt Real.pi)) := by
  let t := heatAgeClamp T p.1
  have ht : 0 ≤ t := le_max_left _ _
  let C := 2 / Real.sqrt (2 * Real.pi)
  let G := fun q => (heatGradientWeight T rate q)⁻¹ * g q
  let k := fun r : ℝ => r^(-1/2 : ℝ) * Real.exp (-(rate*r))
  have hi : IntervalIntegrable k volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      ((integrableOn_exp_age_DuhamelExponentialKernel hrate).mono_set Ioc_subset_Ioi_self)
  have hi' : IntervalIntegrable (fun s : ℝ => k (t-s)) volume 0 t := by
    simpa only [sub_self,sub_zero] using (hi.comp_sub_left t).symm
  have hint : IntegrableOn (fun s : ℝ => (B*C)*k (t-s)) (Ioo 0 t) :=
    (hi'.const_mul (B*C)).1.mono_set Ioo_subset_Ioc_self
  have hpt (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      ‖heatGradientWeight T rate p * heatGradientConvolution G (t-s) s p.2‖ ≤
        (B*C)*k (t-s) := by
    have hage := sub_pos.mpr hs.2
    have hcl : heatAgeClamp T s = s := by
      unfold heatAgeClamp
      rw [min_eq_left (hs.2.le.trans (max_le hT (min_le_right _ _))),max_eq_right hs.1.le]
    -- At the fixed source time, the exponential factor is spatially constant.
    have he : heatGradientConvolution G (t-s) s p.2 =
        Real.exp (rate*s) * heatGradientConvolution g (t-s) s p.2 := by
      unfold heatGradientConvolution
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        unfold G heatGradientWeight
        simp only [hcl,Real.exp_neg,inv_inv]
        ring
    have h := abs_heatGradientConvolution_le hb hage.le s p.2
    rw [gradient_mass_eq_rpow_DuhamelExponentialKernel hage] at h
    rw [he,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (show 0 < heatGradientWeight T rate p from Real.exp_pos _)]
    calc
      _ = Real.exp (-(rate*(t-s))) * |heatGradientConvolution g (t-s) s p.2| := by
        rw [← mul_assoc,heatGradientWeight,← Real.exp_add]
        congr 2
        change -(rate*t) + rate*s = -(rate*(t-s))
        ring
      _ ≤ Real.exp (-(rate*(t-s))) * (B*(C*(t-s)^(-1/2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by unfold k; ring
  have h := norm_integral_le_of_norm_le hint
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => hpt s hs)
  unfold weightedHeatGradientVolterra heatGradientVolterra
  change |heatGradientWeight T rate p * (∫ s in (0 : ℝ)..t,
    heatGradientConvolution G (t-s) s p.2)| ≤ _
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ht,integral_Ioc_eq_integral_Ioo]
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht,intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (weighted_heatAge_integral_le hrate ht)
    (mul_nonneg hB (by unfold C; positivity))).trans_eq (by unfold C; ring)

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped UniformConvergence Topology NNReal ENNReal

namespace OMA.S_mo_307473.Work

theorem weightedHeatGradientVolterra_sub {T rate B C : ℝ} (hT : 0 ≤ T) (hrate : 0 ≤ rate)
    {g h : ℝ × ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hB : ∀ p, |g p| ≤ B) (hC : ∀ p, |h p| ≤ C) (p : ℝ × ℝ) :
    weightedHeatGradientVolterra T rate (fun q => g q - h q) p =
      weightedHeatGradientVolterra T rate g p - weightedHeatGradientVolterra T rate h p := by
  let W := heatGradientWeight T rate
  have hm := (heatGradientWeight_continuous T rate).measurable.inv
  have hbound {f : ℝ × ℝ → ℝ} {M : ℝ} (hf : ∀ p, |f p| ≤ M) (q : ℝ × ℝ) :
      |(W q)⁻¹ * f q| ≤ Real.exp (rate*T) * M := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr (show 0 < W q from Real.exp_pos _))]
    exact mul_le_mul (heatGradientWeight_inv_le hT hrate q) (hf q) (abs_nonneg _) (Real.exp_pos _).le
  have he : (fun q => (W q)⁻¹ * (g q-h q)) =
      fun q => (W q)⁻¹*g q - (W q)⁻¹*h q := by funext q; ring
  change W p * heatGradientVolterra T (fun q => (W q)⁻¹*(g q-h q)) p = _
  have hgm : Measurable (fun q => (W q)⁻¹ * g q) := hm.mul hg
  have hhm : Measurable (fun q => (W q)⁻¹ * h q) := hm.mul hh
  rw [he, heatGradientVolterra_sub hgm hhm (hbound hB) (hbound hC)]
  exact mul_sub .. 

private theorem measurable_uniformBall_closed_DuhamelExponentialFixedPoint (B : ℝ) :
    IsClosed {w : (ℝ × ℝ) →ᵤ ℝ | Measurable (UniformFun.toFun w) ∧ ∀ p, |w p| ≤ B} := by
  apply isSeqClosed_iff_isClosed.mp
  intro v u hv hu
  have heval (p : ℝ × ℝ) : Tendsto (fun n => v n p) atTop (𝓝 (u p)) :=
    ((UniformFun.lipschitzWith_eval p).continuous.continuousAt.tendsto).comp hu
  constructor
  · exact measurable_of_tendsto_metrizable (fun n => (hv n).1) (tendsto_pi_nhds.mpr heval)
  · intro p
    have hn : Tendsto (fun n => |v n p|) atTop (𝓝 |u p|) :=
      continuous_abs.continuousAt.tendsto.comp (heval p)
    exact le_of_tendsto hn (Eventually.of_forall fun n => (hv n).2 p)

set_option maxHeartbeats 1400000 in
/-- Banach fixed point in the exponentially weighted gradient norm. -/
theorem exists_weighted_duhamel_gradient_fixedPoint {T A M rate : ℝ}
    (hT : 0 ≤ T) (hrate : 0 < rate) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hsmall : A * ((2 / Real.sqrt (2 * Real.pi)) * ((1/rate)^(1/2 : ℝ) * Real.sqrt Real.pi)) ≤ 1 / 2)
    {a : ℝ → ℝ} (ha : Measurable a) (hab : ∀ t, |a t| ≤ A)
    {b : ℝ × ℝ → ℝ} (hb : Measurable b) (hbb : ∀ p, |b p| ≤ M) :
    ∃ w : ℝ × ℝ → ℝ, Measurable w ∧ (∀ p, |w p| ≤ 2 * M) ∧
      ∀ p, w p = b p + weightedHeatGradientVolterra T rate (fun q => signedHeatDrift a q * w (q.1,|q.2|)) p := by
  let S : Set ((ℝ × ℝ) →ᵤ ℝ) :=
    {w | Measurable (UniformFun.toFun w) ∧ ∀ p, |w p| ≤ 2 * M}
  let F : ((ℝ × ℝ) →ᵤ ℝ) → ((ℝ × ℝ) →ᵤ ℝ) :=
    fun w => UniformFun.ofFun (fun p => b p +
      weightedHeatGradientVolterra T rate (fun q => signedHeatDrift a q * w (q.1,|q.2|)) p)
  let L := (2 / Real.sqrt (2 * Real.pi)) * ((1/rate)^(1/2 : ℝ) * Real.sqrt Real.pi)
  have hforceM (u : (ℝ × ℝ) →ᵤ ℝ) (hu : u ∈ S) :
      Measurable (fun q => signedHeatDrift a q * u (q.1,|q.2|)) :=
    (signedHeatDrift_measurable ha).mul (hu.1.comp
      (show Measurable (fun q : ℝ × ℝ => (q.1,|q.2|)) by fun_prop))
  have hforceB (u : (ℝ × ℝ) →ᵤ ℝ) (hu : u ∈ S) (p : ℝ × ℝ) :
      |signedHeatDrift a p * u (p.1,|p.2|)| ≤ A * (2 * M) := by
    rw [abs_mul]
    exact mul_le_mul (abs_signedHeatDrift_le hA hab p) (hu.2 (p.1,|p.2|)) (abs_nonneg _) hA
  have hmap : MapsTo F S S := by
    intro u hu
    refine ⟨hb.add (weightedHeatGradientVolterra_measurable (hforceM u hu)), ?_⟩
    intro p
    change |b p + weightedHeatGradientVolterra T rate (fun q => signedHeatDrift a q * u (q.1,|q.2|)) p| ≤ 2 * M
    have hD := abs_weightedHeatGradientVolterra_le hT hrate (mul_nonneg hA (by positivity)) (hforceB u hu) p
    change |weightedHeatGradientVolterra T rate (fun q => signedHeatDrift a q * u (q.1,|q.2|)) p| ≤ (A * (2 * M)) * L at hD
    have hsmall' : A * L ≤ 1 / 2 := hsmall
    linarith [abs_add_le (b p) (weightedHeatGradientVolterra T rate (fun q => signedHeatDrift a q * u (q.1,|q.2|)) p),
      hbb p, mul_le_mul_of_nonneg_right hsmall' hM]
  have hfinite {u v : (ℝ × ℝ) →ᵤ ℝ} (hu : u ∈ S) (hv : v ∈ S) :
      edist u v ≠ ∞ := by
    have h : edist u v ≤ ENNReal.ofReal (4 * M) := by
      apply UniformFun.edist_le.mpr
      intro p
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      change |u p - v p| ≤ 4 * M
      have htri := abs_sub_le (u p) 0 (v p)
      rw [sub_zero, zero_sub, abs_neg] at htri
      linarith [hu.2 p, hv.2 p]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict F S S) := by
    refine ⟨by norm_num, ?_⟩
    intro u v
    have hfin := hfinite u.2 v.2
    let D := (edist (u : (ℝ × ℝ) →ᵤ ℝ) v).toReal
    have hD : 0 ≤ D := ENNReal.toReal_nonneg
    have hpoint (q : ℝ × ℝ) : |u.val q - v.val q| ≤ D := by
      have he := UniformFun.edist_eval_le (f := u.val) (g := v.val) (x := q)
      rw [edist_dist, Real.dist_eq] at he
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp he
    have hdiff (q : ℝ × ℝ) :
        |signedHeatDrift a q * u.val (q.1,|q.2|) - signedHeatDrift a q * v.val (q.1,|q.2|)| ≤ A * D := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (abs_signedHeatDrift_le hA hab q) (hpoint (q.1,|q.2|)) (abs_nonneg _) hA
    change edist (F u.val) (F v.val) ≤ (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) * edist u.val v.val
    have hrew : (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) * edist u.val v.val = ENNReal.ofReal (D / 2) := by
      rw [show D / 2 = (1 / 2 : ℝ) * D by ring, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_toReal hfin]
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        norm_cast
      rw [hhalf]
    rw [hrew]
    apply UniformFun.edist_le.mpr
    intro p
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    change |(b p + weightedHeatGradientVolterra T rate (fun q => signedHeatDrift a q * u.val (q.1,|q.2|)) p) -
      (b p + weightedHeatGradientVolterra T rate (fun q => signedHeatDrift a q * v.val (q.1,|q.2|)) p)| ≤ D / 2
    rw [add_sub_add_left_eq_sub, ← weightedHeatGradientVolterra_sub hT hrate.le
      (hforceM u.val u.2) (hforceM v.val v.2) (hforceB u.val u.2) (hforceB v.val v.2)]
    have h := abs_weightedHeatGradientVolterra_le hT hrate (mul_nonneg hA hD) hdiff p
    change |weightedHeatGradientVolterra T rate
      (fun q => signedHeatDrift a q * u.val (q.1,|q.2|) - signedHeatDrift a q * v.val (q.1,|q.2|)) p| ≤ (A * D) * L at h
    have hsmall' : A * L ≤ 1 / 2 := hsmall
    nlinarith [mul_le_mul_of_nonneg_right hsmall' hD]
  let zero := UniformFun.ofFun (fun _ : ℝ × ℝ => (0 : ℝ))
  have hz : zero ∈ S := ⟨measurable_const, fun _ => by
    change |(0 : ℝ)| ≤ 2 * M
    rw [abs_zero]
    positivity⟩
  obtain ⟨w, hw, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' (measurable_uniformBall_closed_DuhamelExponentialFixedPoint _).isComplete hmap hc hz
      (hfinite hz (hmap hz))
  exact ⟨UniformFun.toFun w, hw.1, hw.2, fun p =>
    (congrArg (fun v : (ℝ × ℝ) →ᵤ ℝ => v p) hfix).symm⟩

set_option maxHeartbeats 1200000 in
/-- A bounded drift on any prescribed finite cutoff admits a bounded
measurable gradient fixed point. -/
theorem exists_duhamel_gradient_finiteCutoff {T A M : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hM : 0 ≤ M)
    {a : ℝ → ℝ} (ha : Measurable a) (hab : ∀ t, |a t| ≤ A)
    {b : ℝ × ℝ → ℝ} (hb : Measurable b) (hbb : ∀ p, |b p| ≤ M) :
    ∃ N ≥ 0, ∃ w : ℝ × ℝ → ℝ, Measurable w ∧ (∀ p, |w p| ≤ N) ∧
      ∀ p, w p = b p + heatGradientVolterra T
        (fun q => signedHeatDrift a q * w (q.1,|q.2|)) p := by
  let C := (2 / Real.sqrt (2 * Real.pi)) * Real.sqrt Real.pi
  let R := 2*A*C+1
  have hC : 0 ≤ C := by unfold C; positivity
  have hR : 0 < R := by unfold R; positivity
  let rate := R^2
  have hrate : 0 < rate := sq_pos_of_pos hR
  have hsmall : A * ((2 / Real.sqrt (2 * Real.pi)) *
      ((1/rate)^(1/2 : ℝ) * Real.sqrt Real.pi)) ≤ 1/2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
      Real.sqrt_one, show Real.sqrt rate = R from Real.sqrt_sq hR.le]
    calc
      _ = A*C/R := by unfold C; ring
      _ ≤ 1/2 := (div_le_iff₀ hR).2 (by unfold R; ring_nf; linarith)
  let W := heatGradientWeight T rate
  have hW (p : ℝ × ℝ) : 0 < W p := Real.exp_pos _
  have hWm := (heatGradientWeight_continuous T rate).measurable
  have hwB (p : ℝ × ℝ) : |W p * b p| ≤ M := by
    rw [abs_mul, abs_of_pos (hW p)]
    have hle : W p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hrate.le (le_max_left _ _)))
    exact (mul_le_mul hle (hbb p) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  obtain ⟨v,hv,hvb,hvf⟩ := exists_weighted_duhamel_gradient_fixedPoint
    hT hrate hA hM hsmall ha hab (hWm.mul hb) hwB
  let w := fun p => (W p)⁻¹ * v p
  refine ⟨Real.exp (rate*T)*(2*M),by positivity,w,hWm.inv.mul hv,?_,?_⟩
  · intro p
    unfold w
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hW p))]
    exact mul_le_mul (heatGradientWeight_inv_le hT hrate.le p) (hvb p)
      (abs_nonneg _) (Real.exp_pos _).le
  · intro p
    have he : (fun q => (W q)⁻¹ * (signedHeatDrift a q * v (q.1,|q.2|))) =
        fun q => signedHeatDrift a q * w (q.1,|q.2|) := by
      funext q
      have hw : W (q.1,|q.2|) = W q := rfl
      unfold w
      rw [hw]
      ring
    have h := hvf p
    change v p = W p * b p + W p * heatGradientVolterra T
      (fun q => (W q)⁻¹ * (signedHeatDrift a q * v (q.1,|q.2|))) p at h
    unfold w
    rw [h,he,← mul_add,← mul_assoc, inv_mul_cancel₀ (hW p).ne',one_mul]
 
end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1100000 in
theorem duhamel_gradient_finiteCutoff_unique {T A M : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A)
    {a : ℝ → ℝ} (ha : Measurable a) (hab : ∀ t, |a t| ≤ A)
    {b u v : ℝ × ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (huB : ∀ p, |u p| ≤ M) (hvB : ∀ p, |v p| ≤ M)
    (huF : ∀ p, u p = b p + heatGradientVolterra T
      (fun q => signedHeatDrift a q * u (q.1,|q.2|)) p)
    (hvF : ∀ p, v p = b p + heatGradientVolterra T
      (fun q => signedHeatDrift a q * v (q.1,|q.2|)) p) :
    u = v := by
  let C := (2 / Real.sqrt (2 * Real.pi)) * Real.sqrt Real.pi
  let R := 2*A*C+1
  have hC : 0 ≤ C := by unfold C; positivity
  have hR : 0 < R := by unfold R; positivity
  let rate := R^2
  have hrate : 0 < rate := sq_pos_of_pos hR
  let L := (2 / Real.sqrt (2 * Real.pi)) * ((1/rate)^(1/2 : ℝ) * Real.sqrt Real.pi)
  have hsmall : A*L ≤ 1/2 := by
    unfold L
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
      Real.sqrt_one, show Real.sqrt rate = R from Real.sqrt_sq hR.le]
    calc
      _ = A*C/R := by unfold C; ring
      _ ≤ 1/2 := (div_le_iff₀ hR).2 (by unfold R; ring_nf; linarith)
  let W := heatGradientWeight T rate
  let d := fun p => W p * (u p - v p)
  have hW (p : ℝ × ℝ) : 0 < W p := Real.exp_pos _
  have hD₀ (p : ℝ × ℝ) : |d p| ≤ 2*M := by
    unfold d
    rw [abs_mul, abs_of_pos (hW p)]
    have hle : W p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hrate.le (le_max_left _ _)))
    have ht := abs_sub_le (u p) 0 (v p)
    rw [sub_zero,zero_sub,abs_neg] at ht
    exact (mul_le_mul hle (ht.trans (by linarith [huB p,hvB p]))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let D := sSup (range (fun p => |d p|))
  have hbdd : BddAbove (range (fun p => |d p|)) :=
    ⟨2*M,fun x ⟨p,hp⟩ => hp ▸ hD₀ p⟩
  have hDb (p : ℝ × ℝ) : |d p| ≤ D := le_csSup hbdd ⟨p,rfl⟩
  have hDn : 0 ≤ D := (abs_nonneg _).trans (hDb (0,0))
  have hDm (p : ℝ × ℝ) : d p =
      weightedHeatGradientVolterra T rate (fun q => signedHeatDrift a q * d (q.1,|q.2|)) p := by
    let f := fun q => signedHeatDrift a q * u (q.1,|q.2|)
    let g := fun q => signedHeatDrift a q * v (q.1,|q.2|)
    have harg : Measurable (fun q : ℝ × ℝ => (q.1, |q.2|)) := by fun_prop
    have hfm : Measurable f := (signedHeatDrift_measurable ha).mul (hu.comp harg)
    have hgm : Measurable g := (signedHeatDrift_measurable ha).mul (hv.comp harg)
    have hfB (q : ℝ × ℝ) : |f q| ≤ A*M := by
      unfold f; rw [abs_mul]
      exact mul_le_mul (abs_signedHeatDrift_le hA hab q) (huB _) (abs_nonneg _) hA
    have hgB (q : ℝ × ℝ) : |g q| ≤ A*M := by
      unfold g; rw [abs_mul]
      exact mul_le_mul (abs_signedHeatDrift_le hA hab q) (hvB _) (abs_nonneg _) hA
    have he : (fun q => (W q)⁻¹ * (signedHeatDrift a q * d (q.1,|q.2|))) =
        fun q => f q - g q := by
      funext q
      have hw : W (q.1,|q.2|) = W q := rfl
      unfold d f g
      rw [hw]
      calc
        _ = ((W q)⁻¹ * W q) * (signedHeatDrift a q * (u (q.1,|q.2|) - v (q.1,|q.2|))) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (hW q).ne',one_mul,mul_sub]
    change W p * (u p-v p) = W p * heatGradientVolterra T _ p
    rw [he,heatGradientVolterra_sub hfm hgm hfB hgB T p]
    have hu' : u p = b p + heatGradientVolterra T f p := huF p
    have hv' : v p = b p + heatGradientVolterra T g p := hvF p
    rw [hu',hv',add_sub_add_left_eq_sub]
  have hii (p : ℝ × ℝ) : |d p| ≤ D/2 := by
    rw [hDm p]
    have hbound (q : ℝ × ℝ) : |signedHeatDrift a q * d (q.1,|q.2|)| ≤ A*D := by
      rw [abs_mul]
      exact mul_le_mul (abs_signedHeatDrift_le hA hab q) (hDb _) (abs_nonneg _) hA
    have h := abs_weightedHeatGradientVolterra_le hT hrate (mul_nonneg hA hDn) hbound p
    change _ ≤ (A*D)*L at h
    nlinarith [mul_le_mul_of_nonneg_right hsmall hDn]
  have hle : D ≤ D/2 := csSup_le ⟨|d (0,0)|,⟨(0,0),rfl⟩⟩ (fun x ⟨p,hp⟩ => hp ▸ hii p)
  have hzero : D = 0 := by linarith
  funext p
  have hp : |d p| ≤ 0 := hzero ▸ hDb p
  have he : d p = 0 := abs_eq_zero.mp (le_antisymm hp (abs_nonneg _))
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hW p).ne')

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1000000 in
/-- The transition datum has a Duhamel gradient fixed point up to each
finite cutoff below the singular terminal time. -/
theorem exists_transition_duhamel_gradient_finiteCutoff {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∃ M ≥ 0, ∃ w : ℝ × ℝ → ℝ, Measurable w ∧ (∀ p, |w p| ≤ M) ∧
      ∀ p, w p = transitionFreeGradient T p +
        heatGradientVolterra T (transitionDuhamelSource T w) p := by
  let a := fun s => quarterTransport (heatAgeClamp T s)
  have hc : Continuous (heatAgeClamp T) := by unfold heatAgeClamp; fun_prop
  have hm (s : ℝ) : heatAgeClamp T s ∈ Icc 0 T :=
    ⟨le_max_left _ _,max_le hT.1.le (min_le_right _ _)⟩
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun s =>
    (quarterTransport_hasDerivAt ((hm s).2.trans_lt hT.2)).continuousAt.comp
      (f := heatAgeClamp T) (x := s) hc.continuousAt
  have hcpt : IsCompact ((fun s => |quarterTransport s|) '' Icc (0 : ℝ) T) := by
    apply isCompact_Icc.image_of_continuousOn
    intro s hs
    exact (quarterTransport_hasDerivAt (hs.2.trans_lt hT.2)).continuousAt.abs.continuousWithinAt
  obtain ⟨A,hA⟩ := hcpt.bddAbove
  have haB (s : ℝ) : |a s| ≤ A := hA ⟨_,hm s,rfl⟩
  obtain ⟨M,hM,hb⟩ := transitionOddProfile_deriv_bounded
  exact exists_duhamel_gradient_finiteCutoff hT.1.le ((abs_nonneg _).trans (haB 0))
    hM.le ha.measurable haB (transitionFreeGradient_measurable T)
    (transitionFreeGradient_bound hb T)

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1200000 in
theorem transitionGradient_finiteCutoff_compatible {S T B C : ℝ}
    (hS : S ∈ Ioo (0 : ℝ) 1) (_hT : T ∈ Ioo (0 : ℝ) 1) (hST : S ≤ T)
    {u v : ℝ × ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (huB : ∀ p, |u p| ≤ B) (hvB : ∀ p, |v p| ≤ C)
    (huF : ∀ p, u p = transitionFreeGradient S p +
      heatGradientVolterra S (transitionDuhamelSource S u) p)
    (hvF : ∀ p, v p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T v) p) :
    ∀ t ∈ Icc 0 S, ∀ z, u (t,z) = v (t,z) := by
  let w := fun p : ℝ × ℝ => v (heatAgeClamp S p.1,p.2)
  let a := fun s => quarterTransport (heatAgeClamp S s)
  have hcl : Continuous (heatAgeClamp S) := by unfold heatAgeClamp; fun_prop
  have hcm (s : ℝ) : heatAgeClamp S s ∈ Icc 0 S :=
    ⟨le_max_left _ _,max_le hS.1.le (min_le_right _ _)⟩
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun s =>
    (quarterTransport_hasDerivAt ((hcm s).2.trans_lt hS.2)).continuousAt.comp
      (f := heatAgeClamp S) (x := s) hcl.continuousAt
  have hcp : IsCompact ((fun s => |quarterTransport s|) '' Icc (0 : ℝ) S) := by
    apply isCompact_Icc.image_of_continuousOn
    intro s hs
    exact (quarterTransport_hasDerivAt (hs.2.trans_lt hS.2)).continuousAt.abs.continuousWithinAt
  obtain ⟨A,hA⟩ := hcp.bddAbove
  have haB (s : ℝ) : |a s| ≤ A := hA ⟨_,hcm s,rfl⟩
  have hclamp {R s : ℝ} (hs : s ∈ Icc 0 R) : heatAgeClamp R s = s := by
    unfold heatAgeClamp
    rw [min_eq_left hs.2,max_eq_right hs.1]
  have hwF (p : ℝ × ℝ) : w p = transitionFreeGradient S p +
      heatGradientVolterra S (transitionDuhamelSource S w) p := by
    let τ := heatAgeClamp S p.1
    have hτ : τ ∈ Icc 0 S := hcm p.1
    have hτT : heatAgeClamp T τ = τ := hclamp ⟨hτ.1,hτ.2.trans hST⟩
    have he : transitionFreeGradient T (τ,p.2) = transitionFreeGradient S p := by
      unfold transitionFreeGradient
      simp only [hτT,τ]
    have hsrc (s : ℝ) (hs : s ∈ Icc 0 τ) (y : ℝ) :
        transitionDuhamelSource S w (s,y) = transitionDuhamelSource T v (s,y) := by
      have hsS : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans hτ.2⟩
      have hsT : s ∈ Icc 0 T := ⟨hs.1,hsS.2.trans hST⟩
      simp only [transitionDuhamelSource,signedHeatDrift,hclamp hsS,hclamp hsT,w]
    have hi : heatGradientVolterra T (transitionDuhamelSource T v) (τ,p.2) =
        heatGradientVolterra S (transitionDuhamelSource S w) p := by
      unfold heatGradientVolterra
      change (∫ s in (0 : ℝ)..heatAgeClamp T τ, heatGradientConvolution
        (transitionDuhamelSource T v) (heatAgeClamp T τ-s) s p.2) = _
      rw [hτT]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hτ.1] at hs
      unfold heatGradientConvolution
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only; rw [hsrc s hs]
    unfold w
    exact (hvF (τ,p.2)).trans (congrArg₂ (· + ·) he hi)
  have hwm : Measurable w := hv.comp
    ((hcl.comp continuous_fst).prodMk continuous_snd).measurable
  have hEq := duhamel_gradient_finiteCutoff_unique (M := max B C)
    hS.1.le ((abs_nonneg _).trans (haB 0)) ha.measurable haB hu hwm
    (fun p => (huB p).trans (le_max_left _ _))
    (fun p => (hvB _).trans (le_max_right _ _)) huF hwF
  intro t ht z
  rw [hEq]
  simp only [w,hclamp ht]

set_option maxHeartbeats 1000000 in
theorem transitionTemperature_finiteCutoff_compatible {S T B C : ℝ}
    (hS : S ∈ Ioo (0 : ℝ) 1) (hT : T ∈ Ioo (0 : ℝ) 1) (hST : S ≤ T)
    {u v : ℝ × ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (huB : ∀ p, |u p| ≤ B) (hvB : ∀ p, |v p| ≤ C)
    (huF : ∀ p, u p = transitionFreeGradient S p +
      heatGradientVolterra S (transitionDuhamelSource S u) p)
    (hvF : ∀ p, v p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T v) p)
    {t : ℝ} (ht : t ∈ Icc 0 S) (z : ℝ) :
    transitionDuhamelTemperature S u t z = transitionDuhamelTemperature T v t z := by
  have hg := transitionGradient_finiteCutoff_compatible hS hT hST hu hv huB hvB huF hvF
  have hclamp {R s : ℝ} (hs : s ∈ Icc 0 R) : heatAgeClamp R s = s := by
    unfold heatAgeClamp
    rw [min_eq_left hs.2,max_eq_right hs.1]
  have htT : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hST⟩
  unfold transitionDuhamelTemperature transitionFreeTemperature
  rw [hclamp ht,hclamp htT]
  congr 1
  unfold duhamelResponse
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hsS : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
  have hsT : s ∈ Icc 0 T := ⟨hs.1,hsS.2.trans hST⟩
  have he : (fun y => transitionDuhamelSource S u (s,y)) =
      fun y => transitionDuhamelSource T v (s,y) := by
    funext y
    simp only [transitionDuhamelSource,signedHeatDrift,hclamp hsS,hclamp hsT,hg s hsS]
  change heatConvolution (fun y => transitionDuhamelSource S u (s,y)) (t-s) z = _
  rw [he]

end OMA.S_mo_307473.Work

end

section

open Set MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1200000 in
theorem transitionDuhamelTemperature_abs_le_two {T M t z : ℝ}
    (hT : T < 1) (ht : t ∈ Ico (0 : ℝ) T) (hz : 0 ≤ z) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    |transitionDuhamelTemperature T w t z| ≤ 2 := by
  let U := transitionDuhamelTemperature T w
  have hT₀ : 0 ≤ T := ht.1.trans ht.2.le
  have hinit (y : ℝ) : U 0 y = transitionOddProfile y := by
    have hcl : heatAgeClamp T 0 = 0 := by simp [heatAgeClamp,min_eq_left hT₀]
    simp [U,transitionDuhamelTemperature,transitionFreeTemperature,hcl,duhamelResponse]
  by_cases ht₀ : t = 0
  · simpa [ht₀,U,hinit] using transitionOddProfile_abs_le z
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
  obtain ⟨B,hB,hrough⟩ := transitionDuhamelMoving_bounded hT hT₀ hM hwb
  have hUB (s y : ℝ) : |U s y| ≤ B := by
    have h := hrough s (boundary (1/4) s-y)
    simpa [U,transitionDuhamelMoving,sub_sub_cancel] using h
  have hmain (c : ℝ) (hc : |c| ≤ 1) : 0 ≤ 2+c*U t z := by
    let W := fun s y => 2+c*U s y
    let A := quarterTransport T
    have hA : 0 ≤ A := mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_pos.mpr hT).le _)
    have hn := bounded_halfLine_nonneg (T := T) hA (show 0 ≤ 2+B by positivity)
      quarterTransport W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hn t ⟨htpos,ht.2⟩ z hz
    · intro s hs R hR
      exact (continuous_const.add (continuous_const.mul
        (transitionDuhamelTemperature_continuous hT hT₀ hM hw hwb hfix))).continuousOn
    · intro s hs y hy
      have hh : |c*U s y| ≤ B := by rw [abs_mul]; exact
        (mul_le_mul hc (hUB s y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      dsimp [W]
      linarith [(abs_le.mp hh).1]
    · intro y hy
      have hh : |c*U 0 y| ≤ 2 := by
        rw [hinit,abs_mul]
        exact (mul_le_mul hc (transitionOddProfile_abs_le y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      dsimp [W]
      linarith [(abs_le.mp hh).1]
    · intro s hs
      simp [W,U,transitionDuhamelTemperature_boundary_zero]
    · intro s hs
      have hτ : 0 < 1 - T := sub_pos.mpr hT
      have hτ' : 1 - T ≤ 1 - s := by linarith [hs.2]
      unfold quarterTransport A
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hτ hτ' (by norm_num)) (by norm_num)
    · intro s hs y hy
      have hd := transitionDuhamelTemperature_hasDerivAt_heat hT hs hy hM hw hwb hfix
      have htime := (hd.const_mul c).const_add 2
      have hspace (x : ℝ) := ((transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix s x).const_mul c).const_add 2
      have hWfirst : deriv (W s) = fun x => c * deriv (U s) x := by
        funext x
        rw [(transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix s x).deriv]
        exact (hspace x).deriv
      unfold parabolicOperator
      rw [show deriv (fun e => W e y) s = _ from htime.deriv,hWfirst,deriv_const_mul_field]
      dsimp only [U]
      ring_nf
      exact (le_rfl : (0 : ℝ) ≤ 0)
    · intro s hs y hy
      exact (((transitionDuhamelTemperature_hasDerivAt_heat hT hs hy hM hw hwb hfix).const_mul c).const_add 2).differentiableAt
    · intro s hs y hy
      exact (((transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix s y).const_mul c).const_add 2).differentiableAt
  have hl := hmain 1 (by norm_num)
  have hr := hmain (-1) (by norm_num)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory Asymptotics
open scoped Topology Interval

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1200000 in
/-- Recover a Fréchet derivative from time differentiation at fixed space
and joint continuity of the spatial derivative. -/
theorem hasFDerivAt_of_spaceGradient
    {U : ℝ → ℝ → ℝ} {w : ℝ × ℝ → ℝ} {t z ℓ M : ℝ}
    (hw : Measurable w) (hB : ∀ p, |w p| ≤ M)
    (hd : ∀ s y, HasDerivAt (U s) (w (s,y)) y)
    (hc : ContinuousAt w (t,z))
    (ht : HasDerivAt (fun s => U s z) ℓ t) :
    HasFDerivAt (fun p : ℝ × ℝ => U p.1 p.2)
      (ℓ • ContinuousLinearMap.fst ℝ ℝ ℝ + w (t,z) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,z) := by
  let d := fun p : ℝ × ℝ => p.2-z
  let A := fun p : ℝ × ℝ => ∫ q in (0 : ℝ)..1, w (p.1,d p*q+z)
  have hA : ContinuousAt A (t,z) := by
    unfold A
    simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    apply continuousAt_of_dominated (bound := fun _ => M)
    · exact Eventually.of_forall fun p =>
        (hw.comp (show Measurable (fun q : ℝ => (p.1,d p*q+z)) by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun p => Eventually.of_forall fun q => by
        simpa only [Real.norm_eq_abs] using hB (p.1,d p*q+z)
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · exact Eventually.of_forall fun q => by
        have harg : Continuous (fun p : ℝ × ℝ => (p.1,d p*q+z)) := by unfold d; fun_prop
        have he : (t,d (t,z)*q+z) = (t,z) := by simp [d]
        have hcc : ContinuousAt w (t,d (t,z)*q+z) := by rwa [he]
        exact hcc.comp (f := fun p : ℝ × ℝ => (p.1,d p*q+z)) (x := (t,z)) harg.continuousAt
  have hAt : A (t,z) = w (t,z) := by simp [A,d,intervalIntegral.integral_const]
  have he (p : ℝ × ℝ) : U p.1 p.2 = U p.1 z + d p*A p := by
    have hi : IntervalIntegrable (fun y => w (p.1,y)) volume z p.2 := by
      apply (intervalIntegrable_const (c := M)).mono_fun'
        (hw.comp (show Measurable (fun y : ℝ => (p.1,y)) by fun_prop)).aestronglyMeasurable
      exact .of_forall fun y => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hB (p.1,y)
    have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd p.1 y) hi
    have hEq := intervalIntegral.smul_integral_comp_mul_add (fun y => w (p.1,y))
      (a := (0 : ℝ)) (b := 1) (d p) z
    simp only [mul_zero,zero_add,mul_one,smul_eq_mul] at hEq
    have hds : d p + z = p.2 := by unfold d; ring
    rw [hds,hi'] at hEq
    change d p*A p = _ at hEq
    linarith
  have hprod : HasFDerivAt (fun p => d p*A p)
      (w (t,z) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,z) := by
    rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
    intro ε hε
    filter_upwards [(Metric.continuousAt_iff'.mp hA) ε hε] with p hp
    have hp' : |A p - w (t,z)| ≤ ε := by
      rw [← hAt]
      exact le_of_lt (by simpa [Real.dist_eq] using hp)
    have hd' : |d p| ≤ ‖p-(t,z)‖ := by
      change ‖(p-(t,z)).2‖ ≤ ‖p-(t,z)‖
      exact norm_snd_le _
    change |d p*A p - d (t,z)*A (t,z) - w (t,z)*d p| ≤ ε * ‖p-(t,z)‖
    rw [show d (t,z) = 0 by simp [d],zero_mul,sub_zero,
      show d p*A p-w (t,z)*d p = d p*(A p-w (t,z)) by ring,abs_mul]
    exact (mul_le_mul hd' hp' (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have ht' : HasFDerivAt (fun p : ℝ × ℝ => U p.1 z)
      (ℓ • ContinuousLinearMap.fst ℝ ℝ ℝ) (t,z) := by
    have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t,z) :=
      hasFDerivAt_fst
    have h := ht.hasFDerivAt.comp (t,z) hfst
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ ℓ).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ) = ℓ • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro p
      simp [mul_comm]
    rwa [heq] at h
  exact (ht'.add hprod).congr_of_eventuallyEq (Eventually.of_forall he)

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

def fixedInteriorBefore (T : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 < T ∧ 0 < q.2}

/-- Transfer the joint C² and pointwise drifted heat equation from the
flat half-line back to the moving spatial boundary. -/
theorem unflatten_classicalHeatInterior {U : ℝ → ℝ → ℝ} {T : ℝ}
    (hC : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => U p.1 p.2) (fixedInteriorBefore T))
    (hEq : ∀ p ∈ fixedInteriorBefore T,
      deriv (fun s => U s p.2) p.1 =
        (1/2) * deriv (deriv (U p.1)) p.2 + quarterTransport p.1 * deriv (U p.1) p.2) :
    let u := fun t x => U t (boundary (1/4) t-x)
    (∀ p ∈ interior (1/4), p.1 < T →
      ContDiffWithinAt ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) (interior (1/4)) p) ∧
    (∀ p ∈ interior (1/4), p.1 < T →
      deriv (fun s => u s p.2) p.1 = (1/2) * deriv (deriv (u p.1)) p.2) := by
  let b := boundary (1/4)
  let P := fun q : ℝ × ℝ => (q.1,b q.1-q.2)
  let V := fun q : ℝ × ℝ => U q.1 q.2
  have hOpen : IsOpen (fixedInteriorBefore T) := by
    convert ((isOpen_Ioo : IsOpen (Ioo (0:ℝ) T)).preimage
      (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
      ((isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).preimage (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))) using 1
    · ext q
      simp [fixedInteriorBefore,and_assoc]
  have hPmem (p : ℝ × ℝ) (hp : p ∈ interior (1/4)) (hpT : p.1 < T) :
      P p ∈ fixedInteriorBefore T := ⟨hp.1,hpT,sub_pos.mpr hp.2.2⟩
  constructor
  · intro p hp hpT
    have hpb : ContDiffAt ℝ 2 b p.1 := by
      unfold b boundary
      change ContDiffAt ℝ 2 (fun t : ℝ => (1-t) ^ (1/4 : ℝ)) p.1
      have hpos : 0 < 1-p.1 := sub_pos.mpr hp.2.1
      fun_prop (disch := positivity)
    have hPc : ContDiffAt ℝ 2 P p := by
      unfold P
      have hfst : ContDiffAt ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) p := by fun_prop
      have hsnd : ContDiffAt ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) p := by fun_prop
      exact hfst.prodMk ((hpb.comp p hfst).sub hsnd)
    exact (((hC _ (hPmem p hp hpT)).contDiffAt (hOpen.mem_nhds (hPmem p hp hpT))).comp
      p hPc).contDiffWithinAt
  · intro p hp hpT
    let q := P p
    let a := quarterTransport p.1
    have hq : q ∈ fixedInteriorBefore T := hPmem p hp hpT
    have hd : DifferentiableAt ℝ V q :=
      ((hC q hq).contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by norm_num)
    let D := fderiv ℝ V q
    have hD : HasFDerivAt V D q := hd.hasFDerivAt
    have htime : HasDerivAt (fun t => (t,q.2)) (1,0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 q.2)
    have hspace : HasDerivAt (fun y => (p.1,y)) (0,1) q.2 :=
      (hasDerivAt_const q.2 p.1).prodMk (hasDerivAt_id q.2)
    have hmov : HasDerivAt (fun t => (t,b t-p.2)) (1,-a) p.1 :=
      (hasDerivAt_id p.1).prodMk ((quarter_boundary_hasDerivAt hp.2.1).sub_const p.2)
    have htd : deriv (fun s => U s q.2) p.1 = D (1,0) := by
      have h : HasFDerivAt V D ((fun s : ℝ => (s,q.2)) p.1) := hD
      exact (h.comp_hasDerivAt p.1 htime).deriv
    have hxd : deriv (U p.1) q.2 = D (0,1) :=
      (hD.comp_hasDerivAt q.2 hspace).deriv
    have hud : deriv (fun s => U s (b s-p.2)) p.1 = D (1,-a) := by
      have h : HasFDerivAt V D ((fun s : ℝ => (s,b s-p.2)) p.1) := hD
      exact (h.comp_hasDerivAt p.1 hmov).deriv
    have hsplit : D (1,-a) = D (1,0) - a*D (0,1) := by
      have heq : ((1 : ℝ),-a) = ((1 : ℝ),(0 : ℝ)) + (-a) • ((0 : ℝ),(1 : ℝ)) := by
        ext <;> simp
      rw [heq,map_add,map_smul]
      simp [sub_eq_add_neg]
    have hfirst : deriv (fun x => U p.1 (b p.1-x)) =
        fun x => -deriv (U p.1) (b p.1-x) :=
      funext fun x => deriv_comp_const_sub _ _ _
    have hsecond : deriv (deriv (fun x => U p.1 (b p.1-x))) p.2 =
        deriv (deriv (U p.1)) q.2 := by
      rw [hfirst]
      change deriv (-(fun x => deriv (U p.1) (b p.1-x))) p.2 = _
      rw [deriv.neg,deriv_comp_const_sub,neg_neg]
    change deriv (fun s => U s (b s-p.2)) p.1 =
      (1/2) * deriv (deriv (fun x => U p.1 (b p.1-x))) p.2
    rw [hud,hsplit,←htd,←hxd,hsecond]
    have h := hEq q hq
    change deriv (fun s => U s q.2) p.1 =
      (1/2) * deriv (deriv (U p.1)) q.2 + a * deriv (U p.1) q.2 at h
    rw [h]
    ring

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1200000 in
theorem transitionDuhamelTemperature_contDiffOn_one {T M : ℝ}
    (hT : T < 1) (hT₀ : 0 ≤ T) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => transitionDuhamelTemperature T w p.1 p.2)
      (fixedInteriorBefore T) := by
  let U := transitionDuhamelTemperature T w
  let V := fun p : ℝ × ℝ => U p.1 p.2
  let S := Ioo (0 : ℝ) T ×ˢ Ioi (0 : ℝ)
  have hOpen : IsOpen S := isOpen_Ioo.prod isOpen_Ioi
  let F := fun p : ℝ × ℝ => deriv (fun u => U u p.2) p.1
  let D := fun p : ℝ × ℝ => F p • ContinuousLinearMap.fst ℝ ℝ ℝ +
    w p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hD (p : ℝ × ℝ) (hp : p ∈ S) : HasFDerivAt V (D p) p := by
    have ht := transitionDuhamelTemperature_hasDerivAt_heat hT hp.1 hp.2 hM hw hwb hfix
    have ht' : HasDerivAt (fun u => U u p.2) (F p) p.1 := by
      dsimp [F,U]
      rw [ht.deriv]
      exact ht
    exact hasFDerivAt_of_spaceGradient hw hwb
      (transitionDuhamelTemperature_hasDerivAt hT hT₀ hM hw hwb hfix)
      (transitionGradient_continuousAt hT hp.1 hM hw hwb hfix) ht'
  have hcontF : ContinuousOn F S := by
    intro p hp
    exact (transitionDuhamelTemperature_timeDeriv_continuousAt hT hp.1 hp.2 hM hw hwb hfix).continuousWithinAt
  have hcontW : ContinuousOn w S := by
    intro p hp
    exact (transitionGradient_continuousAt hT hp.1 hM hw hwb hfix).continuousWithinAt
  have hcontD : ContinuousOn D S :=
    (hcontF.smul continuousOn_const).add (hcontW.smul continuousOn_const)
  have hS : fixedInteriorBefore T = S := by
    ext p
    simp [fixedInteriorBefore,S,and_assoc]
  rw [hS]
  change ContDiffOn ℝ ((0 : ℕ∞) + 1) V S
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hOpen).2
  refine ⟨fun p hp => (hD p hp).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  exact hcontD.congr (fun p hp => (hD p hp).fderiv)

theorem transitionDuhamelMoving_contDiffAt_one {T M t x : ℝ}
    (hT : T < 1) (ht : t ∈ Ioo (0 : ℝ) T) (hx : x < boundary (1/4) t) (hM : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hwb : ∀ p, |w p| ≤ M)
    (hfix : ∀ p, w p = transitionFreeGradient T p +
      heatGradientVolterra T (transitionDuhamelSource T w) p) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => transitionDuhamelMoving T w p.1 p.2) (t,x) := by
  let b := boundary (1/4)
  let P := fun p : ℝ × ℝ => (p.1,b p.1-p.2)
  have hPmem : P (t,x) ∈ fixedInteriorBefore T := ⟨ht.1,ht.2,sub_pos.mpr hx⟩
  have hO : IsOpen (fixedInteriorBefore T) := by
    convert (isOpen_Ioo.prod isOpen_Ioi : IsOpen (Ioo (0 : ℝ) T ×ˢ Ioi (0 : ℝ))) using 1
    ext p
    simp [fixedInteriorBefore,and_assoc]
  have hb : ContDiffAt ℝ 1 b t := by
    unfold b boundary
    change ContDiffAt ℝ 1 (fun s : ℝ => (1-s) ^ (1/4 : ℝ)) t
    have hpos : 0 < 1-t := sub_pos.mpr (ht.2.trans hT)
    fun_prop (disch := positivity)
  have hP : ContDiffAt ℝ 1 P (t,x) := by
    have hf : ContDiffAt ℝ 1 (Prod.fst : ℝ × ℝ → ℝ) (t,x) := by fun_prop
    have hs : ContDiffAt ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) (t,x) := by fun_prop
    have hbf : ContDiffAt ℝ 1 (b ∘ (Prod.fst : ℝ × ℝ → ℝ)) (t,x) := hb.comp (t,x) hf
    exact hf.prodMk (hbf.sub hs)
  have h := transitionDuhamelTemperature_contDiffOn_one hT (ht.1.le.trans ht.2.le) hM hw hwb hfix
  exact ((h _ hPmem).contDiffAt (hO.mem_nhds hPmem)).comp (t,x) hP

end OMA.S_mo_307473.Work

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_307473.Work

set_option maxHeartbeats 1600000 in
/-- A single bounded Duhamel solution on the full preterminal interval.
Spatial and time derivatives in the equation are the actual derivatives. -/
theorem exists_transition_duhamel_fullPreterminal :
    ∃ u : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (parabolicDomain (1/4)) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2) (interior (1/4)) ∧
      (∀ p ∈ parabolicDomain (1/4), |u p.1 p.2| ≤ 2) ∧
      (∀ x ≤ 1, u 0 x = transitionDatum x) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, u t (boundary (1/4) t) = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableWithinAt ℝ (u t)
        (Iic (boundary (1/4) t)) (boundary (1/4) t)) ∧
      (∀ p ∈ interior (1/4), HasDerivAt (fun t => u t p.2)
        ((1/2)*deriv (deriv (u p.1)) p.2) p.1) ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) (interior (1/4)) ∧
      ∀ p ∈ interior (1/4), DifferentiableAt ℝ (deriv (u p.1)) p.2 := by
  classical
  let J := Ioo (0 : ℝ) 1
  choose M hM w hw hwB hwF using
    (fun R : J => exists_transition_duhamel_gradient_finiteCutoff R.property)
  let v := fun R : J => transitionDuhamelMoving R (w R)
  have hcompat (S T : J) (hST : (S : ℝ) ≤ T) {t : ℝ} (ht : t ∈ Icc 0 (S : ℝ)) :
      v S t = v T t := by
    funext x
    exact transitionTemperature_finiteCutoff_compatible S.property T.property hST
      (hw S) (hw T) (hwB S) (hwB T) (hwF S) (hwF T) ht (boundary (1/4) t-x)
  have hcutoff (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      (t+1)/2 ∈ J ∧ t < (t+1)/2 := by
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by linarith [ht.2]⟩
  let c := fun t : ℝ => if ht : t ∈ Ico (0 : ℝ) 1 then
    (⟨(t+1)/2,(hcutoff t ht).1⟩ : J) else ⟨1/2,by constructor <;> norm_num⟩
  let u := fun t => v (c t) t
  have hagree (R : J) (t : ℝ) (ht : t ∈ Ico 0 (R : ℝ)) : u t = v R t := by
    have hh : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1,ht.2.trans R.property.2⟩
    have htc : t < (c t : ℝ) := by simpa only [c,dif_pos hh] using (hcutoff t hh).2
    rcases le_total (c t : ℝ) R with h | h
    · exact hcompat (c t) R h ⟨ht.1,htc.le⟩
    · exact (hcompat R (c t) h ⟨ht.1,ht.2.le⟩).symm
  have hlocal (R : J) (s : Set (ℝ × ℝ)) (hs : ∀ q ∈ s, 0 ≤ q.1)
      (p : ℝ × ℝ) (hp : p.1 < R) :
      (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝[s] p] (fun q => v R q.1 q.2) := by
    have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < (R : ℝ) :=
      continuous_fst.continuousAt.eventually (Iio_mem_nhds hp)
    filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with q hq hqR
    exact congrFun (hagree R q.1 ⟨hs q hq,hqR⟩) q.2
  have hcont (R : J) : Continuous (fun p : ℝ × ℝ => v R p.1 p.2) := by
    have hb : Continuous (boundary (1/4)) :=
      (Real.continuous_rpow_const (by norm_num : 0 ≤ (1/4 : ℝ))).comp (continuous_const.sub continuous_id)
    exact (transitionDuhamelTemperature_continuous R.property.2 R.property.1.le
      (hM R) (hw R) (hwB R) (hwF R)).comp
      (continuous_fst.prodMk ((hb.comp continuous_fst).sub continuous_snd))
  refine ⟨u,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    let R : J := ⟨(p.1+1)/2,(hcutoff p.1 ⟨hp.1,hp.2.1⟩).1⟩
    exact ((hcont R).continuousAt.continuousWithinAt).congr_of_eventuallyEq_of_mem
      (hlocal R _ (fun _ hq => hq.1) p (hcutoff p.1 ⟨hp.1,hp.2.1⟩).2) hp
  · intro p hp
    have ht : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp.1.le,hp.2.1⟩
    let R : J := ⟨(p.1+1)/2,(hcutoff p.1 ht).1⟩
    have hpR : p.1 < (R : ℝ) := (hcutoff p.1 ht).2
    exact (transitionDuhamelMoving_contDiffAt_one R.property.2 ⟨hp.1,hpR⟩ hp.2.2
      (hM R) (hw R) (hwB R) (hwF R)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
      (hlocal R _ (fun _ hq => hq.1.le) p hpR) hp
  · intro p hp
    have ht : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp.1,hp.2.1⟩
    let R : J := ⟨(p.1+1)/2,(hcutoff p.1 ht).1⟩
    have hpR : p.1 < (R : ℝ) := (hcutoff p.1 ht).2
    rw [hagree R p.1 ⟨hp.1,hpR⟩]
    exact transitionDuhamelTemperature_abs_le_two R.property.2 ⟨hp.1,hpR⟩
      (sub_nonneg.mpr hp.2.2) (hM R) (hw R) (hwB R) (hwF R)
  · intro x hx
    let R : J := ⟨1/2,by constructor <;> norm_num⟩
    rw [hagree R 0 ⟨le_rfl,by norm_num [R]⟩]
    exact transitionDuhamelMoving_initial R (w R) hx
  · intro t ht
    let R : J := ⟨(t+1)/2,(hcutoff t ht).1⟩
    rw [hagree R t ⟨ht.1,(hcutoff t ht).2⟩]
    simp [v,transitionDuhamelMoving,transitionDuhamelTemperature_boundary_zero]
  · intro t ht
    have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
    let R : J := ⟨(t+1)/2,(hcutoff t ht').1⟩
    rw [hagree R t ⟨ht.1.le,(hcutoff t ht').2⟩]
    exact (transitionDuhamelMoving_boundary_hasDerivWithinAt R.property.2 R.property.1.le
      (hM R) (hw R) (hwB R) (hwF R) t).differentiableWithinAt
  · intro p hp
    have ht : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp.1.le,hp.2.1⟩
    let R : J := ⟨(p.1+1)/2,(hcutoff p.1 ht).1⟩
    have hpR : p.1 < (R : ℝ) := (hcutoff p.1 ht).2
    have hslice := hagree R p.1 ⟨hp.1.le,hpR⟩
    rw [hslice]
    apply (transitionDuhamelMoving_heat R.property.2 ⟨hp.1,hpR⟩ hp.2.2
      (hM R) (hw R) (hwB R) (hwF R)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hp.1 hpR] with t ht
    exact congrFun (hagree R t ⟨ht.1.le,ht.2⟩) p.2
  · intro p hp
    have ht : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp.1.le,hp.2.1⟩
    let R : J := ⟨(p.1+1)/2,(hcutoff p.1 ht).1⟩
    have hpR : p.1 < (R : ℝ) := (hcutoff p.1 ht).2
    have hc := (transitionDuhamelMoving_parabolicContinuity R.property.2
      ⟨hp.1,hpR⟩ hp.2.2 (hM R) (hw R) (hwB R) (hwF R)).2.1
    apply hc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hp
    have hn : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < (R : ℝ) :=
      continuous_fst.continuousAt.eventually (Iio_mem_nhds hpR)
    filter_upwards [self_mem_nhdsWithin,hn.filter_mono nhdsWithin_le_nhds] with q hq hqR
    change deriv (deriv (u q.1)) q.2 = deriv (deriv (v R q.1)) q.2
    rw [hagree R q.1 ⟨hq.1.le,hqR⟩]
  · intro p hp
    have ht : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp.1.le,hp.2.1⟩
    let R : J := ⟨(p.1+1)/2,(hcutoff p.1 ht).1⟩
    have hpR : p.1 < (R : ℝ) := (hcutoff p.1 ht).2
    rw [hagree R p.1 ⟨hp.1.le,hpR⟩]
    have hfirst : deriv (v R p.1) =
        -(fun x => deriv (transitionDuhamelTemperature R (w R) p.1) (boundary (1/4) p.1-x)) :=
      funext fun _ => deriv_comp_const_sub _ _ _
    rw [hfirst]
    have hd := transitionDuhamelTemperature_hasSecondSpaceDeriv R.property.2 (hM R)
      (hw R) (hwB R) (hwF R) ⟨hp.1,hpR.le⟩ (sub_pos.mpr hp.2.2)
    exact (hd.comp p.2
      (show DifferentiableAt ℝ (fun x : ℝ => boundary (1/4) p.1-x) p.2 by fun_prop)).neg

end OMA.S_mo_307473.Work

end

section

open Set

namespace OMA.S_mo_307473.Work

/-- The bounded moving-boundary solution for the counterexample datum exists
on the entire interval before the terminal time. -/
theorem exists_transition_classical_fullPreterminal :
    ∃ u, IsHeatSolution (1/4) transitionDatum u := by
  obtain ⟨u,hu,hC,hbound,hinit,hlateral,hder,hheat,hxx,hdxx⟩ :=
    exists_transition_duhamel_fullPreterminal
  have hb : Continuous (boundary (1/4)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1/4 : ℝ))).comp
      (continuous_const.sub continuous_id)
  have ho : IsOpen (interior (1/4)) := by
    convert ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage
      (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).inter
      (isOpen_lt continuous_snd (hb.comp continuous_fst)) using 1
    ext q
    simp [interior,and_assoc]
  have fields := heatInteriorFields_of_jointC1 ho hC hdxx hxx hheat
  exact ⟨u,hu,fields.jointC2 ho,⟨2,by norm_num,hbound⟩,hinit,hlateral,hder,
    fun p hp => (hheat p hp).deriv⟩

end OMA.S_mo_307473.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307473.main) :=
  OMA.S_mo_307473.Work.refute_main_of_transition_classical_existence
    OMA.S_mo_307473.Work.exists_transition_classical_fullPreterminal

end
