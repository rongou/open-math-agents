import OMAStatements.S_mo_127161
import Mathlib

open OMA.S_mo_127161
open MeasureTheory Set Filter

namespace OMA.P_mo_127161

theorem intc {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hs : HasCompactSupport u) : Integrable (fun x => u x * v x) :=
  (hu.mul hv).integrable_of_hasCompactSupport hs.mul_right

theorem ibp {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport u) :
    (∫ x, deriv u x * v x) = -(∫ x, u x * deriv v x) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (v := v) (u' := deriv u) (v' := deriv v)
    (fun x _ => (hu.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hv.differentiable (by norm_num) x).hasDerivAt)
    (intc hu.continuous hv.continuous_deriv_one hs)
    (intc hu.continuous_deriv_one hv.continuous hs.deriv)
    (intc hu.continuous hv.continuous hs)
  linarith

theorem duality (μ σ f φ : ℝ → ℝ) (hm : ContDiff ℝ 1 μ) (hs : ContDiff ℝ 2 σ)
    (hf : ContDiff ℝ 2 f) (hp : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x, itoBackwardGen μ σ φ x * f x) =
      ∫ x, φ x * fokkerPlanckOp μ σ f x := by
  let a := fun x => μ x * f x
  let b := fun x => (σ x)^2 * f x
  have ha : ContDiff ℝ 1 a := hm.mul (hf.of_le (by norm_num))
  have hb : ContDiff ℝ 2 b := (hs.pow 2).mul hf
  have hp1 : ContDiff ℝ 1 φ := hp.of_le (by norm_num)
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have hdp : ContDiff ℝ 1 (deriv φ) := hp.deriv'
  have hdb : ContDiff ℝ 1 (deriv b) := hb.deriv'
  have h1 := ibp hp1 ha hc
  have h2 := ibp hdp hb1 hc.deriv
  have h3 := ibp hp1 hdb hc
  have h4 : (∫ x, deriv (deriv φ) x * b x) = ∫ x, φ x * deriv (deriv b) x := by
    linarith
  calc
    _ = ∫ x, deriv φ x * a x + (1/2) * (deriv (deriv φ) x * b x) := by
      congr 1
      funext x
      dsimp [itoBackwardGen, a, b]
      ring
    _ = (∫ x, deriv φ x * a x) + (1/2) * (∫ x, deriv (deriv φ) x * b x) := by
      rw [integral_add (intc hdp.continuous ha.continuous hc.deriv)
        ((intc hdp.continuous_deriv_one hb.continuous hc.deriv.deriv).const_mul _),
        integral_const_mul]
    _ = -(∫ x, φ x * deriv a x) + (1/2) * (∫ x, φ x * deriv (deriv b) x) := by rw [h1, h4]
    _ = ∫ x, -(φ x * deriv a x) + (1/2) * (φ x * deriv (deriv b) x) := by
      have hi : Integrable (fun x => -(φ x * deriv a x)) :=
        (intc hp.continuous ha.continuous_deriv_one hc).neg
      rw [integral_add hi ((intc hp.continuous hdb.continuous_deriv_one hc).const_mul _),
        integral_neg, integral_const_mul]
    _ = _ := by
      congr 1
      funext x
      dsimp [fokkerPlanckOp, a, b]
      ring

theorem continuousFP (μ σ f : ℝ → ℝ) (hm : ContDiff ℝ 1 μ)
    (hs : ContDiff ℝ 2 σ) (hf : ContDiff ℝ 2 f) :
    Continuous (fokkerPlanckOp μ σ f) := by
  have ha : ContDiff ℝ 1 (fun x => μ x * f x) := hm.mul (hf.of_le (by norm_num))
  have hb : ContDiff ℝ 2 (fun x => (σ x)^2 * f x) := (hs.pow 2).mul hf
  have hdb : ContDiff ℝ 1 (deriv (fun x => (σ x)^2 * f x)) := hb.deriv'
  exact ha.continuous_deriv_one.neg.add (continuous_const.mul hdb.continuous_deriv_one)

theorem gx (m s t x : ℝ) :
    HasDerivAt (fun y => gaussianDiffusionDensity m s y t)
      (gaussianDiffusionDensity m s x t * (-(2 * (x-m*t))/(2*s^2*t))) x := by
  have h := (((hasDerivAt_id' x).sub_const (m*t)).pow 2).neg.div_const (2*s^2*t)
  have hd := h.exp.const_mul (Real.sqrt (2*Real.pi*s^2*t))⁻¹
  change HasDerivAt (fun y => gaussianDiffusionDensity m s y t) _ x at hd
  convert hd using 1
  norm_num [gaussianDiffusionDensity, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply] <;> ring

theorem gaussian (m s x t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    deriv (fun q => gaussianDiffusionDensity m s x q) t =
      fokkerPlanckOp (fun _ => m) (fun _ => s) (fun y => gaussianDiffusionDensity m s y t) x := by
  have hpos : 0 < 2 * Real.pi * s^2 * t := by positivity
  have hdpos : 0 < 2*s^2*t := by positivity
  have hrt : 0 < Real.sqrt (2*Real.pi*s^2*t) := Real.sqrt_pos.2 hpos
  have hr : Real.sqrt (2*Real.pi*s^2*t)^2 = 2*Real.pi*s^2*t := Real.sq_sqrt hpos.le
  have hC := (hasDerivAt_id' t).const_mul (2*Real.pi*s^2)
  have hD := (hasDerivAt_id' t).const_mul (2*s^2)
  have hQ := ((hasDerivAt_id' t).const_mul m).const_sub x
  have hT := ((hC.sqrt (by simpa using hpos.ne')).inv (by simpa using hrt.ne')).mul
    (((hQ.pow 2).neg.fun_div hD (by simpa using hdpos.ne')).exp)
  have htime := hT.deriv
  change deriv (fun q => gaussianDiffusionDensity m s x q) t = _ at htime
  have hspace : deriv (fun y => gaussianDiffusionDensity m s y t) =
      fun y => gaussianDiffusionDensity m s y t * (-(2*(y-m*t))/(2*s^2*t)) :=
    funext fun y => (gx m s t y).deriv
  have hlin := (((hasDerivAt_id' x).sub_const (m*t)).const_mul 2).neg.div_const (2*s^2*t)
  have hsecond := ((gx m s t x).mul hlin).deriv
  change deriv (fun y => gaussianDiffusionDensity m s y t * (-(2*(y-m*t))/(2*s^2*t))) x = _ at hsecond
  unfold fokkerPlanckOp
  rw [deriv_const_mul_field, show (deriv (fun y => s^2 * gaussianDiffusionDensity m s y t)) =
      fun y => s^2 * deriv (fun z => gaussianDiffusionDensity m s z t) y from
      deriv_const_mul_field' _, deriv_const_mul_field, hspace, hsecond]
  rw [htime]
  norm_num [gaussianDiffusionDensity, Pi.neg_apply, Pi.pow_apply, Pi.inv_apply, Pi.mul_apply]
  rw [hr]
  field_simp [ne_of_gt hs, ne_of_gt ht, ne_of_gt Real.pi_pos, hrt.ne']
  ring

theorem tv (x : ℝ) (ν : Measure ℝ) (hn : IsProbabilityMeasure ν)
    (ha : ν.AbsolutelyContinuous volume) : tvDist ν (Measure.dirac x) = 2 := by
  unfold tvDist
  have hν : ν {x} = 0 := ha (by simp)
  have hνc : ν.real {x}ᶜ = 1 := by
    rw [measureReal_compl (measurableSet_singleton x)]
    simp [Measure.real, hν]
  have hm : (2 : ℝ) ∈ {r : ℝ | ∃ E : Set ℝ, MeasurableSet E ∧
      r = |ν.real E - (Measure.dirac x).real E| + |ν.real Eᶜ - (Measure.dirac x).real Eᶜ|} := by
    refine ⟨{x}, measurableSet_singleton x, ?_⟩
    rw [hνc]
    norm_num [Measure.real, hν, Measure.dirac_apply]
  have hb : ∀ r ∈ {r : ℝ | ∃ E : Set ℝ, MeasurableSet E ∧
      r = |ν.real E - (Measure.dirac x).real E| + |ν.real Eᶜ - (Measure.dirac x).real Eᶜ|}, r ≤ 2 := by
    rintro r ⟨E, hE, rfl⟩
    have h (A : Set ℝ) : |ν.real A - (Measure.dirac x).real A| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith [measureReal_nonneg (μ := ν) (s := A),
        measureReal_nonneg (μ := Measure.dirac x) (s := A),
        measureReal_le_one (μ := ν) (s := A), measureReal_le_one (μ := Measure.dirac x) (s := A)]
    linarith [h E, h Eᶜ]
  exact le_antisymm (csSup_le ⟨2, hm⟩ hb) (le_csSup ⟨2, hb⟩ hm)

end OMA.P_mo_127161

open OMA.P_mo_127161

theorem OMA.solution : type_of% @OMA.S_mo_127161.main := by
  refine ⟨duality, ?_, gaussian, tv⟩
  intro μ σ f t hm hs hf hc hd
  constructor
  · intro h
    have hfp := continuousFP μ σ (fun y => f y t) hm hs hf
    have he := ae_eq_of_integral_contDiff_smul_eq (μ := volume) hc.locallyIntegrable
      hfp.locallyIntegrable (fun φ hp hcp => by
        have hp2 : ContDiff ℝ 2 φ := hp.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
        simpa only [smul_eq_mul, ← duality μ σ (fun y => f y t) φ hm hs hf hp2 hcp] using
          (hd φ hp2 hcp).unique (h φ hp2 hcp))
    exact congrFun ((hc.ae_eq_iff_eq volume hfp).mp he)
  · intro h φ hp hcp
    rw [duality μ σ (fun y => f y t) φ hm hs hf hp hcp]
    simpa only [← h] using hd φ hp hcp
