import OMAStatements.S_mo_278928
import Mathlib

namespace OMA.P_mo_278928

open OMA.S_mo_278928
open MeasureTheory Set Filter Complex Real
open scoped FourierTransform SchwartzMap TemperedDistribution RealInnerProductSpace ContDiff Topology

noncomputable section

abbrev L2 := Lp (α := ℝ) ℂ 2 (volume : Measure ℝ)

private theorem ae_eq_of_test {u : L2} {v : ℝ → ℂ}
    (hv : LocallyIntegrable v (volume : Measure ℝ))
    (htest : ∀ g : 𝓢(ℝ, ℂ), (∫ x, g x • u x) = ∫ x, g x • v x) :
    (u : ℝ → ℂ) =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq (Lp.memLp u |>.locallyIntegrable (by norm_num)) hv
  intro g hg hgc
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa [Complex.real_smul] using htest (hc.toSchwartzMap hs)

private theorem continuous_transform {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) := by
  change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f)
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner : Continuous fun p : ℝ × ℝ => ⟪p.1, p.2⟫) hf

private theorem forward_ae {f : ℝ → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 (volume : Measure ℝ)) :
    ((𝓕 (h₂.toLp f) : L2) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_test ((continuous_transform h₁).locallyIntegrable)
  intro g
  have hs : ∫ x, (𝓕 g) x • f x = ∫ x, g x • (𝓕 f) x := by
    have ht := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (L := innerₗ ℝ)
      Real.continuous_fourierChar
      (continuous_inner : Continuous fun p : ℝ × ℝ => ⟪p.1, p.2⟫) g.integrable h₁
    rw [flip_innerₗ] at ht
    change (∫ x, (𝓕 (g : ℝ → ℂ)) x • f x) = ∫ x, g x • (𝓕 f) x at ht
    simpa only [← SchwartzMap.fourier_coe] using ht
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h₂.toLp f)) g := (Lp.toTemperedDistribution_apply _ _).symm
    _ = Lp.toTemperedDistribution (h₂.toLp f) (𝓕 g) := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
    _ = ∫ x, (𝓕 g) x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := hs

private theorem inverse_ae {f : ℝ → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 (volume : Measure ℝ)) :
    ((𝓕⁻ (h₂.toLp f) : L2) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  have hc : Continuous (𝓕⁻ f) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact continuous_transform h₁.comp_neg
  apply ae_eq_of_test hc.locallyIntegrable
  intro g
  have hs : ∫ x, (𝓕⁻ g) x • f x = ∫ x, g x • (𝓕⁻ f) x := by
    have ht := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (L := -innerₗ ℝ)
      Real.continuous_fourierChar
      ((continuous_inner : Continuous fun p : ℝ × ℝ => ⟪p.1, p.2⟫).neg) g.integrable h₁
    have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change -⟪y, x⟫ = -⟪x, y⟫
      exact congrArg Neg.neg (real_inner_comm x y)
    rw [hflip] at ht
    change (∫ x, (𝓕⁻ (g : ℝ → ℂ)) x • f x) = ∫ x, g x • (𝓕⁻ f) x at ht
    simpa only [← SchwartzMap.fourierInv_coe] using ht
  calc
    _ = Lp.toTemperedDistribution (𝓕⁻ (h₂.toLp f)) g := (Lp.toTemperedDistribution_apply _ _).symm
    _ = Lp.toTemperedDistribution (h₂.toLp f) (𝓕⁻ g) := by
      rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply]
    _ = ∫ x, (𝓕⁻ g) x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := hs

private def posExp : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator fun x => Complex.exp ((-(2 * Real.pi) : ℂ) * x)

private def negExp : ℝ → ℂ :=
  (Iio (0 : ℝ)).indicator fun x => Complex.exp (((2 * Real.pi) : ℂ) * x)

private def model (x : ℝ) : ℂ :=
  (-(Real.pi : ℂ) * Complex.I) * (posExp x - negExp x)

private def reciprocalModel (x : ℝ) : ℂ := (x / (1 + x ^ 2) : ℝ)

private theorem model_integrable : Integrable model := by
  have hp : Integrable posExp := by
    apply (integrableOn_exp_mul_complex_Ioi (c := 0) ?_).integrable_indicator measurableSet_Ioi
    simpa [Complex.mul_re] using (show 0 < 2 * Real.pi by positivity)
  have hn : Integrable negExp := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Iio
    exact Iff.mp integrableOn_Iic_iff_integrableOn_Iio
      (integrableOn_exp_mul_complex_Iic (by simpa [Complex.mul_re] using
        (show 0 < 2 * Real.pi by positivity)) 0)
  exact (hp.sub hn).const_mul _

private theorem norm_model_le (x : ℝ) : ‖model x‖ ≤ Real.pi := by
  have hπ : ‖(-(Real.pi : ℂ) * Complex.I)‖ = Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [model, norm_mul, hπ, posExp, negExp,
      indicator_of_notMem (show x ∉ Ioi 0 from not_lt.mpr hx.le),
      indicator_of_mem (show x ∈ Iio 0 from hx), zero_sub, norm_neg, Complex.norm_exp]
    apply mul_le_of_le_one_right Real.pi_pos.le
    apply Real.exp_le_one_iff.mpr
    simpa [Complex.mul_re] using
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * Real.pi by positivity) hx.le)
  · simp [model, posExp, negExp, Real.pi_pos.le]
  · rw [model, norm_mul, hπ, posExp, negExp,
      indicator_of_mem (show x ∈ Ioi 0 from hx),
      indicator_of_notMem (show x ∉ Iio 0 from not_lt.mpr hx.le), sub_zero, Complex.norm_exp]
    apply mul_le_of_le_one_right Real.pi_pos.le
    apply Real.exp_le_one_iff.mpr
    simpa [Complex.mul_re] using
      (mul_nonpos_of_nonpos_of_nonneg (show -(2 * Real.pi) ≤ 0 by linarith [Real.pi_pos]) hx.le)

private theorem inverse_model (s : ℝ) : (𝓕⁻ model) s = reciprocalModel s := by
  let p : ℂ := 2 * Real.pi
  let c : ℂ := p * s * Complex.I
  let a : ℂ := c - p
  let b : ℂ := c + p
  have pc : p.re = 2 * Real.pi := by simp [p, Complex.mul_re]
  have cc : c.re = 0 := by simp [c, p, Complex.mul_re, Complex.mul_im]
  have ha : a.re < 0 := by simp [a, pc, cc, Real.pi_pos]
  have hb : 0 < b.re := by simp [b, pc, cc, Real.pi_pos]
  have hi₁ := integrableOn_exp_mul_complex_Ioi ha 0
  have hi₂ := Iff.mp integrableOn_Iic_iff_integrableOn_Iio (integrableOn_exp_mul_complex_Iic hb 0)
  have hk (x : ℝ) :
      Complex.exp (↑(-2 * Real.pi * x * -s) * Complex.I) = Complex.exp (c * x) := by
    congr 1
    push_cast
    dsimp [c, p]
    ring
  have hpos (x : ℝ) :
      Complex.exp (c * x) * posExp x =
        (Ioi (0 : ℝ)).indicator (fun t => Complex.exp (a * t)) x := by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [posExp, indicator_of_mem hx, ← Complex.exp_add]
      congr 1
      dsimp [a, p]
      ring
    · simp [posExp, hx]
  have hneg (x : ℝ) :
      Complex.exp (c * x) * negExp x =
        (Iio (0 : ℝ)).indicator (fun t => Complex.exp (b * t)) x := by
    by_cases hx : x ∈ Iio (0 : ℝ)
    · simp only [negExp, indicator_of_mem hx, ← Complex.exp_add]
      congr 1
      dsimp [b, p]
      ring
    · simp [negExp, hx]
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  simp only [hk, smul_eq_mul, model]
  simp_rw [mul_left_comm (Complex.exp _), mul_sub, hpos, hneg]
  simp_rw [← mul_sub]
  rw [integral_const_mul, integral_sub (hi₁.integrable_indicator measurableSet_Ioi)
    (hi₂.integrable_indicator measurableSet_Iio),
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio,
    ← integral_Iic_eq_integral_Iio, integral_exp_mul_complex_Ioi ha,
    integral_exp_mul_complex_Iic hb]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, reciprocalModel,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  have hane : a ≠ 0 := fun h => ha.ne (by simp [h])
  have hbne : b ≠ 0 := fun h => hb.ne (by simp [h])
  have hd : (1 + (s : ℂ) ^ 2) ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
  dsimp [a, b, c, p]
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * (s : ℂ)) * Complex.I_sq

private def errorTerm (β : ℝ → ℝ) (x : ℝ) : ℂ :=
  cutoffReciprocal β x - reciprocalModel x

private theorem continuous_cutoff {β : ℝ → ℝ} (hβ : Continuous β)
    (hone : ∃ δ > 0, ∀ s : ℝ, |s| < δ → β s = 1) :
    Continuous (cutoffReciprocal β) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨δ, hδ, h⟩ := hone
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with y hy
    have hy' : |y| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    simp [cutoffReciprocal, h y hy']
  · apply Complex.continuous_ofReal.continuousAt.comp
    exact (continuousAt_const.sub hβ.continuousAt).div continuousAt_id hx

private theorem integrable_bounded_memLp {f : ℝ → ℂ} (hf : Integrable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) (volume : Measure ℝ) :=
    (continuous_pow 2).comp_aestronglyMeasurable hf.aestronglyMeasurable.norm
  refine (hf.norm.const_mul C).mono' hm (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private theorem error_integrable_bounded {β : ℝ → ℝ}
    (hβ : Continuous β) (hsupp : ∀ s ∉ Icc (-1 : ℝ) 1, β s = 0)
    (hone : ∃ δ > 0, ∀ s : ℝ, |s| < δ → β s = 1) :
    Integrable (errorTerm β) ∧ ∃ B : ℝ, ∀ x, ‖errorTerm β x‖ ≤ B := by
  have hcq : Continuous reciprocalModel := by
    apply Complex.continuous_ofReal.comp
    exact continuous_id.div (by fun_prop) (fun _ => by positivity)
  have hc : Continuous (errorTerm β) := (continuous_cutoff hβ hone).sub hcq
  have hout (x : ℝ) (hx : x ∉ Icc (-1 : ℝ) 1) :
      ‖errorTerm β x‖ ≤ (1 + x ^ 2)⁻¹ := by
    have habs : 1 ≤ |x| := by
      by_contra! h
      exact hx (by have := abs_lt.mp h; exact ⟨this.1.le, this.2.le⟩)
    have hnonzero : x ≠ 0 := by
      rintro rfl
      norm_num at habs
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hEq : errorTerm β x = ((1 / (x * (1 + x ^ 2)) : ℝ) : ℂ) := by
      rw [errorTerm, cutoffReciprocal, reciprocalModel, hsupp x hx, sub_zero, ← Complex.ofReal_sub]
      congr 1
      field_simp
      ring
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, one_div, mul_inv, abs_mul, abs_inv,
      abs_inv, abs_of_pos hpos]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) (inv_le_one_of_one_le₀ habs)
  constructor
  · have hi : IntegrableOn (errorTerm β) (Icc (-1 : ℝ) 1) :=
      hc.continuousOn.integrableOn_compact isCompact_Icc
    have ho : IntegrableOn (errorTerm β) (Icc (-1 : ℝ) 1)ᶜ := by
      refine Integrable.mono' integrable_inv_one_add_sq.integrableOn
        hc.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.compl :
        MeasurableSet (Icc (-1 : ℝ) 1)ᶜ)] with x hx
      exact hout x hx
    simpa [integrableOn_univ] using hi.union ho
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn : ContinuousOn (errorTerm β) (Icc (-1 : ℝ) 1))
    refine ⟨max B 1, fun x => ?_⟩
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · exact (hB x hx).trans (le_max_left _ _)
    · exact (hout x hx).trans
        ((inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])).trans (le_max_right _ _))

end

end OMA.P_mo_278928

open OMA.P_mo_278928 OMA.S_mo_278928 MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_278928.main := by
  intro β hβ hsupp hone
  obtain ⟨he₁, B, hB⟩ := error_integrable_bounded hβ.continuous hsupp hone
  have he₂ := integrable_bounded_memLp he₁ hB
  have hm₂ := integrable_bounded_memLp model_integrable norm_model_le
  have hinv : ((𝓕⁻ (hm₂.toLp model) : L2) : ℝ → ℂ) =ᵐ[volume] reciprocalModel :=
    (inverse_ae model_integrable hm₂).trans (ae_of_all _ inverse_model)
  have hq : MemLp reciprocalModel 2 (volume : Measure ℝ) :=
    (memLp_congr_ae hinv).mp (Lp.memLp (𝓕⁻ (hm₂.toLp model) : L2))
  have hq_eq : hq.toLp reciprocalModel = 𝓕⁻ (hm₂.toLp model) :=
    Lp.ext (hq.coeFn_toLp.trans hinv.symm)
  have hsum : errorTerm β + reciprocalModel = cutoffReciprocal β := by
    funext x
    simp [errorTerm]
  have hb : MemLp (cutoffReciprocal β) 2 (volume : Measure ℝ) := hsum ▸ he₂.add hq
  have hlp : hb.toLp (cutoffReciprocal β) =
      he₂.toLp (errorTerm β) + hq.toLp reciprocalModel := by
    apply Lp.ext
    filter_upwards [hb.coeFn_toLp, he₂.coeFn_toLp, hq.coeFn_toLp,
      Lp.coeFn_add (he₂.toLp (errorTerm β)) (hq.toLp reciprocalModel)] with x hx he hq' hadd
    rw [hx, hadd, Pi.add_apply, he, hq', errorTerm, sub_add_cancel]
  let g : ℝ → ℂ := 𝓕 (errorTerm β) + model
  have hg : ∀ x, ‖g x‖ ≤ (∫ u, ‖errorTerm β u‖) + Real.pi := by
    intro x
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (norm_model_le x)
    exact VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) (errorTerm β) x
  refine ⟨hb, g, 2 * ((∫ u, ‖errorTerm β u‖) + Real.pi), ?_, ?_⟩
  · rw [hlp, FourierTransform.fourier_add, hq_eq, FourierTransform.fourier_fourierInv_eq]
    exact (Lp.coeFn_add _ _).trans ((forward_ae he₁ he₂).add hm₂.coeFn_toLp)
  · refine ⟨1, by norm_num, ?_⟩
    intro T _ τ
    rw [two_mul ((∫ u, ‖errorTerm β u‖) + Real.pi)]
    exact (norm_sub_le _ _).trans (add_le_add (hg _) (hg _))
