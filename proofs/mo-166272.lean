import OMAStatements.S_mo_166272
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Sort

-- Credit: @dynamicwebpaige

namespace MO166272

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ## Section 1: Normalization and Basic Properties of `law p` -/

lemma kernel_eq (p x : ℝ) :
    OMA.S_mo_166272.kernel p x = ENNReal.ofReal (Real.exp (-|x| ^ p)) := rfl

lemma continuous_abs_rpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun x : ℝ => |x| ^ p) :=
  continuous_abs.rpow_const fun _ => Or.inr hp.le

lemma measurable_kernel {p : ℝ} (hp : 0 < p) :
    Measurable (OMA.S_mo_166272.kernel p) := by
  have hc : Continuous (fun x : ℝ => Real.exp (-|x| ^ p)) :=
    Real.continuous_exp.comp (continuous_abs_rpow hp).neg
  exact ENNReal.continuous_ofReal.measurable.comp hc.measurable

lemma integrable_exp_neg_mul_abs_rpow {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    Integrable (fun x : ℝ => Real.exp (-b * |x| ^ p)) volume := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-b * x ^ p)) (Ioi 0) volume := by
    simpa [Real.rpow_zero] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := p) (s := 0)
      (by norm_num) hp hb
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-b * |x| ^ p)) (Ioi 0) volume := by
    refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  have hIio : IntegrableOn (fun x : ℝ => Real.exp (-b * |x| ^ p)) (Iio 0) volume := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def, abs_neg] using hIoi
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

lemma integrable_exp_neg_abs_rpow {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ => Real.exp (-|x| ^ p)) volume := by
  simpa using integrable_exp_neg_mul_abs_rpow hp zero_lt_one

lemma integral_exp_neg_abs_rpow {p : ℝ} (hp : 0 < p) :
    ∫ x : ℝ, Real.exp (-|x| ^ p) = 2 * Real.Gamma (1 / p + 1) := by
  rw [integral_comp_abs (f := fun x => Real.exp (-x ^ p)), integral_exp_neg_rpow hp]

lemma integral_exp_neg_abs_rpow_pos {p : ℝ} (hp : 0 < p) :
    0 < ∫ x : ℝ, Real.exp (-|x| ^ p) := by
  rw [integral_exp_neg_abs_rpow hp]
  positivity

lemma lintegral_kernel_eq {p : ℝ} (hp : 0 < p) :
    ∫⁻ x : ℝ, OMA.S_mo_166272.kernel p x = ENNReal.ofReal (∫ x : ℝ, Real.exp (-|x| ^ p)) := by
  simp_rw [kernel_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_abs_rpow hp)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]

lemma lintegral_kernel_pos {p : ℝ} (hp : 0 < p) :
    0 < ∫⁻ x : ℝ, OMA.S_mo_166272.kernel p x := by
  rw [lintegral_kernel_eq hp]
  exact ENNReal.ofReal_pos.mpr (integral_exp_neg_abs_rpow_pos hp)

lemma lintegral_kernel_ne_top {p : ℝ} (hp : 0 < p) :
    ∫⁻ x : ℝ, OMA.S_mo_166272.kernel p x ≠ ⊤ := by
  rw [lintegral_kernel_eq hp]
  exact ENNReal.ofReal_ne_top

lemma isProbabilityMeasure_law {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (OMA.S_mo_166272.law p) := by
  constructor
  unfold OMA.S_mo_166272.law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_kernel hp)]
  exact ENNReal.mul_inv_cancel (lintegral_kernel_pos hp).ne' (lintegral_kernel_ne_top hp)

lemma law_eq_withDensity_ofReal {p : ℝ} (hp : 0 < p) :
    OMA.S_mo_166272.law p = volume.withDensity (fun x : ℝ =>
      ENNReal.ofReal ((∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * Real.exp (-|x| ^ p))) := by
  unfold OMA.S_mo_166272.law
  congr 1
  ext x
  rw [lintegral_kernel_eq hp, kernel_eq]
  have hZ : 0 < ∫ y : ℝ, Real.exp (-|y| ^ p) := integral_exp_neg_abs_rpow_pos hp
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ENNReal.ofReal_inv_of_pos hZ,
    div_eq_mul_inv, mul_comm]

lemma integral_law_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 0 < p) (f : ℝ → E) :
    ∫ x, f x ∂(OMA.S_mo_166272.law p) =
      (∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ • ∫ x : ℝ, Real.exp (-|x| ^ p) • f x := by
  have hm : Measurable (fun x : ℝ =>
      ENNReal.ofReal ((∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * Real.exp (-|x| ^ p))) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.comp (continuous_abs_rpow hp).neg).const_mul _).measurable
  rw [law_eq_withDensity_ofReal hp, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (integral_exp_neg_abs_rpow_pos hp).le)
    (Real.exp_pos _).le), mul_smul]
  rw [integral_smul]

lemma law_map_neg {p : ℝ} (hp : 0 < p) :
    (OMA.S_mo_166272.law p).map Neg.neg = OMA.S_mo_166272.law p := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, law_eq_withDensity_ofReal hp,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  rw [← hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [abs_neg, Set.preimage_preimage, neg_neg, Set.preimage_id']

/-! ## Section 2: Characteristic Function of I.I.D. Sums and Gaussian Case `p = 2` -/

lemma charFun_pi_sum {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    charFun ((Measure.pi (fun _ : Fin n => ν)).map (fun x => ∑ i, x i)) t =
      (charFun ν t) ^ n := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_pow (f := fun y : ℝ => Complex.exp (↑t * ↑y * Complex.I))]
  simp [charFun_apply_real]

lemma pi_sum_eq_iff_charFun {n : ℕ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : Fin n => ν)).map (fun x => ∑ i, x i) = μ ↔
      ∀ t : ℝ, (charFun ν t) ^ n = charFun μ t := by
  have : IsProbabilityMeasure ((Measure.pi (fun _ : Fin n => ν)).map (fun x => ∑ i, x i)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  constructor
  · intro h t
    rw [← charFun_pi_sum ν t, h]
  · intro h
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_pi_sum, h t]

lemma law_two_eq_gaussianReal :
    OMA.S_mo_166272.law 2 = gaussianReal 0 (2⁻¹ : ℝ≥0) := by
  have hZ : ∫ x : ℝ, Real.exp (-|x| ^ (2 : ℝ)) = √Real.pi := by
    have h1 : (fun x : ℝ => Real.exp (-|x| ^ (2 : ℝ))) = fun x : ℝ => Real.exp (-1 * x ^ 2) := by
      ext x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, neg_one_mul]
    rw [h1, integral_gaussian 1]
    simp
  rw [law_eq_withDensity_ofReal (by norm_num : (0 : ℝ) < 2),
    gaussianReal_of_var_ne_zero 0 (by positivity)]
  congr 1
  ext x
  rw [gaussianPDF, gaussianPDFReal, hZ]
  congr 1
  have h2 : (2 : ℝ) * Real.pi * ((2⁻¹ : ℝ≥0) : ℝ) = Real.pi := by
    push_cast
    ring
  rw [h2, sub_zero, show (2 : ℝ) * ((2⁻¹ : ℝ≥0) : ℝ) = 1 by push_cast; ring, div_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

lemma infinitelyDivisible_law_two :
    OMA.S_mo_166272.infinitelyDivisible (OMA.S_mo_166272.law 2) := by
  rw [law_two_eq_gaussianReal]
  refine ⟨inferInstance, fun n hn => ?_⟩
  let v : ℝ≥0 := (2 * (n : ℝ≥0))⁻¹
  refine ⟨gaussianReal 0 v, inferInstance, ?_⟩
  rw [pi_sum_eq_iff_charFun]
  intro t
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul]
  congr 1
  simp only [v, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_natCast]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hnC]

/-! ## Section 3: Impossibility for `p > 1, p ≠ 2` -/

lemma lintegral_fin_nat_prod_eq_pow {n : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f (x i) ∂(Measure.pi (fun _ : Fin n => ν)) =
      (∫⁻ y, f y ∂ν) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have heq : (fun p : ℝ × (Fin n → ℝ) =>
        ∏ i : Fin (n + 1), f ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 1) => ℝ) 0).symm p i)) =
        fun p => f p.1 * ∏ i : Fin n, f (p.2 i) := by
      ext p
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    have hm_prod : Measurable (fun y : Fin n → ℝ => ∏ i, f (y i)) :=
      Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
    rw [heq, lintegral_prod_mul hf.aemeasurable hm_prod.aemeasurable, ih, pow_succ']

lemma cosh_mul_abs (s u : ℝ) : Real.cosh (s * |u|) = Real.cosh (s * u) := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu, mul_neg, Real.cosh_neg]

lemma cosh_sub_one_ge_sq_mul {s : ℝ} (hs : 1 ≤ s) (u : ℝ) :
    s ^ 2 * (Real.cosh u - 1) ≤ Real.cosh (s * u) - 1 := by
  suffices ∀ x : ℝ, 0 ≤ x → s ^ 2 * (Real.cosh x - 1) ≤ Real.cosh (s * x) - 1 by
    simpa [Real.cosh_abs, cosh_mul_abs] using this |u| (abs_nonneg u)
  intro x hx
  have h1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ Real.sinh (s * y) - s * Real.sinh y := by
    intro y hy
    have hmono : MonotoneOn (fun t => Real.sinh (s * t) - s * Real.sinh t) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · intro t ht
        have hA : HasDerivAt (fun t => Real.sinh (s * t)) (Real.cosh (s * t) * s) t := by
          have hlin : HasDerivAt (fun t : ℝ => s * t) s t := by
            simpa using (hasDerivAt_id t).const_mul s
          exact (Real.hasDerivAt_sinh (s * t)).comp t hlin
        have hB : HasDerivAt (fun t => s * Real.sinh t) (s * Real.cosh t) t :=
          (Real.hasDerivAt_sinh t).const_mul s
        rw [(hA.fun_sub hB).deriv]
        rw [interior_Ici] at ht
        have ht0 : 0 ≤ t := le_of_lt ht
        have hst : t ≤ s * t := by nlinarith
        have hcosh : Real.cosh t ≤ Real.cosh (s * t) := by
          rw [Real.cosh_le_cosh, abs_of_nonneg ht0, abs_of_nonneg (by nlinarith)]
          exact hst
        nlinarith
    have := hmono (mem_Ici.mpr le_rfl) hy hy
    simpa using this
  have hmono2 : MonotoneOn (fun t => Real.cosh (s * t) - 1 - s ^ 2 * (Real.cosh t - 1)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro t ht
      have hA : HasDerivAt (fun t => Real.cosh (s * t)) (Real.sinh (s * t) * s) t := by
        have hlin : HasDerivAt (fun t : ℝ => s * t) s t := by
          simpa using (hasDerivAt_id t).const_mul s
        exact (Real.hasDerivAt_cosh (s * t)).comp t hlin
      have hB : HasDerivAt (fun t => s ^ 2 * (Real.cosh t - 1)) (s ^ 2 * Real.sinh t) t := by
        simpa using ((Real.hasDerivAt_cosh t).sub_const 1).const_mul (s ^ 2)
      rw [((hA.sub_const 1).fun_sub hB).deriv]
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt ht
      have hfact : Real.sinh (s * t) * s - s ^ 2 * Real.sinh t =
          s * (Real.sinh (s * t) - s * Real.sinh t) := by ring
      rw [hfact]
      exact mul_nonneg (by linarith) (h1 t ht0)
  have := hmono2 (mem_Ici.mpr le_rfl) hx hx
  simp only [mul_zero, Real.cosh_zero, sub_self] at this
  linarith

lemma half_sq_le_cosh_sub_one (y : ℝ) :
    y ^ 2 / 2 ≤ Real.cosh y - 1 := by
  suffices ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 ≤ Real.cosh x - 1 by
    simpa [Real.cosh_abs, sq_abs] using this |y| (abs_nonneg y)
  intro x hx
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sinh t - t := by
    intro t ht
    have hmono : MonotoneOn (fun z => Real.sinh z - z) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun z _ => ?_
      have hd : HasDerivAt (fun z => Real.sinh z - z) (Real.cosh z - 1) z :=
        (Real.hasDerivAt_sinh z).fun_sub (hasDerivAt_id z)
      rw [hd.deriv]
      linarith [Real.one_le_cosh z]
    simpa using hmono (mem_Ici.mpr le_rfl) ht ht
  have hmono2 : MonotoneOn (fun z => Real.cosh z - 1 - z ^ 2 / 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun z hz => ?_
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) (((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2) z :=
      (hasDerivAt_pow 2 z).div_const 2
    rw [(((Real.hasDerivAt_cosh z).sub_const 1).fun_sub hsq).deriv]
    rw [interior_Ici] at hz
    have h2z : ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 = z := by norm_num
    rw [h2z]
    exact h1 z (le_of_lt hz)
  have := hmono2 (mem_Ici.mpr le_rfl) hx hx
  simp only [Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at this
  linarith

lemma cosh_sub_one_le_half_sq_mul_cosh (y : ℝ) :
    Real.cosh y - 1 ≤ y ^ 2 / 2 * Real.cosh y := by
  suffices ∀ x : ℝ, 0 ≤ x → Real.cosh x - 1 ≤ x ^ 2 / 2 * Real.cosh x by
    simpa [Real.cosh_abs, sq_abs] using this |y| (abs_nonneg y)
  intro x hx
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t * Real.cosh t - Real.sinh t := by
    intro t ht
    have hmono : MonotoneOn (fun z => z * Real.cosh z - Real.sinh z) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun z hz => ?_
      have hd := ((hasDerivAt_id' z).fun_mul (Real.hasDerivAt_cosh z)).fun_sub
        (Real.hasDerivAt_sinh z)
      rw [hd.deriv]
      rw [interior_Ici] at hz
      have hz0 : 0 ≤ z := le_of_lt hz
      have hsimp : 1 * Real.cosh z + z * Real.sinh z - Real.cosh z = z * Real.sinh z := by ring
      rw [hsimp]
      exact mul_nonneg hz0 (Real.sinh_nonneg_iff.mpr hz0)
    simpa using hmono (mem_Ici.mpr le_rfl) ht ht
  have hmono2 : MonotoneOn (fun z => z ^ 2 / 2 * Real.cosh z - (Real.cosh z - 1)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun z hz => ?_
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) (((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2) z :=
      (hasDerivAt_pow 2 z).div_const 2
    have hd := (hsq.fun_mul (Real.hasDerivAt_cosh z)).fun_sub
      ((Real.hasDerivAt_cosh z).sub_const 1)
    rw [hd.deriv]
    rw [interior_Ici] at hz
    have hz0 : 0 ≤ z := le_of_lt hz
    have hsimp : ((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2 * Real.cosh z + z ^ 2 / 2 * Real.sinh z -
        Real.sinh z = (z * Real.cosh z - Real.sinh z) + z ^ 2 / 2 * Real.sinh z := by
      norm_num; ring
    rw [hsimp]
    exact add_nonneg (h1 z hz0) (mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr hz0))
  have := hmono2 (mem_Ici.mpr le_rfl) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
    Real.cosh_zero, sub_self] at this
  linarith

lemma cosh_sub_one_le_sq_mul_cosh_mul {s R u : ℝ} (hs : 0 ≤ s) (hu : |u| ≤ R) :
    Real.cosh (s * u) - 1 ≤ s ^ 2 * Real.cosh (s * R) * (Real.cosh u - 1) := by
  have h1 : Real.cosh (s * u) - 1 ≤ (s * u) ^ 2 / 2 * Real.cosh (s * u) :=
    cosh_sub_one_le_half_sq_mul_cosh (s * u)
  have h2 : Real.cosh (s * u) ≤ Real.cosh (s * R) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg hs,
      abs_of_nonneg (mul_nonneg hs (le_trans (abs_nonneg u) hu))]
    exact mul_le_mul_of_nonneg_left hu hs
  have h3 : u ^ 2 / 2 ≤ Real.cosh u - 1 := half_sq_le_cosh_sub_one u
  calc Real.cosh (s * u) - 1
      ≤ (s * u) ^ 2 / 2 * Real.cosh (s * u) := h1
    _ ≤ (s * u) ^ 2 / 2 * Real.cosh (s * R) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = s ^ 2 * Real.cosh (s * R) * (u ^ 2 / 2) := by ring
    _ ≤ s ^ 2 * Real.cosh (s * R) * (Real.cosh u - 1) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg s) (Real.cosh_pos _).le)

lemma cosh_sub_one_le_half_exp {y : ℝ} (hy : 0 ≤ y) :
    Real.cosh y - 1 ≤ Real.exp y / 2 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  linarith

lemma quarter_exp_le_cosh_sub_one {y : ℝ} (hy : 2 ≤ y) :
    Real.exp y / 4 ≤ Real.cosh y - 1 := by
  rw [Real.cosh_eq]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hey : (4 : ℝ) ≤ Real.exp y := he2.trans (Real.exp_le_exp.mpr hy)
  have hneg : 0 < Real.exp (-y) := Real.exp_pos (-y)
  linarith

lemma tendsto_nat_mul_rpow_two_div_sub_one {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) * (a ^ (2 / (n : ℝ)) - 1)) atTop (𝓝 (2 * Real.log a)) := by
  have hd : HasDerivAt (fun x : ℝ => a ^ (2 * x)) (2 * Real.log a) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (Real.log a * (2 * x)))
        (Real.exp (Real.log a * (2 * 0)) * (Real.log a * 2)) 0 := by
      have hlin : HasDerivAt (fun x : ℝ => Real.log a * (2 * x)) (Real.log a * 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul (Real.log a)
      exact hlin.exp
    have heq : (fun x : ℝ => a ^ (2 * x)) = fun x : ℝ => Real.exp (Real.log a * (2 * x)) := by
      ext x
      rw [Real.rpow_def_of_pos ha]
    rw [heq]
    simpa [mul_comm] using h1
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hcomp := hd.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n _
  simp only [Function.comp_def, smul_eq_mul, inv_inv, zero_add, mul_zero, Real.rpow_zero,
    div_eq_mul_inv]

lemma integrable_exp_neg_abs_rpow_add_mul {p : ℝ} (hp : 1 < p) (s : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-|x| ^ p + s * x)) volume := by
  let q : ℝ := p / (p - 1)
  have hpq : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.mpr ⟨hp, by dsimp [q]; field_simp; ring⟩
  let a : ℝ := (2 / p) ^ (1 / p)
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos two_pos (by linarith)) _
  let C₁ : ℝ := a ^ q / q
  have hhalf_int : Integrable (fun x : ℝ => Real.exp (-(1 / 2) * |x| ^ p)) volume :=
    integrable_exp_neg_mul_abs_rpow (by linarith) (by norm_num)
  have hc : Continuous (fun x : ℝ => Real.exp (-|x| ^ p + s * x)) :=
    Real.continuous_exp.comp ((continuous_abs_rpow (by linarith)).neg.add (continuous_const.mul continuous_id))
  refine (hhalf_int.const_mul (Real.exp (C₁ * |s| ^ q))).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hy := Real.young_inequality_of_nonneg (mul_nonneg (abs_nonneg x) (inv_nonneg.mpr ha.le))
    (mul_nonneg ha.le (abs_nonneg s)) hpq
  have hmul : (|x| * a⁻¹) * (a * |s|) = |x| * |s| := by field_simp [ha.ne']
  have hap : a ^ p = 2 / p := by
    dsimp [a]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  have hxp : (|x| * a⁻¹) ^ p / p = (1 / 2) * |x| ^ p := by
    rw [Real.mul_rpow (abs_nonneg x) (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le, hap]
    field_simp
  have hsq : (a * |s|) ^ q / q = C₁ * |s| ^ q := by
    rw [Real.mul_rpow ha.le (abs_nonneg s)]
    dsimp [C₁]
    ring
  rw [hmul, hxp, hsq] at hy
  have hsx : s * x ≤ |x| * |s| := by
    calc s * x ≤ |s * x| := le_abs_self _
      _ = |s| * |x| := abs_mul s x
      _ = |x| * |s| := mul_comm _ _
  linarith

lemma mgf_integrable_and_upper {p : ℝ} (hp : 1 < p) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧
      (∀ s : ℝ, Integrable (fun x : ℝ => Real.exp (s * x)) (OMA.S_mo_166272.law p)) ∧
      (∀ s : ℝ, 0 ≤ s →
        Real.log (∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p)) ≤
          C₁ * s ^ (p / (p - 1)) + C₂) := by
  let q : ℝ := p / (p - 1)
  have hq : 1 < q := by
    dsimp [q]
    rw [one_lt_div (by linarith)]
    linarith
  have hpq : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.mpr ⟨hp, by dsimp [q]; field_simp; ring⟩
  let a : ℝ := (2 / p) ^ (1 / p)
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos two_pos (by linarith)) _
  let C₁ : ℝ := a ^ q / q
  have hC₁ : 0 < C₁ := div_pos (Real.rpow_pos_of_pos ha q) (by linarith)
  have hpwd : ∀ s x : ℝ,
      s * x - |x| ^ p ≤ C₁ * |s| ^ q - (1 / 2) * |x| ^ p := by
    intro s x
    have hy := Real.young_inequality_of_nonneg (mul_nonneg (abs_nonneg x) (inv_nonneg.mpr ha.le))
      (mul_nonneg ha.le (abs_nonneg s)) hpq
    have hmul : (|x| * a⁻¹) * (a * |s|) = |x| * |s| := by field_simp [ha.ne']
    have hap : a ^ p = 2 / p := by
      dsimp [a]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    have hxp : (|x| * a⁻¹) ^ p / p = (1 / 2) * |x| ^ p := by
      rw [Real.mul_rpow (abs_nonneg x) (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le, hap]
      field_simp
    have hsq : (a * |s|) ^ q / q = C₁ * |s| ^ q := by
      rw [Real.mul_rpow ha.le (abs_nonneg s)]
      dsimp [C₁]
      ring
    rw [hmul, hxp, hsq] at hy
    have hsx : s * x ≤ |x| * |s| := by
      calc s * x ≤ |s * x| := le_abs_self _
        _ = |s| * |x| := abs_mul s x
        _ = |x| * |s| := mul_comm _ _
    linarith
  have hhalf_int : Integrable (fun x : ℝ => Real.exp (-(1 / 2) * |x| ^ p)) volume :=
    integrable_exp_neg_mul_abs_rpow (by linarith) (by norm_num)
  have hZpos : 0 < ∫ y : ℝ, Real.exp (-|y| ^ p) := integral_exp_neg_abs_rpow_pos (by linarith)
  have hc_half : Continuous (fun y : ℝ => Real.exp (-(1 / 2) * |y| ^ p)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_abs_rpow (by linarith)))
  have hZ2pos : 0 < ∫ y : ℝ, Real.exp (-(1 / 2) * |y| ^ p) :=
    integral_pos_of_integrable_nonneg_nonzero (x := 0) hc_half hhalf_int
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'
  have hdens_meas : Measurable (fun x : ℝ =>
      ENNReal.ofReal ((∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * Real.exp (-|x| ^ p))) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.comp (continuous_abs_rpow (by linarith)).neg).const_mul _).measurable
  refine ⟨C₁, Real.log ((∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ *
    ∫ y : ℝ, Real.exp (-(1 / 2) * |y| ^ p)), hC₁, ?_, ?_⟩
  · intro s
    rw [law_eq_withDensity_ofReal (by linarith),
      integrable_withDensity_iff_integrable_smul₀' hdens_meas.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine ((integrable_exp_neg_abs_rpow_add_mul hp s).const_mul
      (∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le),
      smul_eq_mul, Real.exp_add, mul_assoc]
  · intro s hs
    have hbound : ∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p) ≤
        ((∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * ∫ y : ℝ, Real.exp (-(1 / 2) * |y| ^ p)) *
          Real.exp (C₁ * s ^ q) := by
      rw [integral_law_eq (by linarith)]
      simp only [smul_eq_mul, ← Real.exp_add]
      calc (∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * ∫ x : ℝ, Real.exp (-|x| ^ p + s * x)
          ≤ (∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ *
              ∫ x : ℝ, Real.exp (C₁ * s ^ q) * Real.exp (-(1 / 2) * |x| ^ p) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZpos.le)
            refine integral_mono (integrable_exp_neg_abs_rpow_add_mul hp s)
              (hhalf_int.const_mul _) fun x => ?_
            rw [← Real.exp_add]
            have := hpwd s x
            rw [abs_of_nonneg hs] at this
            exact Real.exp_le_exp.mpr (by linarith)
        _ = ((∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * ∫ y : ℝ, Real.exp (-(1 / 2) * |y| ^ p)) *
              Real.exp (C₁ * s ^ q) := by
            rw [integral_const_mul]
            ring
    have hMpos : 0 < ∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p) := by
      rw [integral_law_eq (by linarith)]
      simp only [smul_eq_mul, ← Real.exp_add]
      refine mul_pos (inv_pos.mpr hZpos) ?_
      have hc : Continuous (fun x : ℝ => Real.exp (-|x| ^ p + s * x)) :=
        Real.continuous_exp.comp
          ((continuous_abs_rpow (by linarith)).neg.add (continuous_const.mul continuous_id))
      exact integral_pos_of_integrable_nonneg_nonzero (x := 0) hc
        (integrable_exp_neg_abs_rpow_add_mul hp s) (fun _ => (Real.exp_pos _).le)
        (Real.exp_pos _).ne'
    calc Real.log (∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p))
        ≤ Real.log (((∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ *
            ∫ y : ℝ, Real.exp (-(1 / 2) * |y| ^ p)) * Real.exp (C₁ * s ^ q)) :=
          Real.log_le_log hMpos hbound
      _ = C₁ * s ^ q + Real.log ((∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ *
            ∫ y : ℝ, Real.exp (-(1 / 2) * |y| ^ p)) := by
          rw [Real.log_mul (mul_pos (inv_pos.mpr hZpos) hZ2pos).ne' (Real.exp_pos _).ne',
            Real.log_exp, add_comm]

lemma mgf_lower {p : ℝ} (hp : 1 < p) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ s : ℝ, p ≤ s →
      c₁ * s ^ (p / (p - 1)) - C₁ ≤
        Real.log (∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p)) := by
  let q : ℝ := p / (p - 1)
  let c₁ : ℝ := (1 - 1 / p) / 2 * (1 / p) ^ (1 / (p - 1))
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    have : 0 < 1 - 1 / p := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hp
    positivity
  have hZpos : 0 < ∫ y : ℝ, Real.exp (-|y| ^ p) := integral_exp_neg_abs_rpow_pos (by linarith)
  refine ⟨c₁, Real.log (2 * ∫ y : ℝ, Real.exp (-|y| ^ p)), hc₁, fun s hs => ?_⟩
  let x₀ : ℝ := (s / p) ^ (1 / (p - 1))
  have hx₀_ge : 1 ≤ x₀ := Real.one_le_rpow ((one_le_div (by linarith)).mpr hs)
    (div_nonneg zero_le_one (by linarith))
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge
  have hx₀_pow : x₀ ^ (p - 1) = s / p := by
    dsimp [x₀]
    rw [← Real.rpow_mul (div_nonneg (by linarith) (by linarith)),
      one_div_mul_cancel (by linarith), Real.rpow_one]
  have hsq_eq : (1 - 1 / p) * s * (x₀ / 2) = c₁ * s ^ q := by
    dsimp [c₁, x₀, q]
    rw [div_eq_mul_inv s p, Real.mul_rpow (by linarith) (inv_nonneg.mpr (by linarith))]
    have hpow : s * s ^ (1 / (p - 1)) = s ^ (p / (p - 1)) := by
      rw [← Real.rpow_one_add' (by linarith : 0 ≤ s) (by
        have : 0 < 1 / (p - 1) := div_pos one_pos (by linarith)
        linarith)]
      congr 1
      have hp1 : p - 1 ≠ 0 := by linarith
      field_simp [hp1]
      ring
    rw [one_div p]
    calc (1 - p⁻¹) * s * (s ^ (1 / (p - 1)) * p⁻¹ ^ (1 / (p - 1)) / 2)
        = (1 - p⁻¹) / 2 * p⁻¹ ^ (1 / (p - 1)) * (s * s ^ (1 / (p - 1))) := by ring
      _ = (1 - p⁻¹) / 2 * p⁻¹ ^ (1 / (p - 1)) * s ^ (p / (p - 1)) := by rw [hpow]
  have hpoint : ∀ x ∈ Icc (x₀ / 2) x₀, c₁ * s ^ q ≤ s * x - |x| ^ p := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    rw [abs_of_nonneg hx0]
    have hxp : x ^ p ≤ (s / p) * x := by
      have h1 : x ^ (p - 1) ≤ x₀ ^ (p - 1) :=
        Real.rpow_le_rpow hx0 hx.2 (by linarith)
      rw [hx₀_pow] at h1
      have h2 : x ^ p = x ^ (p - 1) * x := by
        rw [mul_comm, ← Real.rpow_one_add' hx0 (by linarith)]
        congr 1
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 hx0
    have h3 : (1 - 1 / p) * s * x ≤ s * x - x ^ p := by
      have : (s / p) * x = (1 / p) * s * x := by ring
      linarith
    have h4 : (1 - 1 / p) * s * (x₀ / 2) ≤ (1 - 1 / p) * s * x := by
      have h1p0 : 0 < 1 - 1 / p := by rw [sub_pos, div_lt_one (by linarith)]; exact hp
      have h1p : 0 ≤ (1 - 1 / p) * s := mul_nonneg h1p0.le (by linarith)
      exact mul_le_mul_of_nonneg_left hx.1 h1p
    linarith
  have hint_vol : Integrable (fun x : ℝ => Real.exp (-|x| ^ p + s * x)) volume :=
    integrable_exp_neg_abs_rpow_add_mul hp s
  have hlower : (2 * ∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * Real.exp (c₁ * s ^ q) ≤
      ∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p) := by
    rw [integral_law_eq (by linarith)]
    simp only [smul_eq_mul, ← Real.exp_add]
    have hIcc : (1 / 2) * Real.exp (c₁ * s ^ q) ≤
        ∫ x : ℝ, Real.exp (-|x| ^ p + s * x) := by
      calc (1 / 2) * Real.exp (c₁ * s ^ q)
          ≤ (x₀ / 2) * Real.exp (c₁ * s ^ q) := by gcongr
        _ = ∫ _ in Icc (x₀ / 2) x₀, Real.exp (c₁ * s ^ q) := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            congr 1
            ring
        _ ≤ ∫ x in Icc (x₀ / 2) x₀, Real.exp (-|x| ^ p + s * x) := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) hint_vol.integrableOn
              measurableSet_Icc fun x hx => ?_
            exact Real.exp_le_exp.mpr (by linarith [hpoint x hx])
        _ ≤ ∫ x : ℝ, Real.exp (-|x| ^ p + s * x) :=
            setIntegral_le_integral hint_vol (ae_of_all _ fun _ => (Real.exp_pos _).le)
    calc (2 * ∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * Real.exp (c₁ * s ^ q)
        = (∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * ((1 / 2) * Real.exp (c₁ * s ^ q)) := by ring
      _ ≤ (∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * ∫ x : ℝ, Real.exp (-|x| ^ p + s * x) :=
          mul_le_mul_of_nonneg_left hIcc (inv_nonneg.mpr hZpos.le)
  have hpos_lhs : 0 < (2 * ∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * Real.exp (c₁ * s ^ q) := by
    positivity
  calc c₁ * s ^ q - Real.log (2 * ∫ y : ℝ, Real.exp (-|y| ^ p))
      = Real.log ((2 * ∫ y : ℝ, Real.exp (-|y| ^ p))⁻¹ * Real.exp (c₁ * s ^ q)) := by
        rw [Real.log_mul (inv_ne_zero (mul_pos two_pos hZpos).ne') (Real.exp_pos _).ne',
          Real.log_inv, Real.log_exp]
        ring
    _ ≤ Real.log (∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p)) :=
        Real.log_le_log hpos_lhs hlower

lemma log_mgf_one_pos {p : ℝ} (hp : 1 < p) :
    0 < Real.log (∫ x : ℝ, Real.exp (1 * x) ∂(OMA.S_mo_166272.law p)) := by
  obtain ⟨_, _, _, hint, _⟩ := mgf_integrable_and_upper hp
  have : IsProbabilityMeasure (OMA.S_mo_166272.law p) := isProbabilityMeasure_law (by linarith)
  have hsym : ∫ x : ℝ, Real.exp (-x) ∂(OMA.S_mo_166272.law p) =
      ∫ x : ℝ, Real.exp x ∂(OMA.S_mo_166272.law p) := by
    conv_rhs => rw [← law_map_neg (by linarith : 0 < p)]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hcosh_int : Integrable (fun x : ℝ => Real.cosh x) (OMA.S_mo_166272.law p) := by
    have h1 : Integrable (fun x : ℝ => Real.exp x) (OMA.S_mo_166272.law p) := by
      simpa using hint 1
    have h2 : Integrable (fun x : ℝ => Real.exp (-x)) (OMA.S_mo_166272.law p) := by
      simpa using hint (-1)
    exact ((h1.add h2).div_const 2).congr (ae_of_all _ fun x => (Real.cosh_eq x).symm)
  have hM_eq : ∫ x : ℝ, Real.exp (1 * x) ∂(OMA.S_mo_166272.law p) =
      ∫ x : ℝ, Real.cosh x ∂(OMA.S_mo_166272.law p) := by
    simp only [one_mul, Real.cosh_eq]
    rw [integral_div, integral_add (by simpa using hint 1) (by simpa using hint (-1)), hsym]
    ring
  rw [hM_eq]
  refine Real.log_pos ?_
  have hsub : 0 < ∫ x : ℝ, (Real.cosh x - 1) ∂(OMA.S_mo_166272.law p) := by
    rw [integral_law_eq (by linarith)]
    simp only [smul_eq_mul]
    refine mul_pos (inv_pos.mpr (integral_exp_neg_abs_rpow_pos (by linarith))) ?_
    have hint_sub : Integrable (fun x : ℝ => Real.exp (-|x| ^ p) * (Real.cosh x - 1)) volume := by
      have h1 := integrable_exp_neg_abs_rpow_add_mul hp 1
      have h2 := integrable_exp_neg_abs_rpow_add_mul hp (-1)
      have h3 := integrable_exp_neg_abs_rpow (by linarith : 0 < p)
      refine (((h1.add h2).div_const 2).sub h3).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply, Pi.add_apply, Real.cosh_eq, Real.exp_add]
      ring_nf
    have hc_sub : Continuous (fun x : ℝ => Real.exp (-|x| ^ p) * (Real.cosh x - 1)) :=
      (Real.continuous_exp.comp (continuous_abs_rpow (by linarith)).neg).mul
        (Real.continuous_cosh.sub continuous_const)
    refine integral_pos_of_integrable_nonneg_nonzero (x := 1) hc_sub hint_sub
      (fun x => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_cosh x))) ?_
    have hlt : (1 : ℝ) < Real.cosh 1 := by linarith [half_sq_le_cosh_sub_one 1]
    exact (mul_pos (Real.exp_pos _) (sub_pos.mpr hlt)).ne'
  rw [integral_sub hcosh_int (integrable_const 1), integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at hsub
  linarith

lemma symmetrized_cosh_integral {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 0 < n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsum : (Measure.pi (fun _ : Fin n => ν)).map (fun x => ∑ i, x i) = OMA.S_mo_166272.law p) :
    let σ := (ν.prod ν).map (fun z : ℝ × ℝ => z.1 - z.2)
    IsProbabilityMeasure σ ∧
    (∀ s : ℝ, Integrable (fun u : ℝ => Real.cosh (s * u) - 1) σ) ∧
    (∀ s : ℝ, ∫ u : ℝ, (Real.cosh (s * u) - 1) ∂σ =
      (∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p)) ^ (2 / (n : ℝ)) - 1) := by
  intro σ
  have : IsProbabilityMeasure (OMA.S_mo_166272.law p) := isProbabilityMeasure_law (by linarith)
  have : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map (by fun_prop)
  obtain ⟨_, _, _, hint_law, _⟩ := mgf_integrable_and_upper hp
  have hν_mgf : ∀ s : ℝ,
      Integrable (fun x : ℝ => Real.exp (s * x)) ν ∧
      ∫ x : ℝ, Real.exp (s * x) ∂ν =
        (∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p)) ^ ((1 : ℝ) / n) := by
    intro s
    let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (s * x))
    have hf_meas : Measurable f := by dsimp [f]; fun_prop
    have hlint : ∫⁻ y, f y ∂(OMA.S_mo_166272.law p) = (∫⁻ y, f y ∂ν) ^ n := by
      rw [← hsum, lintegral_map hf_meas (by fun_prop)]
      have hprod : (fun x : Fin n → ℝ => f (∑ i, x i)) = fun x => ∏ i, f (x i) := by
        ext x
        dsimp [f]
        rw [Finset.mul_sum, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      rw [hprod, lintegral_fin_nat_prod_eq_pow hf_meas]
    have hlaw_lt : ∫⁻ y, f y ∂(OMA.S_mo_166272.law p) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_law s)
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    have hν_lt : ∫⁻ y, f y ∂ν < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_pow hn.ne'] at hlint
      exact hlaw_lt.ne hlint
    have hint_ν : Integrable (fun x : ℝ => Real.exp (s * x)) ν := by
      refine ⟨(by fun_prop : Measurable fun x => Real.exp (s * x)).aestronglyMeasurable, ?_⟩
      simpa [HasFiniteIntegral, f, Real.enorm_eq_ofReal (Real.exp_pos _).le] using hν_lt
    refine ⟨hint_ν, ?_⟩
    have hpow : (∫ x : ℝ, Real.exp (s * x) ∂ν) ^ n =
        ∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_law s)
        (ae_of_all _ fun _ => (Real.exp_pos _).le),
        ← ofReal_integral_eq_lintegral_ofReal hint_ν
        (ae_of_all _ fun _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_pow (integral_nonneg fun _ => (Real.exp_pos _).le)] at hlint
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)
        (pow_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) n)).mp hlint |>.symm
    have hν_nonneg : 0 ≤ ∫ x : ℝ, Real.exp (s * x) ∂ν :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    rw [← hpow, ← Real.rpow_natCast, ← Real.rpow_mul hν_nonneg,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
  have hσ_exp : ∀ s : ℝ,
      Integrable (fun u : ℝ => Real.exp (s * u)) σ ∧
      ∫ u : ℝ, Real.exp (s * u) ∂σ =
        (∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p)) ^ (2 / (n : ℝ)) := by
    intro s
    have h1 := (hν_mgf s).1
    have h2 := (hν_mgf (-s)).1
    have hprod_int : Integrable (fun z : ℝ × ℝ => Real.exp (s * (z.1 - z.2))) (ν.prod ν) := by
      have hmul := Integrable.mul_prod h1 h2
      refine hmul.congr (ae_of_all _ fun z => ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
    have hint_σ : Integrable (fun u : ℝ => Real.exp (s * u)) σ :=
      (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hprod_int
    refine ⟨hint_σ, ?_⟩
    rw [integral_map (by fun_prop) (by fun_prop)]
    have heq : (fun z : ℝ × ℝ => Real.exp (s * (z.1 - z.2))) =
        fun z => Real.exp (s * z.1) * Real.exp ((-s) * z.2) := by
      ext z
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq, integral_prod_mul (f := fun x => Real.exp (s * x))
      (g := fun y => Real.exp ((-s) * y)), (hν_mgf s).2, (hν_mgf (-s)).2]
    have hsym : ∫ x : ℝ, Real.exp (-s * x) ∂(OMA.S_mo_166272.law p) =
        ∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p) := by
      conv_rhs => rw [← law_map_neg (by linarith : 0 < p)]
      rw [integral_map (by fun_prop) (by fun_prop)]
      congr 1
      ext x
      ring_nf
    rw [hsym, ← Real.rpow_add' (integral_nonneg fun _ => (Real.exp_pos _).le) (by positivity)]
    congr 1
    ring
  refine ⟨inferInstance, fun s => ?_, fun s => ?_⟩
  · have h1 := (hσ_exp s).1
    have h2 : Integrable (fun u : ℝ => Real.exp (-(s * u))) σ := by
      simpa [neg_mul] using (hσ_exp (-s)).1
    have hcosh : Integrable (fun u : ℝ => Real.cosh (s * u)) σ :=
      ((h1.add h2).div_const 2).congr (ae_of_all _ fun u => (Real.cosh_eq _).symm)
    exact hcosh.sub (integrable_const 1)
  · have h1 := (hσ_exp s).1
    have h2 : Integrable (fun u : ℝ => Real.exp (-(s * u))) σ := by
      simpa [neg_mul] using (hσ_exp (-s)).1
    have hcosh : Integrable (fun u : ℝ => Real.cosh (s * u)) σ :=
      ((h1.add h2).div_const 2).congr (ae_of_all _ fun u => (Real.cosh_eq _).symm)
    rw [integral_sub hcosh (integrable_const 1), integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
    have hsym_σ : ∫ u : ℝ, Real.exp (-(s * u)) ∂σ = ∫ u : ℝ, Real.exp (s * u) ∂σ := by
      have h1' : ∫ u : ℝ, Real.exp (-(s * u)) ∂σ = ∫ u : ℝ, Real.exp ((-s) * u) ∂σ := by
        congr 1; ext u; ring_nf
      rw [h1', (hσ_exp (-s)).2, (hσ_exp s).2]
      congr 1
      conv_rhs => rw [← law_map_neg (by linarith : 0 < p)]
      rw [integral_map (by fun_prop) (by fun_prop)]
      congr 1; ext x; ring_nf
    have hc_eq : ∫ u : ℝ, Real.cosh (s * u) ∂σ = ∫ u : ℝ, Real.exp (s * u) ∂σ := by
      simp_rw [Real.cosh_eq]
      rw [integral_div, integral_add h1 h2, hsym_σ]
      ring
    rw [hc_eq, (hσ_exp s).2]

lemma not_infinitelyDivisible_of_one_lt_ne_two {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ¬ OMA.S_mo_166272.infinitelyDivisible (OMA.S_mo_166272.law p) := by
  intro hID
  let M : ℝ → ℝ := fun s => ∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p)
  have hMpos : ∀ s : ℝ, 0 < M s := by
    intro s
    rw [show M s = ∫ x : ℝ, Real.exp (s * x) ∂(OMA.S_mo_166272.law p) from rfl,
      integral_law_eq (by linarith)]
    simp only [smul_eq_mul, ← Real.exp_add]
    refine mul_pos (inv_pos.mpr (integral_exp_neg_abs_rpow_pos (by linarith))) ?_
    have hc : Continuous (fun x : ℝ => Real.exp (-|x| ^ p + s * x)) :=
      Real.continuous_exp.comp
        ((continuous_abs_rpow (by linarith)).neg.add (continuous_const.mul continuous_id))
    exact integral_pos_of_integrable_nonneg_nonzero (x := 0) hc
      (integrable_exp_neg_abs_rpow_add_mul hp s) (fun _ => (Real.exp_pos _).le)
      (Real.exp_pos _).ne'
  have hσ_exists : ∀ n : ℕ, 0 < n →
      ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧
        (∀ s : ℝ, Integrable (fun u : ℝ => Real.cosh (s * u) - 1) σ) ∧
        (∀ s : ℝ, ∫ u : ℝ, (Real.cosh (s * u) - 1) ∂σ = M s ^ (2 / (n : ℝ)) - 1) := by
    intro n hn
    obtain ⟨ν, hνprob, hνsum⟩ := hID.2 n hn
    exact ⟨(ν.prod ν).map (fun z : ℝ × ℝ => z.1 - z.2),
      symmetrized_cosh_integral hp hn hνsum⟩
  choose σ hσ_prob hσ_int hσ_eq using fun n : ℕ => hσ_exists (n + 1) (Nat.succ_pos n)
  let I : ℕ → ℝ → ℝ := fun n s => ((n + 1 : ℕ) : ℝ) * ∫ u : ℝ, (Real.cosh (s * u) - 1) ∂(σ n)
  have hI_lim : ∀ s : ℝ, Tendsto (fun n : ℕ => I n s) atTop (𝓝 (2 * Real.log (M s))) := by
    intro s
    have h1 := (tendsto_nat_mul_rpow_two_div_sub_one (hMpos s)).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun n => ?_
    dsimp [I, Function.comp_def]
    rw [hσ_eq n s]
  obtain ⟨C₁, C₂, hC₁, _, hupper⟩ := mgf_integrable_and_upper hp
  let q : ℝ := p / (p - 1)
  rcases lt_or_gt_of_ne hp2 with hlt2 | hgt2
  · -- Case 1 < p < 2, so q > 2
    have hq2 : 2 < q := by
      dsimp [q]
      rw [lt_div_iff₀ (by linarith)]
      linarith
    let T : ℕ → ℝ → ℝ := fun n δ =>
      ((n + 1 : ℕ) : ℝ) * ∫ u in {u : ℝ | δ < |u|}, (Real.cosh u - 1) ∂(σ n)
    have hT_nonneg : ∀ n δ, 0 ≤ T n δ := fun n δ =>
      mul_nonneg (Nat.cast_nonneg _)
        (setIntegral_nonneg (measurableSet_lt measurable_const measurable_abs)
          fun u _ => sub_nonneg.mpr (Real.one_le_cosh u))
    by_cases htail : ∃ δ : ℝ, 0 < δ ∧ ¬ Tendsto (fun n => T n δ) atTop (𝓝 0)
    · -- Subcase 1: non-vanishing tail implies exponential growth of log M(s)
      obtain ⟨δ, hδ, hnot⟩ := htail
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨c, hc, hfreq⟩ := hnot
      have hfreq' : ∃ᶠ n in atTop, c ≤ T n δ := by
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨n, hn, hdist⟩ := hfreq N
        refine ⟨n, hn, ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hT_nonneg n δ)] at hdist
        exact hdist
      have hexp : ∀ s : ℝ, max (2 / δ) 2 ≤ s →
          (c / 2) * Real.exp ((s - 1) * δ) ≤ 2 * Real.log (M s) := by
        intro s hs
        have hs2 : 2 ≤ s := le_trans (le_max_right _ _) hs
        have hsδ : 2 / δ ≤ s := le_trans (le_max_left _ _) hs
        have hfreq_I : ∃ᶠ n in atTop, (c / 2) * Real.exp ((s - 1) * δ) ≤ I n s := by
          refine hfreq'.mono fun n hn => ?_
          have hint_s : Integrable (fun u : ℝ => Real.cosh (s * u) - 1) (σ n) := hσ_int n s
          have hint_1 : Integrable (fun u : ℝ => Real.cosh u - 1) (σ n) := by
            simpa using hσ_int n 1
          have hmeas : MeasurableSet {u : ℝ | δ < |u|} :=
            measurableSet_lt measurable_const measurable_abs
          have hset : (1 / 2) * Real.exp ((s - 1) * δ) * T n δ ≤ I n s := by
            dsimp [T, I]
            rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            calc (1 / 2) * Real.exp ((s - 1) * δ) *
                  ∫ u in {u : ℝ | δ < |u|}, (Real.cosh u - 1) ∂(σ n)
                = ∫ u in {u : ℝ | δ < |u|},
                    ((1 / 2) * Real.exp ((s - 1) * δ) * (Real.cosh u - 1)) ∂(σ n) := by
                  rw [integral_const_mul]
              _ ≤ ∫ u in {u : ℝ | δ < |u|}, (Real.cosh (s * u) - 1) ∂(σ n) := by
                  refine setIntegral_mono_on (hint_1.integrableOn.const_mul _)
                    hint_s.integrableOn hmeas fun u hu => ?_
                  have huδ : δ < |u| := hu
                  have hsu2 : 2 ≤ s * |u| := by
                    calc (2 : ℝ) = (2 / δ) * δ := by field_simp [hδ.ne']
                      _ ≤ s * |u| := mul_le_mul hsδ huδ.le hδ.le (by linarith)
                  have hA : Real.exp (s * |u|) / 4 ≤ Real.cosh (s * u) - 1 := by
                    rw [← cosh_mul_abs]
                    exact quarter_exp_le_cosh_sub_one hsu2
                  have hB : Real.cosh u - 1 ≤ Real.exp |u| / 2 := by
                    simpa [Real.cosh_abs] using cosh_sub_one_le_half_exp (abs_nonneg u)
                  have hC : Real.exp ((s - 1) * δ) ≤ Real.exp ((s - 1) * |u|) :=
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huδ.le (by linarith))
                  calc (1 / 2) * Real.exp ((s - 1) * δ) * (Real.cosh u - 1)
                      ≤ (1 / 2) * Real.exp ((s - 1) * |u|) * (Real.exp |u| / 2) := by
                        gcongr
                        exact sub_nonneg.mpr (Real.one_le_cosh u)
                    _ = Real.exp (s * |u|) / 4 := by
                        rw [show (1 / 2 : ℝ) * Real.exp ((s - 1) * |u|) * (Real.exp |u| / 2) =
                            (Real.exp ((s - 1) * |u|) * Real.exp |u|) / 4 by ring,
                          ← Real.exp_add]
                        congr 2
                        ring
                    _ ≤ Real.cosh (s * u) - 1 := hA
              _ ≤ ∫ u : ℝ, (Real.cosh (s * u) - 1) ∂(σ n) :=
                  setIntegral_le_integral hint_s
                    (ae_of_all _ fun _ => sub_nonneg.mpr (Real.one_le_cosh _))
          calc (c / 2) * Real.exp ((s - 1) * δ)
              = (1 / 2) * Real.exp ((s - 1) * δ) * c := by ring
            _ ≤ (1 / 2) * Real.exp ((s - 1) * δ) * T n δ := by gcongr
            _ ≤ I n s := hset
        by_contra hlt
        push Not at hlt
        obtain ⟨n, hn1, hn2⟩ :=
          (hfreq_I.and_eventually ((hI_lim s).eventually (eventually_lt_nhds hlt))).exists
        linarith
      -- Exponential beats s^q
      have hcontra : Tendsto (fun s : ℝ =>
          (c / 2) * Real.exp ((s - 1) * δ) - 2 * (C₁ * s ^ q + C₂)) atTop atTop := by
        have hdom : Tendsto (fun s : ℝ => s ^ q / Real.exp (δ * s)) atTop (𝓝 0) := by
          have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (Nat.ceil q)
          have h2 : Tendsto (fun s : ℝ => (δ * s) ^ (Nat.ceil q) * Real.exp (-(δ * s)))
              atTop (𝓝 0) :=
            h1.comp (tendsto_id.const_mul_atTop hδ)
          refine squeeze_zero' ?_ ?_ (by simpa using h2.const_mul (δ ^ (Nat.ceil q))⁻¹)
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
            exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
            rw [div_eq_mul_inv, ← Real.exp_neg]
            have hle : s ^ q ≤ s ^ (Nat.ceil q) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hs (Nat.le_ceil q)
            calc s ^ q * Real.exp (-(δ * s))
                ≤ s ^ (Nat.ceil q) * Real.exp (-(δ * s)) := by gcongr
              _ = (δ ^ (Nat.ceil q))⁻¹ * ((δ * s) ^ (Nat.ceil q) * Real.exp (-(δ * s))) := by
                  rw [mul_pow]
                  field_simp [hδ.ne']
        have hinv_exp : Tendsto (fun s : ℝ => Real.exp (-(δ * s))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
        have hcoeff : Tendsto (fun s : ℝ =>
            (c / 2) * Real.exp (-δ) - 2 * C₁ * (s ^ q / Real.exp (δ * s)) -
              2 * C₂ * Real.exp (-(δ * s))) atTop (𝓝 ((c / 2) * Real.exp (-δ))) := by
          simpa using ((tendsto_const_nhds.sub (hdom.const_mul (2 * C₁))).sub
            (hinv_exp.const_mul (2 * C₂)))
        have hexp_top : Tendsto (fun s : ℝ => Real.exp (δ * s)) atTop atTop :=
          Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ)
        have hmul := Tendsto.pos_mul_atTop (by positivity : 0 < (c / 2) * Real.exp (-δ))
          hcoeff hexp_top
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with s _
        have h1 : Real.exp ((s - 1) * δ) = Real.exp (-δ) * Real.exp (δ * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h2 : Real.exp (-(δ * s)) * Real.exp (δ * s) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [h1, sub_mul, sub_mul, mul_assoc (2 * C₁),
          div_mul_cancel₀ _ (Real.exp_pos (δ * s)).ne', mul_assoc (2 * C₂), h2, mul_one]
        ring
      obtain ⟨s, hs1, hs2⟩ := ((eventually_ge_atTop (max (2 / δ) 2)).and
        (hcontra.eventually (eventually_gt_atTop 0))).exists
      have hA := hexp s hs1
      have hB := hupper s (by linarith [le_max_right (2 / δ) 2])
      linarith
    · -- Subcase 2: T n δ → 0 for all δ > 0 implies 2 log M(s) ≤ s^2 (2 log M(1))
      push Not at htail
      have hquad : ∀ s : ℝ, 1 ≤ s → 2 * Real.log (M s) ≤ s ^ 2 * (2 * Real.log (M 1)) := by
        intro s hs
        have hδ_bound : ∀ δ : ℝ, 0 < δ →
            2 * Real.log (M s) ≤ s ^ 2 * Real.cosh (s * δ) * (2 * Real.log (M 1)) := by
          intro δ hδ
          have hR_bound : ∀ R : ℝ, max 2 δ ≤ R →
              2 * Real.log (M s) ≤
                s ^ 2 * Real.cosh (s * δ) * (2 * Real.log (M 1)) +
                  2 * Real.exp (-R) * (2 * Real.log (M (s + 1))) := by
            intro R hR
            have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
            have hstep : ∀ n : ℕ,
                I n s ≤ s ^ 2 * Real.cosh (s * δ) * I n 1 +
                  s ^ 2 * Real.cosh (s * R) * T n δ +
                  2 * Real.exp (-R) * I n (s + 1) := by
              intro n
              have hint_s : Integrable (fun u : ℝ => Real.cosh (s * u) - 1) (σ n) := hσ_int n s
              have hint_1 : Integrable (fun u : ℝ => Real.cosh u - 1) (σ n) := by
                simpa using hσ_int n 1
              have hint_s1 : Integrable (fun u : ℝ => Real.cosh ((s + 1) * u) - 1) (σ n) :=
                hσ_int n (s + 1)
              let S1 : Set ℝ := {u : ℝ | |u| ≤ δ}
              let S2 : Set ℝ := {u : ℝ | δ < |u| ∧ |u| ≤ R}
              let S3 : Set ℝ := {u : ℝ | R < |u|}
              have hS1 : MeasurableSet S1 := measurableSet_le measurable_abs measurable_const
              have hS2 : MeasurableSet S2 :=
                (measurableSet_lt measurable_const measurable_abs).inter
                  (measurableSet_le measurable_abs measurable_const)
              have hS3 : MeasurableSet S3 := measurableSet_lt measurable_const measurable_abs
              have hsplit : ∫ u, (Real.cosh (s * u) - 1) ∂(σ n) =
                  (∫ u in S1, (Real.cosh (s * u) - 1) ∂(σ n)) +
                  (∫ u in S2, (Real.cosh (s * u) - 1) ∂(σ n)) +
                  (∫ u in S3, (Real.cosh (s * u) - 1) ∂(σ n)) := by
                have hU12 : S1 ∪ S2 = {u : ℝ | |u| ≤ R} := by
                  ext u; simp only [S1, S2, mem_union, mem_ofPred_eq]; constructor
                  · rintro (h | ⟨_, h⟩); linarith [le_trans (le_max_right 2 δ) hR]; exact h
                  · intro h; by_cases h' : |u| ≤ δ; exact Or.inl h'; exact Or.inr ⟨lt_of_not_ge h', h⟩
                have hdis12 : Disjoint S1 S2 := by
                  rw [Set.disjoint_iff]; intro u ⟨h1, h2⟩; exact not_lt.mpr h1 h2.1
                have hU123 : (S1 ∪ S2) ∪ S3 = univ := by
                  ext u; rw [hU12]; simp only [S3, mem_union, mem_ofPred_eq, mem_univ, iff_true]
                  exact le_or_gt |u| R
                have hdis123 : Disjoint (S1 ∪ S2) S3 := by
                  rw [hU12, Set.disjoint_iff]; intro u ⟨h1, h2⟩
                  exact not_lt.mpr (show |u| ≤ R from h1) (show R < |u| from h2)
                rw [← setIntegral_univ, ← hU123,
                  setIntegral_union hdis123 hS3 (hint_s.integrableOn) (hint_s.integrableOn),
                  setIntegral_union hdis12 hS2 (hint_s.integrableOn) (hint_s.integrableOn)]
              have hB1 : ∫ u in S1, (Real.cosh (s * u) - 1) ∂(σ n) ≤
                  s ^ 2 * Real.cosh (s * δ) * ∫ u, (Real.cosh (1 * u) - 1) ∂(σ n) := by
                calc ∫ u in S1, (Real.cosh (s * u) - 1) ∂(σ n)
                    ≤ ∫ u in S1, (s ^ 2 * Real.cosh (s * δ) * (Real.cosh u - 1)) ∂(σ n) := by
                      refine setIntegral_mono_on hint_s.integrableOn
                        (hint_1.integrableOn.const_mul _) hS1 fun u hu =>
                        cosh_sub_one_le_sq_mul_cosh_mul (by linarith) hu
                  _ = s ^ 2 * Real.cosh (s * δ) * ∫ u in S1, (Real.cosh u - 1) ∂(σ n) :=
                      integral_const_mul _ _
                  _ ≤ s ^ 2 * Real.cosh (s * δ) * ∫ u, (Real.cosh (1 * u) - 1) ∂(σ n) := by
                      refine mul_le_mul_of_nonneg_left ?_
                        (mul_nonneg (sq_nonneg s) (Real.cosh_pos _).le)
                      simpa using setIntegral_le_integral hint_1
                        (ae_of_all _ fun _ => sub_nonneg.mpr (Real.one_le_cosh _))
              have hB2 : ∫ u in S2, (Real.cosh (s * u) - 1) ∂(σ n) ≤
                  s ^ 2 * Real.cosh (s * R) *
                    ∫ u in {u : ℝ | δ < |u|}, (Real.cosh u - 1) ∂(σ n) := by
                calc ∫ u in S2, (Real.cosh (s * u) - 1) ∂(σ n)
                    ≤ ∫ u in S2, (s ^ 2 * Real.cosh (s * R) * (Real.cosh u - 1)) ∂(σ n) := by
                      refine setIntegral_mono_on hint_s.integrableOn
                        (hint_1.integrableOn.const_mul _) hS2 fun u hu =>
                        cosh_sub_one_le_sq_mul_cosh_mul (by linarith) hu.2
                  _ = s ^ 2 * Real.cosh (s * R) * ∫ u in S2, (Real.cosh u - 1) ∂(σ n) :=
                      integral_const_mul _ _
                  _ ≤ s ^ 2 * Real.cosh (s * R) *
                        ∫ u in {u : ℝ | δ < |u|}, (Real.cosh u - 1) ∂(σ n) := by
                      refine mul_le_mul_of_nonneg_left ?_
                        (mul_nonneg (sq_nonneg s) (Real.cosh_pos _).le)
                      refine setIntegral_mono_set hint_1.integrableOn
                        (ae_of_all _ fun _ => sub_nonneg.mpr (Real.one_le_cosh _))
                        (Eventually.of_forall fun u (hu : u ∈ S2) => hu.1)
              have hB3 : ∫ u in S3, (Real.cosh (s * u) - 1) ∂(σ n) ≤
                  2 * Real.exp (-R) * ∫ u, (Real.cosh ((s + 1) * u) - 1) ∂(σ n) := by
                calc ∫ u in S3, (Real.cosh (s * u) - 1) ∂(σ n)
                    ≤ ∫ u in S3,
                        (2 * Real.exp (-R) * (Real.cosh ((s + 1) * u) - 1)) ∂(σ n) := by
                      refine setIntegral_mono_on hint_s.integrableOn
                        (hint_s1.integrableOn.const_mul _) hS3 fun u hu => ?_
                      have huR : R < |u| := hu
                      have hA : Real.cosh (s * u) - 1 ≤ Real.exp (s * |u|) / 2 := by
                        rw [← cosh_mul_abs]
                        exact cosh_sub_one_le_half_exp (mul_nonneg (by linarith) (abs_nonneg u))
                      have hB : Real.exp ((s + 1) * |u|) / 4 ≤ Real.cosh ((s + 1) * u) - 1 := by
                        have h4 : 2 ≤ (s + 1) * |u| := by nlinarith
                        rw [← cosh_mul_abs]
                        exact quarter_exp_le_cosh_sub_one h4
                      have hC : Real.exp (-|u|) ≤ Real.exp (-R) :=
                        Real.exp_le_exp.mpr (neg_le_neg huR.le)
                      calc Real.cosh (s * u) - 1
                          ≤ Real.exp (s * |u|) / 2 := hA
                        _ = 2 * Real.exp (-|u|) * (Real.exp ((s + 1) * |u|) / 4) := by
                            rw [show 2 * Real.exp (-|u|) * (Real.exp ((s + 1) * |u|) / 4) =
                                (Real.exp (-|u|) * Real.exp ((s + 1) * |u|)) / 2 by ring,
                              ← Real.exp_add]
                            congr 2; ring
                        _ ≤ 2 * Real.exp (-R) * (Real.cosh ((s + 1) * u) - 1) := by gcongr
                  _ = 2 * Real.exp (-R) * ∫ u in S3, (Real.cosh ((s + 1) * u) - 1) ∂(σ n) :=
                      integral_const_mul _ _
                  _ ≤ 2 * Real.exp (-R) * ∫ u, (Real.cosh ((s + 1) * u) - 1) ∂(σ n) := by
                      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                      exact setIntegral_le_integral hint_s1
                        (ae_of_all _ fun _ => sub_nonneg.mpr (Real.one_le_cosh _))
              dsimp [I, T]
              rw [hsplit]
              have hn0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
            have hrhs : Tendsto (fun n : ℕ =>
                s ^ 2 * Real.cosh (s * δ) * I n 1 +
                  s ^ 2 * Real.cosh (s * R) * T n δ +
                  2 * Real.exp (-R) * I n (s + 1)) atTop
                (𝓝 (s ^ 2 * Real.cosh (s * δ) * (2 * Real.log (M 1)) +
                  s ^ 2 * Real.cosh (s * R) * 0 +
                  2 * Real.exp (-R) * (2 * Real.log (M (s + 1))))) :=
              (((hI_lim 1).const_mul _).add ((htail δ hδ).const_mul _)).add
                ((hI_lim (s + 1)).const_mul _)
            simpa only [mul_zero, add_zero] using
              le_of_tendsto_of_tendsto (hI_lim s) hrhs (Eventually.of_forall hstep)
          have hRlim : Tendsto (fun R : ℝ =>
              s ^ 2 * Real.cosh (s * δ) * (2 * Real.log (M 1)) +
                2 * Real.exp (-R) * (2 * Real.log (M (s + 1)))) atTop
              (𝓝 (s ^ 2 * Real.cosh (s * δ) * (2 * Real.log (M 1)))) := by
            have h0 : Tendsto (fun R : ℝ =>
                2 * Real.exp (-R) * (2 * Real.log (M (s + 1)))) atTop (𝓝 0) := by
              simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).mul_const
                (2 * Real.log (M (s + 1)))
            simpa using tendsto_const_nhds.add h0
          exact ge_of_tendsto hRlim (by
            filter_upwards [eventually_ge_atTop (max 2 δ)] with R hR using hR_bound R hR)
        have hδlim : Tendsto (fun δ : ℝ =>
            s ^ 2 * Real.cosh (s * δ) * (2 * Real.log (M 1))) (𝓝[>] 0)
            (𝓝 (s ^ 2 * (2 * Real.log (M 1)))) := by
          have hc : ContinuousAt (fun δ : ℝ =>
              s ^ 2 * Real.cosh (s * δ) * (2 * Real.log (M 1))) 0 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact ge_of_tendsto hδlim (by
          filter_upwards [self_mem_nhdsWithin] with δ hδ using hδ_bound δ hδ)
      -- Now contradict mgf_lower since q > 2
      obtain ⟨c₁, K₁, hc₁, hlower⟩ := mgf_lower hp
      have hdiv : Tendsto (fun s : ℝ => (c₁ * s ^ q - K₁) / s ^ 2) atTop atTop := by
        have hpow : Tendsto (fun s : ℝ => c₁ * s ^ (q - 2)) atTop atTop :=
          (tendsto_rpow_atTop (by linarith : 0 < q - 2)).const_mul_atTop hc₁
        have hK : Tendsto (fun s : ℝ => K₁ / s ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
        have hsub := hpow.atTop_add hK.neg
        refine hsub.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [sub_div, sub_eq_add_neg, mul_div_assoc]
        congr 2
        rw [← Real.rpow_natCast s 2, ← Real.rpow_sub hs, sub_eq_add_neg]
        norm_num
      obtain ⟨s, hs1, hs2⟩ := ((eventually_ge_atTop (max p 1)).and
        (hdiv.eventually (eventually_gt_atTop (Real.log (M 1))))).exists
      have hsp : p ≤ s := le_trans (le_max_left _ _) hs1
      have hs1' : 1 ≤ s := le_trans (le_max_right _ _) hs1
      have hA := hquad s hs1'
      have hB := hlower s hsp
      have hC : Real.log (M 1) < (c₁ * s ^ q - K₁) / s ^ 2 := hs2
      rw [lt_div_iff₀ (by positivity)] at hC
      linarith
  · -- Case p > 2, so q < 2
    have hq2 : q < 2 := by
      dsimp [q]
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hquad_lower : ∀ s : ℝ, 1 ≤ s → s ^ 2 * (2 * Real.log (M 1)) ≤ 2 * Real.log (M s) := by
      intro s hs
      refine le_of_tendsto_of_tendsto ((hI_lim 1).const_mul (s ^ 2)) (hI_lim s)
        (Eventually.of_forall fun n => ?_)
      dsimp [I]
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← integral_const_mul]
      refine integral_mono ((hσ_int n 1).const_mul (s ^ 2)) (hσ_int n s) fun u => ?_
      simpa using cosh_sub_one_ge_sq_mul hs u
    have hdiv : Tendsto (fun s : ℝ => (C₁ * s ^ q + C₂) / s ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => C₁ * s ^ (q - 2)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - q)).const_mul C₁
      have h2 : Tendsto (fun s : ℝ => C₂ / s ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [add_div, mul_div_assoc]
      congr 2
      rw [← Real.rpow_natCast s 2, ← Real.rpow_sub hs]
      congr 1
    have hM1pos : 0 < Real.log (M 1) := log_mgf_one_pos hp
    obtain ⟨s, hs1, hs2⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hdiv.eventually (eventually_lt_nhds hM1pos))).exists
    have hA := hquad_lower s hs1
    have hB := hupper s (by linarith)
    have hC : (C₁ * s ^ q + C₂) / s ^ 2 < Real.log (M 1) := hs2
    rw [div_lt_iff₀ (by positivity)] at hC
    linarith

/-! ## Section 4: Lévy Continuity, Compound Poisson, and Steutel Theorem -/

lemma ae_pos_of_Iic_zero_eq_zero {μ : Measure ℝ} (h : μ (Iic 0) = 0) :
    ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff]
  have heq : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
  rw [heq]
  exact h

lemma ae_nonneg_of_Iio_zero_eq_zero {μ : Measure ℝ} (h : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  have heq : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rw [heq]
  exact h

def toProb (μ : Measure ℝ) [IsProbabilityMeasure μ] : ProbabilityMeasure ℝ :=
  ⟨μ, inferInstance⟩

lemma exists_probMeasure_of_tendsto_charFun
    {μ : ℕ → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    {f : ℝ → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ t : ℝ, Tendsto (fun k => charFun (μ k) t) atTop (𝓝 (f t))) :
    ∃ ν : ProbabilityMeasure ℝ,
      (∀ t : ℝ, charFun (ν : Measure ℝ) t = f t) ∧
      Tendsto (fun k => toProb (μ k)) atTop (𝓝 ν) := by
  have htight : IsTightMeasureSet (Set.range μ) :=
    isTightMeasureSet_of_tendsto_charFun hf h
  let P : ℕ → ProbabilityMeasure ℝ := fun k => toProb (μ k)
  have hS : {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ Set.range P} = Set.range μ := by
    ext m
    simp only [mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨P k, ⟨k, rfl⟩, rfl⟩
  have hcompact : IsCompact (closure (Set.range P)) :=
    isCompact_closure_of_isTightMeasureSet (hS.symm ▸ htight)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨ν, -, hν⟩ := hcompact.ultrafilter_le_nhds (U.map P)
    (le_trans (by simp [Ultrafilter.coe_map]) (monotone_principal subset_closure))
  have hchar : ∀ t : ℝ, charFun (ν : Measure ℝ) t = f t := by
    intro t
    have hν' : Tendsto P U (𝓝 ν) := hν
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hν'
    have h1 : Tendsto (fun k => charFun (μ k) t) U (𝓝 (charFun (ν : Measure ℝ) t)) := by
      simpa [P, toProb, charFun_eq_integral_innerProbChar] using
        hν' (BoundedContinuousFunction.innerProbChar t)
    have h2 : Tendsto (fun k => charFun (μ k) t) U (𝓝 (f t)) := (h t).mono_left hU
    exact tendsto_nhds_unique h1 h2
  refine ⟨ν, hchar, ?_⟩
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simpa [P, toProb, hchar t] using h t

noncomputable def piSum (k : ℕ) (η : Measure ℝ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin k => η)).map (fun x => ∑ i, x i)

lemma isProbabilityMeasure_piSum (k : ℕ) (η : Measure ℝ) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (piSum k η) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

noncomputable def compoundPoisson (Λ : ℝ) (η : Measure ℝ) : Measure ℝ :=
  Measure.sum (fun k : ℕ =>
    ENNReal.ofReal (Real.exp (-Λ) * Λ ^ k / k.factorial) • piSum k η)

lemma hasSum_poisson_weights (Λ : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-Λ) * Λ ^ k / k.factorial) 1 := by
  have h1 : HasSum (fun k : ℕ => Λ ^ k / (k.factorial : ℝ)) (Real.exp Λ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp Λ
  have h2 := h1.mul_left (Real.exp (-Λ))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  refine h2.congr_fun fun k => ?_
  ring

lemma isProbabilityMeasure_compoundPoisson {Λ : ℝ} (hΛ : 0 ≤ Λ) (η : Measure ℝ)
    [IsProbabilityMeasure η] :
    IsProbabilityMeasure (compoundPoisson Λ η) := by
  constructor
  unfold compoundPoisson
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ, (ENNReal.ofReal (Real.exp (-Λ) * Λ ^ k / k.factorial) • piSum k η) univ =
      ENNReal.ofReal (Real.exp (-Λ) * Λ ^ k / k.factorial) := by
    intro k
    have : IsProbabilityMeasure (piSum k η) := isProbabilityMeasure_piSum k η
    simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hasSum_poisson_weights Λ).summable,
    (hasSum_poisson_weights Λ).tsum_eq, ENNReal.ofReal_one]

lemma charFun_compoundPoisson {Λ : ℝ} (hΛ : 0 ≤ Λ) (η : Measure ℝ)
    [IsProbabilityMeasure η] (t : ℝ) :
    charFun (compoundPoisson Λ η) t = Complex.exp (↑Λ * (charFun η t - 1)) := by
  have : IsProbabilityMeasure (compoundPoisson Λ η) := isProbabilityMeasure_compoundPoisson hΛ η
  rw [charFun_apply_real]
  have hint : Integrable (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I))
      (compoundPoisson Λ η) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    have : (↑t * ↑x * Complex.I : ℂ) = ↑(t * x) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  unfold compoundPoisson
  rw [integral_sum_measure hint]
  have hterm : ∀ k : ℕ,
      ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) ∂
        (ENNReal.ofReal (Real.exp (-Λ) * Λ ^ k / k.factorial) • piSum k η) =
      Complex.exp (-(Λ : ℂ)) * ((Λ : ℂ) * charFun η t) ^ k / (k.factorial : ℂ) := by
    intro k
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    have hcf : ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) ∂(piSum k η) = (charFun η t) ^ k := by
      dsimp [piSum]
      simpa [charFun_apply_real] using charFun_pi_sum (n := k) η t
    rw [hcf, mul_pow]
    push_cast
    ring
  simp_rw [hterm]
  have hsum : HasSum (fun k : ℕ => ((Λ : ℂ) * charFun η t) ^ k / (k.factorial : ℂ))
      (Complex.exp ((Λ : ℂ) * charFun η t)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ((Λ : ℂ) * charFun η t)
  have hsum2 := hsum.mul_left (Complex.exp (-(Λ : ℂ)))
  have hcongr : (fun k : ℕ => Complex.exp (-(Λ : ℂ)) *
      (((Λ : ℂ) * charFun η t) ^ k / (k.factorial : ℂ))) =
      fun k : ℕ => Complex.exp (-(Λ : ℂ)) * ((Λ : ℂ) * charFun η t) ^ k / (k.factorial : ℂ) := by
    ext k; ring
  rw [hcongr] at hsum2
  rw [hsum2.tsum_eq, ← Complex.exp_add]
  congr 1
  ring

lemma measure_pi_eval_preimage_null {k : ℕ} {η : Measure ℝ} [IsProbabilityMeasure η]
    {s : Set ℝ} (hs : η s = 0) (i : Fin k) :
    (Measure.pi (fun _ : Fin k => η)) ((fun x : Fin k → ℝ => x i) ⁻¹' s) = 0 := by
  have heq : (fun x : Fin k → ℝ => x i) ⁻¹' s =
      Set.univ.pi (Function.update (fun _ : Fin k => (Set.univ : Set ℝ)) i s) := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst hj; simpa using hx
      · simp [hj]
    · intro hx
      simpa using hx i
  rw [heq, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hs])

lemma piSum_Iio_zero_eq_zero {k : ℕ} {η : Measure ℝ} [IsProbabilityMeasure η]
    (hη : η (Iio 0) = 0) :
    piSum k η (Iio 0) = 0 := by
  unfold piSum
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
  have hsub : (fun x : Fin k → ℝ => ∑ i, x i) ⁻¹' Iio 0 ⊆
      ⋃ i : Fin k, (fun x : Fin k → ℝ => x i) ⁻¹' Iio 0 := by
    intro x hx
    rw [mem_preimage, mem_Iio] at hx
    by_contra h
    simp only [mem_iUnion, mem_preimage, mem_Iio, not_exists, not_lt] at h
    have hsum : 0 ≤ ∑ i : Fin k, x i := Finset.sum_nonneg fun i _ => h i
    linarith
  exact measure_mono_null hsub (measure_iUnion_null fun i => measure_pi_eval_preimage_null hη i)

lemma compoundPoisson_Iio_zero_eq_zero {Λ : ℝ} {η : Measure ℝ} [IsProbabilityMeasure η]
    (hη : η (Iio 0) = 0) :
    compoundPoisson Λ η (Iio 0) = 0 := by
  unfold compoundPoisson
  rw [Measure.sum_apply _ measurableSet_Iio]
  simp [piSum_Iio_zero_eq_zero hη]

lemma laplace_compoundPoisson {Λ r : ℝ} (hΛ : 0 ≤ Λ) (hr : 0 ≤ r)
    {η : Measure ℝ} [IsProbabilityMeasure η] (hη : η (Iio 0) = 0) :
    ∫ x : ℝ, Real.exp (-r * max x 0) ∂(compoundPoisson Λ η) =
      Real.exp (Λ * ((∫ x : ℝ, Real.exp (-r * max x 0) ∂η) - 1)) := by
  have : IsProbabilityMeasure (compoundPoisson Λ η) := isProbabilityMeasure_compoundPoisson hΛ η
  have hbd : ∀ x : ℝ, ‖Real.exp (-r * max x 0)‖ ≤ 1 := by
    intro x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [le_max_right x 0]
  have hint : Integrable (fun x : ℝ => Real.exp (-r * max x 0)) (compoundPoisson Λ η) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ hbd)
  unfold compoundPoisson
  rw [integral_sum_measure hint]
  have hpi : ∀ k : ℕ, ∫ x : ℝ, Real.exp (-r * max x 0) ∂(piSum k η) =
      (∫ x : ℝ, Real.exp (-r * max x 0) ∂η) ^ k := by
    intro k
    unfold piSum
    rw [integral_map (by fun_prop) (by fun_prop)]
    have hae : ∀ᵐ x ∂(Measure.pi (fun _ : Fin k => η)), ∀ i : Fin k, 0 ≤ x i := by
      have hnull : (Measure.pi (fun _ : Fin k => η))
          (⋃ i : Fin k, (fun x : Fin k → ℝ => x i) ⁻¹' Iio 0) = 0 :=
        measure_iUnion_null fun i => measure_pi_eval_preimage_null hη i
      rw [ae_iff]
      refine measure_mono_null ?_ hnull
      intro x hx
      simp only [mem_ofPred_eq, not_forall, not_le] at hx
      obtain ⟨i, hi⟩ := hx
      exact mem_iUnion.mpr ⟨i, hi⟩
    have hcongr : (fun x : Fin k → ℝ => Real.exp (-r * max (∑ i, x i) 0)) =ᵐ[Measure.pi (fun _ => η)]
        (fun x : Fin k → ℝ => ∏ i : Fin k, Real.exp (-r * max (x i) 0)) := by
      filter_upwards [hae] with x hx
      have hsum0 : 0 ≤ ∑ i : Fin k, x i := Finset.sum_nonneg fun i _ => hx i
      rw [max_eq_left hsum0, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [max_eq_left (hx i)]
    rw [integral_congr_ae hcongr,
      integral_fintype_prod_eq_pow (f := fun y : ℝ => Real.exp (-r * max y 0)), Fintype.card_fin]
  have hterm : ∀ k : ℕ,
      ∫ x : ℝ, Real.exp (-r * max x 0) ∂
        (ENNReal.ofReal (Real.exp (-Λ) * Λ ^ k / k.factorial) • piSum k η) =
      Real.exp (-Λ) * (Λ * ∫ x : ℝ, Real.exp (-r * max x 0) ∂η) ^ k / (k.factorial : ℝ) := by
    intro k
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hpi k, mul_pow]
    ring
  simp_rw [hterm]
  have hsum : HasSum (fun k : ℕ =>
      (Λ * ∫ x : ℝ, Real.exp (-r * max x 0) ∂η) ^ k / (k.factorial : ℝ))
      (Real.exp (Λ * ∫ x : ℝ, Real.exp (-r * max x 0) ∂η)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hsum2 := hsum.mul_left (Real.exp (-Λ))
  have hcongr : (fun k : ℕ => Real.exp (-Λ) *
      ((Λ * ∫ x : ℝ, Real.exp (-r * max x 0) ∂η) ^ k / (k.factorial : ℝ))) =
      fun k : ℕ => Real.exp (-Λ) *
        (Λ * ∫ x : ℝ, Real.exp (-r * max x 0) ∂η) ^ k / (k.factorial : ℝ) := by
    ext k; ring
  rw [hcongr] at hsum2
  rw [hsum2.tsum_eq, ← Real.exp_add]
  congr 1
  ring

lemma integral_exp_neg_mul_abs_mul_cexp {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫ x : ℝ, (Real.exp (-s * |x|) : ℂ) * Complex.exp (↑(t * x) * Complex.I) =
      ((2 * s / (s ^ 2 + t ^ 2) : ℝ) : ℂ) := by
  have hint_real : Integrable (fun x : ℝ => Real.exp (-s * |x|)) volume := by
    simpa using integrable_exp_neg_mul_abs_rpow zero_lt_one hs
  have hint : Integrable (fun x : ℝ => (Real.exp (-s * |x|) : ℂ) *
      Complex.exp (↑(t * x) * Complex.I)) volume := by
    refine hint_real.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [← integral_add_compl measurableSet_Iic hint, compl_Iic]
  have hIic : ∫ x in Iic (0 : ℝ), (Real.exp (-s * |x|) : ℂ) *
      Complex.exp (↑(t * x) * Complex.I) = 1 / ((s : ℂ) + ↑t * Complex.I) := by
    have hcongr : EqOn (fun x : ℝ => (Real.exp (-s * |x|) : ℂ) *
        Complex.exp (↑(t * x) * Complex.I))
        (fun x : ℝ => Complex.exp (((s : ℂ) + ↑t * Complex.I) * x)) (Iic 0) := by
      intro x hx
      dsimp only
      rw [abs_of_nonpos (mem_Iic.mp hx), Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr,
      integral_exp_mul_complex_Iic (by simpa using hs) 0]
    simp
  have hIoi : ∫ x in Ioi (0 : ℝ), (Real.exp (-s * |x|) : ℂ) *
      Complex.exp (↑(t * x) * Complex.I) = 1 / ((s : ℂ) - ↑t * Complex.I) := by
    have hcongr : EqOn (fun x : ℝ => (Real.exp (-s * |x|) : ℂ) *
        Complex.exp (↑(t * x) * Complex.I))
        (fun x : ℝ => Complex.exp (((-s : ℂ) + ↑t * Complex.I) * x)) (Ioi 0) := by
      intro x hx
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hx), Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_mul_complex_Ioi (by simpa using hs) 0]
    have hne1 : (-(s : ℂ) + ↑t * Complex.I) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hne2 : ((s : ℂ) - ↑t * Complex.I) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [div_eq_div_iff hne1 hne2]
    ring
  rw [hIic, hIoi]
  have hne_plus : ((s : ℂ) + ↑t * Complex.I) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hne_minus : ((s : ℂ) - ↑t * Complex.I) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hne_sq : ((s : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < s ^ 2 + t ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  push_cast
  field_simp [hne_plus, hne_minus, hne_sq]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma frullani_exp_integral {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-u * x)) * (Real.exp (-a * x) / x) =
      Real.log (1 + u / a) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  have hint : IntegrableOn (fun x : ℝ => (1 - Real.exp (-u * x)) * (Real.exp (-a * x) / x))
      (Ioi 0) volume := by
    have hdom : IntegrableOn (fun x : ℝ => u * Real.exp (-a * x)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul u
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have h1 : 0 ≤ 1 - Real.exp (-u * x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have h2 : 1 - Real.exp (-u * x) ≤ u * x := by
      have := Real.add_one_le_exp (-u * x)
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg h1 (div_nonneg (Real.exp_pos _).le hx0.le))]
    calc (1 - Real.exp (-u * x)) * (Real.exp (-a * x) / x)
        ≤ (u * x) * (Real.exp (-a * x) / x) :=
          mul_le_mul_of_nonneg_right h2 (div_nonneg (Real.exp_pos _).le hx0.le)
      _ = u * Real.exp (-a * x) := by field_simp [hx0.ne']
  have htonelli :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-u * x)) * (Real.exp (-a * x) / x)) =
      ENNReal.ofReal (Real.log (1 + u / a)) := by
    let F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (-(a + p.2) * p.1))
    have hF_meas : Measurable F := by dsimp [F]; fun_prop
    have hleft :
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-u * x)) * (Real.exp (-a * x) / x)) =
        ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) u, F (x, t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx
      have hint_t : IntegrableOn (fun t : ℝ => Real.exp (-(a + t) * x)) (Ioo 0 u) volume :=
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-(a + t) * x)).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu_pos.le]
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun t : ℝ => -Real.exp (-(a + t) * x) / x) (Real.exp (-(a + t) * x)) t := by
        intro t _
        have hlin : HasDerivAt (fun t : ℝ => -(a + t) * x) (-x) t := by
          have h1 : HasDerivAt (fun t : ℝ => a + t) 1 t := (hasDerivAt_id' t).const_add a
          simpa using h1.neg.mul_const x
        have h2 := hlin.exp.neg.div_const x
        have hsimp : -(Real.exp (-(a + t) * x) * -x) / x = Real.exp (-(a + t) * x) := by
          field_simp [hx0.ne']
        rwa [hsimp] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(a + t) * x)).intervalIntegrable _ _)]
      have hexp : Real.exp (-(a + u) * x) = Real.exp (-u * x) * Real.exp (-a * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [add_zero, hexp]
      ring
    have hright :
        ∫⁻ t in Ioo (0 : ℝ) u, ∫⁻ x in Ioi (0 : ℝ), F (x, t) =
        ENNReal.ofReal (Real.log (1 + u / a)) := by
      have hinner : ∀ t ∈ Ioo (0 : ℝ) u,
          ∫⁻ x in Ioi (0 : ℝ), F (x, t) = ENNReal.ofReal ((a + t)⁻¹) := by
        intro t ht
        have hat : 0 < a + t := by linarith [ht.1]
        have hint_x : IntegrableOn (fun x : ℝ => Real.exp (-(a + t) * x)) (Ioi 0) volume :=
          integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hat) 0
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun _ => (Real.exp_pos _).le),
          integral_exp_mul_Ioi (neg_lt_zero.mpr hat) 0]
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
      have hint_inv : IntegrableOn (fun t : ℝ => (a + t)⁻¹) (Ioo 0 u) volume := by
        have hc : ContinuousOn (fun t : ℝ => (a + t)⁻¹) (Icc 0 u) :=
          continuousOn_inv₀.comp (continuous_const.add continuous_id).continuousOn
            fun t ht => (by linarith [ht.1] : a + t ≠ 0)
        exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_inv
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => inv_nonneg.mpr (by linarith [ht.1]))]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu_pos.le,
        intervalIntegral.integral_comp_add_left (fun y : ℝ => y⁻¹) a, add_zero]
      have h0 : (0 : ℝ) ∉ uIcc a (a + u) := by
        rw [uIcc_of_le (by linarith), mem_Icc]
        rintro ⟨h1, _⟩
        linarith
      rw [integral_inv h0, add_div, div_self ha.ne']
    rw [hleft, lintegral_lintegral_swap hF_meas.aemeasurable, hright]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.out])))
        (div_nonneg (Real.exp_pos _).le hx.out.le))] at htonelli
  have hlog0 : 0 ≤ Real.log (1 + u / a) :=
    Real.log_nonneg (by linarith [div_pos hu_pos ha])
  have hint0 : 0 ≤ ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-u * x)) * (Real.exp (-a * x) / x) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.out])))
        (div_nonneg (Real.exp_pos _).le hx.out.le)
  exact (ENNReal.ofReal_eq_ofReal_iff hint0 hlog0).mp htonelli

lemma finite_exp_mixture_interlacing {m : ℕ} (hm : 1 ≤ m)
    {lam w : Fin m → ℝ} (hlam_mono : StrictMono lam) (hlam0 : 0 < lam ⟨0, hm⟩)
    (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1) :
    ∃ mu : Fin (m - 1) → ℝ,
      (∀ k : Fin (m - 1), lam ⟨k.1, by omega⟩ < mu k ∧ mu k < lam ⟨k.1 + 1, by omega⟩) ∧
      (∀ u : ℝ, 0 ≤ u →
        ∑ j : Fin m, w j * (lam j / (lam j + u)) =
          (∏ k : Fin (m - 1), (1 + u / mu k)) / (∏ j : Fin m, (1 + u / lam j))) := by
  have hlam_pos : ∀ j : Fin m, 0 < lam j := fun j =>
    lt_of_lt_of_le hlam0 (hlam_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
  let P : Polynomial ℝ :=
    ∑ j : Fin m, Polynomial.C (w j * lam j) *
      ∏ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam i))
  have hPeval : ∀ x : ℝ, P.eval x =
      ∑ j : Fin m, w j * lam j * ∏ i ∈ Finset.univ.erase j, (x + lam i) := by
    intro x
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have hP0 : P.eval 0 = ∏ i : Fin m, lam i := by
    rw [hPeval]
    have hterm : ∀ j : Fin m,
        w j * lam j * ∏ i ∈ Finset.univ.erase j, ((0 : ℝ) + lam i) =
        w j * ∏ i : Fin m, lam i := by
      intro j
      simp_rw [zero_add]
      rw [mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp_rw [hterm, ← Finset.sum_mul, hw_sum, one_mul]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hpos : 0 < ∏ i : Fin m, lam i := Finset.prod_pos fun i _ => hlam_pos i
    rw [h0, Polynomial.eval_zero] at hP0
    linarith
  have hPdeg : P.natDegree ≤ m - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hdeg1 : ∀ i ∈ Finset.univ.erase j,
        (Polynomial.X + Polynomial.C (lam i)).natDegree = 1 := by
      intro i _
      exact Polynomial.natDegree_X_add_C (lam i)
    rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hsign : ∀ k : Fin m, 0 < (-1 : ℝ) ^ k.1 * P.eval (-lam k) := by
    intro k
    rw [hPeval]
    have hterm : ∀ j : Fin m, j ≠ k →
        w j * lam j * ∏ i ∈ Finset.univ.erase j, (-lam k + lam i) = 0 := by
      intro j hjk
      have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
      rw [Finset.prod_eq_zero hk_mem (by ring), mul_zero]
    rw [Finset.sum_eq_single k (fun j _ hjk => hterm j hjk) (fun h => (h (Finset.mem_univ k)).elim)]
    have hsplit : Finset.univ.erase k = Finset.Iio k ∪ Finset.Ioi k := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
    have hdisj : Disjoint (Finset.Iio k) (Finset.Ioi k) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (lt_trans (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)).false
    rw [hsplit, Finset.prod_union hdisj]
    have hleft : ∏ i ∈ Finset.Iio k, (-lam k + lam i) =
        (-1 : ℝ) ^ k.1 * ∏ i ∈ Finset.Iio k, (lam k - lam i) := by
      have heq : ∀ i ∈ Finset.Iio k, -lam k + lam i = (-1 : ℝ) * (lam k - lam i) := by
        intro i _; ring
      rw [Finset.prod_congr rfl heq, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]
    rw [hleft]
    have hsq : (-1 : ℝ) ^ k.1 * (w k * lam k * ((-1 : ℝ) ^ k.1 *
        (∏ i ∈ Finset.Iio k, (lam k - lam i)) * ∏ i ∈ Finset.Ioi k, (-lam k + lam i))) =
        w k * lam k * (∏ i ∈ Finset.Iio k, (lam k - lam i)) *
          ∏ i ∈ Finset.Ioi k, (-lam k + lam i) := by
      have h1 : ((-1 : ℝ) ^ k.1) * ((-1 : ℝ) ^ k.1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ k.1 * (w k * lam k * ((-1 : ℝ) ^ k.1 *
            (∏ i ∈ Finset.Iio k, (lam k - lam i)) * ∏ i ∈ Finset.Ioi k, (-lam k + lam i)))
          = (((-1 : ℝ) ^ k.1) * ((-1 : ℝ) ^ k.1)) *
            (w k * lam k * (∏ i ∈ Finset.Iio k, (lam k - lam i)) *
              ∏ i ∈ Finset.Ioi k, (-lam k + lam i)) := by ring
        _ = _ := by rw [h1, one_mul]
    rw [hsq]
    have hpos1 : 0 < ∏ i ∈ Finset.Iio k, (lam k - lam i) :=
      Finset.prod_pos fun i hi => sub_pos.mpr (hlam_mono (Finset.mem_Iio.mp hi))
    have hpos2 : 0 < ∏ i ∈ Finset.Ioi k, (-lam k + lam i) :=
      Finset.prod_pos fun i hi => by linarith [hlam_mono (Finset.mem_Ioi.mp hi)]
    exact mul_pos (mul_pos (mul_pos (hw_pos k) (hlam_pos k)) hpos1) hpos2
  have hroot_exists : ∀ k : Fin (m - 1),
      ∃ r : ℝ, lam ⟨k.1, by omega⟩ < r ∧ r < lam ⟨k.1 + 1, by omega⟩ ∧ P.eval (-r) = 0 := by
    intro k
    let k0 : Fin m := ⟨k.1, by omega⟩
    let k1 : Fin m := ⟨k.1 + 1, by omega⟩
    have hlt : -lam k1 < -lam k0 := neg_lt_neg (hlam_mono (show k0 < k1 by simp [k0, k1]))
    have hs0 := hsign k0
    have hs1 := hsign k1
    have hprod_neg : P.eval (-lam k1) * P.eval (-lam k0) < 0 := by
      have hpow : (-1 : ℝ) ^ k1.1 = -((-1 : ℝ) ^ k0.1) := by
        simp [k1, k0, pow_succ]
      rw [hpow] at hs1
      have hmul : ((-1 : ℝ) ^ k0.1 * P.eval (-lam k0)) *
          (-((-1 : ℝ) ^ k0.1) * P.eval (-lam k1)) = -(P.eval (-lam k1) * P.eval (-lam k0)) := by
        have h1 : ((-1 : ℝ) ^ k0.1) * ((-1 : ℝ) ^ k0.1) = 1 := by rw [← mul_pow]; norm_num
        calc ((-1 : ℝ) ^ k0.1 * P.eval (-lam k0)) * (-((-1 : ℝ) ^ k0.1) * P.eval (-lam k1))
            = -(((-1 : ℝ) ^ k0.1 * (-1 : ℝ) ^ k0.1) * (P.eval (-lam k1) * P.eval (-lam k0))) := by
              ring
          _ = -(P.eval (-lam k1) * P.eval (-lam k0)) := by rw [h1, one_mul]
      have hpos : 0 < -(P.eval (-lam k1) * P.eval (-lam k0)) := hmul ▸ mul_pos hs0 hs1
      linarith
    have hcont : ContinuousOn (fun x => P.eval x) (Icc (-lam k1) (-lam k0)) :=
      P.continuous.continuousOn
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hprod_neg)) with hneg | hpos
    · have hpos0 : 0 < P.eval (-lam k0) := by nlinarith
      obtain ⟨y, hyIoo, hy0⟩ := intermediate_value_Ioo hlt.le hcont ⟨hneg, hpos0⟩
      exact ⟨-y, by linarith [hyIoo.2], by linarith [hyIoo.1], by simpa using hy0⟩
    · have hneg0 : P.eval (-lam k0) < 0 := by nlinarith
      obtain ⟨y, hyIoo, hy0⟩ := intermediate_value_Ioo' hlt.le hcont ⟨hneg0, hpos⟩
      exact ⟨-y, by linarith [hyIoo.2], by linarith [hyIoo.1], by simpa using hy0⟩
  choose mu hmu_gt hmu_lt hmu_root using hroot_exists
  refine ⟨mu, fun k => ⟨hmu_gt k, hmu_lt k⟩, ?_⟩
  have hmu_pos : ∀ k : Fin (m - 1), 0 < mu k := fun k =>
    lt_trans (hlam_pos ⟨k.1, by omega⟩) (hmu_gt k)
  have hmu_strict : StrictMono mu := by
    intro a b hab
    have h1 : lam ⟨a.1 + 1, by omega⟩ ≤ lam ⟨b.1, by omega⟩ :=
      hlam_mono.monotone (show (⟨a.1 + 1, by omega⟩ : Fin m) ≤ ⟨b.1, by omega⟩ by
        exact Fin.mk_le_mk.mpr hab)
    linarith [hmu_lt a, hmu_gt b]
  have hneg_inj : Function.Injective (fun k : Fin (m - 1) => -mu k) :=
    neg_injective.comp hmu_strict.injective
  let S : Finset ℝ := Finset.univ.image (fun k : Fin (m - 1) => -mu k)
  let Q : Polynomial ℝ := ∏ k : Fin (m - 1), (Polynomial.X - Polynomial.C (-mu k))
  have hQ_eq : Q = (S.val.map fun a => Polynomial.X - Polynomial.C a).prod := by
    change (∏ k : Fin (m - 1), ((Polynomial.X : Polynomial ℝ) - Polynomial.C (-mu k))) =
      ∏ a ∈ S, ((Polynomial.X : Polynomial ℝ) - Polynomial.C a)
    dsimp [S]
    rw [Finset.prod_image (f := fun a : ℝ => (Polynomial.X : Polynomial ℝ) - Polynomial.C a)
      (fun a _ b _ h => hneg_inj h)]
  have hQ_monic : Q.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hQ_deg : Q.natDegree = m - 1 := by
    dsimp [Q]
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have hQ_dvd : Q ∣ P := by
    rw [hQ_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hP_ne]
    rw [Multiset.le_iff_subset S.nodup]
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨k, -, rfl⟩ := hr
    exact (Polynomial.mem_roots hP_ne).mpr (hmu_root k)
  have hP_fact : P = Polynomial.C P.leadingCoeff * Q :=
    Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hQ_monic hQ_dvd (hQ_deg ▸ hPdeg)
  have hlc : P.leadingCoeff * ∏ k : Fin (m - 1), mu k = ∏ j : Fin m, lam j := by
    have h0 := congrArg (fun p : Polynomial ℝ => p.eval 0) hP_fact
    rw [hP0, Polynomial.eval_mul, Polynomial.eval_C] at h0
    have hQ0 : Q.eval 0 = ∏ k : Fin (m - 1), mu k := by
      simp [Q, Polynomial.eval_prod]
    rw [hQ0] at h0
    exact h0.symm
  intro u hu
  have hL_eq : ∑ j : Fin m, w j * (lam j / (lam j + u)) =
      P.eval u / ∏ j : Fin m, (lam j + u) := by
    have hden_ne : ∏ j : Fin m, (lam j + u) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => (by linarith [hlam_pos j] : lam j + u ≠ 0)
    rw [eq_div_iff hden_ne, Finset.sum_mul, hPeval]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_ne : lam j + u ≠ 0 := by linarith [hlam_pos j]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => lam i + u) (Finset.mem_univ j)]
    have hcomm : ∏ i ∈ Finset.univ.erase j, (lam i + u) =
        ∏ i ∈ Finset.univ.erase j, (u + lam i) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm]
    field_simp [hj_ne]
  rw [hL_eq, hP_fact, Polynomial.eval_mul, Polynomial.eval_C]
  have hQu : Q.eval u = ∏ k : Fin (m - 1), (mu k + u) := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_neg_eq_add]
    exact Finset.prod_congr rfl fun k _ => add_comm _ _
  rw [hQu]
  have hmu_prod_ne : ∏ k : Fin (m - 1), mu k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => (hmu_pos k).ne'
  have hlam_prod_ne : ∏ j : Fin m, lam j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (hlam_pos j).ne'
  have hprod_mu : ∏ k : Fin (m - 1), (1 + u / mu k) =
      (∏ k : Fin (m - 1), (mu k + u)) / ∏ k : Fin (m - 1), mu k := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    field_simp [(hmu_pos k).ne']
  have hprod_lam : ∏ j : Fin m, (1 + u / lam j) =
      (∏ j : Fin m, (lam j + u)) / ∏ j : Fin m, lam j := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    field_simp [(hlam_pos j).ne']
  have hden_ne : ∏ j : Fin m, (lam j + u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (by linarith [hlam_pos j] : lam j + u ≠ 0)
  rw [hprod_mu, hprod_lam, div_div_div_eq, ← hlc]
  field_simp [hden_ne, hmu_prod_ne]

lemma finite_laplace_mixture_root {m : ℕ} (hm : 1 ≤ m)
    {lam w : Fin m → ℝ} (hlam_mono : StrictMono lam) (hlam0 : 0 < lam ⟨0, hm⟩)
    (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1) {n : ℕ} (hn : 0 < n) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ t : ℝ, charFun ν t =
        (((∑ j : Fin m, w j * (lam j / (lam j + t ^ 2 / 2))) ^ ((1 : ℝ) / n) : ℝ) : ℂ) := by
  have hlam_pos : ∀ j : Fin m, 0 < lam j := fun j =>
    lt_of_lt_of_le hlam0 (hlam_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
  obtain ⟨mu, hmu_inter, hL_fact⟩ :=
    finite_exp_mixture_interlacing hm hlam_mono hlam0 hw_pos hw_sum
  have hmu_pos : ∀ k : Fin (m - 1), 0 < mu k := fun k =>
    lt_trans (hlam_pos ⟨k.1, by omega⟩) (hmu_inter k).1
  let L : ℝ → ℝ := fun u => ∑ j : Fin m, w j * (lam j / (lam j + u))
  have hL_pos : ∀ u : ℝ, 0 ≤ u → 0 < L u := fun u hu =>
    Finset.sum_pos (fun j _ => mul_pos (hw_pos j) (div_pos (hlam_pos j) (by linarith [hlam_pos j])))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let g : ℝ → ℝ := fun x =>
    (∑ j : Fin m, Real.exp (-lam j * x)) - ∑ k : Fin (m - 1), Real.exp (-mu k * x)
  have hg_pos : ∀ x : ℝ, 0 < x → 0 < g x := by
    intro x hx
    dsimp [g]
    have hsplit : ∑ j : Fin m, Real.exp (-lam j * x) =
        (∑ k : Fin (m - 1), Real.exp (-lam ⟨k.1, by omega⟩ * x)) +
          Real.exp (-lam ⟨m - 1, by omega⟩ * x) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have h1 : ∀ (a : ℕ) (h : a + 1 = m),
          ∑ j : Fin m, Real.exp (-lam j * x) =
            (∑ k : Fin a, Real.exp (-lam ⟨k.1, by omega⟩ * x)) +
              Real.exp (-lam ⟨a, by omega⟩ * x) := by
        intro a h
        subst h
        rw [Fin.sum_univ_castSucc]
        rfl
      exact h1 (m - 1) hm1.symm
    rw [hsplit, add_sub_right_comm, ← Finset.sum_sub_distrib]
    have hsum_nn : 0 ≤ ∑ k : Fin (m - 1),
        (Real.exp (-lam ⟨k.1, by omega⟩ * x) - Real.exp (-mu k * x)) := by
      refine Finset.sum_nonneg fun k _ => sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
      nlinarith [(hmu_inter k).1]
    linarith [Real.exp_pos (-lam ⟨m - 1, by omega⟩ * x)]
  have hg_le : ∀ x : ℝ, 0 < x → g x ≤ (m : ℝ) * Real.exp (-lam ⟨0, hm⟩ * x) := by
    intro x hx
    dsimp [g]
    have h1 : 0 ≤ ∑ k : Fin (m - 1), Real.exp (-mu k * x) :=
      Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
    have h2 : ∑ j : Fin m, Real.exp (-lam j * x) ≤ (m : ℝ) * Real.exp (-lam ⟨0, hm⟩ * x) := by
      calc ∑ j : Fin m, Real.exp (-lam j * x)
          ≤ ∑ _j : Fin m, Real.exp (-lam ⟨0, hm⟩ * x) := by
            refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
            nlinarith [hlam_mono.monotone (show (⟨0, hm⟩ : Fin m) ≤ j from
              Fin.mk_le_mk.mpr (Nat.zero_le j.1))]
        _ = (m : ℝ) * Real.exp (-lam ⟨0, hm⟩ * x) := by simp
    linarith
  have hlogL : ∀ u : ℝ, 0 ≤ u →
      Real.log (L u) = ∫ x in Ioi (0 : ℝ), (Real.exp (-u * x) - 1) * (g x / x) := by
    intro u hu
    rw [show L u = (∏ k : Fin (m - 1), (1 + u / mu k)) / ∏ j : Fin m, (1 + u / lam j) from
      hL_fact u hu]
    have hmu1_ne : ∀ k : Fin (m - 1), 1 + u / mu k ≠ 0 := fun k => by
      have := hmu_pos k; positivity
    have hlam1_ne : ∀ j : Fin m, 1 + u / lam j ≠ 0 := fun j => by
      have := hlam_pos j; positivity
    have hnum_ne : ∏ k : Fin (m - 1), (1 + u / mu k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => hmu1_ne k
    have hden_ne : ∏ j : Fin m, (1 + u / lam j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hlam1_ne j
    rw [Real.log_div hnum_ne hden_ne,
      Real.log_prod (fun k _ => hmu1_ne k), Real.log_prod (fun j _ => hlam1_ne j)]
    have hfr_mu : ∀ k : Fin (m - 1), Real.log (1 + u / mu k) =
        ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-u * x)) * (Real.exp (-mu k * x) / x) :=
      fun k => (frullani_exp_integral (hmu_pos k) hu).symm
    have hfr_lam : ∀ j : Fin m, Real.log (1 + u / lam j) =
        ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-u * x)) * (Real.exp (-lam j * x) / x) :=
      fun j => (frullani_exp_integral (hlam_pos j) hu).symm
    have hint_one : ∀ a : ℝ, 0 < a →
        IntegrableOn (fun x : ℝ => (1 - Real.exp (-u * x)) * (Real.exp (-a * x) / x))
          (Ioi 0) volume := by
      intro a ha
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul u).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have h1 : 0 ≤ 1 - Real.exp (-u * x) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have h2 : 1 - Real.exp (-u * x) ≤ u * x := by linarith [Real.add_one_le_exp (-u * x)]
      rw [Real.norm_of_nonneg (mul_nonneg h1 (div_nonneg (Real.exp_pos _).le hx0.le))]
      calc (1 - Real.exp (-u * x)) * (Real.exp (-a * x) / x)
          ≤ (u * x) * (Real.exp (-a * x) / x) :=
            mul_le_mul_of_nonneg_right h2 (div_nonneg (Real.exp_pos _).le hx0.le)
        _ = u * Real.exp (-a * x) := by field_simp [hx0.ne']
    simp_rw [hfr_mu, hfr_lam]
    rw [← integral_finsetSum _ (fun k _ => hint_one (mu k) (hmu_pos k)),
      ← integral_finsetSum _ (fun j _ => hint_one (lam j) (hlam_pos j)),
      ← integral_sub (integrable_finsetSum _ fun k _ => hint_one (mu k) (hmu_pos k))
        (integrable_finsetSum _ fun j _ => hint_one (lam j) (hlam_pos j))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    dsimp only [g]
    have hA : ∑ k : Fin (m - 1), (1 - Real.exp (-u * x)) * (Real.exp (-mu k * x) / x) =
        (1 - Real.exp (-u * x)) * ((∑ k : Fin (m - 1), Real.exp (-mu k * x)) / x) := by
      rw [← Finset.mul_sum, Finset.sum_div]
    have hB : ∑ j : Fin m, (1 - Real.exp (-u * x)) * (Real.exp (-lam j * x) / x) =
        (1 - Real.exp (-u * x)) * ((∑ j : Fin m, Real.exp (-lam j * x)) / x) := by
      rw [← Finset.mul_sum, Finset.sum_div]
    rw [hA, hB]
    ring
  -- Truncated compound Poisson sequence for eps_k = 1 / (k + 1)
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k => by dsimp [eps]; positivity
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_div_meas : Measurable (fun x : ℝ => g x / x) := hg_cont.measurable.div measurable_id
  have hg_div_int : ∀ k : ℕ, IntegrableOn (fun x : ℝ => g x / x) (Ioi (eps k)) volume := by
    intro k
    have hdom : IntegrableOn (fun x : ℝ => ((m : ℝ) / eps k) * Real.exp (-lam ⟨0, hm⟩ * x))
        (Ioi (eps k)) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam0) (eps k)).const_mul _
    refine hdom.mono' hg_div_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_gt : eps k < x := hx
    have hx_pos : 0 < x := lt_trans (heps_pos k) hx_gt
    rw [Real.norm_of_nonneg (div_nonneg (hg_pos x hx_pos).le hx_pos.le)]
    calc g x / x
        ≤ ((m : ℝ) * Real.exp (-lam ⟨0, hm⟩ * x)) / x :=
          div_le_div_of_nonneg_right (hg_le x hx_pos) hx_pos.le
      _ ≤ ((m : ℝ) * Real.exp (-lam ⟨0, hm⟩ * x)) / eps k :=
          div_le_div_of_nonneg_left (by positivity) (heps_pos k) hx_gt.le
      _ = ((m : ℝ) / eps k) * Real.exp (-lam ⟨0, hm⟩ * x) := by ring
  let Z : ℕ → ℝ := fun k => ∫ x in Ioi (eps k), g x / x
  have hZ_pos : ∀ k : ℕ, 0 < Z k := by
    intro k
    dsimp [Z]
    have hcont : ContinuousOn (fun x : ℝ => g x / x) (Ioi (eps k)) :=
      hg_cont.continuousOn.div continuousOn_id fun x hx => (lt_trans (heps_pos k) hx).ne'
    have hsubIcc : Icc (eps k + 1) (eps k + 2) ⊆ Ioi (eps k) := fun x hx =>
      mem_Ioi.mpr (by linarith [(mem_Icc.mp hx).1])
    have hIcc_pos : 0 < ∫ x in Icc (eps k + 1) (eps k + 2), g x / x := by
      have hcont_c : ContinuousOn (fun x : ℝ => g x / x) (Icc (eps k + 1) (eps k + 2)) :=
        hcont.mono hsubIcc
      obtain ⟨c, hcIcc, hcmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr (by linarith : eps k + 1 ≤ eps k + 2)) hcont_c
      have hc_pos : 0 < g c / c :=
        div_pos (hg_pos c (by linarith [heps_pos k, (mem_Icc.mp hcIcc).1]))
          (by linarith [heps_pos k, (mem_Icc.mp hcIcc).1])
      calc 0 < (1 : ℝ) * (g c / c) := by linarith
        _ = ∫ _ in Icc (eps k + 1) (eps k + 2), (g c / c) := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            ring
        _ ≤ ∫ x in Icc (eps k + 1) (eps k + 2), g x / x := by
            refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
              ((hg_div_int k).mono_set hsubIcc) measurableSet_Icc fun x hx => hcmin hx
    exact lt_of_lt_of_le hIcc_pos (setIntegral_mono_set (hg_div_int k)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        div_nonneg (hg_pos x (lt_trans (heps_pos k) hx)).le (lt_trans (heps_pos k) hx).le)
      (Eventually.of_forall hsubIcc))
  let ρ : ℕ → Measure ℝ := fun k =>
    volume.withDensity (fun x : ℝ =>
      if eps k < x then ENNReal.ofReal ((Z k)⁻¹ * (g x / x)) else 0)
  have hρ_prob : ∀ k : ℕ, IsProbabilityMeasure (ρ k) := by
    intro k
    constructor
    dsimp [ρ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have heq : (fun x : ℝ => if eps k < x then ENNReal.ofReal ((Z k)⁻¹ * (g x / x)) else 0) =
        (Ioi (eps k)).indicator (fun x => ENNReal.ofReal ((Z k)⁻¹ * (g x / x))) := by
      ext x; simp [Set.indicator]
    rw [heq, lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal ((hg_div_int k).const_mul (Z k)⁻¹)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
          mul_nonneg (inv_nonneg.mpr (hZ_pos k).le)
            (div_nonneg (hg_pos x (lt_trans (heps_pos k) hx)).le (lt_trans (heps_pos k) hx).le)),
      integral_const_mul, inv_mul_cancel₀ (hZ_pos k).ne', ENNReal.ofReal_one]
  let η : ℕ → Measure ℝ := fun k =>
    ((ρ k).prod (gaussianReal 0 1)).map (fun z : ℝ × ℝ => Real.sqrt z.1 * z.2)
  have hη_prob : ∀ k : ℕ, IsProbabilityMeasure (η k) := fun k => by
    have := hρ_prob k
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hη_char : ∀ (k : ℕ) (t : ℝ),
      charFun (η k) t =
        (((Z k)⁻¹ * ∫ x in Ioi (eps k), Real.exp (-(t ^ 2 / 2) * x) * (g x / x) : ℝ) : ℂ) := by
    intro k t
    have := hρ_prob k
    dsimp [η]
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    have hint_prod : Integrable (fun z : ℝ × ℝ =>
        Complex.exp (↑t * ↑(Real.sqrt z.1 * z.2) * Complex.I)) ((ρ k).prod (gaussianReal 0 1)) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
      have : (↑t * ↑(Real.sqrt z.1 * z.2) * Complex.I : ℂ) =
          ↑(t * (Real.sqrt z.1 * z.2)) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [integral_prod _ hint_prod]
    have hinner : ∀ x : ℝ,
        ∫ y : ℝ, Complex.exp (↑t * ↑(Real.sqrt x * y) * Complex.I) ∂(gaussianReal 0 1) =
        Complex.exp (-(t * Real.sqrt x) ^ 2 / 2) := by
      intro x
      have h1 : (fun y : ℝ => Complex.exp (↑t * ↑(Real.sqrt x * y) * Complex.I)) =
          fun y : ℝ => Complex.exp (↑(t * Real.sqrt x) * ↑y * Complex.I) := by
        ext y; congr 1; push_cast; ring
      rw [h1, ← charFun_apply_real, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
        Complex.ofReal_one, one_mul, Complex.ofReal_mul]
      congr 1
      ring
    simp_rw [hinner]
    dsimp [ρ]
    have hm_dens : Measurable (fun x : ℝ =>
        if eps k < x then ENNReal.ofReal ((Z k)⁻¹ * (g x / x)) else 0) :=
      Measurable.ite measurableSet_Ioi
        (ENNReal.continuous_ofReal.measurable.comp (hg_div_meas.const_mul _)) measurable_const
    rw [integral_withDensity_eq_integral_toReal_smul hm_dens
      (ae_of_all _ fun x => by split_ifs <;> simp)]
    have heq_int : (fun x : ℝ =>
        (if eps k < x then ENNReal.ofReal ((Z k)⁻¹ * (g x / x)) else 0).toReal •
          Complex.exp (-(↑t * ↑(Real.sqrt x)) ^ 2 / 2)) =
        (Ioi (eps k)).indicator (fun x : ℝ =>
          (((Z k)⁻¹ * (Real.exp (-(t ^ 2 / 2) * x) * (g x / x)) : ℝ) : ℂ)) := by
      ext x
      by_cases hx : eps k < x
      · have hx0 : 0 < x := lt_trans (heps_pos k) hx
        simp only [if_pos hx, Set.indicator_of_mem (show x ∈ Ioi (eps k) from hx),
          ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (hZ_pos k).le)
            (div_nonneg (hg_pos x hx0).le hx0.le)), Complex.real_smul]
        have hsq : -((t : ℂ) * (Real.sqrt x : ℂ)) ^ 2 / 2 = ((-(t ^ 2 / 2) * x : ℝ) : ℂ) := by
          rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt hx0.le]
          push_cast
          ring
        rw [hsq, ← Complex.ofReal_exp]
        push_cast
        ring
      · simp [if_neg hx, Set.indicator_of_notMem (show x ∉ Ioi (eps k) from hx)]
    rw [heq_int, integral_indicator measurableSet_Ioi, integral_complex_ofReal, integral_const_mul]
  let Λ : ℕ → ℝ := fun k => (Z k) / (n : ℝ)
  have hΛ_nn : ∀ k : ℕ, 0 ≤ Λ k := fun k => div_nonneg (hZ_pos k).le (Nat.cast_nonneg n)
  let Q : ℕ → Measure ℝ := fun k => compoundPoisson (Λ k) (η k)
  have hQ_prob : ∀ k : ℕ, IsProbabilityMeasure (Q k) := fun k => by
    have := hη_prob k
    exact isProbabilityMeasure_compoundPoisson (hΛ_nn k) (η k)
  have hQ_char : ∀ (k : ℕ) (t : ℝ),
      charFun (Q k) t =
        Complex.exp (↑(((1 : ℝ) / n) *
          ∫ x in Ioi (eps k), (Real.exp (-(t ^ 2 / 2) * x) - 1) * (g x / x))) := by
    intro k t
    have := hη_prob k
    dsimp [Q]
    rw [charFun_compoundPoisson (hΛ_nn k) (η k) t, hη_char k t]
    congr 1
    have hsub : (∫ x in Ioi (eps k), Real.exp (-(t ^ 2 / 2) * x) * (g x / x)) - Z k =
        ∫ x in Ioi (eps k), (Real.exp (-(t ^ 2 / 2) * x) - 1) * (g x / x) := by
      have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-(t ^ 2 / 2) * x) * (g x / x))
          (Ioi (eps k)) volume := by
        refine (hg_div_int k).mono' ((by fun_prop : Measurable fun x : ℝ =>
            Real.exp (-(t ^ 2 / 2) * x)).mul hg_div_meas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans (heps_pos k) hx
        have hgx0 : 0 ≤ g x / x := div_nonneg (hg_pos x hx0).le hx0.le
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hgx0)]
        have he1 : Real.exp (-(t ^ 2 / 2) * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        exact mul_le_of_le_one_left hgx0 he1
      dsimp [Z]
      rw [← integral_sub hint1 (hg_div_int k)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      ring
    rw [← hsub]
    dsimp [Λ]
    push_cast
    have hZne : (Z k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ_pos k).ne'
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hZne, hnC]
  have hQ_tendsto : ∀ t : ℝ,
      Tendsto (fun k : ℕ => charFun (Q k) t) atTop
        (𝓝 (((L (t ^ 2 / 2)) ^ ((1 : ℝ) / n) : ℝ) : ℂ)) := by
    intro t
    have hdom : IntegrableOn (fun x : ℝ => (t ^ 2 / 2) * (m : ℝ) * Real.exp (-lam ⟨0, hm⟩ * x))
        (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam0) 0).const_mul _
    have hint_lim : Tendsto (fun k : ℕ =>
        ∫ x in Ioi (eps k), (Real.exp (-(t ^ 2 / 2) * x) - 1) * (g x / x)) atTop
        (𝓝 (∫ x in Ioi (0 : ℝ), (Real.exp (-(t ^ 2 / 2) * x) - 1) * (g x / x))) := by
      have heq_ind : ∀ k : ℕ,
          ∫ x in Ioi (eps k), (Real.exp (-(t ^ 2 / 2) * x) - 1) * (g x / x) =
          ∫ x in Ioi (0 : ℝ), (Ioi (eps k)).indicator
            (fun x : ℝ => (Real.exp (-(t ^ 2 / 2) * x) - 1) * (g x / x)) x := by
        intro k
        rw [setIntegral_indicator measurableSet_Ioi,
          inter_eq_right.mpr (Ioi_subset_Ioi (heps_pos k).le)]
      simp_rw [heq_ind]
      refine tendsto_integral_of_dominated_convergence
        (fun x : ℝ => (t ^ 2 / 2) * (m : ℝ) * Real.exp (-lam ⟨0, hm⟩ * x)) ?_ hdom ?_ ?_
      · intro k
        have hm1 : Measurable (fun x : ℝ => (Real.exp (-(t ^ 2 / 2) * x) - 1) * (g x / x)) :=
          ((by fun_prop : Measurable fun x : ℝ => Real.exp (-(t ^ 2 / 2) * x) - 1).mul hg_div_meas)
        exact (hm1.indicator measurableSet_Ioi).aestronglyMeasurable
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        by_cases hkx : eps k < x
        · rw [Set.indicator_of_mem (show x ∈ Ioi (eps k) from hkx)]
          have h1 : Real.exp (-(t ^ 2 / 2) * x) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
          have h2 : 1 - Real.exp (-(t ^ 2 / 2) * x) ≤ (t ^ 2 / 2) * x := by
            linarith [Real.add_one_le_exp (-(t ^ 2 / 2) * x)]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (sub_nonpos.mpr h1),
            neg_sub, abs_of_nonneg (div_nonneg (hg_pos x hx0).le hx0.le)]
          calc (1 - Real.exp (-(t ^ 2 / 2) * x)) * (g x / x)
              ≤ ((t ^ 2 / 2) * x) * (((m : ℝ) * Real.exp (-lam ⟨0, hm⟩ * x)) / x) :=
                mul_le_mul h2 (div_le_div_of_nonneg_right (hg_le x hx0) hx0.le)
                  (div_nonneg (hg_pos x hx0).le hx0.le) (by positivity)
            _ = (t ^ 2 / 2) * (m : ℝ) * Real.exp (-lam ⟨0, hm⟩ * x) := by field_simp [hx0.ne']
        · rw [Set.indicator_of_notMem (show x ∉ Ioi (eps k) from hkx), norm_zero]
          positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        have heps0 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hev : ∀ᶠ k in atTop, eps k < x := heps0.eventually (gt_mem_nhds hx0)
        refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
        dsimp only
        rw [Set.indicator_of_mem (show x ∈ Ioi (eps k) from hk)]
    have htarget : Complex.exp (↑(((1 : ℝ) / n) *
        ∫ x in Ioi (0 : ℝ), (Real.exp (-(t ^ 2 / 2) * x) - 1) * (g x / x))) =
        (((L (t ^ 2 / 2)) ^ ((1 : ℝ) / n) : ℝ) : ℂ) := by
      rw [← hlogL (t ^ 2 / 2) (by positivity), ← Complex.ofReal_exp]
      congr 1
      rw [Real.rpow_def_of_pos (hL_pos _ (by positivity)), mul_comm]
    rw [← htarget]
    simp_rw [hQ_char]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hint_lim.const_mul _))
  have hf_cont : ContinuousAt
      (fun t : ℝ => (((L (t ^ 2 / 2)) ^ ((1 : ℝ) / n) : ℝ) : ℂ)) 0 := by
    have hL_cont : Continuous (fun t : ℝ => L (t ^ 2 / 2)) := by
      dsimp [L]
      refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
      refine continuous_const.div (continuous_const.add (by fun_prop)) fun t => ?_
      linarith [hlam_pos j, sq_nonneg t]
    exact Complex.continuous_ofReal.continuousAt.comp
      ((hL_cont.continuousAt.rpow continuousAt_const
        (Or.inl (hL_pos (0 ^ 2 / 2) (by positivity)).ne')))
  obtain ⟨ν, hν_char, _⟩ := exists_probMeasure_of_tendsto_charFun (μ := Q) hf_cont hQ_tendsto
  exact ⟨ν, ν.prop, hν_char⟩

lemma infinitelyDivisible_of_laplace_mixture {μ muTilde : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure muTilde]
    (hsupp : muTilde (Iic 0) = 0)
    (hchar : ∀ t : ℝ, charFun μ t = ((∫ s : ℝ, (s ^ 2 / (s ^ 2 + t ^ 2)) ∂muTilde : ℝ) : ℂ)) :
    OMA.S_mo_166272.infinitelyDivisible μ := by
  refine ⟨inferInstance, fun n hn => ?_⟩
  let π : Measure ℝ := muTilde.map (fun s : ℝ => s ^ 2 / 2)
  have hπ_prob : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map (by fun_prop)
  have hπ_supp : π (Iic 0) = 0 := by
    dsimp [π]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    refine measure_mono_null ?_ hsupp
    intro s hs
    simp only [mem_preimage, mem_Iic] at hs ⊢
    have hs0 : s = 0 := by nlinarith [sq_nonneg s]
    linarith
  have hπ_Ioi : π (Ioi 0) = 1 := by
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top π _), hπ_supp, tsub_zero,
      measure_univ]
  have hchar_π : ∀ t : ℝ, charFun μ t = ((∫ x : ℝ, (x / (x + t ^ 2 / 2)) ∂π : ℝ) : ℂ) := by
    intro t
    rw [hchar t]
    congr 1
    dsimp [π]
    have hm_div : Measurable (fun x : ℝ => x / (x + t ^ 2 / 2)) :=
      measurable_id.div (measurable_id.add measurable_const)
    rw [integral_map (by fun_prop) hm_div.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_of_Iic_zero_eq_zero hsupp] with s hs
    have hne : s ^ 2 + t ^ 2 ≠ 0 := by positivity
    have hne2 : s ^ 2 / 2 + t ^ 2 / 2 ≠ 0 := by positivity
    field_simp [hne, hne2]
  -- Discretize π at resolution N = k + 1
  have happrox : ∀ k : ℕ, ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∃ L_k : ℝ → ℝ,
        (∀ t : ℝ, charFun ν t = (((L_k (t ^ 2 / 2)) ^ ((1 : ℝ) / n) : ℝ) : ℂ)) ∧
        (L_k 0 = 1) ∧
        (∀ u : ℝ, 0 < u →
          |L_k u - ∫ x : ℝ, (x / (x + u)) ∂π| ≤
            1 / (((k : ℝ) + 1) * u) + (π (Ioi ((k : ℝ) + 1))).toReal) := by
    intro k
    let N : ℕ := k + 1
    have hN : (0 : ℝ) < (N : ℝ) := by positivity
    let B : Fin (N * N + 1) → Set ℝ := fun j =>
      if j.1 < N * N then Ioc ((j.1 : ℝ) / N) (((j.1 : ℝ) + 1) / N) else Ioi (N : ℝ)
    let a : Fin (N * N + 1) → ℝ := fun j =>
      if j.1 < N * N then ((j.1 : ℝ) + 1) / N else (N : ℝ) + 1
    have hB_meas : ∀ j, MeasurableSet (B j) := fun j => by
      dsimp [B]; split_ifs <;> [exact measurableSet_Ioc; exact measurableSet_Ioi]
    have ha_pos : ∀ j, 0 < a j := fun j => by dsimp [a]; split_ifs <;> positivity
    have ha_strict : StrictMono a := by
      intro i j hij
      dsimp [a]
      by_cases hi : i.1 < N * N <;> by_cases hj : j.1 < N * N
      · rw [if_pos hi, if_pos hj]
        exact div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hij 1) hN
      · rw [if_pos hi, if_neg hj]
        have h1 : ((i.1 : ℝ) + 1) / N ≤ (N : ℝ) := by
          rw [div_le_iff₀ hN]
          have : i.1 + 1 ≤ N * N := hi
          exact_mod_cast this
        linarith
      · omega
      · omega
    have hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rw [Set.disjoint_left]
      intro x hxi hxj
      dsimp [B] at hxi hxj
      by_cases hi : i.1 < N * N
      · rw [if_pos hi] at hxi
        by_cases hj : j.1 < N * N
        · rw [if_pos hj] at hxj
          have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          have hdiv : ((i.1 : ℝ) + 1) / N ≤ (j.1 : ℝ) / N := div_le_div_of_nonneg_right hle hN.le
          linarith [hxi.2, hxj.1]
        · rw [if_neg hj] at hxj
          have hle : ((i.1 : ℝ) + 1) / N ≤ (N : ℝ) := by
            rw [div_le_iff₀ hN]
            have : i.1 + 1 ≤ N * N := hi
            exact_mod_cast this
          linarith [(mem_Ioc.mp hxi).2, mem_Ioi.mp hxj]
      · omega
    have hB_union : (⋃ j : Fin (N * N + 1), B j) = Ioi 0 := by
      ext x
      simp only [mem_iUnion, mem_Ioi]
      constructor
      · rintro ⟨j, hj⟩
        dsimp [B] at hj
        split_ifs at hj with h
        · exact lt_of_le_of_lt (by positivity) hj.1
        · exact lt_trans hN hj
      · intro hx
        by_cases hxN : (N : ℝ) < x
        · refine ⟨⟨N * N, Nat.lt_succ_self _⟩, ?_⟩
          simp [B, hxN]
        · push Not at hxN
          let j0 : ℕ := Nat.ceil (x * N) - 1
          have hpos_ceil : 1 ≤ Nat.ceil (x * N) := Nat.one_le_iff_ne_zero.mpr (by
            intro h0
            have := Nat.ceil_eq_zero.mp h0
            nlinarith)
          have hj0_lt : j0 < N * N := by
            have hle : Nat.ceil (x * N) ≤ N * N := by
              rw [Nat.ceil_le]
              have : x * N ≤ (N : ℝ) * N := by nlinarith
              simpa [Nat.cast_mul] using this
            omega
          refine ⟨⟨j0, by omega⟩, ?_⟩
          simp only [B, if_pos hj0_lt, mem_Ioc]
          have hsucc : ((j0 : ℝ) + 1) = (Nat.ceil (x * N) : ℝ) := by
            dsimp [j0]
            exact_mod_cast Nat.sub_add_cancel hpos_ceil
          constructor
          · rw [div_lt_iff₀ hN]
            have hlt_ceil : (j0 : ℝ) < x * N := by
              have h1 : j0 < Nat.ceil (x * N) := by omega
              exact (Nat.lt_ceil).mp h1
            exact hlt_ceil
          · rw [le_div_iff₀ hN, hsucc]
            exact Nat.le_ceil (x * N)
    let S : Finset (Fin (N * N + 1)) := Finset.univ.filter (fun j => 0 < (π (B j)).toReal)
    have hsum_all : ∑ j : Fin (N * N + 1), (π (B j)).toReal = 1 := by
      have h1 : π (⋃ j : Fin (N * N + 1), B j) = ∑ j : Fin (N * N + 1), π (B j) := by
        rw [measure_iUnion hB_disj hB_meas, tsum_fintype]
      rw [hB_union, hπ_Ioi] at h1
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun j _ => measure_ne_top π _)] at h2
      exact h2.symm
    have hsum_S : ∑ j ∈ S, (π (B j)).toReal = 1 := by
      rw [← hsum_all]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm hj ENNReal.toReal_nonneg
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_S
      norm_num at hsum_S
    have hm : 1 ≤ S.card := Finset.one_le_card.mpr hS_ne
    let emb : Fin S.card ↪o Fin (N * N + 1) := S.orderEmbOfFin rfl
    let lam : Fin S.card → ℝ := fun i => a (emb i)
    let w : Fin S.card → ℝ := fun i => (π (B (emb i))).toReal
    have hlam_mono : StrictMono lam := ha_strict.comp emb.strictMono
    have hlam0 : 0 < lam ⟨0, hm⟩ := ha_pos _
    have hw_pos : ∀ i, 0 < w i := fun i =>
      (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2
    have hw_sum : ∑ i : Fin S.card, w i = 1 := by
      rw [← hsum_S]
      exact Finset.sum_bij (fun i _ => emb i) (fun i _ => S.orderEmbOfFin_mem rfl i)
        (fun _ _ _ _ h => emb.injective h)
        (fun j hj => by
          have hmem : j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hj
          obtain ⟨i, hi⟩ := hmem
          exact ⟨i, Finset.mem_univ _, hi⟩)
        (fun _ _ => rfl)
    obtain ⟨ν, hν_prob, hν_char⟩ := finite_laplace_mixture_root hm hlam_mono hlam0 hw_pos hw_sum hn
    let L_k : ℝ → ℝ := fun u => ∑ i : Fin S.card, w i * (lam i / (lam i + u))
    have hLk_all : ∀ u : ℝ, 0 ≤ u →
        L_k u = ∑ j : Fin (N * N + 1), (π (B j)).toReal * (a j / (a j + u)) := by
      intro u _
      have hsub : ∑ j ∈ S, (π (B j)).toReal * (a j / (a j + u)) =
          ∑ j : Fin (N * N + 1), (π (B j)).toReal * (a j / (a j + u)) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        rw [le_antisymm hj ENNReal.toReal_nonneg, zero_mul]
      rw [← hsub]
      exact Finset.sum_bij (fun i _ => emb i) (fun i _ => S.orderEmbOfFin_mem rfl i)
        (fun _ _ _ _ h => emb.injective h)
        (fun j hj => by
          have hmem : j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hj
          obtain ⟨i, hi⟩ := hmem
          exact ⟨i, Finset.mem_univ _, hi⟩)
        (fun _ _ => rfl)
    refine ⟨ν, hν_prob, L_k, hν_char, ?_, ?_⟩
    · dsimp [L_k]
      simp_rw [add_zero]
      have : ∀ i, w i * (lam i / lam i) = w i := fun i => by
        rw [div_self (ha_pos _).ne', mul_one]
      simp_rw [this]
      exact hw_sum
    · intro u hu
      have hint_x : Integrable (fun x : ℝ => x / (x + u)) π := by
        refine (integrable_const (1 : ℝ)).mono'
          (measurable_id.div (measurable_id.add measurable_const)).aestronglyMeasurable ?_
        filter_upwards [ae_pos_of_Iic_zero_eq_zero hπ_supp] with x hx
        rw [Real.norm_of_nonneg (div_nonneg hx.le (by linarith)), div_le_one (by linarith)]
        linarith
      have hsplit_int : ∫ x : ℝ, (x / (x + u)) ∂π =
          ∑ j : Fin (N * N + 1), ∫ x in B j, (x / (x + u)) ∂π := by
        have hIoi_eq : ∫ x : ℝ, (x / (x + u)) ∂π = ∫ x in Ioi (0 : ℝ), (x / (x + u)) ∂π := by
          rw [← integral_add_compl measurableSet_Iic hint_x, compl_Iic,
            setIntegral_measure_zero _ hπ_supp, zero_add]
        rw [hIoi_eq, ← hB_union, integral_iUnion_fintype hB_meas hB_disj (fun _ => hint_x.integrableOn)]
      rw [hLk_all u hu.le, hsplit_int, ← Finset.sum_sub_distrib]
      have hterm_eq : ∀ j : Fin (N * N + 1),
          (π (B j)).toReal * (a j / (a j + u)) - ∫ x in B j, (x / (x + u)) ∂π =
          ∫ x in B j, (a j / (a j + u) - x / (x + u)) ∂π := by
        intro j
        rw [integral_sub (integrable_const _) hint_x.integrableOn,
          setIntegral_const, Measure.real_def, smul_eq_mul]
      simp_rw [hterm_eq]
      calc |∑ j : Fin (N * N + 1), ∫ x in B j, (a j / (a j + u) - x / (x + u)) ∂π|
          ≤ ∑ j : Fin (N * N + 1), |∫ x in B j, (a j / (a j + u) - x / (x + u)) ∂π| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (N * N + 1),
              (if j.1 < N * N then (1 / ((N : ℝ) * u)) * (π (B j)).toReal else (π (B j)).toReal) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hbound : ∀ x ∈ B j,
                ‖a j / (a j + u) - x / (x + u)‖ ≤
                  if j.1 < N * N then 1 / ((N : ℝ) * u) else 1 := by
              intro x hx
              rw [Real.norm_eq_abs]
              by_cases hj : j.1 < N * N
              · rw [if_pos hj]
                simp only [B, if_pos hj, mem_Ioc] at hx
                have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
                have haj : a j = ((j.1 : ℝ) + 1) / N := by simp [a, hj]
                have hdiff : a j / (a j + u) - x / (x + u) =
                    u * (a j - x) / ((a j + u) * (x + u)) := by
                  field_simp [(by linarith [ha_pos j] : a j + u ≠ 0), (by linarith : x + u ≠ 0)]
                  ring
                have hden_pos : 0 < (a j + u) * (x + u) :=
                  mul_pos (by linarith [ha_pos j]) (by linarith)
                rw [hdiff, abs_div, abs_mul, abs_of_pos hu, abs_of_pos hden_pos]
                have hax : |a j - x| ≤ 1 / (N : ℝ) := by
                  rw [haj]
                  rw [abs_of_nonneg (by linarith [hx.2])]
                  have : ((j.1 : ℝ) + 1) / N - (j.1 : ℝ) / N = 1 / N := by ring
                  linarith [hx.1]
                have hden : u * u ≤ (a j + u) * (x + u) := by
                  nlinarith [ha_pos j, hx0]
                calc u * |a j - x| / ((a j + u) * (x + u))
                    ≤ u * (1 / (N : ℝ)) / (u * u) :=
                      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hax hu.le)
                        (mul_pos hu hu) hden
                  _ = 1 / ((N : ℝ) * u) := by field_simp [hu.ne', hN.ne']
              · rw [if_neg hj]
                simp only [B, if_neg hj, mem_Ioi] at hx
                have h1 : 0 ≤ a j / (a j + u) ∧ a j / (a j + u) ≤ 1 :=
                  ⟨div_nonneg (ha_pos j).le (by linarith [ha_pos j]),
                    (div_le_one (by linarith [ha_pos j])).mpr (by linarith)⟩
                have h2 : 0 ≤ x / (x + u) ∧ x / (x + u) ≤ 1 :=
                  ⟨div_nonneg (lt_trans hN hx).le (by linarith [lt_trans hN hx]),
                    (div_le_one (by linarith [lt_trans hN hx])).mpr (by linarith)⟩
                rw [abs_le]
                constructor <;> linarith
            calc |∫ x in B j, (a j / (a j + u) - x / (x + u)) ∂π|
                ≤ ∫ x in B j, ‖a j / (a j + u) - x / (x + u)‖ ∂π := by
                  simpa only [Real.norm_eq_abs] using
                    norm_integral_le_integral_norm (f := fun x => a j / (a j + u) - x / (x + u))
              _ ≤ ∫ _ in B j, (if j.1 < N * N then 1 / ((N : ℝ) * u) else 1) ∂π := by
                  refine setIntegral_mono_on
                    (((integrable_const _).sub hint_x.integrableOn).norm)
                    (integrable_const _) (hB_meas j) hbound
              _ = (if j.1 < N * N then (1 / ((N : ℝ) * u)) * (π (B j)).toReal
                    else (π (B j)).toReal) := by
                  rw [setIntegral_const, Measure.real_def, smul_eq_mul]
                  split_ifs <;> ring
        _ ≤ 1 / (((k : ℝ) + 1) * u) + (π (Ioi ((k : ℝ) + 1))).toReal := by
            have hlast : ∑ j : Fin (N * N + 1),
                (if j.1 < N * N then (1 / ((N : ℝ) * u)) * (π (B j)).toReal else (π (B j)).toReal) =
                (1 / ((N : ℝ) * u)) * (∑ j : Fin (N * N), (π (B j.castSucc)).toReal) +
                  (π (Ioi (N : ℝ))).toReal := by
              rw [Fin.sum_univ_castSucc]
              have h1 : ∀ j : Fin (N * N),
                  (if (j.castSucc : Fin (N * N + 1)).1 < N * N then
                    (1 / ((N : ℝ) * u)) * (π (B j.castSucc)).toReal else (π (B j.castSucc)).toReal) =
                  (1 / ((N : ℝ) * u)) * (π (B j.castSucc)).toReal := fun j => by
                rw [Fin.val_castSucc, if_pos j.2]
              simp_rw [h1, ← Finset.mul_sum]
              simp [Fin.last, B]
            rw [hlast]
            have hsum_le : ∑ j : Fin (N * N), (π (B j.castSucc)).toReal ≤ 1 := by
              rw [← hsum_all, Fin.sum_univ_castSucc]
              have hnn : 0 ≤ (π (B (Fin.last (N * N)))).toReal := ENNReal.toReal_nonneg
              linarith
            have hN_cast : (N : ℝ) = (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
            rw [hN_cast]
            have hpos_coef : 0 ≤ 1 / (((k : ℝ) + 1) * u) := by positivity
            nlinarith
  choose ν hν_prob L_seq hν_char hL0 hL_err using happrox
  have hL_tendsto : ∀ t : ℝ,
      Tendsto (fun k : ℕ => L_seq k (t ^ 2 / 2)) atTop
        (𝓝 (∫ x : ℝ, (x / (x + t ^ 2 / 2)) ∂π)) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
      have hae : ∀ᵐ x ∂π, x / x = 1 := by
        filter_upwards [ae_pos_of_Iic_zero_eq_zero hπ_supp] with x hx using div_self hx.ne'
      rw [integral_congr_ae hae, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, mul_one]
      simp_rw [hL0]
      exact tendsto_const_nhds
    · have hu : 0 < t ^ 2 / 2 := by positivity
      have h1 : Tendsto (fun k : ℕ => 1 / (((k : ℝ) + 1) * (t ^ 2 / 2))) atTop (𝓝 0) := by
        have hbase : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) * (t ^ 2 / 2)⁻¹) atTop
            (𝓝 (0 * (t ^ 2 / 2)⁻¹)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
        rw [zero_mul] at hbase
        refine hbase.congr fun k => ?_
        rw [one_div, one_div, mul_inv]
      have h2 : Tendsto (fun k : ℕ => (π (Ioi ((k : ℝ) + 1))).toReal) atTop (𝓝 0) := by
        have hanti : Antitone (fun k : ℕ => Ioi ((k : ℝ) + 1)) := fun a b hab x hx =>
          mem_Ioi.mpr (lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add_right hab 1) (mem_Ioi.mp hx))
        have hinter : (⋂ k : ℕ, Ioi ((k : ℝ) + 1)) = ∅ := by
          ext x
          simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
          exact ⟨Nat.ceil x, by linarith [Nat.le_ceil x]⟩
        have hmeas_lim := tendsto_measure_iInter_atTop
          (fun k : ℕ => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top π _⟩
        rw [hinter, measure_empty] at hmeas_lim
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_lim
      have herr : Tendsto (fun k : ℕ =>
          1 / (((k : ℝ) + 1) * (t ^ 2 / 2)) + (π (Ioi ((k : ℝ) + 1))).toReal) atTop (𝓝 0) := by
        simpa using h1.add h2
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) herr
      simpa [Real.norm_eq_abs] using hL_err k (t ^ 2 / 2) hu
  have hchar_tendsto : ∀ t : ℝ,
      Tendsto (fun k : ℕ => charFun (ν k) t) atTop
        (𝓝 (((∫ x : ℝ, (x / (x + t ^ 2 / 2)) ∂π) ^ ((1 : ℝ) / n) : ℝ) : ℂ)) := by
    intro t
    simp_rw [hν_char]
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    exact (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (1 : ℝ) / n)).continuousAt.tendsto.comp
      (hL_tendsto t)
  have hf_cont : ContinuousAt
      (fun t : ℝ => (((∫ x : ℝ, (x / (x + t ^ 2 / 2)) ∂π) ^ ((1 : ℝ) / n) : ℝ) : ℂ)) 0 := by
    have hcont_int : Continuous (fun t : ℝ => ∫ x : ℝ, (x / (x + t ^ 2 / 2)) ∂π) := by
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · intro t
        exact (measurable_id.div (measurable_id.add measurable_const)).aestronglyMeasurable
      · intro t
        filter_upwards [ae_pos_of_Iic_zero_eq_zero hπ_supp] with x hx
        rw [Real.norm_of_nonneg (div_nonneg hx.le (by positivity)),
          div_le_one (by positivity)]
        linarith [sq_nonneg t]
      · filter_upwards [ae_pos_of_Iic_zero_eq_zero hπ_supp] with x hx
        exact continuous_const.div (continuous_const.add (by fun_prop))
          fun t => (by positivity : x + t ^ 2 / 2 ≠ 0)
    exact Complex.continuous_ofReal.continuousAt.comp
      (((Real.continuous_rpow_const (by positivity)).comp hcont_int).continuousAt)
  obtain ⟨ν_lim, hν_lim_char, _⟩ :=
    exists_probMeasure_of_tendsto_charFun (μ := ν) hf_cont hchar_tendsto
  refine ⟨(ν_lim : Measure ℝ), ν_lim.prop, ?_⟩
  rw [pi_sum_eq_iff_charFun]
  intro t
  rw [hν_lim_char t, hchar_π t, ← Complex.ofReal_pow]
  congr 1
  have hint_nn : 0 ≤ ∫ x : ℝ, (x / (x + t ^ 2 / 2)) ∂π := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_pos_of_Iic_zero_eq_zero hπ_supp] with x hx
    exact div_nonneg hx.le (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hint_nn,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]

/-! ## Section 5: Positive `p`-Stable Laplace Transform and `0 < p ≤ 1` Case -/

lemma integrableOn_Ioi_piecewise_rpow {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fun x : ℝ => if x ≤ 1 then a * x ^ (-p) else b * x ^ (-1 - p))
      (Ioi 0) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have h1 : IntegrableOn (fun x : ℝ => a * x ^ (-p)) (Ioc 0 1) volume := by
      have hi : IntervalIntegrable (fun x : ℝ => x ^ (-p)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).const_mul a
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp [(mem_Ioc.mp hx).2]
  · have h2 : IntegrableOn (fun x : ℝ => b * x ^ (-1 - p)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul b
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [not_le.mpr (mem_Ioi.mp hx)]

lemma rpow_eq_integral_one_sub_exp {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r) :
    (p / Real.Gamma (1 - p)) *
      ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-r * x)) * x ^ (-1 - p) = r ^ p := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [Real.zero_rpow hp0.ne']
  have hint : IntegrableOn (fun x : ℝ => (1 - Real.exp (-r * x)) * x ^ (-1 - p))
      (Ioi 0) volume := by
    refine (integrableOn_Ioi_piecewise_rpow (a := r) (b := 1) hp0 hp1).mono'
      ((by fun_prop : Measurable fun x : ℝ => 1 - Real.exp (-r * x)).mul
        (measurable_id.pow_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have h1 : 0 ≤ 1 - Real.exp (-r * x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [Real.norm_of_nonneg (mul_nonneg h1 (Real.rpow_nonneg hx0.le _))]
    by_cases hx1 : x ≤ 1
    · rw [if_pos hx1]
      have h2 : 1 - Real.exp (-r * x) ≤ r * x := by linarith [Real.add_one_le_exp (-r * x)]
      calc (1 - Real.exp (-r * x)) * x ^ (-1 - p)
          ≤ (r * x) * x ^ (-1 - p) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
        _ = r * (x ^ (1 : ℝ) * x ^ (-1 - p)) := by rw [Real.rpow_one]; ring
        _ = r * x ^ (-p) := by rw [← Real.rpow_add hx0]; congr 2; ring
    · rw [if_neg hx1, one_mul]
      have h2 : 1 - Real.exp (-r * x) ≤ 1 := by linarith [Real.exp_pos (-r * x)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) h2
  have htonelli :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-r * x)) * x ^ (-1 - p)) =
      ENNReal.ofReal (Real.Gamma (1 - p) * r ^ p / p) := by
    let F : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-z.2 * z.1) * z.1 ^ (-p))
    have hF_meas : Measurable F :=
      ENNReal.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst)).mul
          (measurable_fst.pow_const _))
    have hleft :
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-r * x)) * x ^ (-1 - p)) =
        ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) r, F (x, t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx
      have hint_t : IntegrableOn (fun t : ℝ => Real.exp (-t * x) * x ^ (-p)) (Ioo 0 r) volume :=
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-t * x) * x ^ (-p)).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_pos.le,
        intervalIntegral.integral_mul_const]
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun t : ℝ => -Real.exp (-t * x) / x) (Real.exp (-t * x)) t := by
        intro t _
        have hlin : HasDerivAt (fun t : ℝ => -t * x) (-x) t := by
          simpa using (hasDerivAt_id' t).neg.mul_const x
        have h2 := hlin.exp.neg.div_const x
        have hsimp : -(Real.exp (-t * x) * -x) / x = Real.exp (-t * x) := by
          field_simp [hx0.ne']
        rwa [hsimp] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t * x)).intervalIntegrable _ _)]
      simp only [neg_zero, zero_mul, Real.exp_zero]
      have hpow : x ^ (-p) / x = x ^ (-1 - p) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx0]
        congr 1; ring
      rw [show (-Real.exp (-r * x) / x - -1 / x) * x ^ (-p) =
          (1 - Real.exp (-r * x)) * (x ^ (-p) / x) by ring, hpow]
    have hright :
        ∫⁻ t in Ioo (0 : ℝ) r, ∫⁻ x in Ioi (0 : ℝ), F (x, t) =
        ENNReal.ofReal (Real.Gamma (1 - p) * r ^ p / p) := by
      have hinner : ∀ t ∈ Ioo (0 : ℝ) r,
          ∫⁻ x in Ioi (0 : ℝ), F (x, t) = ENNReal.ofReal (Real.Gamma (1 - p) * t ^ (p - 1)) := by
        intro t ht
        have ht0 : 0 < t := ht.1
        have hint_x : IntegrableOn (fun x : ℝ => Real.exp (-t * x) * x ^ (-p)) (Ioi 0) volume := by
          have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -p) (b := t)
            (by linarith) zero_lt_one ht0
          refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
          simp only [Real.rpow_one]
          rw [mul_comm]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.out.le _))]
        congr 1
        have heq_f : EqOn (fun x : ℝ => Real.exp (-t * x) * x ^ (-p))
            (fun x : ℝ => x ^ ((1 - p) - 1) * Real.exp (-(t * x))) (Ioi 0) := by
          intro x _
          dsimp only
          rw [show (1 - p) - 1 = -p by ring, neg_mul, mul_comm]
        rw [setIntegral_congr_fun measurableSet_Ioi heq_f,
          Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) ht0]
        have hpow : (1 / t) ^ (1 - p) = t ^ (p - 1) := by
          rw [one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
          congr 1; ring
        rw [hpow, mul_comm]
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
      have hint_t : IntegrableOn (fun t : ℝ => Real.Gamma (1 - p) * t ^ (p - 1))
          (Ioo 0 r) volume := by
        have hi : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 r :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mp hi).mono_set
          Ioo_subset_Ioc_self).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
          mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.rpow_nonneg ht.1.le _))]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_pos.le,
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < p - 1))]
      simp only [sub_add_cancel, Real.zero_rpow hp0.ne', sub_zero]
      ring
    rw [hleft, lintegral_lintegral_swap hF_meas.aemeasurable, hright]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.out])))
        (Real.rpow_nonneg hx.out.le _))] at htonelli
  have hint0 : 0 ≤ ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-r * x)) * x ^ (-1 - p) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.out])))
        (Real.rpow_nonneg hx.out.le _)
  have hGamma : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  have hval := (ENNReal.ofReal_eq_ofReal_iff hint0 (by positivity)).mp htonelli
  rw [hval]
  field_simp [hp0.ne', hGamma.ne']

lemma exists_pos_stable_measure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧
      ∀ r : ℝ, 0 ≤ r → ∫ s : ℝ, Real.exp (-r * s) ∂μ = Real.exp (-r ^ p) := by
  have hGamma : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k => by dsimp [eps]; positivity
  have hpareto_int : ∀ k : ℕ,
      ∫ x in Ioi (eps k), p * (eps k) ^ p * x ^ (-1 - p) = 1 := by
    intro k
    have hderiv : ∀ x ∈ Ici (eps k),
        HasDerivAt (fun y : ℝ => -(eps k) ^ p * y ^ (-p))
          (p * (eps k) ^ p * x ^ (-1 - p)) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le (heps_pos k) (mem_Ici.mp hx)
      have h1 := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hx0.ne')).const_mul (-(eps k) ^ p)
      have hsimp : -(eps k) ^ p * (-p * x ^ (-p - 1)) = p * (eps k) ^ p * x ^ (-1 - p) := by
        rw [show -p - 1 = -1 - p by ring]; ring
      rwa [hsimp] at h1
    have htend : Tendsto (fun y : ℝ => -(eps k) ^ p * y ^ (-p)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hp0).const_mul (-(eps k) ^ p)
    have hint : IntegrableOn (fun x : ℝ => p * (eps k) ^ p * x ^ (-1 - p)) (Ioi (eps k)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (heps_pos k)).const_mul _
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    have hpow : (eps k) ^ p * (eps k) ^ (-p) = 1 := by
      rw [← Real.rpow_add (heps_pos k), add_neg_cancel, Real.rpow_zero]
    linarith
  let ρ : ℕ → Measure ℝ := fun k =>
    volume.withDensity (fun x : ℝ =>
      if eps k < x then ENNReal.ofReal (p * (eps k) ^ p * x ^ (-1 - p)) else 0)
  have hρ_prob : ∀ k : ℕ, IsProbabilityMeasure (ρ k) := by
    intro k
    constructor
    dsimp [ρ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have heq : (fun x : ℝ =>
        if eps k < x then ENNReal.ofReal (p * (eps k) ^ p * x ^ (-1 - p)) else 0) =
        (Ioi (eps k)).indicator (fun x => ENNReal.ofReal (p * (eps k) ^ p * x ^ (-1 - p))) := by
      ext x; simp [Set.indicator]
    rw [heq, lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_Ioi_rpow_of_lt (by linarith) (heps_pos k)).const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
          mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans (heps_pos k) hx).le _)),
      hpareto_int k, ENNReal.ofReal_one]
  have hρ_Iio : ∀ k : ℕ, ρ k (Iio 0) = 0 := by
    intro k
    dsimp [ρ]
    rw [withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun x hx => ?_
    have hnot : ¬ (eps k < x) := by linarith [heps_pos k, mem_Iio.mp hx]
    simp [hnot]
  let Λ : ℕ → ℝ := fun k => (eps k) ^ (-p) / Real.Gamma (1 - p)
  have hΛ_nn : ∀ k : ℕ, 0 ≤ Λ k := fun k => by dsimp [Λ]; positivity
  let μ_seq : ℕ → Measure ℝ := fun k => compoundPoisson (Λ k) (ρ k)
  have hμ_prob : ∀ k : ℕ, IsProbabilityMeasure (μ_seq k) := fun k => by
    have := hρ_prob k
    exact isProbabilityMeasure_compoundPoisson (hΛ_nn k) (ρ k)
  have hμ_Iio : ∀ k : ℕ, μ_seq k (Iio 0) = 0 := fun k => by
    have := hρ_prob k
    exact compoundPoisson_Iio_zero_eq_zero (hρ_Iio k)
  have hcoeff : ∀ k : ℕ, Λ k * (p * (eps k) ^ p) = p / Real.Gamma (1 - p) := by
    intro k
    dsimp [Λ]
    have hpow : (eps k) ^ (-p) * (eps k) ^ p = 1 := by
      rw [← Real.rpow_add (heps_pos k), neg_add_cancel, Real.rpow_zero]
    calc (eps k) ^ (-p) / Real.Gamma (1 - p) * (p * (eps k) ^ p)
        = (p / Real.Gamma (1 - p)) * ((eps k) ^ (-p) * (eps k) ^ p) := by ring
      _ = p / Real.Gamma (1 - p) := by rw [hpow, mul_one]
  have hμ_char : ∀ (k : ℕ) (t : ℝ),
      charFun (μ_seq k) t = Complex.exp (↑(p / Real.Gamma (1 - p)) *
        ∫ x in Ioi (eps k), (Complex.exp (↑(t * x) * Complex.I) - 1) * ↑(x ^ (-1 - p))) := by
    intro k t
    have := hρ_prob k
    dsimp [μ_seq]
    rw [charFun_compoundPoisson (hΛ_nn k) (ρ k) t]
    congr 1
    have hρ_cf : charFun (ρ k) t =
        ∫ x in Ioi (eps k), (↑(p * (eps k) ^ p * x ^ (-1 - p)) : ℂ) *
          Complex.exp (↑(t * x) * Complex.I) := by
      rw [charFun_apply_real]
      dsimp [ρ]
      have hm_dens : Measurable (fun x : ℝ =>
          if eps k < x then ENNReal.ofReal (p * (eps k) ^ p * x ^ (-1 - p)) else 0) :=
        Measurable.ite measurableSet_Ioi
          (ENNReal.continuous_ofReal.measurable.comp
            ((measurable_id.pow_const _).const_mul _)) measurable_const
      rw [integral_withDensity_eq_integral_toReal_smul hm_dens
        (ae_of_all _ fun x => by split_ifs <;> simp)]
      have heq : (fun x : ℝ =>
          (if eps k < x then ENNReal.ofReal (p * (eps k) ^ p * x ^ (-1 - p)) else 0).toReal •
            Complex.exp (↑t * ↑x * Complex.I)) =
          (Ioi (eps k)).indicator (fun x : ℝ =>
            (↑(p * (eps k) ^ p * x ^ (-1 - p)) : ℂ) * Complex.exp (↑(t * x) * Complex.I)) := by
        ext x
        by_cases hx : eps k < x
        · have hx0 : 0 < x := lt_trans (heps_pos k) hx
          have hnn : 0 ≤ p * (eps k) ^ p * x ^ (-1 - p) :=
            mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)
          simp only [if_pos hx, Set.indicator_of_mem (show x ∈ Ioi (eps k) from hx),
            Complex.real_smul]
          rw [ENNReal.toReal_ofReal hnn]
          push_cast
          ring
        · simp [if_neg hx, Set.indicator_of_notMem (show x ∉ Ioi (eps k) from hx)]
      rw [heq, integral_indicator measurableSet_Ioi]
    have hsub : charFun (ρ k) t - 1 =
        (↑(p * (eps k) ^ p) : ℂ) *
          ∫ x in Ioi (eps k), (Complex.exp (↑(t * x) * Complex.I) - 1) * ↑(x ^ (-1 - p)) := by
      have h1_eq : (1 : ℂ) = ∫ x in Ioi (eps k), (↑(p * (eps k) ^ p * x ^ (-1 - p)) : ℂ) := by
        rw [integral_complex_ofReal, hpareto_int k, Complex.ofReal_one]
      have hint1 : IntegrableOn (fun x : ℝ =>
          (↑(p * (eps k) ^ p * x ^ (-1 - p)) : ℂ) * Complex.exp (↑(t * x) * Complex.I))
          (Ioi (eps k)) volume := by
        refine ((integrableOn_Ioi_rpow_of_lt (a := -1 - p) (by linarith) (heps_pos k)).const_mul
          (p * (eps k) ^ p)).mono'
          ((Complex.continuous_ofReal.measurable.comp
            ((measurable_id.pow_const _).const_mul _)).mul (by fun_prop)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans (heps_pos k) hx
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _))]
      have hint2 : IntegrableOn (fun x : ℝ => (↑(p * (eps k) ^ p * x ^ (-1 - p)) : ℂ))
          (Ioi (eps k)) volume := by
        refine ((integrableOn_Ioi_rpow_of_lt (a := -1 - p) (by linarith) (heps_pos k)).const_mul
          (p * (eps k) ^ p)).mono'
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_id.pow_const _).const_mul _)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans (heps_pos k) hx
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _))]
      calc charFun (ρ k) t - 1
          = (∫ x in Ioi (eps k), (↑(p * (eps k) ^ p * x ^ (-1 - p)) : ℂ) *
                Complex.exp (↑(t * x) * Complex.I)) -
              (∫ x in Ioi (eps k), (↑(p * (eps k) ^ p * x ^ (-1 - p)) : ℂ)) := by
            rw [hρ_cf, ← h1_eq]
        _ = ∫ x in Ioi (eps k), ((↑(p * (eps k) ^ p * x ^ (-1 - p)) : ℂ) *
                Complex.exp (↑(t * x) * Complex.I) -
              (↑(p * (eps k) ^ p * x ^ (-1 - p)) : ℂ)) := (integral_sub hint1 hint2).symm
        _ = (↑(p * (eps k) ^ p) : ℂ) *
              ∫ x in Ioi (eps k), (Complex.exp (↑(t * x) * Complex.I) - 1) * ↑(x ^ (-1 - p)) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
            push_cast
            ring
    rw [hsub, ← mul_assoc, ← Complex.ofReal_mul, hcoeff k]
  -- Pointwise convergence of charFun (μ_seq k) t and continuity at 0
  let ψ : ℝ → ℂ := fun t => Complex.exp (↑(p / Real.Gamma (1 - p)) *
    ∫ x in Ioi (0 : ℝ), (Complex.exp (↑(t * x) * Complex.I) - 1) * ↑(x ^ (-1 - p)))
  have hnorm_bound : ∀ (t x : ℝ), 0 < x →
      ‖(Complex.exp (↑(t * x) * Complex.I) - 1) * (↑(x ^ (-1 - p)) : ℂ)‖ ≤
        if x ≤ 1 then |t| * x ^ (-p) else 2 * x ^ (-1 - p) := by
    intro t x hx0
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    by_cases hx1 : x ≤ 1
    · rw [if_pos hx1]
      have hce : ‖Complex.exp (↑(t * x) * Complex.I) - 1‖ ≤ |t| * x := by
        have h1 : ‖Complex.exp (Complex.I * ↑(t * x)) - 1‖ ≤ ‖t * x‖ :=
          Real.norm_exp_I_mul_ofReal_sub_one_le
        rw [mul_comm Complex.I, Real.norm_eq_abs, abs_mul, abs_of_pos hx0] at h1
        exact h1
      calc ‖Complex.exp (↑(t * x) * Complex.I) - 1‖ * x ^ (-1 - p)
          ≤ (|t| * x) * x ^ (-1 - p) :=
            mul_le_mul_of_nonneg_right hce (Real.rpow_nonneg hx0.le _)
        _ = |t| * (x ^ (1 : ℝ) * x ^ (-1 - p)) := by rw [Real.rpow_one]; ring
        _ = |t| * x ^ (-p) := by rw [← Real.rpow_add hx0]; congr 2; ring
    · rw [if_neg hx1]
      have h2 : ‖Complex.exp (↑(t * x) * Complex.I) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (↑(t * x) * Complex.I) - 1‖
            ≤ ‖Complex.exp (↑(t * x) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
  have hchar_lim : ∀ t : ℝ, Tendsto (fun k : ℕ => charFun (μ_seq k) t) atTop (𝓝 (ψ t)) := by
    intro t
    simp_rw [hμ_char]
    refine Complex.continuous_exp.continuousAt.tendsto.comp
      (Tendsto.const_mul _ ?_)
    have heq_ind : ∀ k : ℕ,
        ∫ x in Ioi (eps k), (Complex.exp (↑(t * x) * Complex.I) - 1) * ↑(x ^ (-1 - p)) =
        ∫ x in Ioi (0 : ℝ), (Ioi (eps k)).indicator
          (fun x : ℝ => (Complex.exp (↑(t * x) * Complex.I) - 1) * ↑(x ^ (-1 - p))) x := by
      intro k
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi (heps_pos k).le)]
    simp_rw [heq_ind]
    refine tendsto_integral_of_dominated_convergence
      (fun x : ℝ => if x ≤ 1 then |t| * x ^ (-p) else 2 * x ^ (-1 - p)) ?_
      (integrableOn_Ioi_piecewise_rpow hp0 hp1) ?_ ?_
    · intro k
      have hm1 : Measurable (fun x : ℝ =>
          (Complex.exp (↑(t * x) * Complex.I) - 1) * (↑(x ^ (-1 - p)) : ℂ)) :=
        (by fun_prop : Measurable fun x : ℝ => Complex.exp (↑(t * x) * Complex.I) - 1).mul
          (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _))
      exact (hm1.indicator measurableSet_Ioi).aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      by_cases hkx : eps k < x
      · rw [Set.indicator_of_mem (show x ∈ Ioi (eps k) from hkx)]
        exact hnorm_bound t x hx0
      · rw [Set.indicator_of_notMem (show x ∉ Ioi (eps k) from hkx), norm_zero]
        split_ifs <;> positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have heps0 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hev : ∀ᶠ k in atTop, eps k < x := heps0.eventually (gt_mem_nhds hx)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
      dsimp only
      rw [Set.indicator_of_mem (show x ∈ Ioi (eps k) from hk)]
  have hψ_cont : ContinuousAt ψ 0 := by
    dsimp [ψ]
    refine Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul ?_)
    refine continuousAt_of_dominated (bound := fun x : ℝ =>
        if x ≤ 1 then (1 : ℝ) * x ^ (-p) else 2 * x ^ (-1 - p)) ?_ ?_
      (integrableOn_Ioi_piecewise_rpow hp0 hp1) ?_
    · exact Eventually.of_forall fun t =>
        ((by fun_prop : Measurable fun x : ℝ => Complex.exp (↑(t * x) * Complex.I) - 1).mul
          (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      have ht1 : |t| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        exact ht.le
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      refine (hnorm_bound t x hx).trans ?_
      by_cases hx1 : x ≤ 1
      · rw [if_pos hx1, if_pos hx1]
        exact mul_le_mul_of_nonneg_right ht1 (Real.rpow_nonneg hx.out.le _)
      · rw [if_neg hx1, if_neg hx1]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
          continuous_const)).sub continuous_const).mul continuous_const |>.continuousAt
  obtain ⟨μ_lim, _, hμ_weak⟩ :=
    exists_probMeasure_of_tendsto_charFun (μ := μ_seq) hψ_cont hchar_lim
  -- Show μ_lim (Iio 0) = 0 using bounded continuous test function 1 - exp(min x 0)
  have hμ_lim_Iio : (μ_lim : Measure ℝ) (Iio 0) = 0 := by
    let htest : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x => 1 - Real.exp (min x 0), by fun_prop⟩ 1 fun x y => by
          dsimp only [ContinuousMap.coe_mk]
          have hx1 : 0 < Real.exp (min x 0) := Real.exp_pos _
          have hx2 : Real.exp (min x 0) ≤ 1 := Real.exp_le_one_iff.mpr (min_le_right x 0)
          have hy1 : 0 < Real.exp (min y 0) := Real.exp_pos _
          have hy2 : Real.exp (min y 0) ≤ 1 := Real.exp_le_one_iff.mpr (min_le_right y 0)
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_weak) htest
    have hzero : ∀ k : ℕ, ∫ x : ℝ, htest x ∂(toProb (μ_seq k) : Measure ℝ) = 0 := by
      intro k
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_nonneg_of_Iio_zero_eq_zero (hμ_Iio k)] with x hx
      simp [htest, min_eq_right hx]
    simp_rw [hzero] at hlim
    have hint0 : ∫ x : ℝ, htest x ∂(μ_lim : Measure ℝ) = 0 :=
      tendsto_nhds_unique hlim tendsto_const_nhds
    have hae0 : ∀ᵐ x ∂(μ_lim : Measure ℝ), htest x = 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun x => sub_nonneg.mpr (Real.exp_le_one_iff.mpr (min_le_right x 0)))
        (htest.integrable _)).mp hint0
    rw [ae_iff] at hae0
    refine measure_mono_null ?_ hae0
    intro x hx
    simp only [mem_ofPred_eq]
    have hlt1 : Real.exp (min x 0) < 1 := by
      rw [min_eq_left (mem_Iio.mp hx).le, Real.exp_lt_one_iff]
      exact mem_Iio.mp hx
    exact (sub_pos.mpr hlt1).ne'
  -- Show Laplace transform of μ_lim equals exp(-r^p) for all r ≥ 0
  have hμ_laplace : ∀ r : ℝ, 0 ≤ r →
      ∫ s : ℝ, Real.exp (-r * max s 0) ∂(μ_lim : Measure ℝ) = Real.exp (-r ^ p) := by
    intro r hr
    let gtest : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x => Real.exp (-r * max x 0), by fun_prop⟩ 1 fun x y => by
          dsimp only [ContinuousMap.coe_mk]
          have hx1 : 0 < Real.exp (-r * max x 0) := Real.exp_pos _
          have hx2 : Real.exp (-r * max x 0) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [le_max_right x 0])
          have hy1 : 0 < Real.exp (-r * max y 0) := Real.exp_pos _
          have hy2 : Real.exp (-r * max y 0) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [le_max_right y 0])
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith
    have hlim1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_weak) gtest
    have hseq_eq : ∀ k : ℕ,
        ∫ s : ℝ, gtest s ∂(toProb (μ_seq k) : Measure ℝ) =
        Real.exp ((p / Real.Gamma (1 - p)) *
          ∫ x in Ioi (eps k), (Real.exp (-r * x) - 1) * x ^ (-1 - p)) := by
      intro k
      have := hρ_prob k
      change ∫ s : ℝ, Real.exp (-r * max s 0) ∂(compoundPoisson (Λ k) (ρ k)) = _
      rw [laplace_compoundPoisson (hΛ_nn k) hr (hρ_Iio k)]
      congr 1
      have hρ_int : ∫ x : ℝ, Real.exp (-r * max x 0) ∂(ρ k) =
          ∫ x in Ioi (eps k), p * (eps k) ^ p * x ^ (-1 - p) * Real.exp (-r * x) := by
        dsimp [ρ]
        have hm_dens : Measurable (fun x : ℝ =>
            if eps k < x then ENNReal.ofReal (p * (eps k) ^ p * x ^ (-1 - p)) else 0) :=
          Measurable.ite measurableSet_Ioi
            (ENNReal.continuous_ofReal.measurable.comp
              ((measurable_id.pow_const _).const_mul _)) measurable_const
        rw [integral_withDensity_eq_integral_toReal_smul hm_dens
          (ae_of_all _ fun x => by split_ifs <;> simp)]
        have heq : (fun x : ℝ =>
            (if eps k < x then ENNReal.ofReal (p * (eps k) ^ p * x ^ (-1 - p)) else 0).toReal •
              Real.exp (-r * max x 0)) =
            (Ioi (eps k)).indicator (fun x : ℝ =>
              p * (eps k) ^ p * x ^ (-1 - p) * Real.exp (-r * x)) := by
          ext x
          by_cases hx : eps k < x
          · have hx0 : 0 < x := lt_trans (heps_pos k) hx
            have hnn : 0 ≤ p * (eps k) ^ p * x ^ (-1 - p) :=
              mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)
            simp only [if_pos hx, Set.indicator_of_mem (show x ∈ Ioi (eps k) from hx),
              smul_eq_mul, max_eq_left hx0.le]
            rw [ENNReal.toReal_ofReal hnn]
          · simp [if_neg hx, Set.indicator_of_notMem (show x ∉ Ioi (eps k) from hx)]
        rw [heq, integral_indicator measurableSet_Ioi]
      have hint1 : IntegrableOn (fun x : ℝ => p * (eps k) ^ p * x ^ (-1 - p) * Real.exp (-r * x))
          (Ioi (eps k)) volume := by
        refine ((integrableOn_Ioi_rpow_of_lt (a := -1 - p) (by linarith) (heps_pos k)).const_mul
          (p * (eps k) ^ p)).mono'
          (((measurable_id.pow_const _).const_mul _).mul (by fun_prop)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans (heps_pos k) hx
        have hpos1 : 0 ≤ p * (eps k) ^ p * x ^ (-1 - p) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)
        rw [Real.norm_of_nonneg (mul_nonneg hpos1 (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right hpos1 (Real.exp_le_one_iff.mpr (by nlinarith))
      have hint2 : IntegrableOn (fun x : ℝ => p * (eps k) ^ p * x ^ (-1 - p))
          (Ioi (eps k)) volume :=
        (integrableOn_Ioi_rpow_of_lt (a := -1 - p) (by linarith) (heps_pos k)).const_mul _
      calc Λ k * ((∫ x : ℝ, Real.exp (-r * max x 0) ∂(ρ k)) - 1)
          = Λ k * ((∫ x in Ioi (eps k), p * (eps k) ^ p * x ^ (-1 - p) * Real.exp (-r * x)) -
              ∫ x in Ioi (eps k), p * (eps k) ^ p * x ^ (-1 - p)) := by
            rw [hρ_int, hpareto_int k]
        _ = Λ k * ∫ x in Ioi (eps k),
              (p * (eps k) ^ p * x ^ (-1 - p) * Real.exp (-r * x) -
                p * (eps k) ^ p * x ^ (-1 - p)) := by
            rw [integral_sub hint1 hint2]
        _ = (p / Real.Gamma (1 - p)) *
              ∫ x in Ioi (eps k), (Real.exp (-r * x) - 1) * x ^ (-1 - p) := by
            rw [← hcoeff k, mul_assoc]
            congr 1
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have hlim2 : Tendsto (fun k : ℕ =>
        Real.exp ((p / Real.Gamma (1 - p)) *
          ∫ x in Ioi (eps k), (Real.exp (-r * x) - 1) * x ^ (-1 - p))) atTop
        (𝓝 (Real.exp (-r ^ p))) := by
      have hint_lim : Tendsto (fun k : ℕ =>
          ∫ x in Ioi (eps k), (Real.exp (-r * x) - 1) * x ^ (-1 - p)) atTop
          (𝓝 (∫ x in Ioi (0 : ℝ), (Real.exp (-r * x) - 1) * x ^ (-1 - p))) := by
        have heq_ind : ∀ k : ℕ,
            ∫ x in Ioi (eps k), (Real.exp (-r * x) - 1) * x ^ (-1 - p) =
            ∫ x in Ioi (0 : ℝ), (Ioi (eps k)).indicator
              (fun x : ℝ => (Real.exp (-r * x) - 1) * x ^ (-1 - p)) x := by
          intro k
          rw [setIntegral_indicator measurableSet_Ioi,
            inter_eq_right.mpr (Ioi_subset_Ioi (heps_pos k).le)]
        simp_rw [heq_ind]
        refine tendsto_integral_of_dominated_convergence
          (fun x : ℝ => if x ≤ 1 then r * x ^ (-p) else 1 * x ^ (-1 - p)) ?_
          (integrableOn_Ioi_piecewise_rpow hp0 hp1) ?_ ?_
        · intro k
          exact (((by fun_prop : Measurable fun x : ℝ => Real.exp (-r * x) - 1).mul
            (measurable_id.pow_const _)).indicator measurableSet_Ioi).aestronglyMeasurable
        · intro k
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := hx
          by_cases hkx : eps k < x
          · rw [Set.indicator_of_mem (show x ∈ Ioi (eps k) from hkx)]
            have h1 : Real.exp (-r * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub,
              abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
            by_cases hx1 : x ≤ 1
            · rw [if_pos hx1]
              have h2 : 1 - Real.exp (-r * x) ≤ r * x := by linarith [Real.add_one_le_exp (-r * x)]
              calc (1 - Real.exp (-r * x)) * x ^ (-1 - p)
                  ≤ (r * x) * x ^ (-1 - p) :=
                    mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
                _ = r * (x ^ (1 : ℝ) * x ^ (-1 - p)) := by rw [Real.rpow_one]; ring
                _ = r * x ^ (-p) := by rw [← Real.rpow_add hx0]; congr 2; ring
            · rw [if_neg hx1, one_mul]
              exact mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) (by linarith [Real.exp_pos (-r * x)])
          · rw [Set.indicator_of_notMem (show x ∉ Ioi (eps k) from hkx), norm_zero]
            split_ifs <;> positivity
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have heps0 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          have hev : ∀ᶠ k in atTop, eps k < x := heps0.eventually (gt_mem_nhds hx)
          refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
          dsimp only
          rw [Set.indicator_of_mem (show x ∈ Ioi (eps k) from hk)]
      have hval : (p / Real.Gamma (1 - p)) *
          ∫ x in Ioi (0 : ℝ), (Real.exp (-r * x) - 1) * x ^ (-1 - p) = -r ^ p := by
        have hneg : (fun x : ℝ => (Real.exp (-r * x) - 1) * x ^ (-1 - p)) =
            fun x : ℝ => -((1 - Real.exp (-r * x)) * x ^ (-1 - p)) := by ext x; ring
        rw [hneg, integral_neg, mul_neg, rpow_eq_integral_one_sub_exp hp0 hp1 hr]
      rw [← hval]
      exact Real.continuous_exp.continuousAt.tendsto.comp (hint_lim.const_mul _)
    simp_rw [hseq_eq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  -- Show μ_lim ({0}) = 0 by sending r → ∞
  have hμ_lim_zero : (μ_lim : Measure ℝ) ({0} : Set ℝ) = 0 := by
    have hlimA : Tendsto (fun k : ℕ =>
        ∫ s : ℝ, Real.exp (-((k : ℝ) + 1) * max s 0) ∂(μ_lim : Measure ℝ)) atTop
        (𝓝 (∫ s : ℝ, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) s ∂(μ_lim : Measure ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun _ => by fun_prop) (integrable_const 1) ?_ ?_
      · intro k
        refine ae_of_all _ fun s => ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        nlinarith [le_max_right s 0]
      · filter_upwards [ae_nonneg_of_Iio_zero_eq_zero hμ_lim_Iio] with s hs
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · simp [Set.indicator]
        · rw [Set.indicator_of_notMem (by simpa using hs_pos.ne')]
          have hlin : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * s) atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hs_pos
          have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
          refine hexp.congr fun k => ?_
          dsimp only [Function.comp_def]
          rw [max_eq_left hs, neg_mul]
    have hlimB : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) + 1) ^ p)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_rpow_atTop hp0).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have heq_seq : (fun k : ℕ =>
        ∫ s : ℝ, Real.exp (-((k : ℝ) + 1) * max s 0) ∂(μ_lim : Measure ℝ)) =
        fun k : ℕ => Real.exp (-((k : ℝ) + 1) ^ p) := by
      ext k
      exact hμ_laplace ((k : ℝ) + 1) (by positivity)
    rw [heq_seq] at hlimA
    have hint_eq : ∫ s : ℝ, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) s ∂(μ_lim : Measure ℝ) = 0 :=
      tendsto_nhds_unique hlimA hlimB
    rw [integral_indicator_one (measurableSet_singleton 0), Measure.real_def] at hint_eq
    exact (ENNReal.toReal_eq_zero_iff _).mp hint_eq |>.resolve_right (measure_ne_top _ _)
  have hμ_lim_Iic : (μ_lim : Measure ℝ) (Iic 0) = 0 := by
    have hU : Iic (0 : ℝ) = Iio 0 ∪ {0} := (Iio_union_right (a := (0 : ℝ))).symm
    rw [hU]
    exact measure_union_null hμ_lim_Iio hμ_lim_zero
  refine ⟨(μ_lim : Measure ℝ), μ_lim.prop, hμ_lim_Iic, fun r hr => ?_⟩
  rw [← hμ_laplace r hr]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_of_Iic_zero_eq_zero hμ_lim_Iic] with s hs
  rw [max_eq_left hs.le]

lemma infinitelyDivisible_law_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    OMA.S_mo_166272.infinitelyDivisible (OMA.S_mo_166272.law p) := by
  have : IsProbabilityMeasure (OMA.S_mo_166272.law p) := isProbabilityMeasure_law hp0
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · -- Case p = 1: Laplace distribution (Dirac mixing measure at s = 1)
    refine infinitelyDivisible_of_laplace_mixture (muTilde := Measure.dirac 1) ?_ ?_
    · rw [Measure.dirac_apply' _ measurableSet_Iic]
      simp
    · intro t
      rw [integral_dirac, charFun_apply_real, integral_law_eq zero_lt_one]
      have hZ : ∫ y : ℝ, Real.exp (-|y| ^ (1 : ℝ)) = 2 := by
        rw [integral_exp_neg_abs_rpow zero_lt_one]
        norm_num
      rw [hZ, Complex.real_smul]
      have heq : (fun x : ℝ => Real.exp (-|x| ^ (1 : ℝ)) • Complex.exp (↑t * ↑x * Complex.I)) =
          fun x : ℝ => (Real.exp (-1 * |x|) : ℂ) * Complex.exp (↑(t * x) * Complex.I) := by
        ext x
        rw [Real.rpow_one, Complex.real_smul, neg_one_mul]
        congr 2
        push_cast; ring
      rw [heq, integral_exp_neg_mul_abs_mul_cexp zero_lt_one t]
      push_cast
      ring
  · -- Case 0 < p < 1: positive p-stable mixture of Laplace distributions
    obtain ⟨μ_p, hμ_prob, hμ_Iic, hμ_lap⟩ := exists_pos_stable_measure hp0 hp_lt
    have hae_pos : ∀ᵐ s ∂μ_p, 0 < s := ae_pos_of_Iic_zero_eq_zero hμ_Iic
    let Z : ℝ := ∫ x : ℝ, Real.exp (-|x| ^ p)
    have hZ_pos : 0 < Z := integral_exp_neg_abs_rpow_pos hp0
    have hZ_eq : ∫⁻ s : ℝ, (if 0 < s then ENNReal.ofReal (2 / s) else 0) ∂μ_p =
        ENNReal.ofReal Z := by
      let F : ℝ × ℝ → ℝ≥0∞ := fun z =>
        if 0 < z.2 then ENNReal.ofReal (Real.exp (-z.2 * |z.1|)) else 0
      have hF_meas : Measurable F :=
        Measurable.ite (measurableSet_lt measurable_const measurable_snd)
          (ENNReal.continuous_ofReal.measurable.comp
            (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst.abs)))
          measurable_const
      have h1 : ∫⁻ x : ℝ, ∫⁻ s : ℝ, F (x, s) ∂μ_p ∂volume = ENNReal.ofReal Z := by
        have hinner : ∀ x : ℝ, ∫⁻ s : ℝ, F (x, s) ∂μ_p = ENNReal.ofReal (Real.exp (-|x| ^ p)) := by
          intro x
          have hae_eq : (fun s => F (x, s)) =ᵐ[μ_p]
              fun s => ENNReal.ofReal (Real.exp (-|x| * s)) := by
            filter_upwards [hae_pos] with s hs
            dsimp [F]
            rw [if_pos hs, show -s * |x| = -|x| * s by ring]
          rw [lintegral_congr_ae hae_eq]
          have hint_s : Integrable (fun s : ℝ => Real.exp (-|x| * s)) μ_p := by
            refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
            filter_upwards [hae_pos] with s hs
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            nlinarith [abs_nonneg x]
          rw [← ofReal_integral_eq_lintegral_ofReal hint_s
            (ae_of_all _ fun _ => (Real.exp_pos _).le), hμ_lap |x| (abs_nonneg x)]
        simp_rw [hinner]
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_abs_rpow hp0)
          (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      have h2 : ∫⁻ s : ℝ, ∫⁻ x : ℝ, F (x, s) ∂volume ∂μ_p =
          ∫⁻ s : ℝ, (if 0 < s then ENNReal.ofReal (2 / s) else 0) ∂μ_p := by
        refine lintegral_congr fun s => ?_
        by_cases hs : 0 < s
        · simp only [F, if_pos hs]
          have hint_x : Integrable (fun x : ℝ => Real.exp (-s * |x|)) volume := by
            simpa using integrable_exp_neg_mul_abs_rpow zero_lt_one hs
          rw [← ofReal_integral_eq_lintegral_ofReal hint_x
            (ae_of_all _ fun _ => (Real.exp_pos _).le)]
          congr 1
          have hval : ∫ x : ℝ, Real.exp (-s * |x|) = 2 / s := by
            rw [integral_comp_abs (f := fun x => Real.exp (-s * x)),
              integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
            simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
            ring
          exact hval
        · simp [F, if_neg hs]
      rw [← h2, ← lintegral_lintegral_swap hF_meas.aemeasurable, h1]
    let muTilde : Measure ℝ := μ_p.withDensity (fun s : ℝ =>
      if 0 < s then ENNReal.ofReal (2 / (Z * s)) else 0)
    have hmuTilde_prob : IsProbabilityMeasure muTilde := by
      constructor
      dsimp [muTilde]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hfac : (fun s : ℝ => if 0 < s then ENNReal.ofReal (2 / (Z * s)) else 0) =
          fun s : ℝ => ENNReal.ofReal Z⁻¹ * (if 0 < s then ENNReal.ofReal (2 / s) else 0) := by
        ext s
        by_cases hs : 0 < s
        · rw [if_pos hs, if_pos hs, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
          congr 1; field_simp [hZ_pos.ne', hs.ne']
        · simp [if_neg hs]
      have hm_2s : Measurable (fun s : ℝ => if 0 < s then ENNReal.ofReal (2 / s) else 0) :=
        Measurable.ite measurableSet_Ioi
          (ENNReal.continuous_ofReal.measurable.comp (measurable_const.div measurable_id))
          measurable_const
      rw [hfac, lintegral_const_mul _ hm_2s, hZ_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
        inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]
    have hmuTilde_Iic : muTilde (Iic 0) = 0 := by
      dsimp [muTilde]
      rw [withDensity_apply _ measurableSet_Iic]
      refine setLIntegral_eq_zero measurableSet_Iic fun s hs => ?_
      simp [not_lt.mpr (mem_Iic.mp hs)]
    refine infinitelyDivisible_of_laplace_mixture (muTilde := muTilde) hmuTilde_Iic fun t => ?_
    -- Fubini on volume.prod μ_p to compute charFun (law p) t
    let G : ℝ × ℝ → ℂ := fun z =>
      if 0 < z.2 then (Real.exp (-z.2 * |z.1|) : ℂ) * Complex.exp (↑(t * z.1) * Complex.I) else 0
    have hG_meas : Measurable G :=
      Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        ((Complex.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst.abs))).mul
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_fst)).mul
              measurable_const)))
        measurable_const
    have hG_int : Integrable G (volume.prod μ_p) := by
      refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have henorm : ∀ z : ℝ × ℝ, ‖G z‖ₑ =
          if 0 < z.2 then ENNReal.ofReal (Real.exp (-z.2 * |z.1|)) else 0 := by
        intro z
        by_cases hz : 0 < z.2
        · simp only [G, if_pos hz]
          rw [enorm_eq_nnnorm, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I, mul_one,
            Complex.nnnorm_real, ← enorm_eq_nnnorm, Real.enorm_eq_ofReal (Real.exp_pos _).le]
        · simp [G, if_neg hz]
      simp_rw [henorm]
      have hm_norm : Measurable (fun z : ℝ × ℝ =>
          if 0 < z.2 then ENNReal.ofReal (Real.exp (-z.2 * |z.1|)) else 0) :=
        Measurable.ite (measurableSet_lt measurable_const measurable_snd)
          (ENNReal.continuous_ofReal.measurable.comp
            (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst.abs)))
          measurable_const
      rw [lintegral_prod _ hm_norm.aemeasurable]
      have hinner : ∀ x : ℝ,
          ∫⁻ s : ℝ, (if 0 < s then ENNReal.ofReal (Real.exp (-s * |x|)) else 0) ∂μ_p =
          ENNReal.ofReal (Real.exp (-|x| ^ p)) := by
        intro x
        have hae_eq : (fun s => if 0 < s then ENNReal.ofReal (Real.exp (-s * |x|)) else 0) =ᵐ[μ_p]
            fun s => ENNReal.ofReal (Real.exp (-|x| * s)) := by
          filter_upwards [hae_pos] with s hs
          rw [if_pos hs, show -s * |x| = -|x| * s by ring]
        rw [lintegral_congr_ae hae_eq]
        have hint_s : Integrable (fun s : ℝ => Real.exp (-|x| * s)) μ_p := by
          refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
          filter_upwards [hae_pos] with s hs
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          nlinarith [abs_nonneg x]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_s
          (ae_of_all _ fun _ => (Real.exp_pos _).le), hμ_lap |x| (abs_nonneg x)]
      simp_rw [hinner]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_abs_rpow hp0)
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    have hfub_eq : ∫ x : ℝ, ∫ s : ℝ, G (x, s) ∂μ_p ∂volume =
        ∫ s : ℝ, ∫ x : ℝ, G (x, s) ∂volume ∂μ_p :=
      (integral_prod G hG_int).symm.trans (integral_prod_symm G hG_int)
    have hLHS : ∫ x : ℝ, ∫ s : ℝ, G (x, s) ∂μ_p ∂volume =
        ∫ x : ℝ, (Real.exp (-|x| ^ p) : ℂ) * Complex.exp (↑(t * x) * Complex.I) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hae_eq : (fun s => G (x, s)) =ᵐ[μ_p]
          fun s => (Real.exp (-|x| * s) : ℂ) * Complex.exp (↑(t * x) * Complex.I) := by
        filter_upwards [hae_pos] with s hs
        dsimp [G]
        rw [if_pos hs, show -s * |x| = -|x| * s by ring]
      rw [integral_congr_ae hae_eq, integral_mul_const, integral_complex_ofReal,
        hμ_lap |x| (abs_nonneg x)]
    have hRHS : ∫ s : ℝ, ∫ x : ℝ, G (x, s) ∂volume ∂μ_p =
        ∫ s : ℝ, (if 0 < s then ((2 * s / (s ^ 2 + t ^ 2) : ℝ) : ℂ) else 0) ∂μ_p := by
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      by_cases hs : 0 < s
      · simp only [G, if_pos hs]
        exact integral_exp_neg_mul_abs_mul_cexp hs t
      · simp [G, if_neg hs]
    rw [charFun_apply_real, integral_law_eq hp0, Complex.real_smul]
    have hlaw_int : ∫ x : ℝ, Real.exp (-|x| ^ p) • Complex.exp (↑t * ↑x * Complex.I) =
        ∫ x : ℝ, (Real.exp (-|x| ^ p) : ℂ) * Complex.exp (↑(t * x) * Complex.I) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [Complex.real_smul]
      congr 2
      push_cast; ring
    rw [hlaw_int, ← hLHS, hfub_eq, hRHS, ← integral_const_mul]
    have hm_dens : Measurable (fun s : ℝ =>
        if 0 < s then ENNReal.ofReal (2 / (Z * s)) else 0) :=
      Measurable.ite measurableSet_Ioi
        (ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.div (measurable_const.mul measurable_id)))
        measurable_const
    dsimp [muTilde]
    rw [integral_withDensity_eq_integral_toReal_smul hm_dens
      (ae_of_all _ fun s => by split_ifs <;> simp), ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : 0 < s
    · simp only [if_pos hs, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / (Z * s)), smul_eq_mul]
      push_cast
      have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      have hZne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
      have hden : (s : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
        have : (0 : ℝ) < s ^ 2 + t ^ 2 := by positivity
        exact_mod_cast this.ne'
      field_simp [hne, hZne, hden]
      dsimp [Z]
      exact div_self hZne
    · simp [if_neg hs]

end MO166272

theorem OMA.solution : type_of% @OMA.S_mo_166272.main := by
  intro p hp
  constructor
  · intro hID
    by_contra h
    push Not at h
    exact MO166272.not_infinitelyDivisible_of_one_lt_ne_two h.1 h.2 hID
  · rintro (hle | rfl)
    · exact MO166272.infinitelyDivisible_law_of_le_one hp hle
    · exact MO166272.infinitelyDivisible_law_two
