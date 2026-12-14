import OMAReductions.R_mo_425721_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Analytic.Basic

open MeasureTheory OMA.S_mo_425721
open scoped Matrix.Norms.Elementwise

private noncomputable def gaM : Fin 4 → GaugeMatrix :=
  ![!![0, Complex.I; Complex.I, 0], !![0, 1; -1, 0], !![Complex.I, 0; 0, -Complex.I], 0]

private noncomputable def gaPhi : Base → ℝ := fun x => Real.exp (-‖x‖ ^ 2)

private noncomputable def gaA : Fin 4 → Base → GaugeMatrix := fun i x => gaPhi x • gaM i

private lemma gaM_skew : ∀ i, (gaM i).conjTranspose = -gaM i := by
  intro i
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [gaM, Matrix.conjTranspose_apply]

private lemma gaM_trace : ∀ i, (gaM i).trace = 0 := by
  intro i
  fin_cases i <;> simp [gaM, Matrix.trace, Fin.sum_univ_two]

private lemma gaA_eq : ∀ (i : Fin 4) (x : Base),
    gaA i x = (gaPhi x : ℂ) • gaM i := by
  intro i x
  ext a b
  simp [gaA]

private lemma gaPhi_zero : gaPhi (0 : Base) = 1 := by
  simp [gaPhi]

private lemma gaPhi_analytic : ∀ x : Base, AnalyticAt ℝ gaPhi x := by
  intro x
  have h : gaPhi = fun x : Base => Real.exp (-(∑ i, x i ^ 2)) := by
    funext y
    rw [gaPhi, EuclideanSpace.real_norm_sq_eq]
  rw [h]
  have hcoord : ∀ i : Fin 4, AnalyticAt ℝ (fun x : Base => x i) x := by
    intro i
    have h := (innerSL ℝ (EuclideanSpace.single i 1) : Base →L[ℝ] ℝ).analyticAt x
    simpa [EuclideanSpace.inner_single_left] using h
  have hsum : AnalyticAt ℝ (fun x : Base => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) x := by
    have h0 := (hcoord 0).pow 2
    have h1 := (hcoord 1).pow 2
    have h2 := (hcoord 2).pow 2
    have h3 := (hcoord 3).pow 2
    exact ((h0.add h1).add h2).add h3
  have hsum' : AnalyticAt ℝ (fun x : Base => ∑ i, x i ^ 2) x := by
    simpa [Fin.sum_univ_four] using hsum
  exact analyticAt_rexp.comp hsum'.neg

private lemma gaPhi_contDiff : ContDiff ℝ ⊤ gaPhi := by
  rw [contDiff_omega_iff_analyticOnNhd]
  intro x _
  exact gaPhi_analytic x

private lemma gaPhi_fderiv_zero : fderiv ℝ gaPhi (0 : Base) = 0 := by
  have hns : HasFDerivAt (fun x : Base => ‖x‖ ^ 2) (2 • innerSL ℝ (0 : Base)) (0 : Base) :=
    (hasStrictFDerivAt_norm_sq (x := (0 : Base))).hasFDerivAt
  change fderiv ℝ (fun x : Base => Real.exp (-‖x‖ ^ 2)) 0 = 0
  simpa using (hns.neg.exp).fderiv

private lemma gaA_fderiv_zero : ∀ i, fderiv ℝ (gaA i) (0 : Base) = 0 := by
  intro i
  have hb : DifferentiableAt ℝ gaPhi (0 : Base) := (gaPhi_analytic 0).differentiableAt
  calc fderiv ℝ (gaA i) (0 : Base)
      = fderiv ℝ (fun x => gaPhi x • gaM i) (0 : Base) := rfl
    _ = (fderiv ℝ gaPhi (0 : Base)).smulRight (gaM i) := fderiv_smul_const hb (gaM i)
    _ = 0 := by rw [gaPhi_fderiv_zero]; simp

private lemma gaA_integrable : ∀ (i : Fin 4) (j k : Fin 2),
    Integrable (fun x => gaA i x j k) volume := by
  intro i j k
  have hint : Integrable (fun x : Base =>
      Complex.exp (-(1 : ℂ) * (‖x‖ ^ 2 : ℂ))) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Base) (b := (1 : ℂ)) (by simp) 0 0
    simpa using h
  have hfun : (fun x => gaA i x j k) =
      fun x => gaM i j k * Complex.exp (-(1 : ℂ) * (‖x‖ ^ 2 : ℂ)) := by
    funext x
    rw [gaA_eq]
    simp [gaPhi, Complex.ofReal_exp, mul_comm]
  rw [hfun]
  exact hint.const_mul _

private lemma ga_comm_ne : gaM 0 * gaM 1 - gaM 1 * gaM 0 ≠ 0 := by
  intro h
  have h00 := congrArg (fun N : GaugeMatrix => N 0 0) h
  have h2 : (-Complex.I - Complex.I : ℂ) = 0 := by
    simpa [gaM, Matrix.mul_apply, Fin.sum_univ_two] using h00
  have him := congrArg Complex.im h2
  norm_num [Complex.sub_im, Complex.neg_im, Complex.I_im] at him

theorem OMA.solution : OMA.R_mo_425721_R1.H1 := by
  refine ⟨gaA, ?_, ?_, ?_⟩
  · intro i x
    constructor
    · rw [gaA_eq, Matrix.conjTranspose_smul, gaM_skew i]
      simp
    · rw [gaA_eq, Matrix.trace_smul, gaM_trace i]
      simp
  · intro i
    refine ⟨?_, fun j k => gaA_integrable i j k⟩
    show ContDiff ℝ ⊤ fun x => gaPhi x • gaM i
    exact gaPhi_contDiff.smul_const _
  · refine ⟨0, 1, 0, ?_⟩
    have h0 : gaA 0 (0 : Base) = gaM 0 := by
      rw [gaA_eq]
      simp [gaPhi_zero]
    have h1 : gaA 1 (0 : Base) = gaM 1 := by
      rw [gaA_eq]
      simp [gaPhi_zero]
    have hd0 := gaA_fderiv_zero 0
    have hd1 := gaA_fderiv_zero 1
    simpa [hd0, hd1, h0, h1] using ga_comm_ne
