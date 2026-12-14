import OMAStatements.S_mo_443188
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_443188

private lemma hasDerivAt_heatKernel_x (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heatKernel t)
      ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t)) * (-x / (2 * t))) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (4 * t)) (-x / (2 * t)) x := by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hneg : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-(2 * x)) x := hsq.neg
    have hdiv : HasDerivAt (fun y : ℝ => -(y ^ 2) / (4 * t)) (-(2 * x) / (4 * t)) x :=
      hneg.div_const (4 * t)
    exact hdiv.congr_deriv (by field_simp; ring)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / (4 * t)))
      (Real.exp (-x ^ 2 / (4 * t)) * (-x / (2 * t))) x := h1.exp
  have hmul := hexp.const_mul (Real.sqrt (4 * Real.pi * t))⁻¹
  refine hmul.congr_deriv ?_
  ring

private lemma hasDerivAt_heatKernel_xx (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => deriv (heatKernel t) y)
      ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t)) *
        (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) x := by
  have heq : (fun y => deriv (heatKernel t) y) =
      fun y => (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-y ^ 2 / (4 * t)) * (-y / (2 * t)) := by
    ext y
    exact (hasDerivAt_heatKernel_x t ht y).deriv
  rw [heq]
  have hG := hasDerivAt_heatKernel_x t ht x
  have hlin : HasDerivAt (fun y : ℝ => -y / (2 * t)) (-1 / (2 * t)) x := by
    have := ((hasDerivAt_id x).neg).div_const (2 * t)
    exact this.congr_deriv (by ring)
  have hprod := hG.mul hlin
  refine hprod.congr_deriv ?_
  unfold heatKernel
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

private lemma hasDerivAt_heatKernel_t (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatKernel s x)
      ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t)) *
        (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) t := by
  have h4pt : 0 < 4 * Real.pi * t := by positivity
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr h4pt
  have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (4 * Real.pi * s))
      (4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * t))) t :=
    hlin.sqrt h4pt.ne'
  have hinv : HasDerivAt (fun s : ℝ => (Real.sqrt (4 * Real.pi * s))⁻¹)
      (-(4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * t))) / (Real.sqrt (4 * Real.pi * t)) ^ 2) t :=
    hsqrt.inv hsqrt_pos.ne'
  have harg : HasDerivAt (fun s : ℝ => -x ^ 2 / (4 * s)) (x ^ 2 / (4 * t ^ 2)) t := by
    have h4s : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have hdiv := (hasDerivAt_const t (-x ^ 2)).div h4s (by positivity)
    refine hdiv.congr_deriv ?_
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    ring
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-x ^ 2 / (4 * s)))
      (Real.exp (-x ^ 2 / (4 * t)) * (x ^ 2 / (4 * t ^ 2))) t := harg.exp
  have hprod := hinv.mul hexp
  refine hprod.congr_deriv ?_
  have hsq : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt h4pt.le
  have ht0 : t ≠ 0 := ht.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs0 : Real.sqrt (4 * Real.pi * t) ≠ 0 := hsqrt_pos.ne'
  rw [hsq]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_443188.main := by
  refine ⟨fun t ht => ?_, fun t ht x => ?_⟩
  · unfold heatKernel
    rw [MeasureTheory.integral_const_mul]
    have heq : (fun x : ℝ => Real.exp (-x ^ 2 / (4 * t))) =
        fun x : ℝ => Real.exp (-(4 * t)⁻¹ * x ^ 2) := by
      ext x; congr 1; ring
    rw [heq, integral_gaussian, div_inv_eq_mul, mul_comm Real.pi (4 * t)]
    have h4pt : 0 < 4 * Real.pi * t := by positivity
    have hcomm : 4 * t * Real.pi = 4 * Real.pi * t := by ring
    rw [hcomm]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr h4pt).ne'
  · rw [(hasDerivAt_heatKernel_t t ht x).deriv, (hasDerivAt_heatKernel_xx t ht x).deriv]
