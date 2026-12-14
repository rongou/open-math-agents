import OMAStatements.S_mo_463707
import Mathlib
open Complex
theorem OMA.solution : type_of% @OMA.S_mo_463707.main := by
  intro ε L he hL
  have hk : ((4 * Real.pi / L : ℝ) : ℂ) ≠ 0 := by have : 0 < 4 * Real.pi / L := by positivity
                                                  exact_mod_cast this.ne'
  set k := 4 * Real.pi / L
  set f := fun z : ℂ => exp (z * k) / k
  have hd (z : ℂ) : HasDerivAt f (exp (z * k)) z := by
    simpa [hk] using (((hasDerivAt_id z).mul_const (k : ℂ)).cexp).div_const (k : ℂ)
  have hs (t : ℝ) : ‖deriv (fun s : ℝ => f (s * I)) t‖ = 1 := by
    have := ((hd _).comp (t : ℂ) ((hasDerivAt_id _).mul_const I)).comp_ofReal.deriv
    simp only [Function.comp_def, id] at this
    simp [this, norm_exp]
  refine ⟨(fun z => ‖exp (z * k)‖) ⁻¹' Set.Ioo (1 - ε) (1 + ε), f, L / 2, isOpen_Ioo.preimage (by fun_prop), by fun_prop, fun z hz v => ?_, by positivity, fun t _ => by simp [norm_exp, he], ?_, by simp [hs, hL], by simp [hs]; linarith⟩
  · rw [((hd z).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp only [Set.mem_preimage, Set.mem_Ioo] at hz
    simp
    constructor <;> nlinarith [norm_nonneg v]
  · have : (L : ℂ) / 2 * I * k = 2 * Real.pi * I := by
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      simp only [k]; push_cast; field_simp; norm_num
    simp [f, this]
