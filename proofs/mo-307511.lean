import OMAStatements.S_mo_307511
import Mathlib

open OMA.S_mo_307511

private lemma hder (t : ℝ) : HasDerivAt (fun s : ℝ => (equator s : ℂ)) ((equator t : ℂ) * Complex.I) t := by
  simpa [equator, Circle.coe_exp] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307511.main) := by
  intro h
  have hs : ContDiff ℝ ⊤ (fun t : ℝ => (equator t : ℂ)) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have e := h (ContinuousMap.id Circle) 1 continuous_const hs contDiff_const
  change chernNumber id = chernNumber (fun _ => 1) at e
  unfold chernNumber at e
  simp only [id_eq, (hder _).deriv, deriv_const, zero_div, intervalIntegral.integral_zero] at e
  have hi (t : ℝ) : (equator t : ℂ) * Complex.I / (equator t : ℂ) = Complex.I := by field_simp
  simp_rw [hi] at e
  simp [intervalIntegral.integral_const, Complex.real_smul, Real.pi_ne_zero, Complex.I_ne_zero] at e
