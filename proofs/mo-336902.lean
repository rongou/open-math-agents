import OMAStatements.S_mo_336902

open OMA.S_mo_336902
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336902.main) := by
  intro h
  let v : ℝ≥0 := ⟨Real.exp (-2) / (2 * Real.pi), by positivity⟩
  have hvR : 0 < (v : ℝ) := by
    change 0 < Real.exp (-2) / (2 * Real.pi)
    positivity
  have hv : 0 < v := by exact_mod_cast hvR
  have hv' : v ≠ 0 := ne_of_gt hv
  have hc : 2 * Real.pi * (v : ℝ) = Real.exp (-2) := by
    change 2 * Real.pi * (Real.exp (-2) / (2 * Real.pi)) = _
    field_simp [Real.pi_ne_zero]
  have H := h 1 (fun _ => 0) v (by decide) (fun _ _ _ => Subsingleton.elim _ _) hv
  have hl : labelGivenObs (fun _ : Fin 1 => 0) v = 0 := by
    simp [labelGivenObs, Fin.sum_univ_one, ne_of_gt (gaussianPDFReal_pos 0 v _ hv')]
  have hmoment : (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
    have he := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at he
    simpa using he
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hp (x : ℝ) : -Real.log (gaussianPDFReal 0 v x) =
      -1 + x ^ 2 / (2 * (v : ℝ)) := by
    rw [gaussianPDFReal, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_inv, Real.log_sqrt (by positivity), hc, Real.log_exp, Real.log_exp]
    simp
    ring
  have ho : obsGivenLabel (fun _ : Fin 1 => 0) v = -1 / 2 := by
    simp only [obsGivenLabel, Fin.sum_univ_one, Nat.cast_one, div_one, hp]
    rw [integral_add (integrable_const _) (hi.div_const _), integral_const,
      integral_div, hmoment]
    simp
    field_simp
    <;> ring
  rw [hl, ho] at H
  norm_num at H
