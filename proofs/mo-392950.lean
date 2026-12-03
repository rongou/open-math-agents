import OMAStatements.S_mo_392950
import Mathlib
open OMA.S_mo_392950 MeasureTheory Real
private noncomputable def g (x : ℝ) := Real.exp (-x^2) / Real.sqrt Real.pi
private theorem gd (x : ℝ) : HasDerivAt g (-2*x*g x) x := by
  apply (((hasDerivAt_id x).pow 2).neg.exp.div_const (Real.sqrt Real.pi)).congr_deriv
  simp [g]; ring
private theorem dd (x : ℝ) : HasDerivAt (fun y => -2*y*g y) (-2*g x + (-2*x)*(-2*x*g x)) x := by
  apply (((hasDerivAt_id x).const_mul (-2)).mul (gd x)).congr_deriv
  simp
private theorem gnorm : (∫ x, g x) = 1 := by
  have he := integral_gaussian (1 : ℝ)
  simp at he
  simp only [g,integral_div,he,div_self (ne_of_gt (Real.sqrt_pos.2 Real.pi_pos))]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392950.main) := by
  intro h
  let μ := fun (_ x : ℝ) => -x
  let σ := fun (_ _ : ℝ) => (1 : ℝ)
  let p := fun (_ : ℝ) => g
  have hg : deriv g = fun x => -2*x*g x := funext fun x => (gd x).deriv
  have hD (t : ℝ) : D σ t = fun _ => 1/2 := by funext x; norm_num [D, σ]
  have smooth : ContDiff ℝ 2 g := by unfold g; fun_prop
  have hz := h μ σ p (fun t => ⟨contDiff_id.neg,contDiff_const,smooth⟩) (by intro x; exact contDiff_const) (by intro t x; dsimp [σ,p,g]; constructor <;> positivity) (fun _ => gnorm) (by
    intro t x
    have ha : deriv (fun y => -y*g y) x = -1*g x + (-x)*(-2*x*g x) := ((hasDerivAt_id x).neg.mul (gd x)).deriv
    have hb : deriv (fun y => (1/2:ℝ)*g y) = fun y => (1/2)*(-2*y*g y) := funext fun y => ((gd y).const_mul (1/2)).deriv
    simp only [dt,fp,p,μ,hD,deriv_const,ha,hb,((dd x).const_mul (1/2)).deriv]; ring) 0 0
  simp only [dt,p,μ,hD,deriv_const,deriv_neg,hg,(dd 0).deriv] at hz
  have hp : 0 < g 0 := by unfold g; positivity
  norm_num at hz
  linarith
