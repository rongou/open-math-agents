import OMAStatements.S_mo_239319
import Mathlib
open OMA.S_mo_239319
theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hg1 : ∀ x, HasDerivAt g (-x * g x) x := fun x =>
    (((hasDerivAt_pow 2 x).div_const 2).neg.exp).congr_deriv (by simp [g]; ring)
  have hg2 : ∀ x, HasDerivAt (fun x => -x * g x) ((x^2 - 1) * g x) x := fun x =>
    ((hasDerivAt_id x).neg.mul (hg1 x)).congr_deriv (by simp; ring)
  have d1 : deriv (fun t => F t y z) = fun t => -t * g t * g y * g z := funext fun t =>
    (((hg1 t).mul_const (g y)).mul_const (g z)).deriv
  have d2 : deriv (fun t => F x t z) = fun t => g x * (-t * g t) * g z := funext fun t =>
    (((hg1 t).const_mul (g x)).mul_const (g z)).deriv
  have d3 : deriv (fun t => F x y t) = fun t => g x * g y * (-t * g t) := funext fun t =>
    ((hg1 t).const_mul (g x * g y)).deriv
  rw [d1, d2, d3, (((hg2 x).mul_const (g y)).mul_const (g z)).deriv,
    (((hg2 y).const_mul (g x)).mul_const (g z)).deriv, ((hg2 z).const_mul (g x * g y)).deriv]
  simp only [F]
  ring
