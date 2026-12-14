import OMAStatements.S_mo_486789
import Mathlib
open OMA.S_mo_486789
open scoped ContDiff
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486789.main) := by
  intro h
  let L := 2 * Real.pi
  have hL : 0 < L := by dsimp [L]; positivity
  have hc (c : ℝ) : SmoothCircle L (fun _ => c) := ⟨contDiff_const, fun _ => rfl⟩
  obtain ⟨w, hw, hp, he⟩ := h L hL (fun _ => 1) (fun _ => 0) (hc 1) (hc 0)
  have hd := hw.1.differentiable (by norm_num)
  obtain ⟨x, _, hx⟩ := exists_deriv_eq_zero hL hw.1.continuous.continuousOn (by simpa using (hw.2 0).symm)
  let u := fun y : ℝ => Real.sin (y - x)
  have hu : SmoothCircle L u := by
    refine ⟨by dsimp [u]; fun_prop, ?_⟩
    intro y
    dsimp [u,L]
    rw [add_sub_right_comm, Real.sin_add_two_pi]
  have hdu (y : ℝ) : HasDerivAt u (Real.cos (y-x)) y := by
    simpa [u] using ((hasDerivAt_id y).sub_const x).sin
  have hfun : deriv u = fun y => Real.cos (y-x) := funext fun y => (hdu y).deriv
  have hh := he u hu x
  have hd' : DifferentiableAt ℝ (deriv u) x := by rw [hfun]; fun_prop
  have prod := ((hd x).hasDerivAt.mul hd'.hasDerivAt).deriv
  change deriv (fun y => w y * deriv u y) x = _ at prod
  rw [prod, hx, (hdu x).deriv] at hh
  simp at hh
  nlinarith [hp x]
