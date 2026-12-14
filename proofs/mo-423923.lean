import OMAStatements.S_mo_423923
import Mathlib
open OMA.S_mo_423923 in
theorem bdc (c : ℝ) : BD (fun _ => c) := by
  intro n
  refine ⟨‖c‖, fun p => ?_⟩
  cases n with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ n => rw [iteratedFDeriv_const_of_ne (by omega)]; simp
open OMA.S_mo_423923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423923.main) := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) (fun p => p.2) (fun p => p.2^2 + p.1) id (fun x => x^2)
    contDiff_const contDiff_const (bdc 0) (bdc 1) ⟨1, one_pos, fun _ => le_rfl⟩
    (by fun_prop) (by fun_prop) (fun _ => rfl) (fun x => by simp) (fun t _ => rfl)
    (by intro t x _ _; simp [dt, dx])
    (by intro t x _; simp [dt, dx]) 1 1 one_pos one_pos
  simp [dt, dx] at this
  clear h
  have e : (fun y : ℝ => (y ^ 2 + 1) / 2 - y * (2 * y) / 2) = fun y => 1/2 - y^2/2 := by
    funext y; ring
  rw [e] at this
  simp at this
