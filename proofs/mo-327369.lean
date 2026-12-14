import OMAStatements.S_mo_327369
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327369.main) := by
  intro h
  have c (x t y : ℝ) : x - Real.sinh (y + t) = 0 ↔ Real.arsinh x - t = y := by
    rw [sub_eq_zero, sub_eq_iff_eq_add]; exact ⟨fun h => h ▸ Real.arsinh_sinh _, fun h => h ▸ (Real.sinh_arsinh x).symm⟩
  obtain ⟨a, b, s, r, ha, e, -⟩ := (h 1 0 0 (fun x t => Real.arsinh x - t 0) (· 0) (· 0) _ _ (fun y z => y 0 - z 0) _ _
    (fun x t y => c x (t 0) (y 0)) (fun x t z => c x (t 0) (z 0)) (fun _ _ => sub_eq_zero) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => sub_eq_zero) (fun _ _ _ => sub_eq_zero)).1 fun t y z => by simp [sub_eq_zero, Real.sinh_injective.eq_iff]
  have e0 := e (fun _ => 0) (fun _ => 0); have e1 := e (fun _ => 1) (fun _ => 0); have e2 := e (fun _ => -1) (fun _ => 0)
  have f0 := e (fun _ => 0) (fun _ => 1); have f1 := e (fun _ => 1) (fun _ => 1); have f2 := e (fun _ => -1) (fun _ => 1)
  simp [Real.sinh_add] at e0 e1 e2 f0 f1 f2
  have z := (mul_eq_zero.1 (by linear_combination e0 * 2 - e1 - e2 : a (fun _ => 0) * (s (fun _ => 1) + s (fun _ => -1) - 2 * s (fun _ => 0)) = 0)).resolve_left (ha _)
  nlinarith [Real.sinh_pos_iff.2 one_pos, Real.one_lt_cosh.2 one_ne_zero, congrArg (a (fun _ => 1) * ·) z]
