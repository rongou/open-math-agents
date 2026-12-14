import OMAStatements.S_mo_307504
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307504.main) := by
  intro h
  have hconv := h 2 1 (by norm_num) (by norm_num)
  let x : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 0 else 1
  let y : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0
  have hx : Function.Injective x := by
    intro i j hij
    have h0 := congrFun hij 0
    fin_cases i <;> fin_cases j <;> simp [x] at h0 ⊢
  have hy : Function.Injective y := by
    intro i j hij
    have h0 := congrFun hij 0
    fin_cases i <;> fin_cases j <;> simp [y] at h0 ⊢
  have hz : Function.Injective (((1 / 2 : ℝ) • x) + ((1 / 2 : ℝ) • y)) :=
    hconv hx hy (by norm_num) (by norm_num) (by norm_num)
  have heq : (((1 / 2 : ℝ) • x) + ((1 / 2 : ℝ) • y)) 0 =
      (((1 / 2 : ℝ) • x) + ((1 / 2 : ℝ) • y)) 1 := by
    ext k
    simp [x, y]
  have h01 : (0 : Fin 2) = 1 := hz heq
  exact absurd h01 (by decide)
