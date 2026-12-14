import OMAStatements.S_mo_422139
import Mathlib

open Matrix OMA.S_mo_422139

namespace OMA.P_mo_422139

lemma grid_injective {n : ℕ} (a : ℝ) {d : ℝ} (hd : d ≠ 0) :
    Function.Injective (fun i : Fin n => (grid a d i : ℂ)) := by
  intro i j h
  have hr := Complex.ofReal_injective h
  simp only [grid] at hr
  have hprod : ((i.val : ℝ) - (j.val : ℝ)) * d = 0 := by
    linear_combination hr
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hd)
  apply Fin.ext
  exact_mod_cast hv

end OMA.P_mo_422139

open OMA.P_mo_422139

theorem OMA.solution : type_of% @OMA.S_mo_422139.main := by
  intro n f a b dx dy hdx hdy c hc hf
  let u (i : Fin n) : ℂ := grid a dx i
  let v (j : Fin n) : ℂ := grid b dy j
  have hfactor : Matrix.of (fun i j : Fin n => f (grid a dx i, grid b dy j)) =
      vandermonde u * diagonal c * (vandermonde v).transpose := by
    ext i j
    change f (grid a dx i, grid b dy j) = _
    rw [hf, Matrix.mul_apply]
    simp
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hfactor, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  exact mul_ne_zero
    (mul_ne_zero (det_vandermonde_ne_zero_iff.mpr (grid_injective a hdx))
      (Finset.prod_ne_zero_iff.mpr fun k _ => hc k))
    (det_vandermonde_ne_zero_iff.mpr (grid_injective b hdy))
