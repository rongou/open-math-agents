import OMAStatements.S_mo_272552
import Mathlib

open Matrix OMA.S_mo_272552

-- Expand the quadratic form as a sum of squares using the diagonal excesses.
private lemma posDef_three (a b c d e f : ℝ)
    (ha : 0 < a - d - e) (hb : 0 < b - d - f) (hc : 0 < c - e - f)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    (!![a, d, e; d, b, f; e, f, c] : Mat 3).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · intro v hv
    have hform : star v ⬝ᵥ ((!![a, d, e; d, b, f; e, f, c] : Mat 3) *ᵥ v) =
        (a - d - e) * v 0 ^ 2 + (b - d - f) * v 1 ^ 2 + (c - e - f) * v 2 ^ 2 +
        d * (v 0 + v 1) ^ 2 + e * (v 0 + v 2) ^ 2 + f * (v 1 + v 2) ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.star_apply]
      ring
    rw [hform]
    have hcoord : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    have h0 := mul_nonneg ha.le (sq_nonneg (v 0))
    have h1 := mul_nonneg hb.le (sq_nonneg (v 1))
    have h2 := mul_nonneg hc.le (sq_nonneg (v 2))
    have h01 := mul_nonneg hd (sq_nonneg (v 0 + v 1))
    have h02 := mul_nonneg he (sq_nonneg (v 0 + v 2))
    have h12 := mul_nonneg hf (sq_nonneg (v 1 + v 2))
    have hdiag : 0 < (a - d - e) * v 0 ^ 2 + (b - d - f) * v 1 ^ 2 +
        (c - e - f) * v 2 ^ 2 := by
      obtain ⟨i, hi⟩ := hcoord
      fin_cases i
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero hi)) h1) h2
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos h0 (mul_pos hb (sq_pos_of_ne_zero hi))) h2
      · exact add_pos_of_nonneg_of_pos (add_nonneg h0 h1) (mul_pos hc (sq_pos_of_ne_zero hi))
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hdiag h01) h02) h12

private def exampleM : Mat 3 := !![4, 1, 1; 1, 4, 2; 1, 2, 7]
private def exampleX : Fin 3 → ℝ := ![0, 1, 0]
private noncomputable def leftL : Mat 3 := !![6/9, 0, 3/9; 0, 1, 0; 3/9, 0, 6/9]
private noncomputable def rightL : Mat 3 := !![5/9, 2/9, 2/9; 2/9, 5/9, 2/9; 2/9, 2/9, 5/9]

private lemma left_feasible (spd : Bool) : leftL ∈ feasible exampleM exampleX spd := by
  have hpos : leftL.PosDef := by
    apply posDef_three <;> norm_num
  refine ⟨?_, ?_, (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit, fun _ => hpos,
    ![0, 4, 3], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [leftL]
  · intro j
    fin_cases j <;> norm_num [leftL, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num
  · ext i
    fin_cases i <;> norm_num [leftL, exampleM, exampleX, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma right_feasible (spd : Bool) : rightL ∈ feasible exampleM exampleX spd := by
  have hpos : rightL.PosDef := by
    apply posDef_three <;> norm_num
  refine ⟨?_, ?_, (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit, fun _ => hpos,
    ![1/27, 100/27, 100/27], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [rightL]
  · intro j
    fin_cases j <;> norm_num [rightL, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num
  · ext i
    fin_cases i <;> norm_num [rightL, exampleM, exampleX, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma midpoint_infeasible (spd : Bool) :
    (1/2 : ℝ) • leftL + (1/2 : ℝ) • rightL ∉ feasible exampleM exampleX spd := by
  rintro ⟨_, _, _, _, y, hy, heq⟩
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  norm_num [leftL, rightL, exampleM, exampleX, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.cons_val_two] at h0 h1 h2
  -- The row combination with coefficients (25, -2, -11) isolates y 0.
  linarith only [h0, h1, h2, hy 0]

theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  refine ⟨3, exampleM, exampleX, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleM]
  · apply posDef_three <;> norm_num
  · intro i
    fin_cases i <;> norm_num [exampleX]
  · norm_num [exampleX, Fin.sum_univ_succ]
  · intro spd E _ _ C f hC heq
    have hc : Convex ℝ (feasible exampleM exampleX spd) := heq ▸ hC.affine_image f
    exact midpoint_infeasible spd
      (hc (left_feasible spd) (right_feasible spd) (by norm_num) (by norm_num) (by norm_num))
