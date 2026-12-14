import OMAStatements.S_mo_293189
import Mathlib
open Matrix OMA.S_mo_293189
theorem OMA.solution : type_of% @OMA.S_mo_293189.main := by
  intro n
  have g (p : Option (Fin n) → EuclideanSpace ℝ (Fin n)) : reduced (squaredSides p) = (2:ℝ) • gram ℝ fun i => p (some i) - p none := by
    ext i j
    simp only [reduced, squaredSides, gram, Matrix.smul_apply, of_apply, dist_comm (p none), dist_eq_norm]
    rw [show p (some i) - p (some j) = (p (some i) - p none) - (p (some j) - p none) by abel, norm_sub_sq_real (p (some i) - p none)]
    simp
  refine ⟨by simp only [denseCost]; nlinarith, fun s => ?_, fun p q => ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin n) ℝ := fun i j => if i = 0 then 1 else s none (some j)
    let C : Matrix (Fin n) (Fin 2) ℝ := fun i j => if j = 0 then 1 else s (some i) none
    let D : Matrix (Fin n) (Fin n) ℝ := fun i j => s (some i) (some j)
    change (fromBlocks A B C D).det = _
    have h := congrArg det (show fromBlocks A 0 0 1 * fromBlocks A B C D = fromBlocks 1 (A * B) C D by rw [fromBlocks_multiply]; simp [A, ← Matrix.ext_iff, Fin.forall_fin_two, mul_apply, one_apply])
    rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_one₁₁, show D - C * (A * B) = -reduced s by ext i j; simp only [Matrix.sub_apply, mul_apply, Fin.sum_univ_two, Matrix.neg_apply]; simp [A, B, C, D, reduced]; ring, det_neg] at h
    simp [A, det_fin_two] at h
    rw [pow_succ]; linear_combination -h
  · rw [g, g, det_smul, det_smul, mul_lt_mul_iff_right₀ (by positivity), vol, vol, div_lt_div_iff_of_pos_right (by positivity)]
    exact Real.sqrt_lt_sqrt_iff (posSemidef_gram ℝ fun i => p (some i) - p none).det_nonneg
