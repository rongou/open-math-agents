import OMAStatements.S_mo_299562
import Mathlib
open OMA.S_mo_299562
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_299562.main := by
  have U (a : ℝ) (A : Matrix (Fin 6) (Fin 6) ℝ) (hA : a = 2 ∧ A = !![0, 12/7, 3/7, 0, 0, 0; 0, 0, 0, 31/14, -6/7, 0; 0, 0, 0, -6/7, -4/7, 0; 0, 0, 0, 0, 0, 12/7; 0, 0, 0, 0, 0, 3/7; 0, 0, 0, 0, 0, 0] ∨ a = 3 ∧ A = !![0, 27/26, 3/26, 0, 0, 0; 0, 0, 0, 107/78, -9/26, 0; 0, 0, 0, -9/26, -23/26, 0; 0, 0, 0, 0, 0, 27/26; 0, 0, 0, 0, 0, 3/26; 0, 0, 0, 0, 0, 0]) :
      IsDual (lef a (-1)) A ∧ ∀ L, IsDual (lef a (-1)) L → L = A := by
    rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨⟨?_, ?_⟩, fun L ⟨h1, h2⟩ => ?_⟩
    all_goals first
      | have q := fun i j => congrFun (congrFun h1 i) j
        have := q 0 0; have := q 1 1; have := q 1 2; have := q 2 1; have := q 2 2; have := q 3 3; have := q 3 4; have := q 4 3; have := q 4 4; have := q 5 5
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, lef, cupH, cupE, hdeg] at *
        ext i j; have := congrFun (congrFun h2 i) j
        fin_cases i <;> fin_cases j <;> simp at this ⊢ <;> linarith
      | ext i j; fin_cases i <;> fin_cases j <;> simp [lef, cupH, cupE, hdeg, Matrix.vecMul_diagonal, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  obtain ⟨h1, u1⟩ := U 2 _ (.inl ⟨rfl, rfl⟩)
  obtain ⟨h2, u2⟩ := U 3 _ (.inr ⟨rfl, rfl⟩)
  refine ⟨⟨_, h1⟩, ⟨_, h2⟩, fun L M hL hM h => ?_⟩
  rw [u1 L hL, u2 M hM] at h
  have e := congrFun (congrFun h 0) 3
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at e; norm_num at e
