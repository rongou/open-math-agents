import OMAStatements.S_mo_488566
import Mathlib
open OMA.S_mo_488566
private noncomputable def G : M := !![-2,0,0; 0,1,0; 0,0,-(1/2)]
private def U : V := ![1,0,0]
private def W : V := ![0,0,1]
private theorem a : U ≠ 0 := fun h => one_ne_zero (congrFun h 0)
private theorem b : W ≠ 0 := fun h => one_ne_zero (congrFun h 2)
private theorem c : G.mulVec U = (-2 : ℂ) • U := by ext i; fin_cases i <;> norm_num [G,U,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
private theorem d : G.mulVec W = (-(1/2) : ℂ) • W := by ext i; fin_cases i <;> norm_num [G,W,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
private theorem e : hyperbolic G := by
  refine ⟨U,W,⟨a,?_, -2,c⟩,⟨b,?_,_,d⟩,?_,?_⟩
  · norm_num [U,J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.star_apply]
  · norm_num [W,J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.star_apply]
  · rintro ⟨c,h⟩; simpa [U,W] using congrFun h 0
  · rintro x ⟨_,j,a,k⟩
    have l : -2 * x 0 = a * x 0 := by
      simpa [G,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun k 0
    have m : x 1 = a * x 1 := by
      simpa [G,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun k 1
    have n : -(1/2 : ℂ) * x 2 = a * x 2 := by
      simpa [G,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun k 2
    by_cases z : x 0 = 0
    · have y : x 1 = 0 := by
        have : (x 1) * star (x 1) = 0 := by
          simpa [J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.star_apply,z] using j
        simpa using this
      right; refine ⟨x 2,?_⟩; funext i; fin_cases i <;> simp [W,z,y]
    · have o : a = -2 := by apply mul_right_cancel₀ z; linear_combination -l
      rw [o] at m n
      have y : x 1 = 0 := by linear_combination (1/3 : ℂ) * m
      have t : x 2 = 0 := by linear_combination (2/3 : ℂ) * n
      left; refine ⟨x 0,?_⟩; funext i; fin_cases i <;> simp [U,y,t]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488566.main) := by
  intro h
  have n : G ≠ 1 := by intro e; have := congrFun (congrFun e 0) 0; norm_num [G] at this
  have d : G.det = 1 := by norm_num [G,Matrix.det_fin_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have j : G.conjTranspose * J * G = J := by ext i k; fin_cases i <;> fin_cases k <;> norm_num [G,J,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply,map_ofNat]
  obtain ⟨r,i,g⟩ := (h G n d j).mp e (-2) ⟨U,a,c⟩
  have f := congrArg Complex.re g
  norm_num at f
  linarith
