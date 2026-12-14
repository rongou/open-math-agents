import OMAStatements.S_mo_275156
import Mathlib
open scoped Matrix.Norms.Elementwise
open OMA.S_mo_275156 Matrix
namespace Counter
def X : M := !![0,0,0,0;0,0,1,0;0,-1,0,0;0,0,0,0]
def Y : M := !![0,0,0,0;0,0,0,0;0,0,0,1;0,0,-1,0]
def oneform (k : Fin 4) (Z : M) : Field := fun i _ => if i = k then Z else 0
theorem rotationX : X.transpose * η + η * X = 0 := by
 ext i j; fin_cases i <;> fin_cases j <;> norm_num [X, η, mul_apply, Fin.sum_univ_four, diagonal_apply, transpose_apply]
theorem rotationY : Y.transpose * η + η * Y = 0 := by
 ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y, η, mul_apply, Fin.sum_univ_four, diagonal_apply, transpose_apply]
theorem good (k : Fin 4) (Z : M) (h : Z.transpose * η + η * Z = 0) : spin (oneform k Z) ∧ flat (oneform k Z) := by
 have hd (i : Fin 4) : fderiv ℝ (oneform k Z i) = 0 := by
   by_cases hi : i = k
   · rw [show oneform k Z i = Function.const E Z by funext x; simp [oneform, hi]]
     exact fderiv_const Z
   · rw [show oneform k Z i = Function.const E 0 by funext x; simp [oneform, hi]]
     exact fderiv_const 0
 constructor
 · intro i
   refine ⟨contDiff_const, ?_⟩
   intro p
   by_cases e : i = k <;> simp [oneform, e, h]
 · intro p i j
   simp [hd]
   by_cases a : i = k <;> by_cases b : j = k <;> simp [oneform, a, b]
end Counter
open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275156.main) := by
 rintro ⟨S, hS, _⟩
 have hA := (hS _).2 (good 0 X rotationX)
 have hB := (hS _).2 (good 1 Y rotationY)
 have hO := (hS _).2 (good 0 0 (by simp))
 let C : Field := oneform 0 X + oneform 1 Y
 have hC : C ∈ S := by
   convert S.smul_vsub_vadd_mem (1 : ℝ) hA hO hB using 1 <;>
     ext i p <;> simp [C, oneform]
 have hCflat := ((hS _).1 hC).2 (0 : E) 0 1
 have hC0 : fderiv ℝ (C 0) = 0 := by
   rw [show C 0 = Function.const E X by funext p; simp [C, oneform]]
   exact fderiv_const X
 have hC1 : fderiv ℝ (C 1) = 0 := by
   rw [show C 1 = Function.const E Y by funext p; simp [C, oneform]]
   exact fderiv_const Y
 rw [hC0, hC1] at hCflat
 have hc := congrArg (fun m : M => m 1 3) hCflat
 norm_num [C, oneform, X, Y, mul_apply, Fin.sum_univ_four] at hc
 exact one_ne_zero hc
