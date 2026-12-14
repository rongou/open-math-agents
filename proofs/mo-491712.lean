import OMAStatements.S_mo_491712
import Mathlib
open OMA.S_mo_491712

private lemma v {a b : ℝ} (h : a*a+b*b=0) : a=0 ∧ b=0 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem OMA.solution : type_of% @OMA.S_mo_491712.main := by
  classical
  refine ⟨by ext <;> norm_num [gen], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x,y⟩
    refine ⟨(x+y)/2,(x-y)/2, ?_⟩
    ext <;> simp [gen] <;> ring
  · rintro ⟨x,y⟩ h
    have p := congrArg Prod.fst h
    have q := congrArg Prod.snd h
    simp_all
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · norm_num [gram, Matrix.det_fin_two]
  · simp [action, gen]
  · intro X a
    simp [action]
  · rintro ⟨f,h⟩
    let X : M := !![1,0;0,0]
    let Y : M := !![0,0;0,1]
    have d : Y.transpose * gram = gram * X := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [X,Y,gram,Matrix.mul_apply,Fin.sum_univ_two]
    have z : Y * X = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [X,Y,Matrix.mul_apply,Fin.sum_univ_two]
    have k := congrArg f z
    rw [map_mul, map_zero, h X Y d] at k
    have l : f X = 0 := by
      ext i j
      have m := congrFun (congrFun k j) j
      simp [Matrix.mul_apply,Fin.sum_univ_two] at m
      fin_cases i
      · exact (v m).1
      · exact (v m).2
    have s : X = 0 := f.injective (l.trans (map_zero f).symm)
    have o := congrFun (congrFun s 0) 0
    norm_num [X] at o
