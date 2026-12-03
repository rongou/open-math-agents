import OMAStatements.S_mo_277180
import Mathlib
open OMA.S_mo_277180
noncomputable section
private def X : M 3 3 := !![3/2,1/4,1/4;1/4,3/2,1/4;1/4,1/4,11/4]
private def D : M 3 2 := !![1,0;0,1;1,1]
private def U : M 3 2 := !![1,-1/4;-1/4,1;1,1]
private theorem third {α : Type*} (a : α) (v : Fin 2 → α) : Matrix.vecCons a v (2 : Fin 3) = v 1 := rfl
private theorem clipped : clip U = D := by
 ext i j; fin_cases i <;> fin_cases j <;> norm_num [clip,U,D,Matrix.of_apply]
private theorem normal : LS X D U := by
 unfold LS
 ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,Fin.sum_univ_three] <;> norm_num [X,U,D,Matrix.of_apply,third,Matrix.cons_val,Matrix.empty_val']
private theorem symmX : X.transpose = X := by
 ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277180.main) := by
 intro h
 have hx : Nonneg X := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [X,Matrix.of_apply]
 have hd : Nonneg D := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [D,Matrix.of_apply]
 have hu : ¬ Nonneg U := by
  intro hp
  have hh := hp (0 : Fin 3) (1 : Fin 2)
  norm_num [U,Matrix.of_apply] at hh
 specialize h 3 3 2 (by decide) (by decide) (by decide) X (fun _ => D) (fun _ => U) (fun _ => U) hx hd (fun _ => by simpa only [clipped,symmX] using And.intro normal (And.intro normal (Eq.refl D)))
 rcases h with ⟨s, hs⟩ | ⟨A,B,ha,hb,hc,_⟩
 · exact hs.elim hu hu
 · have ea : D = A := tendsto_nhds_unique tendsto_const_nhds ha
   rw [clipped] at hb
   have eb : D = B := tendsto_nhds_unique tendsto_const_nhds hb
   subst A; subst B
   have hh := (hc 0 0).2
   simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,Fin.sum_univ_three] at hh
   norm_num [D,X,Matrix.of_apply,third,Matrix.cons_val,Matrix.empty_val'] at hh
