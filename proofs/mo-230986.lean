import OMAStatements.S_mo_230986
import Mathlib
open OMA.S_mo_230986
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_230986.main := by
  constructor
  · rintro ⟨a,b,c⟩
    simp [recover,cob,adw,w,E,F,H,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] <;> constructor <;> ring_nf <;> simp
  · intro δ hd
    have hr : recover δ = (0,0,1/2) := by
      unfold recover
      rw [(hd (0,0) (0,1)).2.2, (hd (0,0) (1,0)).2.2, (hd (0,0) (0,1)).1]
      norm_num [w,H,E]
    constructor
    · intro X hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with h|h|h <;> subst X <;> funext u v
      all_goals rw [hr]
      · rw [(hd u v).1]
        obtain ⟨i,j⟩ := u; obtain ⟨k,l⟩ := v
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [cob,adw,w,E,F,H,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
      · rw [(hd u v).2.1]
        obtain ⟨i,j⟩ := u; obtain ⟨k,l⟩ := v
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [cob,adw,w,E,F,H,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
      · rw [(hd u v).2.2]
        obtain ⟨i,j⟩ := u; obtain ⟨k,l⟩ := v
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [cob,adw,w,E,F,H,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
    · intro g _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [bracket,hr,trw,w,E,F,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
