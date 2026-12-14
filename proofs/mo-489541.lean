import OMAStatements.S_mo_489541
import Mathlib
open OMA.S_mo_489541
theorem OMA.solution : type_of% @OMA.S_mo_489541.main := by
  constructor
  · let B : P → P → P := fun x y => (0,det x y)
    refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z; ext <;> simp [B,det] <;> ring
    · intro a x y; ext <;> simp [B,det] <;> ring
    · intro x; ext <;> simp [B,det,mul_comm]
    · intro x y; ext <;> simp [B,det] <;> ring
    · intro x y z; ext <;> simp [B,det] <;> ring
    · rintro U s t ⟨a,b⟩ ⟨c,d⟩
      constructor
      · simp only [B,det]; fun_prop
      · intro h k; change B (s 1) (t 1) = twist (B (s 0) (t 0)); rw [b h k, d h k]; ext <;> simp [twist,B,det] <;> ring
    · refine ⟨fun _ => (1,0), fun r => (0,1-2*r), ⟨continuousOn_const, by simp [twist]⟩, ⟨?_, by norm_num [twist]⟩, ?_⟩
      · fun_prop
      · norm_num [B,det,Prod.ext_iff]
  · rintro ⟨s,t,⟨a,b⟩,⟨c,d⟩,l⟩
    let f := fun r => det (s r) (t r)
    have e : ContinuousOn f I := by dsimp [f,det]; fun_prop
    have g : (0:ℝ) ∈ I := by norm_num [I]
    have i : (1:ℝ) ∈ I := by norm_num [I]
    have j : f 1 = -f 0 := by simp [f,det,twist,b g i,d g i]; ring
    have k : (0:ℝ) ∈ f '' I := by
      by_cases o : f 0 ≤ 0
      · exact intermediate_value_Icc (by norm_num) e ⟨o,by linarith⟩
      · exact intermediate_value_Icc' (by norm_num) e ⟨by linarith,by linarith⟩
    obtain ⟨r,m,n⟩ := k
    exact l r m n
