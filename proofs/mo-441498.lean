import OMAStatements.S_mo_441498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441498.main := by
  intro a b c s hk hu
  dsimp only
  have eqn : (a*c^2+b*s^2)^2-(a*c^2+b*s^2)*(a+b)+((b-a)*c*s)^2+a*b=0 := by
    linear_combination (a^2*c^2+b^2*s^2-a*b)*hu
  have tr : a*c^2+b*s^2+(a*s^2+b*c^2)=a+b := by linear_combination (a+b)*hu
  have factor : (a*c^2+b*s^2)*(a*c^2+b*s^2-(a+b)) = -(((b-a)*c*s)^2+a*b) := by
    linarith only [eqn]
  refine ⟨by linarith, fun h => by linarith, eqn, ?_, ?_, ?_⟩
  · rw [← neg_eq_zero, ← factor, mul_eq_zero, sub_eq_zero]
    ring_nf
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
