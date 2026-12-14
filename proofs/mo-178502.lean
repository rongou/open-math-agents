import OMAStatements.S_mo_178502
import Mathlib
open OMA.S_mo_178502
def z : M := (0,0)
def f : Bar z z := ⟨z,z,rfl⟩
def p (n : ℚ) : Sq z z := ⟨f,n⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178502.main) := by
  intro H
  have h : compBar f (p 0).toBar = (p 1).toBar := by
    unfold compBar p f comp z
    norm_num
  obtain ⟨γ, _, _, u,v,he⟩ := H z z z (p 0) (p 1) f h
  norm_num [compSq,p,f,z] at he

