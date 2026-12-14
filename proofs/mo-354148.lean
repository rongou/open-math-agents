import OMAStatements.S_mo_354148
import Mathlib
open OMA.S_mo_354148 Matrix
private def H : M := !![⟨2,0⟩, ⟨1,1⟩; ⟨1,-1⟩, ⟨2,0⟩]
private lemma hh : Principal H := by
  refine ⟨?_, by decide, ?_⟩
  · ext i j <;> fin_cases i <;> fin_cases j <;> decide
  · rw [Matrix.det_fin_two]; decide
private lemma hi : Principal (1 : M) := by
  refine ⟨?_, by decide, Matrix.det_one⟩
  ext i j <;> fin_cases i <;> fin_cases j <;> decide
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354148.main) := by
  intro h
  obtain ⟨P, _, hp⟩ := h H 1 hh hi
  have e := congrArg (fun A : M => (A 0 0).re) hp
  simp [Matrix.mul_apply, Fin.sum_univ_two, H, adj] at e
  change _ = (1 : ℤ) at e
  ring_nf at e
  omega
