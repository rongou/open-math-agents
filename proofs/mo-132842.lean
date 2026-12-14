import OMAStatements.S_mo_132842
import Mathlib

/-!
Take U = V = 1 and W = -1. Every column of V and W is an eigenvector of U = 1, both are unitary,
and the spectra are {1} and {-1}, which differ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_132842.main := by
  intro n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hW : spectrum ℂ (-1 : Matrix (Fin n) (Fin n) ℂ) = {-1} := by
    have h : (-1 : Matrix (Fin n) (Fin n) ℂ) = algebraMap ℂ _ (-1) := by
      rw [map_neg, map_one]
    rw [h, spectrum.scalar_eq]
  have h1 : spectrum ℂ (1 : Matrix (Fin n) (Fin n) ℂ) = {1} := spectrum.one_eq
  refine ⟨1, 1, -1, one_mem _, ⟨one_mem _, fun j => ⟨1, ?_⟩⟩, ⟨?_, fun j => ⟨1, ?_⟩⟩, ?_, h1, hW, ?_⟩
  · rw [Matrix.one_mulVec, one_smul]
  · rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul_neg, one_mul]
  · rw [Matrix.one_mulVec, one_smul]
  · intro h
    have h2 := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    norm_num at h2
  · rw [h1, hW, Ne, Set.singleton_eq_singleton_iff]
    norm_num
