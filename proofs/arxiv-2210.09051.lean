import OMAStatements.S_arxiv_2210_09051
import Mathlib

open OMA.S_arxiv_2210_09051 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09051.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨h0, h1, hd⟩
    rw [Matrix.det_fin_two] at hd
    refine ⟨?_, ?_, ?_⟩
    · simp [twist, corner, h0]
    · simp [twist, corner, h1]; norm_num
    · rw [Matrix.det_fin_two]
      simp [twist, corner, h0, h1]
      rw [h0] at hd
      linear_combination hd
  · rintro A ⟨h0, h1, hd⟩
    rw [Matrix.det_fin_two] at hd
    refine ⟨?_, ?_, ?_⟩
    · simp [untwist, corner, h0]
    · simp [untwist, corner, h1]; norm_num
    · rw [Matrix.det_fin_two]
      simp [untwist, corner, h0, h1]
      rw [h0] at hd
      linear_combination hd
  · intro A _
    simp [twist, untwist]
  · intro A _
    simp [twist, untwist]
  · rintro b x ⟨h0, _, _⟩
    have hbx : 1 + b * x = 0 := by
      simpa [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] using h0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twist, corner, upper, lower, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | exact Or.inl hbx | linear_combination hbx
