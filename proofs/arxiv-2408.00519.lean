import OMAStatements.S_arxiv_2408_00519

open OMA.S_arxiv_2408_00519

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_00519.main := by
  intro α ν x hα h
  have hα2 : 0 < α ^ 2 := by positivity
  have e : 4 * x ^ 2 / α ^ 2 - 4 * ν * x / α ^ 2 - 1 = (4 * x ^ 2 - 4 * ν * x - α ^ 2) / α ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ hα2] at h
  have h2 : (2 * x - ν) ^ 2 ≤ ν ^ 2 + α ^ 2 := by nlinarith
  have h3 := Real.abs_le_sqrt h2
  rw [abs_le] at h3
  constructor <;> linarith [h3.1, h3.2]
