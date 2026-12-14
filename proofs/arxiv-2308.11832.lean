import OMAStatements.S_arxiv_2308_11832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11832.main := by
  intro V _ _ Q hQ0 hQ2 Φ₂ Ψ
  dsimp only
  have h4 : 0 ≤ 4 - Q ^ 2 := by nlinarith
  have hsq : (Real.sqrt (4 - Q ^ 2)) ^ 2 = 4 - Q ^ 2 := Real.sq_sqrt h4
  have h1 : Q / 2 * (Q / 2) + Real.sqrt (4 - Q ^ 2) / 2 * (Real.sqrt (4 - Q ^ 2) / 2) = 1 := by
    field_simp
    nlinarith [hsq]
  have hb : Real.sqrt (4 - Q ^ 2) / 2 * (Real.sqrt (4 - Q ^ 2) / 2) =
      1 - Q / 2 * (Q / 2) := by linarith
  constructor
  · simp only [smul_add, smul_sub, smul_smul]
    rw [hb]
    module
  · simp only [smul_add, smul_sub, smul_smul]
    rw [hb]
    module
