import OMAStatements.S_arxiv_2207_04275

open OMA.S_arxiv_2207_04275

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_04275.main := by
  intro A _ l e₁ e₂ χ
  fin_cases χ <;>
    simp [Fin.sum_univ_seven, changesSign, branch, characterClass, Nat.testBit] <;>
    abel
