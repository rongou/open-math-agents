import OMAStatements.S_arxiv_2410_22259

open OMA.S_arxiv_2410_22259

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_22259.main := by
  have h : (20 : ZMod 20) = 0 := by decide
  refine ⟨⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩, ?_⟩
  intro i j
  refine Prod.ext ?_ ?_
  · simp only [reflectionA, reflectionB, discrClass, Prod.fst_neg]
    linear_combination (10 * i + 8 * j) * h
  · simp only [reflectionA, reflectionB, discrClass, Prod.snd_neg]
    linear_combination (14 * i + 11 * j) * h
