import OMAStatements.S_arxiv_2512_02570

open OMA.S_arxiv_2512_02570

namespace OMA.P_arxiv_2512_02570

theorem zs (a b : ℤ) : a • b = a * b := rfl

end OMA.P_arxiv_2512_02570

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02570.main := by
  intro m₁ m₂ n₁ n₂ h
  refine ⟨((m₁ - n₁) + (m₂ - n₂)) / 2, (m₁ - n₁) + ((m₁ - n₁) + (m₂ - n₂)) / 2, ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, OMA.P_arxiv_2512_02570.zs]
    omega
  · simp only [Prod.snd_add, Prod.smul_snd, OMA.P_arxiv_2512_02570.zs]
    omega
