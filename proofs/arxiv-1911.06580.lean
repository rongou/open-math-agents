import OMAStatements.S_arxiv_1911_06580

open OMA.S_arxiv_1911_06580

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_06580.main := by
  intro V W _ _ _ _ pairV pairW _ _ φ scale _ hφ
  apply LinearMap.ext
  intro x
  apply pairV.injective
  apply LinearMap.ext
  intro y
  simp [LinearEquiv.dualMap_apply, hφ]
