import OMAStatements.S_arxiv_2605_22706

open OMA.S_arxiv_2605_22706

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_22706.main := by
  rintro ⟨a, b, c, h⟩
  have h0 := congrFun h (0 : Fin 4)
  have h1 := congrFun h (1 : Fin 4)
  have h2 := congrFun h (2 : Fin 4)
  simp [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] at h0 h1 h2
  omega
