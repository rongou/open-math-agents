import OMAStatements.S_mo_326406

open DihedralGroup

theorem OMA.solution : type_of% @OMA.S_mo_326406.main := by
  refine ⟨DihedralGroup 4 × DihedralGroup 1, inferInstance, inferInstance, inferInstance, ?_⟩
  let D : Finset (DihedralGroup 4 × DihedralGroup 1) :=
    {(r 0, r 0), (r 0, sr 0), (r 1, r 0), (r 3, r 0), (sr 0, r 0), (sr 2, sr 0)}
  refine ⟨D, 2, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro g hg
    revert g hg
    decide
  · refine ⟨(r 1, r 0), (sr 0, r 0), by decide⟩
