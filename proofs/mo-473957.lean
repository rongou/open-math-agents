import OMAStatements.S_mo_473957

open OMA.S_mo_473957 in
theorem OMA.solution : type_of% @OMA.S_mo_473957.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      norm_num [Fin.forall_fin_succ, signedDistance, normal, vertex, Fin.add_def]
  · norm_num [lengthSq, vertex]
  · intro i p
    constructor
    · rintro ⟨h1, h2⟩
      fin_cases i <;> norm_num [onBisector, signedDistance, normal, Fin.add_def, Prod.ext_iff] at * <;> refine ⟨?_, ?_⟩ <;> linarith
    · rintro rfl
      simp [onBisector, signedDistance]

