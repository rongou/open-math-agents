import OMAStatements.S_mo_233891

open OMA.S_mo_233891

theorem OMA.solution : type_of% @OMA.S_mo_233891.main := by
  constructor
  · intro K _
    exact ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance⟩
  · intro K L₁ L₂ _ _ _ _ _ _ _
    exact ⟨IsAlgClosure.equiv K L₁ L₂⟩
