import OMAStatements.S_mo_99173

theorem OMA.solution : type_of% @OMA.S_mo_99173.main := by
  intro F L E _ _ _ _ _ _ _ c
  rw [Algebra.norm_apply, Algebra.norm_apply, ← Algebra.baseChange_lmul,
    LinearMap.det_baseChange]
