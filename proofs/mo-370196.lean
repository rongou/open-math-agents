import OMAStatements.S_mo_370196

-- Problem: mo-370196 (statement written in this run, statements/mo-370196.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_mo_370196.main := by
  intro R _ p _ _
  exact @Module.Flat.iff_forall_isTrivialRelation R R _ _
    (frobenius R p).toAlgebra.toModule
