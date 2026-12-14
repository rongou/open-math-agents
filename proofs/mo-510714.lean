import OMAStatements.S_mo_510714

open CategoryTheory OMA.S_mo_510714

theorem OMA.solution : type_of% @OMA.S_mo_510714.main := by
  intro C _ _ _ _ _ G
  simp [generators, cogenerators, witnessSources, witnessTargets, distinctPairs,
    isSeparator_def, isCoseparator_def, Finset.mem_inf, Sigma.forall, Prod.forall]
  constructor <;> constructor <;> intro h X Y f g <;> contrapose! <;>
    first | exact h X Y f g | exact h f g
