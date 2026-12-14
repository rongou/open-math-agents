import OMAStatements.S_mo_346952

-- uses note #1042028 and note #1044196 by @intellicoins1.
-- The registered statement allows the empty manifold. Every double quotient contains the identity class.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346952.main) := by
  intro h
  let := ChartedSpace.empty (EuclideanSpace ℝ (Fin 0)) Empty
  obtain ⟨L, Γ, H, _, _, ⟨e⟩⟩ := h 0 Empty
  let := L.group
  let := L.topologicalSpace
  exact (e.symm (Quotient.mk _ (1 : L.carrier))).elim


