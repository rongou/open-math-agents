import OMAStatements.S_mo_291589

open OMA.S_mo_291589

theorem OMA.solution : type_of% @OMA.S_mo_291589.main := by
  intro K _ _ _ _ E _ _ Γ _ v _
  have hN : E.fixingSubgroup.Normal := by
    rw [← E.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  have hF : E.fixingSubgroup.FiniteIndex := by
    rw [← E.restrictNormalHom_ker]
    infer_instance
  refine ⟨?_, ?_⟩
  · exact Subgroup.normal_subgroupOf
  · exact Subgroup.finite_quotient_of_finiteIndex
