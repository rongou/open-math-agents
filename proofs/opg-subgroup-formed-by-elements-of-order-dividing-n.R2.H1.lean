import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2

theorem OMA.solution :
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2.H1 := by
  intro G _ _ n hcomm _ _ _
  refine ⟨{
    carrier := {x : G | x ^ n = 1}
    one_mem' := one_pow n
    mul_mem' := fun {a b} ha hb => by
      have hc : Commute a b := hcomm a b
      rw [Set.mem_setOf_eq, hc.mul_pow, ha, hb, mul_one]
    inv_mem' := fun {a} ha => by
      rw [Set.mem_setOf_eq, inv_pow, ha, inv_one]
  }, fun _ => Iff.rfl⟩
