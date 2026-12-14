import OMAStatements.S_mo_361420

-- Problem: mo-361420 (statement written in this run, statements/mo-361420.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_mo_361420.main := by
  intro n U _ V K hV ε hε p _ f g hf hg hf0 hg0
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => U)
    (fun _ _ => hV) ⟨neg_lt_zero.mpr hε, hε⟩
    (fun t ht => (hf t ht).symm) (fun t ht => (hg t ht).symm)
    (hf0.trans hg0.symm)
