import OMAStatements.S_mo_116023

theorem OMA.solution : type_of% @OMA.S_mo_116023.main := by
  intro r ρ htor g
  have hS_fin : IsOfFinOrder ModularGroup.S := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨4, by norm_num, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hST_fin : IsOfFinOrder (ModularGroup.S * ModularGroup.T) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨6, by norm_num, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hS : ρ ModularGroup.S = 1 := htor _ hS_fin
  have hST : ρ (ModularGroup.S * ModularGroup.T) = 1 := htor _ hST_fin
  have hT : ρ ModularGroup.T = 1 := by
    rw [map_mul, hS, one_mul] at hST
    exact hST
  have hmem : g ∈ ρ.ker := by
    have htop : (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ≤ ρ.ker := by
      rw [← SpecialLinearGroup.SL2Z_generators]
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hS
      · exact hT
    exact htop (Subgroup.mem_top g)
  exact hmem
