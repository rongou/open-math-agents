import OMAStatements.S_mo_294263

open LieAlgebra LieModule Polynomial Module

theorem OMA.solution : type_of% @OMA.S_mo_294263.main := by
  intro L _ _ _ _ H _ h
  classical
  let A : Weight ℂ H L → Submodule ℂ L := fun χ => (genWeightSpace L χ : Submodule ℂ L)
  have hA : DirectSum.IsInternal A := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' ℂ H L)
    · exact LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' ℂ H L)
  let v : ∀ χ, Basis (Fin (finrank ℂ (A χ))) ℂ (A χ) := fun χ => Module.finBasis ℂ (A χ)
  let b := DirectSum.IsInternal.collectedBasis hA v
  have hb : ∀ τ, ad ℂ L (h : L) (b τ) = τ.1 h • b τ := by
    intro τ
    have hmem : (b τ) ∈ rootSpace H τ.1 := DirectSum.IsInternal.collectedBasis_mem hA v τ
    have := IsKilling.lie_eq_smul_of_mem_rootSpace hmem h
    rw [ad_apply]
    exact this
  have hdiag : LinearMap.toMatrix b b (ad ℂ L (h : L)) =
      Matrix.diagonal (fun σ => σ.1 h) := by
    ext σ τ
    rw [LinearMap.toMatrix_apply, hb, map_smul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hst : τ = σ
    · subst hst; simp
    · simp [hst, Ne.symm hst]
  have h1 : (ad ℂ L (h : L)).charpoly =
      ∏ χ : Weight ℂ H L, (X - C (χ h)) ^ finrank ℂ (A χ) := by
    rw [← LinearMap.charpoly_toMatrix _ b, hdiag, Matrix.charpoly_diagonal,
      Fintype.prod_sigma]
    simp
  rw [h1, OMA.S_mo_294263.rootPolynomial]
  simp only [IsKilling.rootSystem_toLinearMap_apply, IsKilling.rootSystem_root_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun χ : Weight ℂ H L => χ.IsNonZero)]
  rw [Finset.prod_coe_sort H.root (fun α => X - C ((Weight.toLinear ℂ H L α) h))]
  rw [mul_comm (X ^ finrank ℂ H)]
  congr 1
  · refine Finset.prod_congr rfl fun χ hχ => ?_
    have hχ' : χ.IsNonZero := (Finset.mem_filter.mp hχ).2
    have : finrank ℂ (A χ) = 1 := IsKilling.finrank_rootSpace_eq_one χ hχ'
    rw [this, pow_one]
    rfl
  · -- zero weights
    have hz : ∀ χ ∈ Finset.univ.filter (fun χ : Weight ℂ H L => ¬ χ.IsNonZero),
        (χ : H → ℂ) = 0 := by
      intro χ hχ
      exact (Weight.coe_eq_zero_iff _).mpr (not_not.mp (Finset.mem_filter.mp hχ).2)
    have hsum : ∑ χ ∈ Finset.univ.filter (fun χ : Weight ℂ H L => ¬ χ.IsNonZero),
        finrank ℂ (A χ) = finrank ℂ H := by
      have hH : finrank ℂ ((rootSpace H (0 : H → ℂ) : LieSubmodule ℂ H L) : Submodule ℂ L)
          = finrank ℂ H := by
        rw [rootSpace_zero_eq]
        rfl
      by_cases hex : ∃ χ0 : Weight ℂ H L, χ0.IsZero
      · obtain ⟨χ0, h0⟩ := hex
        have hS : Finset.univ.filter (fun χ : Weight ℂ H L => ¬ χ.IsNonZero) = {χ0} := by
          ext χ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            not_not]
          constructor
          · intro hχ
            ext x
            rw [hχ.eq, h0.eq]
          · rintro rfl; exact h0
        rw [hS, Finset.sum_singleton, ← hH]
        show finrank ℂ ((genWeightSpace L χ0 : LieSubmodule ℂ H L) : Submodule ℂ L) = _
        rw [h0.eq]
      · have hS : Finset.univ.filter (fun χ : Weight ℂ H L => ¬ χ.IsNonZero) = ∅ := by
          ext χ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not,
            Finset.notMem_empty, iff_false]
          exact fun hχ => hex ⟨χ, hχ⟩
        have hbot : genWeightSpace L (0 : H → ℂ) = ⊥ := by
          by_contra hne
          exact hex ⟨⟨0, hne⟩, rfl⟩
        rw [hS, Finset.sum_empty, ← hH]
        show 0 = finrank ℂ ((genWeightSpace L (0 : H → ℂ) : LieSubmodule ℂ H L) : Submodule ℂ L)
        rw [hbot, LieSubmodule.bot_toSubmodule, finrank_bot]
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun χ hχ => ?_
    simp [hz χ hχ]
