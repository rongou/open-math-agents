import OMAStatements.S_mo_279790

theorem OMA.solution : type_of% @OMA.S_mo_279790.main := by
  intro k L _ _ _ _ K
  have independent (t : K) (ht : Transcendental k t) :
      AlgebraicIndependent k (fun _ : Unit => t) :=
    (algebraicIndependent_singleton_iff ()).2 ht
  have algebraicOverGenerator (h : Algebra.trdeg k K = 1)
      (t : K) (ht : Transcendental k t) :
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K := by
    have basis := (independent t ht).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h])
    exact basis.isAlgebraic_field
  refine ⟨⟨?_, ?_⟩, algebraicOverGenerator⟩
  · intro h
    have hne : Algebra.trdeg k K ≠ 0 := by simp [h]
    obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.mp hne).transcendental
    exact ⟨t, ht, algebraicOverGenerator h t ht⟩
  · rintro ⟨t, ht, halg⟩
    have basis := (independent t ht).isTranscendenceBasis_iff_isAlgebraic.mpr
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp halg)
    simpa using basis.cardinalMk_eq_trdeg.symm
