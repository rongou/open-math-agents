import OMAStatements.S_mo_121177

theorem OMA.solution : type_of% @OMA.S_mo_121177.main := by
  intro k _ n I A
  constructor
  · rintro ⟨m, ⟨e⟩⟩
    refine ⟨(Ideal.Quotient.isDomain_iff_prime I).mp
      (Function.Injective.isDomain e.symm.toRingHom e.symm.injective), m,
      fun j => e (MvPolynomial.X j), ?_, ?_⟩
    · have hEval : MvPolynomial.aeval (fun j => e (MvPolynomial.X j)) = e.toAlgHom := by
        ext j
        simp
      rw [Algebra.adjoin_range_eq_range_aeval, hEval]
      exact (AlgHom.range_eq_top _).mpr e.surjective
    · simpa using e.trdeg_eq.symm
  · rintro ⟨hPrime, m, a, hGen, hTrdeg⟩
    letI : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).mpr hPrime
    letI : Algebra.IsIntegral (Algebra.adjoin k (Set.range a)) A :=
      Algebra.isIntegral_of_surjective fun z => ⟨⟨z, by rw [hGen]; trivial⟩, rfl⟩
    exact ⟨m, ⟨(Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k a
      (by simp [hTrdeg])).1.aevalEquiv.trans
      ((Subalgebra.equivOfEq _ _ hGen).trans Subalgebra.topEquiv)⟩⟩

