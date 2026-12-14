import OMAStatements.S_arxiv_2204_10924

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_10924.main := by
  intro R A _ _ _ _ _ I
  constructor
  · intro hI
    obtain ⟨I', hII'⟩ : ∃ I' : FractionalIdeal R⁰ A, I * I' = 1 :=
      ⟨(hI.unit⁻¹ : (FractionalIdeal R⁰ A)ˣ), hI.unit.mul_inv⟩
    have hfin : {J : Ideal R | J.IsMaximal}.Finite := by
      have h1 : (Set.range (MaximalSpectrum.asIdeal : MaximalSpectrum R → Ideal R)).Finite :=
        Set.finite_range _
      have h2 : Set.range (MaximalSpectrum.asIdeal : MaximalSpectrum R → Ideal R) =
          {J : Ideal R | J.IsMaximal} := by
        ext J
        constructor
        · rintro ⟨m, rfl⟩
          exact m.isMaximal
        · intro h
          exact ⟨⟨J, h⟩, rfl⟩
      rw [← h2]
      exact h1
    have hp := FractionalIdeal.isPrincipal.of_finite_maximals_of_inv le_rfl hfin I I' hII'
    obtain ⟨a, ha⟩ := hp.principal
    have hIa : I = FractionalIdeal.spanSingleton R⁰ a := by
      apply FractionalIdeal.coeToSubmodule_injective
      show (I : Submodule R A) = (FractionalIdeal.spanSingleton R⁰ a : Submodule R A)
      rw [FractionalIdeal.coe_spanSingleton]
      exact ha
    rw [hIa] at hII'
    have h1 : (1 : A) ∈ FractionalIdeal.spanSingleton R⁰ a * I' := by
      rw [hII']
      exact FractionalIdeal.one_mem_one R⁰
    obtain ⟨b, -, hb⟩ := (FractionalIdeal.mem_singleton_mul).mp h1
    exact ⟨Units.mkOfMulEqOne a b hb.symm, hIa⟩
  · rintro ⟨a, rfl⟩
    have h : FractionalIdeal.spanSingleton R⁰ (a : A) *
        FractionalIdeal.spanSingleton R⁰ ((a⁻¹ : Aˣ) : A) = 1 := by
      rw [FractionalIdeal.spanSingleton_mul_spanSingleton, Units.mul_inv]
      exact FractionalIdeal.spanSingleton_one
    exact ⟨Units.mkOfMulEqOne _ _ h, rfl⟩
