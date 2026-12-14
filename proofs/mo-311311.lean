import OMAStatements.S_mo_311311

open OMA.S_mo_311311
open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_311311.main := by
  classical
  intro k R _ _ _ _ _ hd x hx r S _ _ _ _
  have hrank (i : Fin (2 * (r + 1))) :
      ∃ n : ℕ, Module.rankAtStalk (R := R) (S i) = n := by
    refine ⟨Module.rankAtStalk (R := R) (S i) ⊥, ?_⟩
    ext p
    simpa using (Module.rankAtStalk_eq_of_le_of_finite_of_flat
      (S i) (bot_le : (⊥ : PrimeSpectrum R) ≤ p)).symm
  have h (s : Finset (Fin (2 * (r + 1)))) :
      ∃ (T : Type _) (_ : CommRing T) (_ : Algebra R T)
        (_ : Module.FaithfullyFlat R T) (_ : Module.Finite R T)
        (_ : Algebra.Etale R T),
        ∀ i ∈ s, Algebra.IsFiniteSplit T (T ⊗[R] S i) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨T, _, _, _, _, _, hT⟩ := ih
      obtain ⟨n, hn⟩ := hrank i
      have hrankT : Module.rankAtStalk (R := T) (T ⊗[R] S i) = n := by
        ext p
        simp [Module.rankAtStalk_baseChange, hn]
      obtain ⟨U, _, _, _, _, _, hU⟩ :=
        Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hrankT
      algebraize [(algebraMap T U).comp (algebraMap R T)]
      refine ⟨U, inferInstance, inferInstance, Module.FaithfullyFlat.trans R T U,
        Module.Finite.trans T U, Algebra.Etale.comp R T U, ?_⟩
      intro j hj
      have hj' := Finset.mem_insert.mp hj
      have e := Algebra.TensorProduct.cancelBaseChange R T U U (S j)
      rcases hj' with rfl | hj'
      · letI := hU
        exact Algebra.IsFiniteSplit.of_algEquiv e
      · letI := hT j hj'
        exact Algebra.IsFiniteSplit.of_algEquiv e
  obtain ⟨T, _, _, _, _, _, hT⟩ := h Finset.univ
  obtain ⟨y, hy⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := R) (B := T) ⟨x, hx.isPrime⟩
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨y, congrArg PrimeSpectrum.asIdeal hy⟩, ?_⟩
  intro i
  letI := hT i (Finset.mem_univ i)
  exact Algebra.IsFiniteSplit.nonempty_algEquiv_fun T (T ⊗[R] S i)
