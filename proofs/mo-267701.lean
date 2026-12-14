import OMAStatements.S_mo_267701

open OMA.S_mo_267701

theorem OMA.solution : type_of% @OMA.S_mo_267701.main := by
  intro n X _ _ _ _ _ F x hx
  have h1 : ∀ᶠ q in nhds (⟨x, 0⟩ : TStar n X), Propagates n F q.proj q.snd := by
    by_contra hcon
    apply hx
    unfold microSupport
    rw [mem_closure_iff_frequently]
    exact Filter.not_eventually.mp hcon
  have h2 : ContinuousAt (Bundle.zeroSection (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun y : X => TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) y →L[ℝ]
        Bundle.Trivial X ℝ y)) x :=
    Bundle.Trivialization.continuousAt_zeroSection ℝ x
  exact h2.eventually h1
