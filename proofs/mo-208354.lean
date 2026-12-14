import OMAStatements.S_mo_208354

open OMA.S_mo_208354

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208354.main) := by
  intro h
  have hmem : (MvPolynomial.X 0 : P) ∈ (degreeOne : Set P) :=
    Algebra.subset_adjoin (Or.inl rfl)
  rw [← h] at hmem
  have h1 := hmem (fun _ => 1)
  simp only [coadjoint, MvPolynomial.pderiv_X, map_one, one_mul] at h1
  simp at h1
