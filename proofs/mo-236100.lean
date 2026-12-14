import OMAStatements.S_mo_236100

open OMA.S_mo_236100

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236100.main) := by
  intro h
  obtain ⟨e⟩ := h (fun _ => 1) (fun s => s / 2 + 1) contDiffOn_const (fun _ _ => one_pos)
    (fun s _ => by simpa using ((hasDerivAt_id s).div_const 2).add_const 1)
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum invAlg) := inferInstance
  obtain ⟨⟨z, hz⟩, -⟩ := Quotient.exists_rep (e.symm p)
  have h0 := Complex.normSq_nonneg (z : ℂ)
  linarith
