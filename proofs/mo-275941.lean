import OMAStatements.S_mo_275941


open OMA.S_mo_275941

theorem OMA.solution : type_of% @OMA.S_mo_275941.main := by
  intro n k x z hi
  have hdim : k + 1 < n := by
    simpa [Module.finrank_fin_fun] using hi.fintype_card_le_finrank
  let W := Submodule.span ℝ (Set.range x)
  have hproper : W ≠ ⊤ := by
    intro h
    have hsize := finrank_le_of_span_eq_top h
    simp at hsize
    omega
  have hmem (y : Fin n → ℝ) : combination x y ∈ W := by
    unfold combination
    exact Submodule.sum_mem W fun j _ => W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  rintro ⟨S, T, -, -, ho, hz, hs⟩
  have hsub : T ⊆ W := by
    intro t ht
    obtain ⟨u, -, rfl⟩ := hs ht
    exact hmem u
  exact hproper (W.eq_top_of_nonempty_interior' ⟨combination x z, interior_mono hsub (by rwa [ho.interior_eq])⟩)
