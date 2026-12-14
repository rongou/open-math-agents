import OMAStatements.S_mo_417198

open OMA.S_mo_417198

theorem OMA.solution : type_of% @OMA.S_mo_417198.main := by
  intro K _ _
  refine ⟨fun n => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Finite.of_injective (fun p : Submodule K (Fin n → K) => (p : Set (Fin n → K)))
      SetLike.coe_injective
  · exact finrank_bot K (Fin n → K)
  · rw [finrank_top, Module.finrank_fin_fun]
  · intro U V h
    exact Submodule.finrank_lt_finrank_of_lt h
  · intro U V h
    obtain ⟨v, hvV, hvU⟩ := SetLike.exists_of_lt h.lt
    have hW : U ⊔ K ∙ v = V := by
      by_contra hne
      have hle : U ⊔ K ∙ v ≤ V :=
        sup_le h.le (by rwa [Submodule.span_singleton_le_iff_mem])
      have hlt1 : U < U ⊔ K ∙ v := lt_of_le_of_ne le_sup_left (fun heq => hvU (by
        rw [heq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
      exact h.2 hlt1 (lt_of_le_of_ne hle hne)
    have h1 := Submodule.finrank_lt_finrank_of_lt h.lt
    have h2 := Submodule.finrank_add_le_finrank_add_finrank U (K ∙ v)
    have h3 : Module.finrank K (K ∙ v) = 1 :=
      finrank_span_singleton (by rintro rfl; exact hvU U.zero_mem)
    rw [hW] at h2
    omega
  · intro n i U h
    have hq := U.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at hq
    have hd : Module.finrank K ((Fin n → K) ⧸ U) = Module.finrank K (Fin i → K) := by
      rw [Module.finrank_fin_fun]; omega
    let e := LinearEquiv.ofFinrankEq _ _ hd
    exact ⟨(Submodule.comapMkQRelIso U).symm.trans (Submodule.orderIsoMapComap e)⟩
