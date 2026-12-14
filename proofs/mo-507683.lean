import OMAStatements.S_mo_507683

namespace OMA.S_mo_507683

private lemma solution_proof :
    ∃ (G : Type) (grp : Group G), letI := grp
      Countable G ∧ ∃ (S : Finset G) (H : Subgroup G),
        (∀ g ∈ S, g⁻¹ ∈ S) ∧ (∀ g, (wordSizes S g).Nonempty) ∧ Hecke H ∧
        ∃ C d : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → growth S H n ≤ C * (n + 1) ^ d := by
  refine ⟨Unit, inferInstance, inferInstance, {()}, ⊤, ?_, ?_, ?_, 1, 0, by norm_num, ?_⟩
  · intro g _
    exact Finset.mem_singleton.mpr rfl
  · intro g
    exact ⟨0, [], by simp, rfl, rfl⟩
  · intro g
    exact Set.toFinite _
  · intro n hn
    have hempty : {g : Unit | wordLength ({()} : Finset Unit) g = n} = ∅ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      have h0 : wordLength ({()} : Finset Unit) g = 0 := by
        apply le_antisymm
        · exact Nat.sInf_le ⟨[], by simp, rfl, rfl⟩
        · exact Nat.zero_le _
      omega
    simp [growth, hempty]

end OMA.S_mo_507683

theorem OMA.solution : type_of% @OMA.S_mo_507683.main :=
  OMA.S_mo_507683.solution_proof
