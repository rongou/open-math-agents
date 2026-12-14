import OMAStatements.S_mo_36812

section
open Classical

theorem OMA.solution : type_of% @OMA.S_mo_36812.main := by
  intro Mdl c hc hnonhalt hspec
  obtain ⟨M₀, hM₀⟩ := Mdl.exists_decider
  obtain ⟨M', C, d, hacc, htime, hagree⟩ := Mdl.kleene_override M₀ c hc
  have hM'_dec : ∀ N x t, Mdl.accepts M' N x t ↔ ¬ Mdl.HaltsWithin N x t := by
    intro N x t
    by_cases h : (N, x) = c M'
    · have hN : N = (c M').1 := congrArg Prod.fst h
      have hx : x = (c M').2 := congrArg Prod.snd h
      subst hN
      subst hx
      exact ⟨fun _ => hnonhalt M' t, fun _ => hacc t⟩
    · exact (hagree N x t h).trans (hM₀ N x t)
  exact hspec M' hM'_dec ⟨C, d, htime⟩

end
