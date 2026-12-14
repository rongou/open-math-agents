import OMAStatements.S_mo_223262

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223262.main) := by
  intro h
  letI : TopologicalSpace Bool := ⊤
  have hs (Y : Type) [TopologicalSpace Y] [IndiscreteTopology Y] [Inhabited Y] :
      TopologicalSpace.SeparableSpace Y :=
    ⟨⟨{default}, Set.countable_singleton _, dense_indiscrete ⟨default, by simp⟩⟩⟩
  have hc := (h ℝ Bool (hs Bool) ⟨true, false, by decide⟩).mp (hs (ℝ → Bool))
  exact not_countable hc
