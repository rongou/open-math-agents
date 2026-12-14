import OMAStatements.S_opg_a_diagram_about_funcoids_and_reloids


open OMA.S_opg_a_diagram_about_funcoids_and_reloids

/-- If a funcoid on `Unit` relates `univ` to `univ`, its outer reloid is not the bottom filter:
every generator meets `univ ×ˢ univ`, so it contains the only point of `Unit × Unit`, and the
pure filter at that point lies below the outer reloid. -/
lemma outerReloid_not_le_bot (f : Funcoid Unit Unit) (hf : f.rel Set.univ Set.univ) :
    ¬ outerReloid f ≤ ⊥ := by
  intro hle
  have hpure : (pure ((), ()) : Filter (Unit × Unit)) ≤ outerReloid f := by
    unfold outerReloid
    rw [Filter.le_generate_iff]
    intro R hR
    obtain ⟨⟨⟨⟩, ⟨⟩⟩, -, hp⟩ := hR Set.univ Set.univ hf
    exact hp
  exact Filter.NeBot.ne Filter.pure_neBot (le_bot_iff.mp (hpure.trans hle))

/-- The claim fails for `r = ⊥` on `Unit × Unit`: the top funcoid relates `univ` to `univ`,
but no funcoid with outer reloid below `⊥` does. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_a_diagram_about_funcoids_and_reloids.main) := by

  intro h
  have h1 : (other (⊥ : Filter (Unit × Unit))).rel Set.univ Set.univ := by
    rw [h Unit Unit ⊥]
    exact ⟨Set.univ_nonempty, Set.univ_nonempty⟩
  obtain ⟨f, hf, hrel⟩ := h1
  exact outerReloid_not_le_bot f hrel hf
