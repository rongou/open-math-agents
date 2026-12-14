import OMAStatements.S_mo_122546

-- Problem: containment of NFA languages is not preserved by Büchi acceptance (MathOverflow 122546)
-- Upstream: formal-conjectures statements/mo-122546.lean (declaration OMA.S_mo_122546.main)
-- Credit: @yhay81
-- One letter. A has one state that is start and accepting with all transitions, so it accepts a^ω.
-- B has states false, true, all starting, true accepting; false moves anywhere, true is stuck.
-- Every step set of the full set is full again (List.foldl_fixed'), so B accepts every finite word,
-- but true has no transitions, so an infinite run of B is never in true and B does not accept a^ω.
theorem OMA.solution : type_of% @OMA.S_mo_122546.main :=
  ⟨Unit, Unit, Bool, inferInstance, inferInstance, inferInstance, ⟨fun _ _ => ⊤, ⊤, ⊤⟩, ⟨fun s _ => {_t | ¬s}, ⊤, {true}⟩,
    fun x _ => ⟨true, rfl, by rw [NFA.eval, NFA.evalFrom, List.foldl_fixed'] <;> simp [NFA.stepSet, Set.ext_iff]⟩,
    fun h => let ⟨r, _, h1, h2⟩ := h default ⟨fun _ => (), ⟨⟩, fun _ => ⟨⟩, fun N => ⟨N, le_rfl, ⟨⟩⟩⟩
      let ⟨n, _, e⟩ := h2 0; h1 n e⟩
