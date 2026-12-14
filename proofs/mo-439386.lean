import OMAStatements.S_mo_439386

-- Mathlib's mem_normalizer_iff_map_conj_eq reduces the goal to the TI alternative conjSub g H = H;
-- the other alternative is ruled out since x = g x g⁻¹ lies in H ⊓ conjSub g H = ⊥.
theorem OMA.solution : type_of% @OMA.S_mo_439386.main := fun _ _ _ t x m n g c =>
  Subgroup.mem_normalizer_iff_map_conj_eq.2 <| (t g).resolve_left fun h => n (h.le ⟨m, x, m, by simp [← c x rfl]⟩)
