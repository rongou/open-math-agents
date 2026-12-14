import OMAStatements.S_mo_335936
open CategoryTheory Limits

-- A nonzero map f from the separator G gives the epi G -> image f with nonzero target;
-- a simple subquotient of image f is one of X via the mono image.ι f.
theorem OMA.solution : type_of% @OMA.S_mo_335936.main := fun G hG => ⟨fun h Q _ _ => h Q, fun h X hX =>
  let ⟨f, hf⟩ := not_forall.1 (hX ∘ (IsZero.iff_id_eq_zero X).2 ∘ hG.def _ _)
  let ⟨Y, S, i, p, _, h⟩ := h _ (factorThruImage f) inferInstance fun hz => hf (by simp [eq_zero_of_image_eq_zero (hz.eq_of_src _ _)])
  ⟨Y, S, _, p, mono_comp i (image.ι f), h⟩⟩
