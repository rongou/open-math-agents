import OMAStatements.S_mo_141010


/-- A vertex map matching initial and terminal vertices along `φ`, built from the edge map. -/
theorem vertexMap {V E V' E' : Type} (s t : E → V) (s' t' : E' → V')
    (hs : Function.Surjective s) (ht : Function.Surjective t) (φ : E → E')
    (hφ : ∀ e f, t e = s f → t' (φ e) = s' (φ f)) :
    ∃ F : V → V', ∀ e, F (s e) = s' (φ e) ∧ F (t e) = t' (φ e) := by
  refine ⟨fun v => s' (φ (hs v).choose), fun e => ⟨?_, ?_⟩⟩
  · obtain ⟨d, hd⟩ := ht (s e)
    exact (hφ d _ (hd.trans (hs (s e)).choose_spec.symm)).symm.trans (hφ d e hd)
  · exact (hφ e _ (hs (t e)).choose_spec.symm).symm


theorem OMA.solution : type_of% @OMA.S_mo_141010.main := by
  intro V E V' E' s t s' t' hs ht hs' ht' φ hφ
  obtain ⟨F, hF⟩ := vertexMap s t s' t' hs ht φ fun e f h => (hφ e f).1 h
  obtain ⟨G, hG⟩ := vertexMap s' t' s t hs' ht' φ.symm fun e f h => by
    simpa [hφ] using h
  refine ⟨⟨F, G, fun v => ?_, fun v => ?_⟩, hF⟩
  · obtain ⟨e, rfl⟩ := hs v
    simp [(hF e).1, (hG (φ e)).1]
  · obtain ⟨e, rfl⟩ := hs' v
    simp [(hG e).1, (hF (φ.symm e)).1]

