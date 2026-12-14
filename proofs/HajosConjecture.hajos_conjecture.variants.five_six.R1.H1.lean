import OMAReductions.R_HajosConjecture_hajos_conjecture_variants_five_six_R1

open SimpleGraph in
-- A k-clique is itself a subdivision of K_k: every edge is a one-edge path with no inner vertex.
theorem OMA.solution : OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1.H1 := by
  intro V _ G k _ _ hc
  obtain ⟨s, hs⟩ := not_forall_not.1 hc
  let e := s.equivFinOfCardEq hs.card_eq
  have hf : Function.Injective fun i => (e.symm i : V) := fun i j h => e.symm.injective (Subtype.ext h)
  have a i j (h : (completeGraph (Fin k)).Adj i j) : G.Adj (e.symm i) (e.symm j) :=
    hs.isClique (e.symm i).2 (e.symm j).2 fun h' => h (hf h')
  exact ⟨fun i => e.symm i, fun w w' h => .cons (a w w' h) .nil, hf,
    fun w w' h => .cons .nil (by simpa using G.ne_of_adj (a w w' h)), by simp, by simp⟩
