import OMAStatements.S_mo_232149

open OMA.S_mo_232149

-- Unfold everything, glue p, q (resp. id) with r (resp. f) by piecewise maps and let aesop check the
-- matching axioms; the only hand-made step is that f maps S into S.
theorem OMA.solution : type_of% @OMA.S_mo_232149.main := by
  classical
  intro V G S p q a b c
  unfold MatchingOn differenceEdges alternatingEdges Function.Involutive at *
  refine ⟨fun ⟨f, _, _, _, h⟩ => ?_, fun ⟨r, _⟩ => ⟨S.piecewise p r, S.piecewise q r, by unfold Set.piecewise; aesop⟩⟩
  have k x (e : x ∈ S) : f x ∈ S := ((h x (f x)).1 (.inl ⟨rfl, fun d => by simpa [d] using (h x (p x)).2 ⟨e, .inl rfl⟩⟩)).2.elim (· ▸ (a.2.1 x e).1) (· ▸ (b.2.1 x e).1)
  have := fun x => k (f x)
  exact ⟨fun x => if x ∈ S then x else f x, by aesop⟩
