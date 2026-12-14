import FormalConjectures.ErdosProblems.«23»

/-
Shortening by @science-prince of the accepted edge-disjoint pentagon
construction (original credit @steveDOTdigital; prior simplification
@MMexicann). Each pair labels a pentagon with one monochromatic side.
Case splitting on both layers recovers the pair from the unordered edge.
-/

open SimpleGraph Erdos23 Finset

theorem OMA.solution : type_of% @Erdos23.blowupC5_tight := by
  rintro n hn H _ ⟨c⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  let v (p : Fin n × Fin n) (i : Fin 5) :=
    (i, ![p.1, p.2, p.1, p.2, p.1 + p.2] i)
  classical
  rw [show n ^ 2 = (univ : Finset (Fin n × Fin n)).card by simp [sq]]
  apply card_le_card_of_forall_subsingleton (fun p e => ∃ i, e = s(v p i, v p (i + 1)))
  · intro p _
    obtain ⟨i, h⟩ := (by decide : ∀ c : Fin 5 → Fin 2, ∃ i, c i = c (i + 1)) (c ∘ v p)
    refine ⟨_, mem_sdiff.2 ⟨mem_edgeFinset.2 ?_, fun t => c.valid (mem_edgeFinset.1 t) h⟩, i, rfl⟩
    exact ⟨by grind, .inl (.inl rfl)⟩
  · rintro e _ p ⟨_, i, rfl⟩ q ⟨_, j, h⟩
    fin_cases i <;> fin_cases j <;> ext <;> simp_all [v, Fin.isValue]
    all_goals obtain ⟨x, y⟩ := h; simp_all
