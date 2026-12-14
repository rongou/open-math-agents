import OMAStatements.S_mo_156971

open OMA.S_mo_156971

def triples (i : Fin 4) := Finset.univ.erase i

theorem triples_injective : Function.Injective triples := by
  intro i j h
  by_contra hij
  have hi : i ∈ triples j := by simp [triples, hij]
  rw [← h] at hi
  simpa [triples] using hi

theorem triples_independent :
    LinearIndependent (ZMod 2) (incidence ∘ triples) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_four, incidence, triples] at h0 h1 h2 h3
  have classify : ∀ a b c d : ZMod 2,
      b + c + d = 0 → a + c + d = 0 → a + b + d = 0 → a + b + c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by decide
  obtain ⟨ha, hb, hc, hd⟩ := classify _ _ _ _ h0 h1 h2 h3
  intro i
  fin_cases i <;> assumption

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156971.main) := by
  intro h
  obtain ⟨e, he⟩ := (h 4 4 _ triples_injective).2 triples_independent
  obtain ⟨a, _, hf⟩ := he 2
  have h0 := hf 0 (by decide)
  have h1 := hf 1 (by decide)
  simp [triples] at h0 h1
  exact (by decide : (0 : Fin 4) ≠ 1) (e.injective (h0.symm.trans h1))
