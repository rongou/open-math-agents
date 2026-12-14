import FormalConjectures.ErdosProblems.«23»

/-!
A shorter neighborhood-cut proof, adapted from the main proof by @uwe-schwarz
and predecessors (original solution: @mbilenko03). Shortening: @science-prince.
The finite certificate supplies the two spare vertices; congruence closure
compares both deleted edges to the same unordered pair.
-/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n1 := by
  classical
  intro G f
  obtain ⟨c,e,h⟩ : ∃ (c : Fin 5 → Prop) (e : Sym2 (Fin 5)),
      ∀ i j, G.Adj i j → (c i ↔ c j) → s(i,j) = e := by
    by_cases p : ∃ v a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b
    · obtain ⟨v,a,b,u,w,t⟩ := p
      have d : ∀ v a b : Fin 5, v ≠ a → v ≠ b → a ≠ b →
          ∃ x y : Fin 5, ∀ i, i = v ∨ i = a ∨ i = b ∨ i = x ∨ i = y := by decide
      obtain ⟨x,y,l⟩ := d v a b u.ne w.ne t
      refine ⟨G.Adj v, s(x,y), fun i j r _ => ?_⟩
      have := mt is3Clique_triple_iff.2 (f {v,i,j})
      grind [Sym2.eq_iff, l i, l j, r.symm, r.ne]
    · refine ⟨fun i => ∃ j, G.Adj i j ∧ i < j, s(0,0), fun i j r _ => ?_⟩
      grind [r.symm, r.ne]
  refine ⟨G ⊓ (⊤ : SimpleGraph Prop).comap c, inf_le_left, ?_, ?_⟩
  · simpa using (Coloring.mk c (fun h => h.2) : (G ⊓ _).Coloring Prop).colorable
  · apply card_le_one.mpr
    rintro ⟨i,j⟩ u ⟨k,l⟩ v
    simp at u v
    grind [h i j, h k l]
