import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1

namespace OMA.R_Erdos556_erdos_556_R1_H2_R1_H1_R1

open SimpleGraph
open scoped SimpleGraph

/-- The two-colour Ramsey bound R(C₅,C₅) ≤ 9, formulated on a
nine-vertex subset of the ambient three-coloured complete graph.
If one colour is absent on that subset, one of the other two
colours contains a five-cycle. -/
def H1 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 17),
    (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c →
    ∀ i : Fin 3, ∀ s : Finset (Fin 17),
      s.card = 9 →
      (∀ x ∈ s, ∀ y ∈ s, ¬ (c i).Adj x y) →
      ∃ j : Fin 3, j ≠ i ∧ cycleGraph 5 ⊑ c j

/-- The remaining three-colour Ramsey problem under three structural
restrictions on every colour graph:
its independence number is at most eight, every independent
eight-set dominates its complement, and every bipartition has
a monochromatic edge of that colour inside one of its parts.
In particular, none of the three colour graphs is bipartite. -/
def H2 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 17),
    (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c →
    (∀ i : Fin 3, ∀ s : Finset (Fin 17),
      (∀ x ∈ s, ∀ y ∈ s, ¬ (c i).Adj x y) →
      s.card ≤ 8) →
    (∀ i : Fin 3, ∀ s : Finset (Fin 17),
      s.card = 8 →
      (∀ x ∈ s, ∀ y ∈ s, ¬ (c i).Adj x y) →
      ∀ v : Fin 17, v ∉ s →
        ∃ w ∈ s, (c i).Adj v w) →
    (∀ i : Fin 3, ∀ s : Finset (Fin 17),
      (∃ x ∈ s, ∃ y ∈ s, (c i).Adj x y) ∨
      (∃ x ∈ sᶜ, ∃ y ∈ sᶜ, (c i).Adj x y)) →
    ∃ i, cycleGraph 5 ⊑ c i

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H2_R1.H1 := by
  classical
  intro hRamsey hStructural c hc
  by_contra hfree
  have hbound :
      ∀ i : Fin 3, ∀ s : Finset (Fin 17),
        (∀ x ∈ s, ∀ y ∈ s, ¬ (c i).Adj x y) →
        s.card ≤ 8 := by
    intro i s hs
    by_contra hcard
    have hlarge : 9 ≤ s.card := by omega
    obtain ⟨t, hts, ht⟩ :=
      Finset.exists_subset_card_eq hlarge
    have hind : ∀ x ∈ t, ∀ y ∈ t, ¬ (c i).Adj x y := by
      intro x hx y hy
      exact hs x (hts hx) y (hts hy)
    obtain ⟨j, _, hj⟩ := hRamsey c hc i t ht hind
    exact hfree ⟨j, hj⟩
  have hdom :
      ∀ i : Fin 3, ∀ s : Finset (Fin 17),
        s.card = 8 →
        (∀ x ∈ s, ∀ y ∈ s, ¬ (c i).Adj x y) →
        ∀ v : Fin 17, v ∉ s →
          ∃ w ∈ s, (c i).Adj v w := by
    intro i s hcard hs v hv
    by_contra hnone
    have hnonadj : ∀ w ∈ s, ¬ (c i).Adj v w := by
      intro w hw hadj
      exact hnone ⟨w, hw, hadj⟩
    have hins :
        ∀ x ∈ insert v s, ∀ y ∈ insert v s, ¬ (c i).Adj x y := by
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          exact fun h => h.ne rfl
        · exact hnonadj y hy
      · rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          intro hadj
          exact hnonadj x hx hadj.symm
        · exact hs x hx y hy
    have hle := hbound i (insert v s) hins
    rw [Finset.card_insert_of_notMem hv, hcard] at hle
    omega
  have hcut :
      ∀ i : Fin 3, ∀ s : Finset (Fin 17),
        (∃ x ∈ s, ∃ y ∈ s, (c i).Adj x y) ∨
        (∃ x ∈ sᶜ, ∃ y ∈ sᶜ, (c i).Adj x y) := by
    intro i s
    by_contra hcutfree
    have hs : ∀ x ∈ s, ∀ y ∈ s, ¬ (c i).Adj x y := by
      intro x hx y hy hadj
      exact hcutfree (Or.inl ⟨x, hx, y, hy, hadj⟩)
    have hsc : ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, ¬ (c i).Adj x y := by
      intro x hx y hy hadj
      exact hcutfree (Or.inr ⟨x, hx, y, hy, hadj⟩)
    have hleft := hbound i s hs
    have hright := hbound i sᶜ hsc
    have htotal : s.card + sᶜ.card = 17 := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  exact hfree (hStructural c hc hbound hdom hcut)

end OMA.R_Erdos556_erdos_556_R1_H2_R1_H1_R1
