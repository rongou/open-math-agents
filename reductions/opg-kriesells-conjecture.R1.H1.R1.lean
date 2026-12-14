import OMAReductions.R_opg_kriesells_conjecture_R1

namespace OMA.R_opg_kriesells_conjecture_R1_H1_R1

open SimpleGraph OMA.S_opg_kriesells_conjecture

/-- Each colour occurs across every cut separating terminals. -/
private def CoversCuts {V : Type} (G : SimpleGraph V) (T : Set V)
    (c : Sym2 V → Fin 2) : Prop :=
  ∀ (i : Fin 2) (S : Set V), (∃ u ∈ T, u ∈ S) → (∃ v ∈ T, v ∉ S) →
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ c s(x, y) = i

private lemma extract {V : Type} (G : SimpleGraph V) (T : Set V)
    (ht : T.Nonempty) (c : Sym2 V → Fin 2) (hc : CoversCuts G T c) (i : Fin 2) :
    ∃ H : G.Subgraph, (H.coe.IsTree ∧ T ⊆ H.verts) ∧ ∀ e ∈ H.edgeSet, c e = i := by
  obtain ⟨t, ht⟩ := ht
  let F := G ⊓ fromEdgeSet {e | c e = i}
  let K := F.connectedComponentMk t
  let C := K.supp
  have hTC : T ⊆ C := by
    intro v hv
    by_contra h
    obtain ⟨x, hx, y, hy, hxy, he⟩ := hc i C ⟨t, ht, rfl⟩ ⟨v, hv, h⟩
    have ha : F.Adj x y := ⟨hxy, (fromEdgeSet_adj {e | c e = i}).mpr ⟨he, hxy.ne⟩⟩
    exact hy (K.mem_supp_of_adj_mem_supp hx ha)
  have hconn : (F.induce C).Connected := K.connected_toSimpleGraph
  obtain ⟨T_tree, hT_le, hT_tree⟩ := hconn.exists_isTree_le
  let H₀ : G.Subgraph :=
    { verts := C
      Adj := fun u v => ∃ (hu : u ∈ C) (hv : v ∈ C), T_tree.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := by
        rintro u v ⟨hu, hv, hadj⟩
        exact (show F.Adj u v from hT_le hadj).1
      edge_vert := by
        rintro u v ⟨hu, _, _⟩
        exact hu
      symm := ⟨by
        rintro u v ⟨hu, hv, hadj⟩
        exact ⟨hv, hu, hadj.symm⟩⟩ }
  have hiso : T_tree ≃g H₀.coe :=
    { toFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
      invFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := by
        intro ⟨u, hu⟩ ⟨v, hv⟩
        constructor
        · rintro ⟨_, _, h⟩; exact h
        · intro h; exact ⟨hu, hv, h⟩ }
  refine ⟨H₀, ⟨(SimpleGraph.Iso.isTree_iff hiso).mp hT_tree, hTC⟩, ?_⟩
  intro e
  induction e using Sym2.ind with
  | h a b =>
    intro he
    obtain ⟨ha, hb, hab⟩ := Subgraph.mem_edgeSet.mp he
    have hf : F.Adj a b := hT_le hab
    exact ((fromEdgeSet_adj {e | c e = i}).mp hf.2).1

/-- The spanning case asks for both colours on every nontrivial cut. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (Set.univ : Set V).Nonempty →
    (∀ u ∈ (Set.univ : Set V), ∀ v ∈ (Set.univ : Set V),
      HasEdgeDisjointPaths G u v 4) →
    ∃ c : Sym2 V → Fin 2, CoversCuts G Set.univ c

/-- With Steiner vertices, cuts isolating only nonterminals need no colour guarantee. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V), T ≠ Set.univ →
    T.Nonempty → (∀ u ∈ T, ∀ v ∈ T, HasEdgeDisjointPaths G u v 4) →
    ∃ c : Sym2 V → Fin 2, CoversCuts G T c

theorem main : H1 → H2 → OMA.R_opg_kriesells_conjecture_R1.H1 := by
  intro span proper V _ G T ht hp
  have hc : ∃ c : Sym2 V → Fin 2, CoversCuts G T c := by
    by_cases h : T = Set.univ
    · subst T
      exact span V G ht hp
    · exact proper V G T h ht hp
  obtain ⟨c, hc⟩ := hc
  choose H hH using extract G T ht c hc
  refine ⟨H, fun i => (hH i).1, ?_⟩
  intro i j hij
  exact Set.disjoint_left.mpr fun e hi hj =>
    hij (((hH i).2 e hi).symm.trans ((hH j).2 e hj))

end OMA.R_opg_kriesells_conjecture_R1_H1_R1
