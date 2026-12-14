import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_R1

-- Credit: @Jivatmanx

/-!
Proves `opg-hamiltonian-cycles-in-line-graphs.R1.H1`, the sufficiency half of the theorem of
Harary and Nash-Williams (1965): if `G ≃g H.lineGraph` has at least three vertices and `H` has a
closed trail `T` (possibly a single vertex) such that every edge of `H` has an end on `T`, then
`G` is Hamiltonian.

The Hamiltonian cycle is written down explicitly. Walk along `T`. When the walk stands at a vertex
`x` and is about to use the trail edge `x y`, first list the edges at `x` that are not on `T` and
have not been listed yet, then list `x y`; at the end of the walk, list the remaining edges, which
all contain its last vertex. Consecutive edges of the list share the vertex where the walk stood,
the last and the first edge share the start of `T`, every edge of `H` is listed exactly once (an
edge of `T` when the walk uses it, any other edge at the first vertex of the walk that lies on
it), and there are at least three edges. Read cyclically, the list is a Hamiltonian cycle of the
line graph.

* `trail_list` builds the list by induction on the walk.
* `isHamiltonian_of_list` turns a duplicate-free cyclic list of all vertices, at least three of
  them, with consecutive entries adjacent, into a Hamiltonian cycle.
* `OMA.solution` carries the list to `G` along the isomorphism.
-/

open SimpleGraph

namespace OMA.P_opg_hamiltonian_cycles_in_line_graphs_R1_H1

/-- A list whose members are pairwise related is a chain. -/
theorem isChain_of_forall {α : Type*} (R : α → α → Prop) :
    ∀ l : List α, (∀ x ∈ l, ∀ y ∈ l, R x y) → l.IsChain R
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: t, h => by
      refine List.IsChain.cons_cons (h a (by simp) b (by simp)) ?_
      exact isChain_of_forall R (b :: t)
        (fun x hx y hy => h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))

/-- In a duplicate-free chain, consecutive entries are also distinct. -/
theorem isChain_ne {α : Type*} (R : α → α → Prop) :
    ∀ l : List α, l.Nodup → l.IsChain R → l.IsChain (fun a b => a ≠ b ∧ R a b)
  | [], _, _ => .nil
  | [a], _, _ => .singleton a
  | a :: b :: t, hnd, hch => by
      rw [List.isChain_cons_cons] at hch
      have hab : a ≠ b := by
        intro hab
        subst hab
        simp at hnd
      exact List.IsChain.cons_cons ⟨hab, hch.1⟩ (isChain_ne R (b :: t) hnd.of_cons hch.2)

/-- A chain of adjacent vertices is the support of a walk. -/
theorem exists_walk {V : Type*} (G : SimpleGraph V) :
    ∀ (l : List V) (a b : V), (a :: (l ++ [b])).IsChain G.Adj →
      ∃ p : G.Walk a b, p.support = a :: (l ++ [b])
  | [], a, b, h => ⟨Walk.cons (by simpa using h) Walk.nil, by simp⟩
  | c :: l, a, b, h => by
      rw [List.cons_append, List.isChain_cons_cons] at h
      obtain ⟨q, hq⟩ := exists_walk G l c b h.2
      exact ⟨Walk.cons h.1 q, by simp [hq]⟩

/-- A cyclic arrangement of all vertices without repetitions, with at least three vertices and
consecutive ones adjacent (also the last and the first), gives a Hamiltonian cycle. -/
theorem isHamiltonian_of_list {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (l : List V) (hnd : l.Nodup) (hall : ∀ v, v ∈ l) (hlen : 3 ≤ l.length)
    (hch : l.IsChain G.Adj) (hwrap : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, a ≠ b → G.Adj a b) :
    G.IsHamiltonian := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  have hx : x ∉ y :: z :: rest := (List.nodup_cons.1 hnd).1
  have hxy : x ≠ y := fun h => hx (by simp [h])
  have hxz : x ≠ z := fun h => hx (by simp [h])
  rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch
  obtain ⟨hxy', hyz', hzr⟩ := hch
  have hlastne : ∀ a ∈ (z :: rest).getLast?, a ≠ x := fun a ha hax =>
    hx (List.mem_cons_of_mem y (hax ▸ List.mem_of_mem_getLast? ha))
  have hw : ∀ a ∈ (z :: rest).getLast?, G.Adj a x := fun a ha =>
    hwrap a (by simpa using ha) x (by simp) (hlastne a ha)
  have hch' : (z :: (rest ++ [x])).IsChain G.Adj := by
    have h2 : ((z :: rest) ++ [x]).IsChain G.Adj :=
      List.IsChain.append hzr (List.IsChain.singleton x) (fun a ha b hb => by
        simp at hb
        subst hb
        exact hw a ha)
    exact h2
  obtain ⟨q, hq⟩ := exists_walk G rest z x hch'
  have hperm : (y :: z :: (rest ++ [x])).Perm (x :: y :: z :: rest) :=
    List.perm_append_singleton x (y :: z :: rest)
  have hpnd : (y :: z :: (rest ++ [x])).Nodup := hperm.nodup_iff.2 hnd
  have hpath : (Walk.cons hyz' q).IsPath := by
    rw [Walk.isPath_def, Walk.support_cons, hq]
    exact hpnd
  have hcyc : (Walk.cons hxy' (Walk.cons hyz' q)).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hpath, ?_⟩
    rw [Walk.edges_cons, List.mem_cons, not_or]
    constructor
    · intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hxy h1
      · exact hxz h1
    · intro h
      have hy := Walk.snd_mem_support_of_mem_edges q h
      rw [hq] at hy
      exact (List.nodup_cons.1 hpnd).1 hy
  have hham : (Walk.cons hxy' (Walk.cons hyz' q)).IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    refine ⟨hcyc, fun a => ?_⟩
    rw [Walk.support_cons, List.tail_cons, Walk.support_cons, hq]
    exact List.count_eq_one_of_mem hpnd (hperm.mem_iff.2 (hall a))
  exact fun _ => ⟨x, _, hham⟩

theorem mem_head?_append_cons {α : Type*} (l₁ l₂ : List α) (a x : α)
    (hx : x ∈ (l₁ ++ a :: l₂).head?) : x ∈ l₁ ∨ x = a := by
  cases l₁ with
  | nil =>
    right
    simp at hx
    simp [hx]
  | cons y ys =>
    left
    simp at hx
    simp [hx]

theorem mem_getLast?_append_cons {α : Type*} (l₁ l₂ : List α) (a x : α)
    (hx : x ∈ (l₁ ++ a :: l₂).getLast?) : x ∈ (a :: l₂).getLast? := by
  simpa using hx

/-- The Harary–Nash-Williams list along a trail `p` from `a` to `b`: the edges of `p` and of `S`
(edges off `p`, each with an end on `p`), each once, consecutive ones sharing a vertex, the first
one containing `a` and the last one containing `b`. Before each edge `u v` of `p`, the edges of
`S` at `u` not listed yet are listed. -/
theorem trail_list {W : Type*} (H : SimpleGraph W) {a b : W} (p : H.Walk a b) :
    p.IsTrail → ∀ S : Finset H.edgeSet, (∀ x ∈ S, (x : Sym2 W) ∉ p.edges) →
      (∀ x ∈ S, ∃ v ∈ p.support, v ∈ (x : Sym2 W)) →
      ∃ L : List H.edgeSet, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S ∨ (x : Sym2 W) ∈ p.edges) ∧
        L.IsChain (fun x y : H.edgeSet => ∃ v, v ∈ (x : Sym2 W) ∧ v ∈ (y : Sym2 W)) ∧
        (∀ x ∈ L.head?, a ∈ (x : Sym2 W)) ∧ (∀ x ∈ L.getLast?, b ∈ (x : Sym2 W)) ∧
        (L = [] → a = b) := by
  classical
  induction p with
  | @nil u =>
    intro _ S _ hS
    have hu : ∀ x ∈ S, u ∈ (x : Sym2 W) := by
      intro x hx
      obtain ⟨v, hv, hvx⟩ := hS x hx
      rw [Walk.support_nil, List.mem_singleton] at hv
      rw [hv] at hvx
      exact hvx
    refine ⟨S.toList, S.nodup_toList, fun x => by simp, ?_, ?_, ?_, fun _ => rfl⟩
    · exact isChain_of_forall _ _ (fun x hx y hy =>
        ⟨u, hu x (Finset.mem_toList.1 hx), hu y (Finset.mem_toList.1 hy)⟩)
    · intro x hx
      exact hu x (Finset.mem_toList.1 (List.mem_of_mem_head? hx))
    · intro x hx
      exact hu x (Finset.mem_toList.1 (List.mem_of_mem_getLast? hx))
  | @cons u v w h q ih =>
    intro hp S hS1 hS2
    rw [Walk.isTrail_cons] at hp
    have hmem : s(u, v) ∈ H.edgeSet := h
    have hS1' : ∀ x ∈ S, (x : Sym2 W) ≠ s(u, v) ∧ (x : Sym2 W) ∉ q.edges := by
      intro x hx
      have := hS1 x hx
      rw [Walk.edges_cons, List.mem_cons, not_or] at this
      exact this
    obtain ⟨L, hnd, hmemL, hch, hhd, hlst, hnil⟩ :=
      ih hp.1 (S.filter (fun x : H.edgeSet => u ∉ (x : Sym2 W)))
        (fun x hx => (hS1' x (Finset.mem_filter.1 hx).1).2)
        (fun x hx => by
          obtain ⟨t, ht, htx⟩ := hS2 x (Finset.mem_filter.1 hx).1
          rw [Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact absurd htx (Finset.mem_filter.1 hx).2
          · exact ⟨t, ht, htx⟩)
    refine ⟨(S.filter (fun x : H.edgeSet => u ∈ (x : Sym2 W))).toList ++ ⟨s(u, v), hmem⟩ :: L,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_cons]
      refine ⟨Finset.nodup_toList _, ⟨?_, hnd⟩, ?_⟩
      · intro hin
        rcases (hmemL _).1 hin with h1 | h1
        · exact (Finset.mem_filter.1 h1).2 (Sym2.mem_mk_left u v)
        · exact hp.2 h1
      · intro x hx y hy hxy
        rw [← hxy] at hy
        rw [Finset.mem_toList, Finset.mem_filter] at hx
        rw [List.mem_cons] at hy
        rcases hy with hy | hy
        · exact (hS1' x hx.1).1 (congrArg Subtype.val hy)
        · rcases (hmemL x).1 hy with h1 | h1
          · exact (Finset.mem_filter.1 h1).2 hx.2
          · exact (hS1' x hx.1).2 h1
    · intro x
      simp only [List.mem_append, List.mem_cons, Finset.mem_toList, Finset.mem_filter, hmemL,
        Walk.edges_cons, Subtype.ext_iff]
      by_cases hux : u ∈ (x : Sym2 W) <;> tauto
    · refine List.IsChain.append ?_ ?_ ?_
      · exact isChain_of_forall _ _ (fun x hx y hy =>
          ⟨u, (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2,
            (Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2⟩)
      · rw [List.isChain_cons]
        exact ⟨fun y hy => ⟨v, Sym2.mem_mk_right u v, hhd y hy⟩, hch⟩
      · intro x hx y hy
        simp at hy
        subst hy
        exact ⟨u, (Finset.mem_filter.1 (Finset.mem_toList.1 (List.mem_of_mem_getLast? hx))).2,
          Sym2.mem_mk_left u v⟩
    · intro x hx
      rcases mem_head?_append_cons _ L ⟨s(u, v), hmem⟩ x hx with hx' | hx'
      · exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx')).2
      · rw [hx']
        exact Sym2.mem_mk_left u v
    · intro x hx
      have hx' := mem_getLast?_append_cons _ L ⟨s(u, v), hmem⟩ x hx
      by_cases hL : L = []
      · have hvw : v = w := hnil hL
        rw [hL] at hx'
        simp at hx'
        subst hx'
        rw [← hvw]
        exact Sym2.mem_mk_right u v
      · obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hL
        rw [List.getLast?_cons_cons] at hx'
        exact hlst x hx'
    · intro hc
      simp at hc

end OMA.P_opg_hamiltonian_cycles_in_line_graphs_R1_H1

open OMA.P_opg_hamiltonian_cycles_in_line_graphs_R1_H1

theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_line_graphs_R1.H1 := by
  intro V _ _ G W H e u T hT hdom hcard
  classical
  have : Fintype H.edgeSet := Fintype.ofEquiv V e.toEquiv
  obtain ⟨L, hnd, hmem, hch, hhd, hlst, -⟩ := trail_list H T hT
    (Finset.univ.filter (fun x : H.edgeSet => (x : Sym2 W) ∉ T.edges))
    (fun x hx => (Finset.mem_filter.1 hx).2)
    (fun x _ => hdom x x.2)
  have hall : ∀ x : H.edgeSet, x ∈ L := by
    intro x
    rw [hmem]
    by_cases hx : (x : Sym2 W) ∈ T.edges
    · exact Or.inr hx
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
  have hMnd : (L.map e.symm).Nodup := hnd.map e.symm.injective
  have hMall : ∀ v, v ∈ L.map e.symm := fun v => List.mem_map.2 ⟨e v, hall _, by simp⟩
  refine isHamiltonian_of_list G (L.map e.symm) hMnd hMall ?_ ?_ ?_
  · have h1 : (L.map e.symm).toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (hMall v))
    rw [← List.toFinset_card_of_nodup hMnd, h1, Finset.card_univ]
    exact hcard
  · rw [List.isChain_map]
    exact (isChain_ne _ L hnd hch).imp (fun ⦃a b⦄ hab =>
      e.symm.map_adj_iff.2 (lineGraph_adj_iff_exists.2 hab))
  · intro a ha b hb hab
    rw [List.getLast?_map, Option.mem_map] at ha
    rw [List.head?_map, Option.mem_map] at hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact e.symm.map_adj_iff.2 (lineGraph_adj_iff_exists.2
      ⟨fun h => hab (congrArg e.symm h), u, hlst a' ha', hhd b' hb'⟩)
