import FormalConjectures.ErdosProblems.«742»

/-! The proof gives the stronger bound `3 m ≤ n (n - 1)`. For each vertex `v`, the edges missing `v`
are covered by pairs `(z, p)` with `z` a non-neighbour of `v` and `p` outside `{v, z}`; a pair encodes the
edge `pz`, or else the edge from `p` to the unique common neighbour of `p` and `z`.
So `m ≤ d(v) + (n - 1 - d(v)) (n - 2)`. Summing over all `v` gives the result directly.

Reused from the incumbent (credit @steveDOTdigital): criticality gives each triangle edge a missing pair
with a unique common neighbour; that pair decodes back to the edge; edges with an end not adjacent to `v`
encode themselves; the cover by edges at `v` plus decoded pairs; `n ≥ 3` from a pair at distance two;
passing between `diam` and `ediam`; the degree sum identity.
New here: dropping the diagonal pairs, so the factor is `n - 2` and not `n - 1`; averaging over
all `v` in place of a vertex of maximum degree, which removes the case analysis on sizes;
the single epsilon decoder; complement degrees. -/

open SimpleGraph Finset in
theorem OMA.solution : type_of% @Erdos742.variants.plesnik_bound := by
  classical
  intro V _ _ G _ c
  have E : G.ediam = 2 := (ENat.toNat_eq_iff two_ne_zero).1 c.1
  have := G.nontrivial_of_diam_ne_zero (by simp [c.1])
  have ⟨x, y, e⟩ := G.exists_edist_eq_ediam_of_finite
  have ⟨u, _, z, r, s⟩ := G.edist_eq_two_iff.1 (e.trans E)
  have ⟨k, n⟩ := Nat.exists_eq_add_of_le' (Fintype.two_lt_card_iff.2 ⟨x, y, z, u, r.ne, s.ne⟩)
  have L v : #G.edgeFinset ≤ G.degree v + Gᶜ.degree v * (k + 1) := by
    refine (card_le_card (t := G.incidenceFinset v ∪ (Gᶜ.neighborFinset v).biUnion fun z ↦
      ({v, z}ᶜ : Finset V).image fun p ↦ s(p, Classical.epsilon fun t ↦
        G.Adj p t ∧ (t = z ∨ ¬G.Adj p z ∧ G.Adj t z))) ?_).trans ((card_union_le ..).trans (add_le_add (by simp) (card_biUnion_le_card_mul _ _ _ fun z m ↦ card_image_le.trans ?_)))
    · rintro ⟨x, y⟩ h
      have h : G.Adj x y := by simpa using h
      have F := h.symm
      have H := h.ne
      by_contra N
      have A : ¬ (G.deleteEdges {s(x, y)}).ediam ≤ 2 := fun l ↦ c.2 _ h
        (by rw [diam, l.antisymm (E ▸ ediam_anti (G.deleteEdges_le _))]; rfl)
      rw [mem_union, not_or] at N
      have j p q z (e : p = x ∧ q = y ∨ p = y ∧ q = x) (a : ∀ t, G.Adj p t ∧ (t = z ∨ ¬G.Adj p z ∧ G.Adj t z) ↔ t = q) :
          p = v ∨ p = z ∨ z = v ∨ G.Adj v z := by
        by_contra!
        refine N.2 (mem_biUnion.2 ⟨z, by simp; grind, mem_image.2 ⟨p, by simp; grind, ?_⟩⟩)
        simpa only [a, Classical.epsilon_singleton] using Sym2.eq_iff.2 e
      have i : v ≠ x ∧ v ≠ y := by simpa [incidenceSet, h] using N.1
      have X : G.Adj v y ∧ G.Adj v x := by grind [j x y y, j y x x]
      have B a b := not_lt.2 (G.edist_le_ediam (u := a) (v := b)|>.trans E.le)
      simp only [ediam_le_iff, not_forall, not_le, two_lt_edist_iff, Set.eq_empty_iff_forall_notMem, mem_commonNeighbors, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at A B
      obtain ⟨a, b, d, f, g⟩ := A
      specialize B a b
      obtain ⟨t, p, q⟩ : ∃ t, G.Adj a t ∧ G.Adj b t := by grind [G.adj_comm]
      have P := j a t b
      have Q := j b t a
      have S := g t
      have R := g v
      grind [G.adj_comm]
    · rw [card_compl, card_pair ((Gᶜ.mem_neighborFinset ..).1 m).ne, n]
      rfl
  have T := sum_le_sum fun v (_ : v ∈ univ) ↦ L v
  have U : ∑ v, (Gᶜ.degree v + G.degree v) = ∑ v : V, (k + 2) := sum_congr rfl fun v _ ↦ by
    have := G.degree_compl v
    have := G.degree_lt_card_verts v
    omega
  simp only [sum_add_distrib, ← sum_mul, sum_degrees_eq_twice_card_edges, sum_const, card_univ, n, smul_eq_mul] at T U
  have W : #G.edgeFinset * 3 ≤ (k + 3) * (k + 2) := by nlinarith
  rify at W
  simp [n]
  nlinarith
