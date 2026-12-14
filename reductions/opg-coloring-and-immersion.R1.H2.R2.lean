import OMAReductions.R_opg_coloring_and_immersion_R1
import Mathlib

/-!
# Coloring and immersion, `t ≥ 8`: reduction to immersion-critical graphs

This file proves that the open case `t ≥ 8` of the Abu-Khzam–Langston conjecture follows from the
conjecture for *immersion-critical* graphs of bounded minimum degree, together with the published
minimum-degree theorem of Dvořák and Yepremyan (2018): minimum degree at least `11 t + 7` forces an
immersion of `K_t`.

The reduction proved here.

* An immersion of `K_t` is transported along any injective graph homomorphism, in particular to a
  supergraph and from an induced subgraph.
* Splitting off: if `uv, vw` are edges and `uw` is not, let `G'` be obtained from `G` by deleting
  `uv, vw` and adding `uw`. Every immersion of `K_t` in `G'` gives one in `G` (replace `uw` by
  `u v w` in the one path that uses it, then shorten the walks to paths).
* A minimal counterexample (fewest edges) is therefore *immersion-critical*: deleting any edge or
  splitting off any pair of edges at a vertex makes the graph `(t - 1)`-colourable. It contains no
  `K_t`; after discarding isolated vertices every vertex has a neighbour.
* Dirac-type edge-connectivity: in such a graph every edge cut has at least `t - 1` edges. If a cut
  had at most `t - 2` edges, both sides are `(t - 1)`-colourable (delete one edge on the other side),
  and Hall's theorem gives a permutation of the colours of one side avoiding the at most `t - 2`
  colour conflicts along the cut, so the whole graph would be `(t - 1)`-colourable.

What is left.

* `H1`: immersion-critical graphs (as above, with all cuts of size at least `t - 1`, so minimum
  degree at least `t - 1`) having a vertex of degree less than `11 t + 7` immerse `K_t`.
* `H2`: minimum degree at least `11 t + 7` forces an immersion of `K_t` (Dvořák and Yepremyan,
  "Complete graph immersions and minimum degree", J. Graph Theory 88 (2018); the weaker bound
  `200 t` is due to DeVos, Dvořák, Fox, McDonald, Mohar and Scheide, Combinatorica 34 (2014)).
-/

namespace OMA.R_opg_coloring_and_immersion_R1_H2_R2

open OMA.S_opg_coloring_and_immersion SimpleGraph Finset
open scoped Classical

/-- The conjecture for immersion-critical graphs, `t ≥ 8`, having a vertex of degree below
`11 t + 7`. The graph needs `t` colours, contains no `K_t`, has no isolated vertex, becomes
`(t - 1)`-colourable after deleting any edge or after splitting off any two edges `uv, vw` with
`uw` not an edge, and every edge cut has at least `t - 1` edges. -/
def H1 : Prop :=
  ∀ (t : ℕ), 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber →
    G.CliqueFree t →
    (∀ v : V, ∃ w : V, G.Adj v w) →
    (∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Colorable (t - 1)) →
    (∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → ¬ G.Adj u w →
      (SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(v, w)}) ∪ {s(u, w)})).Colorable (t - 1)) →
    (∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      t - 1 ≤ ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
    (∃ v : V, ((univ : Finset V).filter (G.Adj v)).card < 11 * t + 7) →
    ImmersesComplete G t

/-- Minimum degree at least `11 t + 7` forces an immersion of `K_t` (Dvořák–Yepremyan), for
`t ≥ 8`. -/
def H2 : Prop :=
  ∀ (t : ℕ), 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V →
    (∀ v : V, 11 * t + 7 ≤ ((univ : Finset V).filter (G.Adj v)).card) →
    ImmersesComplete G t

section Lemmas

/-! ### Transporting immersions -/

/-- An immersion of `K_t` is transported along an injective homomorphism. -/
private theorem imm_of_hom {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    (f : G →g J) (hf : Function.Injective f) {t : ℕ}
    (h : ImmersesComplete G t) : ImmersesComplete J t := by
  obtain ⟨phi, hinj, P, paths, disj⟩ := h
  refine ⟨f ∘ phi, hf.comp hinj, fun a b => (P a b).map f, ?_, ?_⟩
  · intro a b hab
    exact (paths a b hab).map hf
  · intro a b c d hab hcd hne
    rw [Walk.edges_map, Walk.edges_map]
    exact (disj a b c d hab hcd hne).map (Sym2.map.injective hf)

/-- An immersion of `K_t` in a subgraph is one in the graph. -/
private theorem imm_of_le {V : Type} {G G' : SimpleGraph V} (hle : G ≤ G') {t : ℕ}
    (h : ImmersesComplete G t) : ImmersesComplete G' t :=
  imm_of_hom (Hom.ofLE hle) (fun _ _ hab => hab) h

/-- The complete graph on `Fin t` immerses `K_t`. -/
private theorem imm_top (t : ℕ) : ImmersesComplete (⊤ : SimpleGraph (Fin t)) t := by
  have hadj : ∀ i j : Fin t, i ≠ j → (⊤ : SimpleGraph (Fin t)).Adj i j := fun i j h => h
  refine ⟨id, Function.injective_id, fun i j => if h : i = j then
      (Walk.nil : (⊤ : SimpleGraph (Fin t)).Walk i i).copy rfl h
    else Walk.cons (hadj i j h) Walk.nil, ?_, ?_⟩
  · intro i j hij
    simp only [id, dif_neg hij.ne]
    simp [Walk.isPath_def, hij.ne]
  · intro i j i' j' hij hij' hne
    simp only [id, dif_neg hij.ne, dif_neg hij'.ne, Walk.edges_cons, Walk.edges_nil]
    intro e he he'
    simp only [List.mem_singleton] at he he'
    subst he
    rcases Sym2.eq_iff.mp he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (Prod.ext h1 h2)
    · subst h1
      subst h2
      exact (lt_asymm hij hij').elim

/-- A copy of `K_t` gives an immersion of `K_t`. -/
private theorem imm_of_not_cliqueFree {V : Type} {G : SimpleGraph V} {t : ℕ}
    (h : ¬ G.CliqueFree t) : ImmersesComplete G t := by
  rw [cliqueFree_iff, not_isEmpty_iff] at h
  obtain ⟨f⟩ := h
  exact imm_of_hom f.toHom f.injective (imm_top t)

/-- Lifting a walk of the split graph to the original graph: the edge `uw` is replaced by the
two edges `uv, vw`. -/
private theorem lift_exists {V : Type} {G G' : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w)
    (hG' : ∀ x y, G'.Adj x y → s(x, y) ≠ s(u, w) → G.Adj x y) :
    ∀ {a b : V} (p : G'.Walk a b), ∃ q : G.Walk a b, ∀ e ∈ q.edges,
      (e ∈ p.edges ∧ e ≠ s(u, w)) ∨ (s(u, w) ∈ p.edges ∧ (e = s(u, v) ∨ e = s(v, w))) := by
  intro a b p
  induction p with
  | nil => exact ⟨Walk.nil, by simp⟩
  | @cons a c b h p ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases hd : s(a, c) = s(u, w)
    · have hdet : ∃ r : G.Walk a c, ∀ e ∈ r.edges, e = s(u, v) ∨ e = s(v, w) := by
        rcases Sym2.eq_iff.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1
          subst h2
          refine ⟨Walk.cons huv (Walk.cons hvw Walk.nil), ?_⟩
          intro e he
          simpa using he
        · subst h1
          subst h2
          refine ⟨Walk.cons hvw.symm (Walk.cons huv.symm Walk.nil), ?_⟩
          intro e he
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.mem_nil_iff,
            or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr (Sym2.eq_swap)
          · exact Or.inl (Sym2.eq_swap)
      obtain ⟨r, hr⟩ := hdet
      refine ⟨r.append q, ?_⟩
      intro e he
      rw [Walk.edges_append, List.mem_append] at he
      rcases he with he | he
      · exact Or.inr ⟨by simp [Walk.edges_cons, hd], hr e he⟩
      · rcases hq e he with h1 | h1
        · exact Or.inl ⟨by simp [Walk.edges_cons, h1.1], h1.2⟩
        · exact Or.inr ⟨by simp [Walk.edges_cons, h1.1], h1.2⟩
    · refine ⟨Walk.cons (hG' a c h hd) q, ?_⟩
      intro e he
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl ⟨by simp [Walk.edges_cons], hd⟩
      · rcases hq e he with h1 | h1
        · exact Or.inl ⟨by simp [Walk.edges_cons, h1.1], h1.2⟩
        · exact Or.inr ⟨by simp [Walk.edges_cons, h1.1], h1.2⟩

/-- Splitting off: an immersion of `K_t` in the graph obtained by replacing the edges `uv, vw`
by the new edge `uw` gives an immersion of `K_t` in the original graph. -/
private theorem imm_of_split {V : Type} {G : SimpleGraph V} {u v w : V} {t : ℕ}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w)
    (h : ImmersesComplete
      (SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(v, w)}) ∪ {s(u, w)})) t) :
    ImmersesComplete G t := by
  set G' := SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(v, w)}) ∪ {s(u, w)}) with hG'def
  have hG' : ∀ x y, G'.Adj x y → s(x, y) ≠ s(u, w) → G.Adj x y := by
    intro x y hxy hne
    rw [hG'def, fromEdgeSet_adj] at hxy
    rcases hxy.1 with h1 | h1
    · exact h1.1
    · exact absurd h1 hne
  have hvw' : v ≠ w := hvw.ne
  have huvG' : s(u, v) ∉ G'.edgeSet := by
    rw [hG'def, edgeSet_fromEdgeSet]
    simp [hvw', huw]
  have hvwG' : s(v, w) ∉ G'.edgeSet := by
    rw [hG'def, edgeSet_fromEdgeSet]
    simp [hvw', huv.ne']
  obtain ⟨φ, hφ, P, -, hdisj⟩ := h
  choose q hq using fun i j => lift_exists huv hvw hG' (P i j)
  refine ⟨φ, hφ, fun i j => (q i j).bypass, fun i j _ => Walk.bypass_isPath _, ?_⟩
  intro i j i' j' hij hij' hne e he he'
  have h1 := hq i j e (Walk.edges_bypass_subset_edges _ he)
  have h2 := hq i' j' e (Walk.edges_bypass_subset_edges _ he')
  have hD := hdisj i j i' j' hij hij' hne
  rcases h1 with ⟨h1, -⟩ | ⟨h1, h1e⟩ <;> rcases h2 with ⟨h2, -⟩ | ⟨h2, h2e⟩
  · exact hD h1 h2
  · have hmem := (P i j).edges_subset_edgeSet h1
    rcases h2e with rfl | rfl
    · exact huvG' hmem
    · exact hvwG' hmem
  · have hmem := (P i' j').edges_subset_edgeSet h2
    rcases h1e with rfl | rfl
    · exact huvG' hmem
    · exact hvwG' hmem
  · exact hD h1 h2

/-! ### Colourings across a small edge cut -/

/-- If the two sides of an edge cut with fewer than `k` edges are properly `k`-coloured, then a
permutation of the colours of one side (Hall's theorem) gives a proper `k`-colouring of `G`. -/
private theorem colorable_of_small_cut {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (A : Finset V) (cA cB : V → Fin k)
    (hA : ∀ x y, x ∈ A → y ∈ A → G.Adj x y → cA x ≠ cA y)
    (hB : ∀ x y, x ∉ A → y ∉ A → G.Adj x y → cB x ≠ cB y)
    (hcut : ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card < k) :
    G.Colorable k := by
  set C := (A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2) with hCdef
  set F : Finset (Fin k × Fin k) := C.image (fun p => (cA p.1, cB p.2)) with hFdef
  have hF : F.card < k := lt_of_le_of_lt card_image_le hcut
  set T : Fin k → Finset (Fin k) := fun j => (univ : Finset (Fin k)).filter (fun i => (i, j) ∉ F)
    with hTdef
  have hall : ∀ s : Finset (Fin k), s.card ≤ (s.biUnion T).card := by
    intro s
    by_contra hlt
    push Not at hlt
    set U := s.biUnion T with hUdef
    have hsub : Uᶜ ×ˢ s ⊆ F := by
      intro ij hij
      rw [mem_product] at hij
      obtain ⟨hi, hj⟩ := hij
      by_contra hnot
      apply (mem_compl.mp hi)
      exact mem_biUnion.mpr ⟨ij.2, hj, mem_filter.mpr ⟨mem_univ _, hnot⟩⟩
    have hcard := card_le_card hsub
    rw [card_product, card_compl, Fintype.card_fin] at hcard
    have hs : s.card ≤ k := by simpa using card_le_univ s
    have hU : U.card < k := lt_of_lt_of_le hlt hs
    have e1 : (k - U.card) * (U.card + 1) ≤ (k - U.card) * s.card := Nat.mul_le_mul_left _ hlt
    have e2 : U.card ≤ (k - U.card) * U.card := Nat.le_mul_of_pos_left _ (by omega)
    have hk : k - U.card + U.card = k := Nat.sub_add_cancel hU.le
    generalize k - U.card = m at e1 e2 hk hcard
    rw [Nat.mul_add, Nat.mul_one] at e1
    omega
  obtain ⟨σ, hσinj, hσ⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  refine ⟨Coloring.mk (fun v => if v ∈ A then cA v else σ (cB v)) ?_⟩
  intro x y hxy
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [hx, hy, if_true, if_false]
  · exact hA x y hx hy hxy
  · intro heq
    have hmem : (cA x, cB y) ∈ F := mem_image.mpr
      ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_compl.mpr hy⟩, hxy⟩, rfl⟩
    have hσy := hσ (cB y)
    rw [hTdef, mem_filter] at hσy
    exact hσy.2 (heq ▸ hmem)
  · intro heq
    have hmem : (cA y, cB x) ∈ F := mem_image.mpr
      ⟨(y, x), mem_filter.mpr ⟨mem_product.mpr ⟨hy, mem_compl.mpr hx⟩, hxy.symm⟩, rfl⟩
    have hσx := hσ (cB x)
    rw [hTdef, mem_filter] at hσx
    exact hσx.2 (heq ▸ hmem)
  · intro heq
    exact hB x y hx hy hxy (hσinj heq)

/-- Dirac-type edge connectivity: in a graph that needs more than `k` colours, has no isolated
vertex and becomes `k`-colourable after deleting any edge, every edge cut has at least `k`
edges. -/
private theorem cut_large {X : Type} [Fintype X] (K : SimpleGraph X) (k : ℕ)
    (hnc : ¬ K.Colorable k)
    (hdel : ∀ u v, K.Adj u v → (K.deleteEdges {s(u, v)}).Colorable k)
    (hiso : ∀ v, ∃ w, K.Adj v w) :
    ∀ A : Finset X, A.Nonempty → Aᶜ.Nonempty →
      k ≤ ((A ×ˢ Aᶜ).filter (fun p => K.Adj p.1 p.2)).card := by
  intro A hA hAc
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy⟩ := hAc
  have hyA : y ∉ A := mem_compl.mp hy
  obtain ⟨z, hyz⟩ := hiso y
  obtain ⟨x, hx⟩ := hA
  obtain ⟨z', hxz⟩ := hiso x
  obtain ⟨c1⟩ := hdel y z hyz
  obtain ⟨c2⟩ := hdel x z' hxz
  apply hnc
  refine colorable_of_small_cut K k A c1 c2 ?_ ?_ hlt
  · intro a b ha hb hab
    apply c1.valid
    rw [deleteEdges_adj]
    refine ⟨hab, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, -⟩ | ⟨-, rfl⟩)
    · exact hyA ha
    · exact hyA hb
  · intro a b ha hb hab
    apply c2.valid
    rw [deleteEdges_adj]
    refine ⟨hab, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, -⟩ | ⟨-, rfl⟩)
    · exact ha hx
    · exact hb hx

/-! ### Chromatic number and edge counts -/

private theorem not_colorable_of_le {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) (h : (t : ℕ∞) ≤ G.chromaticNumber) : ¬ G.Colorable (t - 1) := by
  intro hc
  have h1 : (t : ℕ∞) ≤ ((t - 1 : ℕ) : ℕ∞) := h.trans hc.chromaticNumber_le
  have h2 : t ≤ t - 1 := by exact_mod_cast h1
  omega

private theorem le_of_not_colorable {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) (h : ¬ G.Colorable (t - 1)) : (t : ℕ∞) ≤ G.chromaticNumber := by
  by_contra hlt
  push Not at hlt
  apply h
  rw [← chromaticNumber_le_iff_colorable]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hn] at hlt ⊢
  have h1 : n < t := by exact_mod_cast hlt
  have h2 : n ≤ t - 1 := by omega
  exact_mod_cast h2

private theorem card_deleteEdge_lt {V : Type} [Fintype V] (G : SimpleGraph V) {u v : V}
    (h : G.Adj u v) : (G.deleteEdges {s(u, v)}).edgeSet.ncard < G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr h) (Set.toFinite _)

private theorem card_split_lt {V : Type} [Fintype V] (G : SimpleGraph V) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) :
    (SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(v, w)}) ∪ {s(u, w)})).edgeSet.ncard <
      G.edgeSet.ncard := by
  have hsub : (SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(v, w)}) ∪ {s(u, w)})).edgeSet
      ⊆ insert s(u, w) (G.edgeSet \ {s(u, v), s(v, w)}) := by
    intro e he
    rw [edgeSet_fromEdgeSet] at he
    rcases he.1 with h1 | h1
    · exact Set.mem_insert_of_mem _ h1
    · rw [Set.mem_singleton_iff] at h1
      exact h1 ▸ Set.mem_insert _ _
  have hne : s(u, v) ≠ s(v, w) := by
    rw [Ne, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact huv.ne h1
    · exact huw h1
  have h2 : ({s(u, v), s(v, w)} : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact huv
    · exact hvw
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  rw [Set.ncard_pair hne] at h3
  have h4 : (G.edgeSet \ {s(u, v), s(v, w)}).ncard = G.edgeSet.ncard - 2 := by
    rw [Set.ncard_sdiff h2 (Set.toFinite _), Set.ncard_pair hne]
  calc _ ≤ (insert s(u, w) (G.edgeSet \ {s(u, v), s(v, w)})).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (G.edgeSet \ {s(u, v), s(v, w)}).ncard + 1 := Set.ncard_insert_le _ _
    _ < G.edgeSet.ncard := by omega

/-! ### The critical case -/

private theorem critical_case (h1 : H1) (h2 : H2) (t : ℕ) (ht : 8 ≤ t) {V : Type} [Fintype V]
    (G : SimpleGraph V) (hnc : ¬ G.Colorable (t - 1))
    (hdel : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Colorable (t - 1))
    (hsplit : ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w → ¬ G.Adj u w →
      (SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(v, w)}) ∪ {s(u, w)})).Colorable (t - 1))
    (hcf : G.CliqueFree t) : ImmersesComplete G t := by
  set W : Set V := {v | ∃ w, G.Adj v w} with hWdef
  set K := G.induce W with hKdef
  have hlift : ImmersesComplete K t → ImmersesComplete G t := fun hK =>
    imm_of_hom (Embedding.induce W).toHom Subtype.val_injective hK
  have h0 : 0 < t - 1 := by omega
  -- `K` still needs `t` colours.
  have hncK : ¬ K.Colorable (t - 1) := by
    rintro ⟨c⟩
    apply hnc
    refine ⟨Coloring.mk (fun v => if hv : v ∈ W then c ⟨v, hv⟩ else ⟨0, h0⟩) ?_⟩
    intro x y hxy
    have hx : x ∈ W := ⟨y, hxy⟩
    have hy : y ∈ W := ⟨x, hxy.symm⟩
    simp only [dif_pos hx, dif_pos hy]
    exact c.valid (show K.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  have hcfK : K.CliqueFree t := by
    rw [cliqueFree_iff] at hcf ⊢
    exact ⟨fun f => hcf.false ((Embedding.induce W).toCopy.comp f)⟩
  have hisoK : ∀ v : W, ∃ w : W, K.Adj v w := by
    intro v
    obtain ⟨w, hw⟩ := v.2
    exact ⟨⟨w, ⟨v, hw.symm⟩⟩, hw⟩
  have hdelK : ∀ a b : W, K.Adj a b → (K.deleteEdges {s(a, b)}).Colorable (t - 1) := by
    intro a b hab
    obtain ⟨c⟩ := hdel a b hab
    let f : K.deleteEdges {s(a, b)} →g G.deleteEdges {s((a : V), (b : V))} :=
      ⟨Subtype.val, by
        intro x y hxy
        rw [deleteEdges_adj] at hxy ⊢
        refine ⟨hxy.1, ?_⟩
        intro hmem
        apply hxy.2
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
        rcases hmem with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨Subtype.ext e1, Subtype.ext e2⟩
        · exact Or.inr ⟨Subtype.ext e1, Subtype.ext e2⟩⟩
    exact ⟨c.comp f⟩
  have hsplitK : ∀ a b c : W, K.Adj a b → K.Adj b c → a ≠ c → ¬ K.Adj a c →
      (SimpleGraph.fromEdgeSet ((K.edgeSet \ {s(a, b), s(b, c)}) ∪ {s(a, c)})).Colorable
        (t - 1) := by
    intro a b c hab hbc hac hnac
    have hac' : (a : V) ≠ (c : V) := fun h => hac (Subtype.ext h)
    obtain ⟨col⟩ := hsplit a b c hab hbc hac' hnac
    let f : SimpleGraph.fromEdgeSet ((K.edgeSet \ {s(a, b), s(b, c)}) ∪ {s(a, c)}) →g
        SimpleGraph.fromEdgeSet ((G.edgeSet \ {s((a : V), (b : V)), s((b : V), (c : V))}) ∪
          {s((a : V), (c : V))}) :=
      ⟨Subtype.val, by
        intro x y hxy
        rw [fromEdgeSet_adj] at hxy ⊢
        refine ⟨?_, fun h => hxy.2 (Subtype.ext h)⟩
        rcases hxy.1 with hm | hm
        · left
          refine ⟨hm.1, ?_⟩
          have hm2 := hm.2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff,
            Subtype.ext_iff] at hm2 ⊢
          exact hm2
        · right
          simp only [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff] at hm ⊢
          exact hm⟩
    exact ⟨col.comp f⟩
  have hcutK := cut_large K (t - 1) hncK hdelK hisoK
  have hneW : Nonempty W := by
    by_contra hW
    rw [not_nonempty_iff] at hW
    exact hncK ⟨Coloring.mk (fun v => isEmptyElim v) (fun {v} _ => isEmptyElim v)⟩
  apply hlift
  by_cases hδ : ∀ v : W, 11 * t + 7 ≤ ((univ : Finset W).filter (K.Adj v)).card
  · exact h2 t ht W K hneW hδ
  · push Not at hδ
    exact h1 t ht W K (le_of_not_colorable (by omega) hncK) hcfK hisoK hdelK hsplitK hcutK hδ

end Lemmas

theorem main : H1 → H2 → OMA.R_opg_coloring_and_immersion_R1.H2 := by
  intro h1 h2 t ht V _ G hχ
  have hnc := not_colorable_of_le (by omega) hχ
  suffices key : ∀ n, ∀ K : SimpleGraph V, K.edgeSet.ncard = n → ¬ K.Colorable (t - 1) →
      ImmersesComplete K t from key _ G rfl hnc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hK hncK
  by_cases hA : ∃ u v, K.Adj u v ∧ ¬ (K.deleteEdges {s(u, v)}).Colorable (t - 1)
  · obtain ⟨u, v, huv, hnc'⟩ := hA
    exact imm_of_le (deleteEdges_le _)
      (ih _ (hK ▸ card_deleteEdge_lt K huv) _ rfl hnc')
  push Not at hA
  by_cases hB : ∃ u v w, K.Adj u v ∧ K.Adj v w ∧ u ≠ w ∧ ¬ K.Adj u w ∧
      ¬ (SimpleGraph.fromEdgeSet ((K.edgeSet \ {s(u, v), s(v, w)}) ∪ {s(u, w)})).Colorable
        (t - 1)
  · obtain ⟨u, v, w, huv, hvw, huw, -, hnc'⟩ := hB
    exact imm_of_split huv hvw huw
      (ih _ (hK ▸ card_split_lt K huv hvw huw) _ rfl hnc')
  push Not at hB
  by_cases hC : K.CliqueFree t
  · exact critical_case h1 h2 t ht K hncK hA hB hC
  · exact imm_of_not_cliqueFree hC

end OMA.R_opg_coloring_and_immersion_R1_H2_R2
