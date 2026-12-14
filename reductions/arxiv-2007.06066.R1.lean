import OMAStatements.S_arxiv_2007_06066

/-!
# Linear arboricity of 2-degenerate graphs with maximum degree 3 or 4: reduction to C1-free graphs

Proved in this file: the lower bound (no coloring with 0 or 1 colors when the maximum degree
is at least 3, so the arboricity is at least 2), the computation of the infimum, and the
induction on the number of edges which deletes the edges at a reducible vertex v, colors the
rest and extends the coloring back to v (the extension itself is H1). Deleting edges keeps
2-degeneracy and the degree bound. An edgeless graph is colored directly, and a 2-degenerate
graph with an edge has a vertex of degree 1 or 2 (degeneracy applied to the vertices of
positive degree).

Call v reducible (configuration C1) if v has degree at most 1, or degree 2 and a neighbour of
degree at most 3.
H1 (extension lemma, proved as a step): a 2-linear coloring of G minus the edges at a reducible
v extends to G. Every neighbour u of v keeps at most 3 edges, so some color is free at u. If
the two edges at v can get different colors, v becomes a leaf in both classes; otherwise the
neighbour of degree at most 3 has both its remaining edges in one color and is isolated in the
other one, so both edges at v take that other color without closing a cycle.
H2 (open core): a minimal counterexample is not C1-free. A C1-free graph has no vertex of degree
1, and each vertex of degree 2 has both neighbours of degree 4; this is where the naive
extension fails (both neighbours see the pattern a, a, b with the b-edges on one b-path).

Consequences: theorem maxDegree_three derives the case of maximum degree 3 from H1 alone (when
all degrees are at most 3, the vertex of degree 1 or 2 is reducible), so that half of the
target is settled once the H1 step is accepted. The conjecture is reduced to 2-degenerate
graphs of maximum degree 4 in which every vertex of degree 2 sits between two vertices of
degree 4.

Evidence for H2: it follows from the conjecture, and an exhaustive search (nauty geng plus
backtracking with a cycle test) found a 2-linear coloring of every connected 2-degenerate graph
of maximum degree 3 or 4 on at most 13 vertices (43,829,537 such graphs on 13 vertices).
-/

namespace OMA.R_arxiv_2007_06066_R1

open OMA.S_arxiv_2007_06066

theorem degree_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    G.degree v = (G.neighborSet v).ncard := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]

theorem colorClass_fin_one {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 1) :
    colorClass G c 0 = G := by
  ext x y
  simp only [colorClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨⟨h, _⟩, _⟩
    exact h
  · intro h
    exact ⟨⟨h, Subsingleton.elim _ _⟩, h.ne⟩

/-- A graph of maximum degree at least 3 has no linear coloring with fewer than 2 colors. -/
theorem two_le_of_isLinearColoring {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : 3 ≤ G.maxDegree) (c : Sym2 (Fin n) → Fin k) (hc : IsLinearColoring G c) : 2 ≤ k := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have : G.maxDegree ≤ 0 := G.maxDegree_le_of_forall_degree_le 0 (fun v => v.elim0)
      omega
    · exact hpos
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain _ | _ | k := k
  · exact (c s(⟨0, hn⟩, ⟨0, hn⟩)).elim0
  · obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
    have h2 := (hc 0).2 w
    rw [colorClass_fin_one, ← degree_eq_ncard, ← hw] at h2
    omega
  · omega

theorem deleteEdges_incidenceSet_adj {n : ℕ} (G : SimpleGraph (Fin n)) (v x y : Fin n) :
    (G.deleteEdges (G.incidenceSet v)).Adj x y ↔ G.Adj x y ∧ x ≠ v ∧ y ≠ v := by
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_, ?_⟩
    · rintro rfl
      exact hn ⟨h, Sym2.mem_mk_left _ _⟩
    · rintro rfl
      exact hn ⟨h, Sym2.mem_mk_right _ _⟩
  · rintro ⟨h, hx, hy⟩
    refine ⟨h, fun hm => ?_⟩
    rcases Sym2.mem_iff.mp hm.2 with h' | h'
    · exact hx h'.symm
    · exact hy h'.symm

/-- Deleting the edges at a vertex keeps 2-degeneracy. -/
theorem isDegenerate_deleteEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) [DecidableRel (G.deleteEdges (G.incidenceSet v)).Adj] (h : IsDegenerate G 2) :
    IsDegenerate (G.deleteEdges (G.incidenceSet v)) 2 := by
  intro s hs
  obtain ⟨x, hx, hcard⟩ := h s hs
  refine ⟨x, hx, le_trans (Finset.card_le_card ?_) hcard⟩
  intro y hy
  simp only [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, ((deleteEdges_incidenceSet_adj G v x y).mp hy.2).1⟩

/-- Deleting edges does not raise the maximum degree. -/
theorem maxDegree_deleteEdges_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) [DecidableRel (G.deleteEdges (G.incidenceSet v)).Adj] {k : ℕ}
    (h : G.maxDegree ≤ k) : (G.deleteEdges (G.incidenceSet v)).maxDegree ≤ k := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro w
  rw [degree_eq_ncard]
  have hsub : (G.deleteEdges (G.incidenceSet v)).neighborSet w ⊆ G.neighborSet w := by
    intro y hy
    exact ((deleteEdges_incidenceSet_adj G v w y).mp hy).1
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := G.degree_le_maxDegree w
  rw [degree_eq_ncard] at h2
  omega

/-- Deleting the edges at a vertex of positive degree removes at least one edge. -/
theorem ncard_edgeSet_deleteEdges_lt {n : ℕ} (G : SimpleGraph (Fin n)) (v u : Fin n)
    (hvu : G.Adj v u) :
    (G.deleteEdges (G.incidenceSet v)).edgeSet.ncard < G.edgeSet.ncard := by
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  rw [SimpleGraph.edgeSet_deleteEdges, Set.ssubset_iff_of_subset Set.sdiff_subset]
  refine ⟨s(v, u), (SimpleGraph.mem_edgeSet G).mpr hvu, fun h => h.2 ?_⟩
  exact ⟨(SimpleGraph.mem_edgeSet G).mpr hvu, Sym2.mem_mk_left _ _⟩

theorem colorClass_le {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin k) (i : Fin k) :
    colorClass G c i ≤ G := by
  intro x y h
  rw [colorClass, SimpleGraph.fromEdgeSet_adj] at h
  exact (SimpleGraph.mem_edgeSet G).mp h.1.1

/-- An edgeless graph has a 2-linear coloring. -/
theorem exists_isLinearColoring_of_edgeless {n : ℕ} (G : SimpleGraph (Fin n))
    (hE : ∀ x y, ¬ G.Adj x y) : ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c := by
  have hbot : ∀ i, colorClass G (fun _ => (0 : Fin 2)) i = ⊥ := by
    intro i
    ext x y
    simp only [SimpleGraph.bot_adj, iff_false]
    exact fun h => hE x y (colorClass_le G _ i h)
  refine ⟨fun _ => 0, fun i => ⟨?_, fun x => ?_⟩⟩
  · rw [hbot i]
    exact SimpleGraph.isAcyclic_bot
  · rw [hbot i]
    simp

/-- A 2-degenerate graph with an edge has a vertex of degree 1 or 2. -/
theorem exists_degree_pos_le_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (x y : Fin n) (hxy : G.Adj x y) :
    ∃ v, 0 < G.degree v ∧ G.degree v ≤ 2 := by
  obtain ⟨v, hv, hcard⟩ := hdeg (Finset.univ.filter fun w => 0 < G.degree w)
    ⟨x, by simpa using (G.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩⟩
  have hv' : 0 < G.degree v := by simpa using hv
  refine ⟨v, hv', ?_⟩
  have heq : (Finset.univ.filter fun w => 0 < G.degree w).filter (G.Adj v) =
      G.neighborFinset v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨(G.degree_pos_iff_exists_adj w).mpr ⟨v, h.symm⟩, h⟩
  rw [heq, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact hcard

/-- From a 2-linear coloring to the value of the arboricity. -/
theorem linearArboricity_eq_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : 3 ≤ G.maxDegree) (c : Sym2 (Fin n) → Fin 2) (hc : IsLinearColoring G c) :
    linearArboricity G = 2 := by
  unfold linearArboricity
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ?_ ?_)
  · exact ⟨c, hc⟩
  · exact ⟨2, c, hc⟩
  · rintro k ⟨c', hc'⟩
    exact two_le_of_isLinearColoring G hmax c' hc'

/-- H1. Extension lemma for a reducible vertex v (configuration C1): v has degree at most 1, or
degree 2 and a neighbour of degree at most 3. Every 2-linear coloring of G with the edges at v
deleted extends to a 2-linear coloring of G. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (c : Sym2 (Fin n) → Fin 2),
    G.maxDegree ≤ 4 →
    (G.degree v ≤ 1 ∨ (G.degree v = 2 ∧ ∃ w, G.Adj v w ∧ G.degree w ≤ 3)) →
    IsLinearColoring (G.deleteEdges (G.incidenceSet v)) c →
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoring G c'

/-- H2. A minimal counterexample is not C1-free: let G be 2-degenerate with maximum degree at
most 4, such that every vertex of degree at most 2 with a neighbour has degree exactly 2 and
only neighbours of degree 4. If every 2-degenerate graph of maximum degree at most 4 with fewer
edges has a 2-linear coloring, then so does G. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate G 2 → G.maxDegree ≤ 4 →
    (∀ v w, G.Adj v w → G.degree v ≤ 2 → G.degree v = 2 ∧ G.degree w = 4) →
    (∀ (n' : ℕ) (G' : SimpleGraph (Fin n')) [DecidableRel G'.Adj],
      G'.edgeSet.ncard < G.edgeSet.ncard → IsDegenerate G' 2 → G'.maxDegree ≤ 4 →
      ∃ c : Sym2 (Fin n') → Fin 2, IsLinearColoring G' c) →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

-- The induction on the number of edges.
theorem exists_isLinearColoring (h1 : H1) (h2 : H2) (m : ℕ) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.edgeSet.ncard = m →
      IsDegenerate G 2 → G.maxDegree ≤ 4 → ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n G _ hm hdeg hmax
  by_cases hred : ∃ v, G.degree v ≠ 0 ∧
      (G.degree v ≤ 1 ∨ (G.degree v = 2 ∧ ∃ w, G.Adj v w ∧ G.degree w ≤ 3))
  · obtain ⟨v, hv0, hv⟩ := hred
    obtain ⟨u, hvu⟩ := (G.degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero hv0)
    let _ : DecidableRel (G.deleteEdges (G.incidenceSet v)).Adj := Classical.decRel _
    have hlt := ncard_edgeSet_deleteEdges_lt G v u hvu
    obtain ⟨c, hc⟩ := ih _ (hm ▸ hlt) n (G.deleteEdges (G.incidenceSet v)) rfl
      (isDegenerate_deleteEdges G v hdeg) (maxDegree_deleteEdges_le G v hmax)
    exact h1 n G v c hmax hv hc
  · push Not at hred
    by_cases hE : ∀ x y, ¬ G.Adj x y
    · exact exists_isLinearColoring_of_edgeless G hE
    refine h2 n G hdeg hmax ?_ ?_
    · intro v w hvw hv2
      have hpos : G.degree v ≠ 0 := ((G.degree_pos_iff_exists_adj v).mpr ⟨w, hvw⟩).ne'
      obtain ⟨hv1, hw⟩ := hred v hpos
      have hv2' : G.degree v = 2 := by omega
      have hw3 := hw hv2' w hvw
      have hw4 := G.degree_le_maxDegree w
      exact ⟨hv2', by omega⟩
    · intro n' G' _ hlt hdeg' hmax'
      exact ih _ (hm ▸ hlt) n' G' rfl hdeg' hmax'

-- Maximum degree at most 3: the same induction never meets a C1-free graph with an edge.
theorem exists_isLinearColoring_of_maxDegree_le_three (h1 : H1) (m : ℕ) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.edgeSet.ncard = m →
      IsDegenerate G 2 → G.maxDegree ≤ 3 → ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n G _ hm hdeg hmax
  by_cases hE : ∀ x y, ¬ G.Adj x y
  · exact exists_isLinearColoring_of_edgeless G hE
  push Not at hE
  obtain ⟨x, y, hxy⟩ := hE
  obtain ⟨v, hv0, hv2⟩ := exists_degree_pos_le_two G hdeg x y hxy
  obtain ⟨u, hvu⟩ := (G.degree_pos_iff_exists_adj v).mp hv0
  let _ : DecidableRel (G.deleteEdges (G.incidenceSet v)).Adj := Classical.decRel _
  have hlt := ncard_edgeSet_deleteEdges_lt G v u hvu
  obtain ⟨c, hc⟩ := ih _ (hm ▸ hlt) n (G.deleteEdges (G.incidenceSet v)) rfl
    (isDegenerate_deleteEdges G v hdeg) (maxDegree_deleteEdges_le G v hmax)
  refine h1 n G v c (by omega) ?_ hc
  by_cases h1v : G.degree v ≤ 1
  · exact Or.inl h1v
  · exact Or.inr ⟨by omega, u, hvu, le_trans (G.degree_le_maxDegree u) hmax⟩

/-- The case of maximum degree 3 of the target, from H1 alone. -/
theorem maxDegree_three (h1 : H1) : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate G 2 → G.maxDegree = 3 → linearArboricity G = 2 := by
  intro n G _ hdeg hmax
  obtain ⟨c, hc⟩ := exists_isLinearColoring_of_maxDegree_le_three h1 _ n G rfl hdeg hmax.le
  exact linearArboricity_eq_two G hmax.ge c hc

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_06066.main := by
  intro h1 h2 n G _ hdeg hmax
  have hmax' : 3 ≤ G.maxDegree ∧ G.maxDegree ≤ 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmax
    omega
  obtain ⟨c, hc⟩ := exists_isLinearColoring h1 h2 _ n G rfl hdeg hmax'.2
  exact linearArboricity_eq_two G hmax'.1 c hc

end OMA.R_arxiv_2007_06066_R1
