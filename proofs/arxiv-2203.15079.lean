import OMAStatements.S_arxiv_2203_15079

/-!
Following Ganguly and McDonough, Lemma 3.1, telescope along walks from each
vertex to a common root. The edge-list sums form an additive subgroup:
append lists for addition and reverse the orientation of each edge for
negation. The degree-zero hypothesis cancels the root's total coefficient.
-/

section

open OMA.S_arxiv_2203_15079

private def edgeSum {V : Type} [DecidableEq V] (edges : List (V × V)) : V → ℤ :=
  (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum

private theorem edgeSum_swap {V : Type} [DecidableEq V] (edges : List (V × V)) :
    edgeSum (edges.map Prod.swap) = -edgeSum edges := by
  induction edges with
  | nil => simp [edgeSum]
  | cons e edges ih =>
    change vertexDivisor e.2 - vertexDivisor e.1 + edgeSum (edges.map Prod.swap) =
      -(vertexDivisor e.1 - vertexDivisor e.2 + edgeSum edges)
    rw [ih]
    abel

private def edgeSums {V : Type} [DecidableEq V] (G : SimpleGraph V) : AddSubgroup (V → ℤ) where
  carrier := {D | ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧ edgeSum edges = D}
  zero_mem' := ⟨[], by simp, rfl⟩
  add_mem' := by
    rintro _ _ ⟨xs, hx, rfl⟩ ⟨ys, hy, rfl⟩
    refine ⟨xs ++ ys, ?_, by simp [edgeSum]⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hx e he
    · exact hy e he
  neg_mem' := by
    rintro _ ⟨xs, hx, rfl⟩
    refine ⟨xs.map Prod.swap, ?_, edgeSum_swap xs⟩
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact (hx f hf).symm

private theorem walk_difference {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {v r : V} (w : G.Walk v r) : vertexDivisor v - vertexDivisor r ∈ edgeSums G := by
  induction w with
  | nil => simp
  | @cons u v r huv w ih =>
    change ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
      edgeSum edges = vertexDivisor v - vertexDivisor r at ih
    obtain ⟨edges, hEdges, hSum⟩ := ih
    refine ⟨(u, v) :: edges, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact huv
      · exact hEdges e he
    · change vertexDivisor u - vertexDivisor v + edgeSum edges =
        vertexDivisor u - vertexDivisor r
      rw [hSum]
      abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hG D hD
  obtain ⟨r⟩ := hG.nonempty
  have hdifference (v : V) : vertexDivisor v - vertexDivisor r ∈ edgeSums G := by
    obtain ⟨w⟩ := hG.preconnected v r
    exact walk_difference w
  have hsum : (∑ v, D v • (vertexDivisor v - vertexDivisor r)) ∈ edgeSums G :=
    (edgeSums G).sum_mem fun v _ => (edgeSums G).zsmul_mem (hdifference v) (D v)
  have hrepresentation : (∑ v, D v • (vertexDivisor v - vertexDivisor r)) = D := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hD, zero_smul, sub_zero]
    funext v
    rw [Finset.sum_apply, Finset.sum_eq_single v]
    · simp [vertexDivisor]
    · intro u _ hu
      simp [vertexDivisor, Ne.symm hu]
    · simp
  rwa [hrepresentation] at hsum

end
