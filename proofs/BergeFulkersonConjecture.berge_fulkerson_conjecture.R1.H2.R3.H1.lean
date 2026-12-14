import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3

/-! Six perfect matchings cover every edge of the Petersen graph twice. -/

open SimpleGraph BergeFulkersonConjecture

private def mask (v : PetersenVertex) : Nat :=
  v.val.sum fun i => 2 ^ i.val

private def edges : Fin 6 → List (Nat × Nat)
  | 0 => [(3, 12), (5, 18), (9, 20), (10, 17), (6, 24)]
  | 1 => [(3, 12), (5, 24), (9, 18), (6, 17), (10, 20)]
  | 2 => [(3, 20), (5, 10), (9, 18), (12, 17), (6, 24)]
  | 3 => [(3, 20), (5, 24), (6, 9), (10, 17), (12, 18)]
  | 4 => [(3, 24), (5, 10), (9, 20), (6, 17), (12, 18)]
  | _ => [(3, 24), (5, 18), (6, 9), (12, 17), (10, 20)]

private def inTable (i : Fin 6) (v w : PetersenVertex) : Bool :=
  (edges i).contains (min (mask v) (mask w), max (mask v) (mask w))

private def matching (i : Fin 6) : petersenGraph.Subgraph where
  verts := Set.univ
  Adj v w := inTable i v w = true
  adj_sub := by
    have h : ∀ j v w, inTable j v w = true → petersenGraph.Adj v w := by decide
    intro v w
    exact h i v w
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => by simpa only [inTable, min_comm, max_comm] using h⟩

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3.H1 := by
  refine ⟨matching, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    have h : ∀ j v, ∃ w, inTable j v w = true ∧
        ∀ u, inTable j v u = true → u = w := by decide
    exact h i
  · intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      have h : ∀ a b, petersenGraph.Adj a b →
          (Finset.univ.filter (fun i => inTable i a b = true)).card = 2 := by decide
      intro hvw
      convert h v w hvw using 1
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subgraph.mem_edgeSet
