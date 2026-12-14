import OMAStatements.S_arxiv_2208_08809

/-!
# Reduction R1 for arxiv-2208.08809 (lir(²G) ≤ 2 for doubled graphs)

Credit: @bigdegenenergy

Split on whether the connected graph `G` is bipartite (`G.Colorable 2`).

* H1 (bipartite case, proved in the source paper arXiv:2208.08809): every connected
  bipartite graph other than K_2 has a 2-coloring of its doubled edges in which both
  color classes are locally irregular.
* H2 (open remainder): the same holds for every connected non-bipartite graph. Such a graph
  contains an odd cycle, so it cannot be K_2 and that exclusion is not needed here.

Combination: given `G`, use H1 if `G.Colorable 2` holds and H2 otherwise.
-/

namespace OMA.R_arxiv_2208_08809_R1

/-- Bipartite case (the paper's bipartite theorem). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → G.Colorable 2 →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) →
        OMA.S_arxiv_2208_08809.colDeg G c b u ≠ OMA.S_arxiv_2208_08809.colDeg G c b v

/-- Non-bipartite case (open remainder). -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → ¬ G.Colorable 2 →
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v : Fin n, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u, v) i = b) →
        OMA.S_arxiv_2208_08809.colDeg G c b u ≠ OMA.S_arxiv_2208_08809.colDeg G c b v

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_08809.main := by
  intro h1 h2 n G hc hK
  by_cases hb : G.Colorable 2
  · exact h1 n G hc hb hK
  · exact h2 n G hc hb

end OMA.R_arxiv_2208_08809_R1
