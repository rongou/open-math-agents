import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte

-- Credit: @JasperFrancois
-- uses note #437341
/-!
Four perfect matchings leave a prescribed set of edges for the fifth.
Tutte's odd-component criterion tests the graph left after removing the
endpoints of those edges. Team note #437341 proposed this residual graph.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1

open SimpleGraph BergeFulkersonConjecture

/-- Choose four perfect matchings whose missed edges form a matching and whose
unmatched vertices satisfy Tutte's odd-component criterion. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    ∃ (M : Fin 4 → G.Subgraph) (F : G.Subgraph),
      (∀ i, (M i).IsPerfectMatching) ∧ F.IsMatching ∧
      (∀ e, e ∈ F.edgeSet ↔ e ∈ G.edgeSet ∧ ∀ i, e ∉ (M i).edgeSet) ∧
      ∀ u, ¬ (G.induce F.vertsᶜ).IsTutteViolator u

/-- In a finite graph, extend a prescribed matching over a Tutte-admissible remainder. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (F : G.Subgraph), F.IsMatching →
    (∀ u, ¬ (G.induce F.vertsᶜ).IsTutteViolator u) →
    ∃ N : G.Subgraph, N.IsPerfectMatching ∧ F ≤ N

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1.H2 := by
  intro choose extend V _ _ G _ cubic bridgeless uncolourable
  classical
  obtain ⟨M, F, perfect, matching, missed, tutte⟩ := choose G cubic bridgeless uncolourable
  obtain ⟨N, hn, incl⟩ := extend G F matching tutte
  refine ⟨Fin.lastCases N M, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.lastCases_last] using hn
    · simpa using perfect i
  · intro e he
    by_cases covered : ∃ i, e ∈ (M i).edgeSet
    · obtain ⟨i, hi⟩ := covered
      exact ⟨i.castSucc, by simpa using hi⟩
    · have hF := (missed e).2 ⟨he, fun i h => covered ⟨i, h⟩⟩
      exact ⟨Fin.last 4, by simpa only [Fin.lastCases_last] using SimpleGraph.Subgraph.edgeSet_mono incl hF⟩

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1
