import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1
import Mathlib

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1

open OMA.S_opg_list_colorings_of_edge_critical_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 2 →
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card < G.edgeFinset.card →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card = G.maxDegree + 1 →
      (∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ a ∈ L s(u,v) ∧ a ∈ L s(u,w)) →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree →
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card < G.edgeFinset.card →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card = G.maxDegree + 1 →
      (∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ a ∈ L s(u,v) ∧ a ∈ L s(u,w)) →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R1.H1 := by
  intro h1 h2 V _ _ G _ hnot hcrit L hsize hlt hcard hocc
  by_cases hdeg : G.maxDegree ≤ 2
  · exact h1 V G hdeg hnot hcrit L hsize hlt hcard hocc
  · exact h2 V G (by omega) hnot hcrit L hsize hlt hcard hocc

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1
