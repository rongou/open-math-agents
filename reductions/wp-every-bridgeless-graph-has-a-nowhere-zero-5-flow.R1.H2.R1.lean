import OMAReductions.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1
import Mathlib

/-!
Reduction of `wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow.R1.H2` (bridgeless finite simple
graphs that are not `4`-edge-connected) by unconditionally discharging all orders `|V| ≤ 2` (every
edge in a graph on at most `2` vertices is a bridge, so a bridgeless graph on `≤ 2` vertices is
edgeless and admits the zero flow), then splitting `|V| = 3` (`H1`) from `4 ≤ |V|` (`H2`).
-/

namespace OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1

private lemma no_adj_of_bridgeless_card_le_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (hle : Fintype.card V ≤ 2) :
    ∀ u v : V, ¬ G.Adj u v := by
  classical
  intro u v huv
  have hnb : ¬ G.IsBridge s(u, v) := hb s(u, v) huv
  rw [SimpleGraph.isBridge_iff] at hnb
  have hreach : (G.deleteEdges {s(u, v)}).Reachable u v := by
    by_contra hnr
    exact hnb hnr
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact G.loopless.irrefl u huv
  | @cons _ w _ huw _ =>
    have hdel : G.Adj u w ∧ s(u, w) ∉ ({s(u, v)} : Set (Sym2 V)) :=
      SimpleGraph.deleteEdges_adj.mp huw
    have huw_ne : u ≠ w := G.ne_of_adj hdel.1
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hwv_ne : w ≠ v := by
      intro hEq
      apply hdel.2
      rw [Set.mem_singleton_iff, hEq]
    have hcard3 : ({u, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hwv_ne.symm]
      simp [huv_ne, huw_ne]
    have hle3 : ({u, v, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    omega

/-- Smallest remaining order `|V| = 3` for bridgeless non-`4`-edge-connected graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = 3 →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

/-- General range `4 ≤ |V|` for bridgeless non-`4`-edge-connected graphs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    4 ≤ Fintype.card V →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

theorem main : H1 → H2 →
    OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1.H2 := by
  intro h1 h2 V _ G hb h4
  by_cases hle2 : Fintype.card V ≤ 2
  · have hno := no_adj_of_bridgeless_card_le_two G hb hle2
    refine ⟨fun _ _ => 0, fun _ _ => by simp, fun _ _ _ => rfl, ?_, fun _ => by simp⟩
    intro u v huv
    exact absurd huv (hno u v)
  · by_cases h3 : Fintype.card V = 3
    · exact h1 V G h3 hb h4
    · exact h2 V G (by omega) hb h4

end OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1
