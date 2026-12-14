import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

open Finset SimpleGraph

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v,G.degree v=3) → G.edgeFinset.card<30 → Nonempty V → G.CliqueFree 3 →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T=G.edgeFinset ∧ (∀ v,Even (S.filter (v∈·)).card) ∧ (∀ v,Even (T.filter (v∈·)).card)) →
    ∃ (F : SimpleGraph V) (mate : V → V) (rs : List (Σ a : V,F.Walk a a)),
      (∀ p∈rs,p.2.IsCycle) ∧
      rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts) ∧
      (∀ v,∃ p∈rs,v∈p.2.toSubgraph.verts) ∧
      (∀ v,(F.neighborSet v).ncard=2) ∧
      Function.Involutive mate ∧ (∀ v,mate v≠v) ∧
      (∀ v,¬F.Adj v (mate v)) ∧ (∀ a b,G.Adj a b ↔ F.Adj a b ∨ mate a=b) ∧
      rs.map (fun p=>p.2.length) ∈ [[5,5],[5,7],[5,9],[5,11],[5,13],[7,7],[7,9],[7,11],[9,9],[4,4,5,5],[4,5,5],[4,5,7],[4,5,9],[4,7,7],[5,5,6],[5,5,8],[5,6,7]]

def H2 : Prop :=
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e=s(a,b) ∧ a∈S ∧ b∉S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (mate : V→V) (rs : List (Σ a : V,F.Walk a a)),
    (∀ p∈rs,p.2.IsCycle) →
    rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts) →
    (∀ v,∃ p∈rs,v∈p.2.toSubgraph.verts) →
    (∀ v,(F.neighborSet v).ncard=2) →
    Function.Involutive mate → (∀ v,mate v≠v) →
    (∀ v,¬F.Adj v (mate v)) → (∀ a b,G.Adj a b ↔ F.Adj a b ∨ mate a=b) →
    G.CliqueFree 3 → (∀ v,G.degree v=3) →
    (∀ L,P V G L → P V G Lᶜ → 4≤C V G L) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T=G.edgeFinset ∧ (∀ v,Even (S.filter (v∈·)).card) ∧ (∀ v,Even (T.filter (v∈·)).card)) →
    rs.map (fun p=>p.2.length) ∈ [[5,5],[5,7],[5,9],[5,11],[5,13],[7,7],[7,9],[7,11],[9,9]] →
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S∈rows,S⊆G.edgeFinset ∧ ∀ v,Even (S.filter (v∈·)).card) ∧
      (∀ e∈G.edgeFinset,∃ S∈rows,e∈S) ∧ 5*(rows.map Finset.card).sum≤7*G.edgeFinset.card

def H3 : Prop :=
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e=s(a,b) ∧ a∈S ∧ b∉S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (mate : V→V) (rs : List (Σ a : V,F.Walk a a)),
    (∀ p∈rs,p.2.IsCycle) →
    rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts) →
    (∀ v,∃ p∈rs,v∈p.2.toSubgraph.verts) →
    (∀ v,(F.neighborSet v).ncard=2) →
    Function.Involutive mate → (∀ v,mate v≠v) →
    (∀ v,¬F.Adj v (mate v)) → (∀ a b,G.Adj a b ↔ F.Adj a b ∨ mate a=b) →
    G.CliqueFree 3 → (∀ v,G.degree v=3) →
    (∀ L,P V G L → P V G Lᶜ → 4≤C V G L) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T=G.edgeFinset ∧ (∀ v,Even (S.filter (v∈·)).card) ∧ (∀ v,Even (T.filter (v∈·)).card)) →
    rs.map (fun p=>p.2.length) ∈ [[4,4,5,5],[4,5,5],[4,5,7],[4,5,9],[4,7,7]] →
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S∈rows,S⊆G.edgeFinset ∧ ∀ v,Even (S.filter (v∈·)).card) ∧
      (∀ e∈G.edgeFinset,∃ S∈rows,e∈S) ∧ 5*(rows.map Finset.card).sum≤7*G.edgeFinset.card

def H4 : Prop :=
  let P := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ S
  let C := fun (V : Type) (G : SimpleGraph V) (S : Set V) =>
    ({e : Sym2 V | ∃ a b, e=s(a,b) ∧ a∈S ∧ b∉S ∧ G.Adj a b} : Set (Sym2 V)).ncard
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (mate : V→V) (rs : List (Σ a : V,F.Walk a a)),
    (∀ p∈rs,p.2.IsCycle) →
    rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts) →
    (∀ v,∃ p∈rs,v∈p.2.toSubgraph.verts) →
    (∀ v,(F.neighborSet v).ncard=2) →
    Function.Involutive mate → (∀ v,mate v≠v) →
    (∀ v,¬F.Adj v (mate v)) → (∀ a b,G.Adj a b ↔ F.Adj a b ∨ mate a=b) →
    G.CliqueFree 3 → (∀ v,G.degree v=3) →
    (∀ L,P V G L → P V G Lᶜ → 4≤C V G L) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T=G.edgeFinset ∧ (∀ v,Even (S.filter (v∈·)).card) ∧ (∀ v,Even (T.filter (v∈·)).card)) →
    rs.map (fun p=>p.2.length) ∈ [[5,5,6],[5,5,8],[5,6,7]] →
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S∈rows,S⊆G.edgeFinset ∧ ∀ v,Even (S.filter (v∈·)).card) ∧
      (∀ e∈G.edgeFinset,∃ S∈rows,e∈S) ∧ 5*(rows.map Finset.card).sum≤7*G.edgeFinset.card


-- Credit: @sovrana
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro geometry pairs squares mixed V _ _ G _ hb hc he hn _ hf hcut hp _ _
  obtain ⟨F,m,rs,hC,hd,hu,hF,hm,hnm,hsep,ha,hl⟩ := geometry V G hb hc he hn hf hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact pairs V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact pairs V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact pairs V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact pairs V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact pairs V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact pairs V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact pairs V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact pairs V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact pairs V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact squares V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact squares V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact squares V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact squares V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact squares V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact mixed V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact mixed V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)
  · exact mixed V G F m rs hC hd hu hF hm hnm hsep ha hf hc hcut hp (by rw [h]; decide +kernel)

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
