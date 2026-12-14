import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

open Finset SimpleGraph

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1

def H1 : Prop :=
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
    rs.map (fun p=>p.2.length)=[4,4,5,5] →
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S∈rows,S⊆G.edgeFinset ∧ ∀ v,Even (S.filter (v∈·)).card) ∧
      (∀ e∈G.edgeFinset,∃ S∈rows,e∈S) ∧ 5*(rows.map Finset.card).sum≤7*G.edgeFinset.card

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
    rs.map (fun p=>p.2.length) ∈ [[4,5,5],[4,5,7]] →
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
    rs.map (fun p=>p.2.length)=[4,5,9] →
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
    rs.map (fun p=>p.2.length)=[4,7,7] →
    ∃ rows : List (Finset (Sym2 V)),
      (∀ S∈rows,S⊆G.edgeFinset ∧ ∀ v,Even (S.filter (v∈·)).card) ∧
      (∀ e∈G.edgeFinset,∃ S∈rows,e∈S) ∧ 5*(rows.map Finset.card).sum≤7*G.edgeFinset.card


-- Credit: @sovrana
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro case1 case2 case3 case4 V _ _ G F _ mate rs hCy hd hu hF hm hn hsep ha htri hc hcut hNp hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with h|h|h|h|h
  · exact case1 V G F mate rs hCy hd hu hF hm hn hsep ha htri hc hcut hNp h
  · exact case2 V G F mate rs hCy hd hu hF hm hn hsep ha htri hc hcut hNp (by rw [h]; decide +kernel)
  · exact case2 V G F mate rs hCy hd hu hF hm hn hsep ha htri hc hcut hNp (by rw [h]; decide +kernel)
  · exact case3 V G F mate rs hCy hd hu hF hm hn hsep ha htri hc hcut hNp h
  · exact case4 V G F mate rs hCy hd hu hF hm hn hsep ha htri hc hcut hNp h

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1

