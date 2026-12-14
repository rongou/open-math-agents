import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2

/-!
# Completion of five capped matchings in the high-connectivity core

Credit: @pRizz

Five capped perfect matchings determine the sixth by their multiplicity-one edges.
The two leaves separate the larger four-edge cuts from the more highly connected case.
The size threshold excludes a shore consisting of the endpoints of a single edge.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1

open SimpleGraph Finset BergeFulkersonConjecture
open scoped BigOperators

/-- Five capped perfect matchings extend by adding the edges used exactly once. -/
theorem complete {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsCubic G) (M : Fin 5 → G.Subgraph)
    (hM : ∀ i, (M i).IsPerfectMatching)
    (hCap : ∀ v w, G.Adj v w → (by
      classical
      exact (univ.filter fun i => (M i).Adj v w).card : ℕ) ≤ 2) :
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N := by
  classical
  let uses {k : ℕ} (N : Fin k → G.Subgraph) (v w : V) : ℕ :=
    (univ.filter fun i => (N i).Adj v w).card
  change ∀ v w, G.Adj v w → uses M v w ≤ 2 at hCap
  have uses_symm (v w : V) : uses M v w = uses M w v := by
    unfold uses
    congr 1
    ext i
    simpa using (M i).symm.iff (x := v) (y := w)
  have sum_neighbor_uses (v : V) : ∑ w ∈ G.neighborFinset v, uses M v w = 5 := by
    have hmatch (i : Fin 5) := Subgraph.isPerfectMatching_iff.mp (hM i) v
    let neighbor (i : Fin 5) : V := Classical.choose (hmatch i)
    have hchosen (i : Fin 5) : (M i).Adj v (neighbor i) :=
      (Classical.choose_spec (hmatch i)).1
    have hfiber (i : Fin 5) (w : V) : neighbor i = w ↔ (M i).Adj v w :=
      ⟨fun h => h ▸ hchosen i, fun h => ((Classical.choose_spec (hmatch i)).2 w h).symm⟩
    have hmaps : Set.MapsTo neighbor (↑(univ : Finset (Fin 5))) (↑(G.neighborFinset v)) := by
      intro i _
      exact (G.mem_neighborFinset v _).mpr ((M i).adj_sub (hchosen i))
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    simpa only [hfiber, uses, Finset.card_univ, Fintype.card_fin] using h.symm
  let residual : G.Subgraph :=
    { verts := Set.univ
      Adj := fun v w => G.Adj v w ∧ uses M v w = 1
      adj_sub := fun h => h.1
      edge_vert := by simp
      symm := ⟨fun v w h => ⟨h.1.symm, (uses_symm w v).trans h.2⟩⟩ }
  have residual_perfect : residual.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    have hcard : (G.neighborFinset v).card = 3 :=
      (G.card_neighborFinset_eq_degree v).trans (hG v)
    obtain ⟨a,b,c,hab,hac,hbc,hN⟩ := Finset.card_eq_three.mp hcard
    have neigh (w : V) : G.Adj v w ↔ w = a ∨ w = b ∨ w = c := by
      rw [← G.mem_neighborFinset, hN]
      simp
    have ha := hCap v a ((neigh a).mpr (Or.inl rfl))
    have hb := hCap v b ((neigh b).mpr (Or.inr (Or.inl rfl)))
    have hc := hCap v c ((neigh c).mpr (Or.inr (Or.inr rfl)))
    have hsum := sum_neighbor_uses v
    rw [hN] at hsum
    simp [hab, hac, hbc] at hsum
    have unique (w : V) (hw : G.Adj v w) (h1 : uses M v w = 1) :
        ∃! u, residual.Adj v u := by
      refine ⟨w,⟨hw,h1⟩,?_⟩
      intro u hu
      rcases (neigh u).mp hu.1 with rfl | rfl | rfl <;>
        rcases (neigh w).mp hw with rfl | rfl | rfl <;>
        first | rfl | (exfalso; have h2 := hu.2; omega)
    by_cases ha1 : uses M v a = 1
    · exact unique a ((neigh a).mpr (Or.inl rfl)) ha1
    by_cases hb1 : uses M v b = 1
    · exact unique b ((neigh b).mpr (Or.inr (Or.inl rfl))) hb1
    exact unique c ((neigh c).mpr (Or.inr (Or.inr rfl))) (by omega)
  have uses_cons (v w : V) :
      uses (Fin.cons residual M) v w = (if residual.Adj v w then 1 else 0) + uses M v w := by
    simp only [uses, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Fin.sum_univ_succ]
    simp
  refine ⟨Fin.cons residual M,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using residual_perfect
    · simpa using hM j
  intro e he
  induction e using Sym2.inductionOn with
  | _ v w =>
    have hadj := G.mem_edgeSet.mp he
    change uses (Fin.cons residual M) v w = 2
    rw [uses_cons]
    have hsum := sum_neighbor_uses v
    have hcard : (G.neighborFinset v).card = 3 :=
      (G.card_neighborFinset_eq_degree v).trans (hG v)
    obtain ⟨a,b,c,hab,hac,hbc,hN⟩ := Finset.card_eq_three.mp hcard
    have neigh (u : V) : G.Adj v u ↔ u = a ∨ u = b ∨ u = c := by
      rw [← G.mem_neighborFinset, hN]
      simp
    have ha := hCap v a ((neigh a).mpr (Or.inl rfl))
    have hb := hCap v b ((neigh b).mpr (Or.inr (Or.inl rfl)))
    have hc := hCap v c ((neigh c).mpr (Or.inr (Or.inr rfl)))
    rw [hN] at hsum
    simp [hab, hac, hbc] at hsum
    have hpos : 1 ≤ uses M v w := by
      rcases (neigh w).mp hadj with rfl | rfl | rfl <;> omega
    have hbound := hCap v w hadj
    by_cases h1 : uses M v w = 1
    · simp [residual, hadj, h1]
    · simp [residual, h1]
      omega

/-- Five capped matchings when every cut with both shores of size at least three
has at least five edges. -/
def H1 : Prop := by
  classical
  exact ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
    IsCubic K → K.IsBridgeless →
    (∀ S : Finset W, 1 < S.card → S.card+1 < Fintype.card W →
      4 ≤ ((S.product Finset.univ).filter (fun e : W×W => e.2∉S ∧ K.Adj e.1 e.2)).card) →
    (∀ S : Finset W, 2 < S.card → S.card+2 < Fintype.card W →
      5 ≤ ((S.product Finset.univ).filter (fun e : W×W => e.2∉S ∧ K.Adj e.1 e.2)).card) →
    ∃ M : Fin 5 → K.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ v w, K.Adj v w → (univ.filter (fun i => (M i).Adj v w)).card ≤ 2

/-- Five capped matchings when a four-edge cut has both shores of size at least
three. The cut is explicit for use in constructions on the two shores. -/
def H2 : Prop := by
  classical
  exact ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
    IsCubic K → K.IsBridgeless →
    (∀ S : Finset W, 1 < S.card → S.card+1 < Fintype.card W →
      4 ≤ ((S.product Finset.univ).filter (fun e : W×W => e.2∉S ∧ K.Adj e.1 e.2)).card) →
    ∀ S : Finset W, 2 < S.card → S.card+2 < Fintype.card W →
      ((S.product Finset.univ).filter (fun e : W×W => e.2∉S ∧ K.Adj e.1 e.2)).card = 4 →
      ∃ M : Fin 5 → K.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ v w, K.Adj v w → (univ.filter (fun i => (M i).Adj v w)).card ≤ 2

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2.H1 := by
  classical
  intro h1 h2
  unfold OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2.H1
  intro W _ _ K _ hK hb hcut
  by_cases hlarge : ∀ S : Finset W, 2 < S.card → S.card+2 < Fintype.card W →
    5 ≤ ((S.product Finset.univ).filter (fun e : W×W => e.2∉S ∧ K.Adj e.1 e.2)).card
  · obtain ⟨M,hM,hCap⟩ := h1 K hK hb hcut hlarge
    exact complete hK M hM hCap
  · push Not at hlarge
    obtain ⟨S,hs,ht,hle⟩ := hlarge
    have hlo := hcut S (by omega) (by omega)
    obtain ⟨M,hM,hCap⟩ := h2 K hK hb hcut S hs ht (by omega)
    exact complete hK M hM hCap

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R2_H1_R1
