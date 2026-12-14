import OMAReductions.R_arxiv_2108_09573_R1

/-!
Step H1 of reduction arxiv-2108.09573.R1: minimum degree at least three.

Credit: @bigdegenenergy

Handshake: `2|E| ≥ 3n`, so `2c - 1 ≥ n + 1`, while the whole vertex set is both a vertex and an
edge metric generator, so `dim G ≤ n` and `edim G ≤ n`.
-/

namespace OMA.H1Proof_arxiv_2108_09573

open OMA.S_arxiv_2108_09573

lemma dist_ne_zero {V : Type} {G : SimpleGraph V} (hc : G.Connected) {x y : V} (h : x ≠ y) :
    G.dist x y ≠ 0 := by
  intro h0
  exact h (((hc.preconnected x y).dist_eq_zero_iff).1 h0)

lemma univ_vertex {V : Type} [Fintype V] {G : SimpleGraph V} (hc : G.Connected) :
    IsVertexGenerator G Finset.univ := by
  intro u v huv
  refine ⟨u, Finset.mem_univ _, ?_⟩
  rw [SimpleGraph.dist_self]
  exact (dist_ne_zero hc huv).symm

lemma univ_edge {V : Type} [Fintype V] {G : SimpleGraph V} (hc : G.Connected) :
    IsEdgeGenerator G Finset.univ := by
  intro a b c d hab hcd hne
  by_cases hac : a = c ∨ a = d
  · have hb : b ≠ c ∧ b ≠ d := by
      rcases hac with rfl | rfl
      · refine ⟨hab.ne.symm, ?_⟩
        intro h; subst h; exact hne rfl
      · refine ⟨?_, hab.ne.symm⟩
        intro h; subst h; exact hne Sym2.eq_swap
    refine ⟨b, Finset.mem_univ _, ?_⟩
    have h1 := dist_ne_zero hc hb.1
    have h2 := dist_ne_zero hc hb.2
    simp only [SimpleGraph.dist_self]
    omega
  · push_neg at hac
    refine ⟨a, Finset.mem_univ _, ?_⟩
    have h1 := dist_ne_zero hc hac.1
    have h2 := dist_ne_zero hc hac.2
    simp only [SimpleGraph.dist_self]
    omega

theorem dim_le {V : Type} [Fintype V] {G : SimpleGraph V} (hc : G.Connected) :
    dim G ≤ Fintype.card V :=
  Nat.sInf_le ⟨Finset.univ, Finset.card_univ, univ_vertex hc⟩

theorem edim_le {V : Type} [Fintype V] {G : SimpleGraph V} (hc : G.Connected) :
    edim G ≤ Fintype.card V :=
  Nat.sInf_le ⟨Finset.univ, Finset.card_univ, univ_edge hc⟩

theorem card_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v, 3 ≤ (G.neighborSet v).ncard) :
    3 * Fintype.card V ≤ 2 * G.edgeSet.ncard := by
  classical
  have hd : ∀ v, (G.neighborSet v).ncard = G.degree v := by
    intro v
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborSet_eq_degree,
      Set.toFinset_card]
  have he : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]
  rw [he, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have : ∑ _v : V, 3 ≤ ∑ v, G.degree v :=
    Finset.sum_le_sum (fun v _ => by rw [← hd]; exact hdeg v)
  simpa [mul_comm] using this

end OMA.H1Proof_arxiv_2108_09573

theorem OMA.solution : OMA.R_arxiv_2108_09573_R1.H1 := by
  intro V _ G hc hdeg
  have h1 := OMA.H1Proof_arxiv_2108_09573.dim_le hc
  have h2 := OMA.H1Proof_arxiv_2108_09573.edim_le hc
  have h3 := OMA.H1Proof_arxiv_2108_09573.card_le G hdeg
  unfold OMA.S_arxiv_2108_09573.cyclomatic
  constructor <;> omega
