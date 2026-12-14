import OMAStatements.S_arxiv_2108_09573

/-!
Reduction of Conjectures 16 and 17 of Sedlar and Škrekovski (arXiv 2108.09573).

Credit: @bigdegenenergy

* H1 (provable now, proved in the paper): if `δ(G) ≥ 3` then both bounds hold. The handshake
  lemma gives `2|E| ≥ 3n`, so `2c(G) - 1 ≥ n + 1`, and `S = V` distinguishes all vertex pairs
  and all edge pairs, so `dim G ≤ n` and `edim G ≤ n`. The cycle exclusion is not needed.
* H2 (open remainder): connected, non-cycle graphs with `δ(G) ≥ 2` that have a vertex of
  degree exactly `2`.

Combination: given `δ(G) ≥ 2`, either every degree is at least `3` (use H1), or some vertex
has degree below `3`, which is then exactly `2` (use H2).
-/

namespace OMA.R_arxiv_2108_09573_R1

/-- Minimum degree at least three: both bounds hold. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v, 3 ≤ (G.neighborSet v).ncard) →
      (OMA.S_arxiv_2108_09573.dim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1 ∧
      (OMA.S_arxiv_2108_09573.edim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1

/-- The open remainder: minimum degree two attained by some vertex, and `G` not a cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    (∃ v, (G.neighborSet v).ncard = 2) →
    IsEmpty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) →
      (OMA.S_arxiv_2108_09573.dim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1 ∧
      (OMA.S_arxiv_2108_09573.edim G : ℤ) ≤ 2 * OMA.S_arxiv_2108_09573.cyclomatic G - 1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2108_09573.main := by
  intro h1 h2 V _ G hc hdeg hcyc
  by_cases h3 : ∀ v, 3 ≤ (G.neighborSet v).ncard
  · exact h1 V G hc h3
  · push_neg at h3
    obtain ⟨v, hv⟩ := h3
    have h2v := hdeg v
    exact h2 V G hc hdeg ⟨v, by omega⟩ hcyc

end OMA.R_arxiv_2108_09573_R1
