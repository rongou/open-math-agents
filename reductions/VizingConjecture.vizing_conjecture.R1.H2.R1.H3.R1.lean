import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Domination-Edge-Critical Supergraph & Symmetry Reduction for Vizing's Conjecture

`VizingConjecture.vizing_conjecture.R1.H2.R1.H3` asks for Vizing's inequality
`γ(G) * γ(H) ≤ γ(G □ H)` for all finite simple graphs `G, H` with `4 ≤ γ(G)` and `4 ≤ γ(H)`.

Following the classical edge-completion method (Barcalkin–German 1979), adding edges to `G`
or `H` never increases `γ(G □ H)`. Maximizing each factor among supergraphs with the same
domination number produces domination-edge-critical graphs (every strictly larger supergraph
has strictly smaller domination number), and commutativity of the box product orders the two
domination numbers:
* `H1`: **Domination-Edge-Critical Supergraph Completion & Box-Product Antitonicity**:
  1. Every finite simple graph `G` embeds as a spanning subgraph `G ≤ G'` in a
     domination-edge-critical graph `G'` with `γ(G') = γ(G)` and
     `∀ G'' > G', γ(G'') < γ(G')`.
  2. `G ≤ G'` and `H ≤ H'` imply `γ(G' □ H') ≤ γ(G □ H)`.
* `H2`: Vizing's inequality restricted to domination-edge-critical graphs `G, H` satisfying
  `4 ≤ γ(G) ≤ γ(H)`.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1

open SimpleGraph

/-- Domination-edge-critical supergraph completion for finite simple graphs together with
antitonicity of `(G □ H).dominationNumber` under spanning supergraphs `G ≤ G'`, `H ≤ H'`. -/
def H1 : Prop :=
  (∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α),
    ∃ G' : SimpleGraph α,
      G ≤ G' ∧ G'.dominationNumber = G.dominationNumber ∧
      ∀ G'' : SimpleGraph α, G' < G'' → G''.dominationNumber < G'.dominationNumber) ∧
  (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G G' : SimpleGraph α) (H H' : SimpleGraph β),
    G ≤ G' → H ≤ H' → (G' □ H').dominationNumber ≤ (G □ H).dominationNumber)

/-- Vizing's inequality restricted to domination-edge-critical finite graphs `G, H` with
`4 ≤ γ(G) ≤ γ(H)`. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    4 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    (∀ G' : SimpleGraph α, G < G' → G'.dominationNumber < G.dominationNumber) →
    (∀ H' : SimpleGraph β, H < H' → H'.dominationNumber < H.dominationNumber) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1.H3 := by
  intro ⟨hcrit, hmono⟩ h2 α β _ _ _ _ G H hG hH
  obtain ⟨G', hGG', hG'dom, hG'crit⟩ := hcrit G
  obtain ⟨H', hHH', hH'dom, hH'crit⟩ := hcrit H
  have hbox : (G' □ H').dominationNumber ≤ (G □ H).dominationNumber :=
    hmono G G' H H' hGG' hHH'
  rw [← hG'dom, ← hH'dom]
  rcases le_total G'.dominationNumber H'.dominationNumber with hle | hle
  · exact (h2 G' H' (hG'dom ▸ hG) hle hG'crit hH'crit).trans hbox
  · rw [mul_comm]
    exact ((h2 H' G' (hH'dom ▸ hH) hle hH'crit hG'crit).trans
      (OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1.dominationNumber_boxProd_comm_le G' H')).trans
      hbox

end OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1
