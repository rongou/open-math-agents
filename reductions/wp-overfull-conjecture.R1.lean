import OMAStatements.S_wp_overfull_conjecture

/-!
Split the Chetwynd-Hilton Overfull Conjecture (1986) into the open forward direction
(Class 2 with Δ(G) > |V|/3 implies existence of a max-degree overfull subgraph) and
the elementary reverse direction (existence of such an overfull subgraph implies Class 2).
-/

namespace OMA.R_wp_overfull_conjecture_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
    OMA.S_wp_overfull_conjecture.IsClassTwo G →
    ∃ S : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull S ∧
      OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
    (∃ S : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull S ∧
      OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree) →
    OMA.S_wp_overfull_conjecture.IsClassTwo G

theorem main : H1 → H2 → type_of% @OMA.S_wp_overfull_conjecture.main := by
  intro h1 h2 V _ G _ hdeg
  exact ⟨h1 V G hdeg, h2 V G hdeg⟩

end OMA.R_wp_overfull_conjecture_R1
