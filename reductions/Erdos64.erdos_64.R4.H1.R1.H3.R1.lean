import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1
import Mathlib

/-!
# Order floor for the cubic non-vertex-transitive C4-free C8-free step (Erdos Problem 64)

Step Erdos64.erdos_64.R4.H1.R1.H3 concerns connected cubic non-vertex-transitive C4-free C8-free graphs of even order at
least 12. An exhaustive nauty-geng enumeration of connected cubic C4-free graphs, triangles allowed (geng -c -f -d3 -D3),
finds 3, 8, 36, 269, 2761 and 36101 graphs on 10, 12, ..., 20 vertices (none below 10), and every one of them contains an
8-cycle. So the step has no instance on at most 20 vertices.

1. H1 (small orders): every connected cubic C4-free graph on at most 20 vertices contains an 8-cycle.
2. H2 (the core): the step with its order floor raised from 12 to 21.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H1_R1_H3_R1

open SimpleGraph Finset

/-- Connected cubic C4-free graphs on at most 20 vertices contain an 8-cycle. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ x, G.degree x = 3) → (¬ cycleGraph 4 ⊑ G) →
    Fintype.card V ≤ 20 → cycleGraph 8 ⊑ G

/-- The step on at least 21 vertices. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ x, G.degree x = 3) →
    (¬ ∀ x y, ∃ g : G ≃g G, g x = y) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    Even (Fintype.card V) →
    21 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H1_R1.H3 := by
  intro h1 h2 V G _ _ hc hd hnvt h4 h8 he h12 _
  by_cases hsmall : Fintype.card V ≤ 20
  · exact absurd (h1 V G hc hd h4 hsmall) h8
  · exact h2 V G hc hd hnvt h4 h8 he (by omega)

end OMA.R_Erdos64_erdos_64_R4_H1_R1_H3_R1
