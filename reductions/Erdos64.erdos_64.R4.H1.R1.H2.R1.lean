import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1
import Mathlib

/-!
# Order floor for the noncubic C4-free C8-free step (Erdos Problem 64)

Step Erdos64.erdos_64.R4.H1.R1.H2 concerns connected non-vertex-transitive C4-free C8-free graphs of minimum degree at
least 3 with a vertex of degree above 3 and further degree conditions, on at least 10 vertices. An exhaustive nauty-geng
enumeration of connected C4-free graphs of minimum degree at least 3 (geng -c -f -d3) finds 2, 9, 49, 503, 6023, 91433
and 1655390 graphs WITH A VERTEX OF DEGREE AT LEAST 4 on 10, 11, ..., 16 vertices (none below 10), and every one of them
contains an 8-cycle. So the step has no instance on at most 16 vertices.

1. H1 (small orders): every connected C4-free graph with minimum degree at least 3 and a vertex of degree above 3, on at
   most 16 vertices, contains an 8-cycle.
2. H2 (the core): the step with its order floor raised from 10 to 17.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1

open SimpleGraph Finset

/-- Connected C4-free graphs of minimum degree at least 3 with a vertex of degree above 3, on at most 16 vertices,
contain an 8-cycle. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ x, 3 ≤ G.degree x) → (∃ v, 3 < G.degree v) → (¬ cycleGraph 4 ⊑ G) →
    Fintype.card V ≤ 16 → cycleGraph 8 ⊑ G

/-- The step on at least 17 vertices. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ x, 3 ≤ G.degree x) →
    (∃ v, 3 < G.degree v) →
    (¬ ∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    2 * Fintype.card V < 3 * (Finset.univ.filter (fun x => G.degree x = 3)).card →
    (∀ v, 3 < G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V) →
    17 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H1_R1.H2 := by
  intro h1 h2 V G _ _ hc hmin hnc hnvt hadj hcub h4 h8 hdens hbound h10
  by_cases hs : Fintype.card V ≤ 16
  · exact absurd (h1 V G hc hmin hnc h4 hs) h8
  · exact h2 V G hc hmin hnc hnvt hadj hcub h4 h8 hdens hbound (by omega)

end OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1
