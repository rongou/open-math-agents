import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1
import Mathlib

/-!
# Order floor for the girth-5 octagon-free cubic step of Erdos Problem 64

Step Erdos64.erdos_64.R2.H1.R1.H1.R1.H1 concerns connected cubic graphs on `Fin n` with no triangle, codegree at most
one (no 4-cycle), a 5-cycle with the stated neighbourhood structure, no 8-cycle, even order and `16 ≤ n`. Triangle-free
with codegree at most one means girth at least 5. An exhaustive nauty-geng enumeration of connected cubic graphs of
girth at least 5 (geng -c -t -f -d3 -D3) finds 1, 2, 9, 49, 455, 5783, 90938 and 1620479 graphs on 10, 12, ..., 24
vertices, and every one of them contains an 8-cycle. So the step has no instance on at most 24 vertices.

1. H1 (small orders): every connected cubic graph on `Fin n` with no triangle and codegree at most one, with `n ≤ 24`,
   contains an 8-cycle (the enumeration above).
2. H2 (the core): the step with its order floor raised from 16 to 25.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset

/-- Connected cubic graphs on `Fin n` with no triangle and codegree at most one, `n ≤ 24`, contain an 8-cycle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    n ≤ 24 → cycleGraph 8 ⊑ G

/-- The step on at least 25 vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    Even n →
    25 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 n G _ hc hd ht hcd h5 h8 hx hw he h16
  by_cases hs : n ≤ 24
  · exact absurd (h1 n G hc hd ht hcd hs) h8
  · exact h2 n G hc hd ht hcd h5 h8 hx hw he (by omega)

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R1
