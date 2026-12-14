import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1
import Mathlib

/-!
# Order floor for the equality-density {3,4}-degree step (Erdos Problem 64)

Step Erdos64.erdos_64.R2.H2.R1.H1.R1.H1 concerns connected graphs on `Fin n` with every degree 3 or 4, exactly two
thirds of the vertices of degree 3, codegree at most one (no 4-cycle), no 8-cycle and further structure, with `15 ≤ n`
and `3 ∣ n`. Such a graph has minimum degree 3 and (as `n > 0`) a vertex of degree 4. An exhaustive nauty-geng
enumeration of connected C4-free graphs of minimum degree at least 3 (geng -c -f -d3) finds 2, 9, 49, 503, 6023, 91433
and 1655390 graphs with a vertex of degree at least 4 on 10, ..., 16 vertices, and every one contains an 8-cycle. So the
step has no instance on at most 16 vertices.

1. H1 (small orders): every connected graph on `Fin n` with all degrees 3 or 4, two thirds of them 3, codegree at most
   one, with `n ≤ 16`, contains an 8-cycle.
2. H2 (the core): the step with its order floor raised from 15 to 17.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

/-- Small orders of the {3,4}-degree equality-density class contain an 8-cycle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    2 * n = 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ x, G.degree x = 3 ∨ G.degree x = 4) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    n ≤ 16 → cycleGraph 8 ⊑ G

/-- The step on at least 17 vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    17 ≤ n →
    3 ∣ n →
    2 * n = 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ x, G.degree x = 3 ∨ G.degree x = 4) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ y, G.degree y = 3 → ((G.neighborFinset y).filter (fun z => G.degree z = 3)).card = 1) →
    (∀ a, G.degree a = 3 →
      ∃ b v, G.degree b = 3 ∧ G.degree v = 4 ∧ G.Adj a b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    (∀ v, G.degree v = 4 → ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      ∀ c d, G.Adj v c → G.Adj v d → G.Adj c d → (c = a ∧ d = b) ∨ (c = b ∧ d = a)) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 n G _ hc h15 h3 hden hdeg hadj hy hA hcd h8 hC hm hv4
  by_cases hs : n ≤ 16
  · exact absurd (h1 n G hc hden hdeg hcd hs) h8
  · exact h2 n G hc (by omega) h3 hden hdeg hadj hy hA hcd h8 hC hm hv4

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1
