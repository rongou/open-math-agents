import Mathlib

/-!
# Computational complexity of exact computation of the doubling dimension

Source: https://mathoverflow.net/questions/461420
Credit: @marcusbuffett

Reduce Dominating Set to the doubling constant, which determines the
doubling dimension. For a graph on n vertices, take n + 1 disjoint
copies, put distance 1 on edges, and distance 2 between other distinct
points. This uses n(n + 1) points and a distance matrix computable by
adjacency lookups. Use closed balls throughout.
-/

namespace OMA.S_mo_461420

abbrev Copies (V : Type*) [Fintype V] := Fin (Fintype.card V + 1) × V

def metricTable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : Copies V) : ℕ :=
  if x = y then 0 else if x.1 = y.1 ∧ G.Adj x.2 y.2 then 1 else 2

def doublesAtMost {X : Type*} (d : X → X → ℕ) (k : ℕ) : Prop :=
  ∀ (c : X) (r : ℝ), 0 ≤ r → ∃ centers : Finset X, centers.card ≤ k ∧
    ∀ x, (d c x : ℝ) ≤ r → ∃ y ∈ centers, (d y x : ℝ) ≤ r / 2

def dominates {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ x, ∃ y ∈ D, y = x ∨ G.Adj y x

theorem main : ∀ (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    let d := metricTable G
    (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧
    (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ k, doublesAtMost d ((Fintype.card V + 1) * k) ↔
      ∃ D : Finset V, D.card ≤ k ∧ dominates G D) := by
  sorry

end OMA.S_mo_461420
