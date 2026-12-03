import Mathlib

/-!
# Dense graphs without large regular subgraphs

Naysh, MathOverflow 455928, https://mathoverflow.net/questions/455928.
Answer to the sparsity question: `K_{m,km}` has `km²` edges but no positive-degree
regular subgraph on more than `2m` vertices. Taking fixed `k` with `2/(1+k)<δ`
works for every fixed positive density threshold `δ`. Vertices in the two parts
are disjoint copies; each unordered bipartite edge has a unique ordered encoding
(left endpoint, right endpoint). An arbitrary edge subset, not necessarily an
induced subgraph, is allowed. For positive regular degree its vertex set is exactly
the set of endpoints.
-/

namespace OMA.S_mo_455928

abbrev Edges (m k : ℕ) := Finset (Fin m × Fin (k*m))

def leftDeg {m k : ℕ} (s : Edges m k) (i : Fin m) :=
  ((Finset.univ : Finset (Fin (k*m))).filter (fun j => (i,j) ∈ s)).card

def rightDeg {m k : ℕ} (s : Edges m k) (j : Fin (k*m)) :=
  ((Finset.univ : Finset (Fin m)).filter (fun i => (i,j) ∈ s)).card

theorem main : ∀ m k r : ℕ, 0 < r →
    (Finset.univ : Edges m k).card = k*m^2 ∧
    ∀ s : Edges m k,
      (∀ i, leftDeg s i = 0 ∨ leftDeg s i = r) →
      (∀ j, rightDeg s j = 0 ∨ rightDeg s j = r) →
      (Finset.univ.filter (fun i => 0 < leftDeg s i)).card +
        (Finset.univ.filter (fun j => 0 < rightDeg s j)).card ≤ 2*m := by
  sorry

end OMA.S_mo_455928
