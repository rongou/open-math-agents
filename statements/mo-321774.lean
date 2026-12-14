import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Ore degree-sum condition implies connectivity and common neighbors

Source: https://mathoverflow.net/questions/321774 (question body, Insight).

In discussing polynomial-time sufficient conditions for NP-complete graph properties, the
question cites Ore's condition (`deg u + deg v ≥ |V|` for non-adjacent `u ≠ v`) for
Hamiltonicity.

Here we formalize the elementary connectivity consequence of Ore's degree-sum bound: for any
finite simple graph `G` on `V` with `Fintype.card V ≥ 2`, if
`G.degree u + G.degree v ≥ Fintype.card V - 1` for every pair of distinct non-adjacent
vertices `u ≠ v`, then every pair of distinct non-adjacent vertices shares a common neighbor
(so `G` has diameter at most `2`) and `G` is connected.

Credit: @yhay81

Not stated here: Ore's full Hamiltonicity theorem, Chvátal-Erdős, Kőnig's edge-coloring
theorem, or the computational complexity question.
-/

open SimpleGraph

namespace OMA.S_mo_321774

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2 ≤ Fintype.card V →
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V - 1 ≤ G.degree u + G.degree v) →
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v) ∧
      G.Connected := by
  sorry

end OMA.S_mo_321774
