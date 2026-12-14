import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# What are the best bounds to date on the maximum girth of a cubic graph?

Source: https://mathoverflow.net/questions/141883 (question body).
Conventions: A finite `k`-regular graph on `n` vertices is modeled as a `SimpleGraph V` on a
nonempty finite type `V` with `G.IsRegularOfDegree k`, and its girth is `G.egirth : ℕ∞`.
The Moore counting bound stated here is: if `G` has girth at least `2 * r + 1`, then
`1 + ∑ d ∈ Finset.range r, k * (k - 1) ^ d ≤ Fintype.card V` (which gives the `2 log_{k-1} n`
upper bound on the girth mentioned in the question).
Credit: @yhay81

Not stated here: the open question of improving the asymptotic constants `4/3` and `2`, and the
Lubotzky–Phillips–Sarnak lower bound construction.
-/

namespace OMA.S_mo_141883

/-- Moore lower bound: a finite `k`-regular simple graph on a nonempty vertex set with extended
girth at least `2 * r + 1` has at least `1 + ∑ d ∈ Finset.range r, k * (k - 1) ^ d` vertices. -/
theorem main :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k r : ℕ), G.IsRegularOfDegree k → ((2 * r + 1 : ℕ) : ℕ∞) ≤ G.egirth →
      1 + ∑ d ∈ Finset.range r, k * (k - 1) ^ d ≤ Fintype.card V := by
  sorry

end OMA.S_mo_141883
