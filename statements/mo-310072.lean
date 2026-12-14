import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Edge count and Euler characteristic of `(g, b)`-trivalent graphs

Source: https://mathoverflow.net/questions/310072 (question body).
Credit: @yhay81

The question considers trivalent graphs with `b` univalent (boundary) vertices and genus `g`
(having `2g - 2 + b` trivalent vertices and `b` univalent vertices).

We formalize the combinatorial vertex-count, edge-count, and Euler-characteristic formulas
for any finite simple graph `G` on `V` whose vertices all have degree `3` or `1`, with
`2g + b - 2` vertices of degree `3` and `b` vertices of degree `1` (`2 ≤ 2 * g + b`):
1. `Fintype.card V = 2 * g + 2 * b - 2`;
2. `G.edgeFinset.card = 3 * g + 2 * b - 3`;
3. `(Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) = 1 - (g : ℤ)`.

Not stated here: IH-moves, the 1-dimensional CW complex on `G_{g,b}`, or 2-cells making it
simply connected.
-/

namespace OMA.S_mo_310072

/-- For any finite simple graph `G` with `2g + b - 2` vertices of degree `3`, `b` vertices
of degree `1`, and no vertices of any other degree (`2 ≤ 2 * g + b`), we have
`|V| = 2g + 2b - 2`, `|E| = 3g + 2b - 3`, and `|V| - |E| = 1 - g`. -/
theorem main :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (g b : ℕ), 2 ≤ 2 * g + b →
      (∀ v : V, G.degree v = 3 ∨ G.degree v = 1) →
      (Finset.univ.filter (fun v : V => G.degree v = 3)).card = 2 * g + b - 2 →
      (Finset.univ.filter (fun v : V => G.degree v = 1)).card = b →
      Fintype.card V = 2 * g + 2 * b - 2 ∧
      G.edgeFinset.card = 3 * g + 2 * b - 3 ∧
      (Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) = 1 - (g : ℤ) := by
  sorry

end OMA.S_mo_310072
