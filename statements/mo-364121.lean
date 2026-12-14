import Mathlib

namespace OMA.S_mo_364121

open Classical

/-- Distance from a vertex `v` to an edge `e = {u, w}` in a simple graph `G`,
defined as `min (G.edist v u) (G.edist v w)`. -/
noncomputable def edgeDist {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (e : Sym2 (Fin n)) : ℕ∞ :=
  Sym2.lift ⟨fun u w => min (G.edist v u) (G.edist v w), fun _ _ => min_comm _ _⟩ e

/-- A vertex subset `W` distinguishes two edges `e₁` and `e₂` if some vertex in `W`
has different distances to `e₁` and `e₂`. -/
def distinguishes {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (e₁ e₂ : Sym2 (Fin n)) : Prop :=
  ∃ v ∈ W, edgeDist G v e₁ ≠ edgeDist G v e₂

/-- A vertex subset `W` is an edge-resolving set of `G` if it distinguishes every pair
of distinct edges of `G`. -/
def IsEdgeResolving {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : Prop :=
  ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, e₁ ≠ e₂ → distinguishes G W e₁ e₂

/-- Formalization of Lemma 2.2 from Zubrilina's paper on the edge metric dimension of
random graphs, as asked in MathOverflow 364121: for any fixed graph `G` on `n ≥ 1`
vertices with at most `n^2 * p` edges (`p > 0`), if for every pair of distinct edges
`e₁, e₂ ∈ E(G)` the fraction of `ω`-element vertex subsets `W` failing to distinguish
`e₁` and `e₂` is at most `1 / (n^4 * p^2)`, then `G` admits an edge-resolving set of
size `ω` (i.e., `edim(G) ≤ ω`). -/
theorem main :
    ∀ (n ω : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)),
      0 < n →
      ω ≤ n →
      0 < p →
      (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 * p →
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, e₁ ≠ e₂ →
        (((Finset.univ.powersetCard ω).filter (fun W => ¬ distinguishes G W e₁ e₂)).card : ℝ) /
          ((Finset.univ.powersetCard ω : Finset (Finset (Fin n))).card : ℝ) ≤
          1 / ((n : ℝ) ^ 4 * p ^ 2)) →
      ∃ W : Finset (Fin n), W.card = ω ∧ IsEdgeResolving G W := by
  sorry

end OMA.S_mo_364121
