import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities

namespace OMA.S_mo_388758

/-!
# Expansion in hypergraphs (MathOverflow 388758)

We formalize H. A. Helfgott's question on expansion in `d`-regular, `k`-uniform
hypergraphs, addressing both his proposed multilinear `ℓ₂`-norm expansion inequality
and the relation between spectral, mixing, and set-boundary notions of expansion:

1. **Graph case (`k = 2`) — exact spectral equivalence**: For a `d`-regular `2`-uniform
   hypergraph (a `d`-regular simple graph), Helfgott's `ε`-expander inequality with
   respect to the uniform probability `ℓ₂` norm is logically equivalent to the spectral
   operator-norm gap `‖A f‖₂ ≤ (1 - ε) d ‖f‖₂` on functions orthogonal to constants,
   which in particular bounds every nontrivial eigenvalue by `(1 - ε) d`.
2. **Failure of Helfgott's `ℓ₂` inequality for `k ≥ 3`**: For every `k ≥ 3` and `d ≥ 1`,
   once `|V| > max(6 k² d, 4 d² k^(k - 2))`, every `d`-regular `k`-uniform hypergraph
   admits a function `f : V → ℂ` orthogonal to constants whose hyperedge product sum
   strictly exceeds `(d / k) |V| |f|₂^k` (violating Helfgott's inequality for every
   `ε ≥ 0`).
3. **Sharp `ℓ_k` normalization**: By contrast, replacing the `ℓ₂` norm by the uniform
   probability `ℓ_k` norm yields the universal sharp upper bound
   `‖∑_{e ∈ E} ∏_{v ∈ e} f(v)‖ ≤ (d / k) |V| |f|_k^k`, attained by constant functions.
4. **1-skeleton spectral expansion, mixing, and set boundaries (`k ≥ 2`)**: A spectral
   gap of `1 - ε` for the `(k - 1) d`-regular 1-skeleton adjacency operator `adjOp E` on
   functions orthogonal to constants implies both a hypergraph Expander Mixing Lemma for
   co-occurring vertex pairs and a Cheeger-type edge-boundary lower bound for all vertex
   subsets `S ⊆ V`.
-/

/-- A `k`-uniform, `d`-regular hypergraph on a finite vertex type `V`, represented by its
finite set of hyperedges `E : Finset (Finset V)`. -/
def IsUniformRegular {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (k d : ℕ) : Prop :=
  (∀ e ∈ E, e.card = k) ∧ (∀ v : V, (E.filter (fun e => v ∈ e)).card = d)

/-- The `ℓ₂` norm of `f : V → ℂ` with respect to the uniform probability measure on `V`:
`|f|₂ = ((1 / |V|) ∑_{v ∈ V} ‖f(v)‖²)^(1/2)`. -/
noncomputable def probL2Norm {V : Type*} [Fintype V] (f : V → ℂ) : ℝ :=
  Real.sqrt ((∑ v : V, ‖f v‖ ^ 2) / (Fintype.card V : ℝ))

/-- The 1-skeleton (codegree) adjacency operator of a hypergraph `E`:
`(adjOp E f)(u) = ∑_{e ∈ E, u ∈ e} ∑_{v ∈ e \ {u}} f(v)`.
When `E` is `2`-uniform, this is the standard graph adjacency operator. -/
def adjOp {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (f : V → ℂ) (u : V) : ℂ :=
  ∑ e ∈ E.filter (fun e => u ∈ e), ∑ v ∈ e.erase u, f v

/-- The symmetrized bilinear edge form for a `2`-uniform hypergraph:
`bilinearEdgeForm E f₁ f₂ = (1 / 2) ∑_{e ∈ E} ∑_{u ∈ e} ∑_{v ∈ e \ {u}} f₁(u) f₂(v)`. -/
noncomputable def bilinearEdgeForm {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (f₁ f₂ : V → ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * ∑ e ∈ E, ∑ u ∈ e, ∑ v ∈ e.erase u, f₁ u * f₂ v

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 0 < Fintype.card V →
      ∀ (d : ℕ) (E : Finset (Finset V)), IsUniformRegular E 2 d → ∀ (ε : ℝ),
        ((∀ f₁ f₂ : V → ℂ, (∑ v : V, f₁ v = 0) → (∑ v : V, f₂ v = 0) →
            ‖bilinearEdgeForm E f₁ f₂‖ ≤
              (1 - ε) * ((d : ℝ) / 2) * (Fintype.card V : ℝ) *
                probL2Norm f₁ * probL2Norm f₂) ↔
          (∀ f : V → ℂ, (∑ v : V, f v = 0) →
            probL2Norm (adjOp E f) ≤ (1 - ε) * (d : ℝ) * probL2Norm f)) ∧
        ((∀ f : V → ℂ, (∑ v : V, f v = 0) →
            probL2Norm (adjOp E f) ≤ (1 - ε) * (d : ℝ) * probL2Norm f) →
          ∀ (lam : ℂ) (f : V → ℂ), (∃ v : V, f v ≠ 0) → (∑ v : V, f v = 0) →
            (∀ u : V, adjOp E f u = lam * f u) → ‖lam‖ ≤ (1 - ε) * (d : ℝ))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (k d : ℕ),
      3 ≤ k → 1 ≤ d →
      6 * k ^ 2 * d < Fintype.card V →
      4 * d ^ 2 * k ^ (k - 2) < Fintype.card V →
      ∀ (E : Finset (Finset V)), IsUniformRegular E k d →
        ∃ f : V → ℂ, (∑ v : V, f v = 0) ∧
          ((d : ℝ) / (k : ℝ)) * (Fintype.card V : ℝ) * (probL2Norm f) ^ k <
            ‖∑ e ∈ E, ∏ v ∈ e, f v‖) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V], 0 < Fintype.card V →
      ∀ (k d : ℕ), 1 ≤ k →
      ∀ (E : Finset (Finset V)), IsUniformRegular E k d →
        (∀ f : V → ℂ,
          ‖∑ e ∈ E, ∏ v ∈ e, f v‖ ≤
            ((d : ℝ) / (k : ℝ)) * (Fintype.card V : ℝ) *
              ((∑ v : V, ‖f v‖ ^ k) / (Fintype.card V : ℝ))) ∧
        (‖∑ e ∈ E, ∏ _v ∈ e, (1 : ℂ)‖ =
          ((d : ℝ) / (k : ℝ)) * (Fintype.card V : ℝ))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V], 0 < Fintype.card V →
      ∀ (k d : ℕ), 2 ≤ k →
      ∀ (E : Finset (Finset V)), IsUniformRegular E k d → ∀ (ε : ℝ),
        (∀ f : V → ℂ, (∑ v : V, f v = 0) →
          probL2Norm (adjOp E f) ≤
            (1 - ε) * ((k - 1 : ℕ) : ℝ) * (d : ℝ) * probL2Norm f) →
        (∀ S T : Finset V,
          |((∑ e ∈ E, ∑ u ∈ e ∩ S, ((e.erase u) ∩ T).card : ℕ) : ℝ) -
            (((k - 1 : ℕ) : ℝ) * (d : ℝ) / (Fintype.card V : ℝ)) *
              (S.card : ℝ) * (T.card : ℝ)| ≤
            (1 - ε) * ((k - 1 : ℕ) : ℝ) * (d : ℝ) *
              Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
                (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) *
                (1 - (T.card : ℝ) / (Fintype.card V : ℝ)))) ∧
        (∀ S : Finset V,
          ε * ((k - 1 : ℕ) : ℝ) * (d : ℝ) * (S.card : ℝ) *
            (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) ≤
            ∑ e ∈ E, ((e ∩ S).card : ℝ) * ((e \ S).card : ℝ))) := by
  sorry

end OMA.S_mo_388758
