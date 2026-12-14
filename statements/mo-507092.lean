import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Closed infinite-dimensional subspaces of separable real Hilbert spaces are isomorphic to `ℓ²(ℕ, ℝ)`

Source: https://mathoverflow.net/questions/507092 (comment by Thomas Rot on the unanswered
question).

To analyze the Sobolev space $H^1(M, L)$ of a line bundle $L$ over a compact manifold $M$, the
comment outlines embedding it as a closed infinite-dimensional subspace of a separable Hilbert
space and deducing that it is separable and linearly isometrically isomorphic to $\ell^2(\mathbb{N})$.

Here `H` is a separable real Hilbert space (`[NormedAddCommGroup H] [InnerProductSpace ℝ H]
[CompleteSpace H] [TopologicalSpace.SeparableSpace H]`), `V : Submodule ℝ H` is a closed
infinite-dimensional subspace (`IsClosed (V : Set H)` and `¬ FiniteDimensional ℝ V`), and we
state that `V` is separable (`TopologicalSpace.SeparableSpace V`) and linearly isometrically
isomorphic to `lp (fun _ : ℕ => ℝ) 2` (`Nonempty (V ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2)`).

Credit: @yhay81

Not stated here: vector bundles $E \oplus L \cong \underline{\mathbb{R}^n}$, Sobolev spaces
$H^1(M, L)$, the spectral theorem for the connection Laplacian, or the homotopy equivalence
$(H^1(M, L) \setminus \{0\}) / \{\pm 1\} \simeq \mathbb{RP}^\infty$.
-/

namespace OMA.S_mo_507092

/-- Every closed infinite-dimensional subspace `V` of a separable real Hilbert space `H` is
separable and linearly isometrically isomorphic to `ℓ²(ℕ, ℝ)`. -/
theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (V : Submodule ℝ H),
      IsClosed (V : Set H) → ¬ FiniteDimensional ℝ V →
        TopologicalSpace.SeparableSpace V ∧ Nonempty (V ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2) := by
  sorry

end OMA.S_mo_507092
