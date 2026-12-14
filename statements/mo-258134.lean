import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic

/-!
# Question on the differentiability of the solution mapping in the obstacle problem

Source: https://mathoverflow.net/questions/258134 (question body).
Credit: @yhay81

The question considers the obstacle problem, phrased as a variational inequality over a
convex subset `K` of a Hilbert space (specifically `K = {v ∈ H¹₀(Ω) : v ≥ φ}`), and denotes
the solution map by `u = σ(f)`. Implicit in defining the solution map `σ(f)` is that the
abstract obstacle variational inequality has at most one solution and is equivalent to
minimizing the quadratic energy functional over `K`.

We state this abstract characterization in any real inner product space `H` with a convex
subset `K ⊆ H` and data `f ∈ H`: an element `u ∈ K` satisfies the variational inequality
`∀ v ∈ K, ⟪u, v - u⟫_ℝ ≥ ⟪f, v - u⟫_ℝ` if and only if `u` minimizes
`J(v) = (1 / 2) * ‖v‖^2 - ⟪f, v⟫_ℝ` over `K`, and any two solutions in `K` are equal.
(The question writes `≤` in its informal display; we use the standard sign convention `≥`
matching energy minimization.)

Not stated here: the Fréchet or directional differentiability of the solution map `σ`
(which is the open reference request of the question).
-/

namespace OMA.S_mo_258134

open scoped RealInnerProductSpace

/-- The quadratic energy functional `J f v = (1/2) ‖v‖² - ⟪f, v⟫` of the abstract obstacle
problem. -/
noncomputable def energy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f v : H) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 - ⟪f, v⟫

/-- In any real inner product space `H` with convex `K ⊆ H` and `f ∈ H`, an element `u ∈ K`
solves the variational inequality iff it minimizes `energy f` on `K`, and the solution is
unique. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (K : Set H) (_ : Convex ℝ K) (f : H),
      (∀ u ∈ K,
        (∀ v ∈ K, ⟪f, v - u⟫ ≤ ⟪u, v - u⟫) ↔ (∀ v ∈ K, energy f u ≤ energy f v)) ∧
      (∀ u₁ ∈ K, ∀ u₂ ∈ K,
        (∀ v ∈ K, ⟪f, v - u₁⟫ ≤ ⟪u₁, v - u₁⟫) →
        (∀ v ∈ K, ⟪f, v - u₂⟫ ≤ ⟪u₂, v - u₂⟫) → u₁ = u₂) := by
  sorry

end OMA.S_mo_258134
