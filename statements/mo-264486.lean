import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Inclusion chain C_c(X) ⊆ C_0(X) ⊆ C_b(X) and closed subalgebra property of C_0(X)

Source: https://mathoverflow.net/questions/264486 (question body:
"C_c(X) ⊆ C_0(X) ⊆ C_b(X) ⊆ C(X) ... under which ... C_0(X) ... is in turn
a closed subalgebra of C_b(X)").

For any topological space `X`, we define `C_0(X)` as the continuous functions
`f : X → ℝ` satisfying `Filter.Tendsto f (Filter.cocompact X) (nhds 0)`.
We prove:
1. Every continuous function `f : X → ℝ` with `HasCompactSupport f` vanishes at
   infinity (`C_c(X) ⊆ C_0(X)`);
2. Every continuous function `f : X → ℝ` vanishing at infinity is bounded
   (`∃ C, ∀ x, |f x| ≤ C`, i.e. `C_0(X) ⊆ C_b(X)`);
3. In `BoundedContinuousFunction X ℝ` with the supremum norm, the set
   `S := {f | Filter.Tendsto f (Filter.cocompact X) (nhds 0)}` is a closed
   non-unital subalgebra (closed under `0`, `+`, `*`, scalar multiplication, and
   topologically closed in the sup-norm topology).

Credit: @yhay81

Not stated: density of `C_c(X)` in `C_0(X)` for locally compact Hausdorff
spaces, vague convergence of Radon measures, or weak-* topologies on duals.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_264486

/-- The inclusion chain `C_c(X) ⊆ C_0(X) ⊆ C_b(X)` and the closed non-unital
subalgebra property of `C_0(X)` inside `BoundedContinuousFunction X ℝ`. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X],
      (∀ f : X → ℝ, Continuous f → HasCompactSupport f →
        Tendsto f (cocompact X) (𝓝 0)) ∧
      (∀ f : X → ℝ, Continuous f → Tendsto f (cocompact X) (𝓝 0) →
        ∃ C : ℝ, ∀ x : X, |f x| ≤ C) ∧
      (let S : Set (BoundedContinuousFunction X ℝ) :=
        {f | Tendsto f (cocompact X) (𝓝 0)}
       (0 : BoundedContinuousFunction X ℝ) ∈ S ∧
       (∀ f ∈ S, ∀ g ∈ S, f + g ∈ S) ∧
       (∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) ∧
       (∀ (c : ℝ), ∀ f ∈ S, c • f ∈ S) ∧
       IsClosed S) := by
  sorry

end OMA.S_mo_264486
