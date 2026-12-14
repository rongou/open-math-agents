import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Basic

/-! # Continuous functions from ℝ to a discrete topological space are constant
Source: https://mathoverflow.net/questions/426736 (question body)

For any discrete topological space `A`, every continuous function `f : ℝ → A` is
constant (`∀ x y : ℝ, f x = f y`).

Credit: @yhay81

This formalizes the classical topological analogue of Mike Shulman's axiom `ℝ♭`
recalled in the question body (that every continuous map from `ℝ` to a discrete space
is constant); it does not address the question's main problem on the discreteness of
the higher inductive-inductive Cauchy reals in constructive real-cohesive homotopy type
theory.
-/

namespace OMA.S_mo_426736

theorem main :
    ∀ (A : Type) [TopologicalSpace A] [DiscreteTopology A] (f : ℝ → A),
      Continuous f → ∀ x y : ℝ, f x = f y := by
  sorry

end OMA.S_mo_426736
