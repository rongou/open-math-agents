import Mathlib

/-!
# Flat contravariant connections and local parallel coframes

Source: https://mathoverflow.net/questions/106922
Credit: @futurum-dev

Does a flat contravariant connection on a Poisson manifold admit a local
parallel coframe around each regular point? The answer is no. We exhibit a
counterexample on the real line with the zero Poisson bivector. Its rank is
constantly zero, so every point is regular.

In the global coframe dx, one-forms on an open set U are represented by
coefficients smooth on U. Values of a coefficient outside U are immaterial.
For the zero bivector the anchor and the cotangent bracket vanish identically.
The contravariant connection is therefore linear over smooth functions in
both slots. It is specified by the smooth coefficient Γ of D_dx dx.
-/

namespace OMA.S_mo_106922

open scoped ContDiff

/-- Coefficient of D_(a dx) (b dx) on the real line with zero Poisson tensor. -/
def connection (Γ a b : ℝ → ℝ) : ℝ → ℝ := fun x => Γ x * a x * b x

/-- Vanishing of the curvature on local one-forms. The bracket term is zero. -/
def Flat (Γ : ℝ → ℝ) : Prop :=
  ∀ (U : Set ℝ), IsOpen U → ∀ (a b s : ℝ → ℝ),
    ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b U → ContDiffOn ℝ ∞ s U →
    Set.EqOn (connection Γ a (connection Γ b s)) (connection Γ b (connection Γ a s)) U

/-- On a line, a coframe is a nowhere vanishing one-form; it is parallel if
its covariant derivative in every cotangent direction vanishes. -/
def HasLocalParallelCoframe (Γ : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ (U : Set ℝ), IsOpen U ∧ p ∈ U ∧ ∃ s : ℝ → ℝ,
    ContDiffOn ℝ ∞ s U ∧ (∀ x ∈ U, s x ≠ 0) ∧
    ∀ a : ℝ → ℝ, ContDiffOn ℝ ∞ a U → ∀ x ∈ U, connection Γ a s x = 0

/-- A flat contravariant connection with no local parallel coframe at any
point of this regular Poisson manifold. -/
theorem main : ∃ Γ : ℝ → ℝ, ContDiff ℝ ∞ Γ ∧ Flat Γ ∧
    ∀ p : ℝ, ¬ HasLocalParallelCoframe Γ p := by
  sorry

end OMA.S_mo_106922
