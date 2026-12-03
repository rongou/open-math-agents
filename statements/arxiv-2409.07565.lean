import Mathlib

/-!
# The critical exponent of the symmetric quartic two-matrix model

Source: https://arxiv.org/abs/2409.07565 (equation (7) and Conjecture 2).

In the case `(g, α, β) = (g, g, g)`, the orthogonal change of matrix variables
`X = (A+B)/√2`, `Y = (A-B)/√2` splits the action into two independent
quartic one-matrix actions of coupling `2g`. The trace identity below states
this for any real algebra with cyclic trace. The transformation preserves the
Gaussian measure, hence also the formal expansion about the Gaussian model.

Section 3 gives the one-matrix second moment as `(4a-a²)/3`, where
`a = 2/(1+√(1+12g))` at coupling `g`. At coupling `2g` it gives the second
moment of either rotated matrix, and of `A` by symmetry. The first moment
is zero. The free-energy derivative is `(m₂-1)/(2g)` by §4.1.2, with its
removable singularity filled in below. Thus the first critical point is at
`-1/24`. A nonzero square-root term in this derivative would give the
conjectured string susceptibility exponent `1/2`. The actual first
noninteger power is `3/2`, yielding `-1/2`.
-/

namespace OMA.S_arxiv_2409_07565

open Filter
open scoped Topology

/-- The single-matrix action in Section 3, with coupling `c`. -/
noncomputable def singleAction {R : Type*} [Ring R] [Algebra ℝ R]
    (tr : R →ₗ[ℝ] ℝ) (c : ℝ) (X : R) : ℝ :=
  tr (X ^ 2) / 2 + c / 4 * tr (X ^ 4)

/-- The action of equation (7) on the diagonal `α = β = g`. -/
noncomputable def doubleAction {R : Type*} [Ring R] [Algebra ℝ R]
    (tr : R →ₗ[ℝ] ℝ) (g : ℝ) (A B : R) : ℝ :=
  tr (A ^ 2 + B ^ 2) / 2 + g / 4 * tr (A ^ 4 + B ^ 4) +
    g / 2 * tr (A * B * A * B) + g * tr (A ^ 2 * B ^ 2)

noncomputable def critical : ℝ := -1 / 24

noncomputable def secondMoment (g : ℝ) : ℝ :=
  let a := 2 / (1 + Real.sqrt (1 + 24 * g))
  (4 * a - a ^ 2) / 3

/-- The first derivative of the planar free energy on the Gaussian branch. -/
noncomputable def freeEnergyDerivative (g : ℝ) : ℝ :=
  let s := Real.sqrt (1 + 24 * g)
  (-4 * (1 + 3 * s)) / (1 + s) ^ 3

theorem main :
    (∀ {R : Type} [Ring R] [Algebra ℝ R] (tr : R →ₗ[ℝ] ℝ),
      (∀ U V, tr (U * V) = tr (V * U)) → ∀ (g : ℝ) (A B : R),
      doubleAction tr g A B =
        singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
        singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B))) ∧
    (∀ g, critical < g → g ≠ 0 →
      freeEnergyDerivative g = (secondMoment g - 1) / (2 * g)) ∧
    (∀ c d : ℝ, Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) - c) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 d) → c = -4 ∧ d = 0) ∧
    Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4 - 288 * h) /
        (h * Real.sqrt h))
      (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by sorry

end OMA.S_arxiv_2409_07565
