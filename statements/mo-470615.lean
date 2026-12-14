import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Excising the trace of a \(\mathrm{II}_1\)-factor

Source: https://mathoverflow.net/questions/470615

A factor is represented by a concrete von Neumann algebra with scalar center.
For type \(\mathrm{II}_1\) we require diffuseness and equip the factor with its
faithful normal tracial state. Normality is expressed by preservation of
suprema of nonempty upward-directed sets of positive operators. The operator
order is expressed by the C-star algebra spectral order.

The finite-set formulation of excision is equivalent to the net formulation.
Order the pairs of finite sets and positive tolerances by enlarging the set
and decreasing the tolerance. The projections in the net are required to be
nonzero, as in projection excision.
-/

namespace OMA.S_mo_470615

open scoped CStarAlgebra ComplexOrder

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The usual order on bounded operators, expressed through the spectrum. -/
noncomputable scoped instance operatorOrder : PartialOrder (H →L[ℂ] H) :=
  CStarAlgebra.spectralOrder _

/-- The center consists of scalar multiples of the identity. -/
def HasScalarCenter (M : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ M, (∀ y ∈ M, Commute x y) → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)

/-- Every nonzero projection has a nonzero proper subprojection. -/
def HasNoMinimalProjections (M : VonNeumannAlgebra H) : Prop :=
  ∀ p ∈ M, IsStarProjection p → p ≠ 0 →
    ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ q ≠ p ∧ q * p = q

/-- The conditions on the trace of the factor. -/
structure IsFaithfulNormalTracialState (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →L[ℂ] ℂ) : Prop where
  normalized : τ 1 = 1
  positive : ∀ x : M.toStarSubalgebra, 0 ≤ (x : H →L[ℂ] H) → 0 ≤ τ x
  faithful : ∀ x : M.toStarSubalgebra, 0 ≤ (x : H →L[ℂ] H) → τ x = 0 → x = 0
  tracial : ∀ x y, τ (x * y) = τ (y * x)
  normal : ∀ (s : Set M.toStarSubalgebra) (x : M.toStarSubalgebra),
    s.Nonempty → DirectedOn (fun a b : M.toStarSubalgebra => (a : H →L[ℂ] H) ≤ (b : H →L[ℂ] H)) s →
    (∀ a ∈ s, 0 ≤ (a : H →L[ℂ] H)) →
    IsLUB (((↑) : M.toStarSubalgebra → H →L[ℂ] H) '' s) (x : H →L[ℂ] H) →
    IsLUB ((fun y => (τ y).re) '' s) (τ x).re

theorem main :
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →L[ℂ] ℂ),
      HasScalarCenter M → HasNoMinimalProjections M → IsFaithfulNormalTracialState M τ →
      ∀ (F : Finset M.toStarSubalgebra) (ε : ℝ), 0 < ε →
        ∃ e : M.toStarSubalgebra, IsStarProjection e ∧ e ≠ 0 ∧
          ∀ a ∈ F, ‖e * a * e - τ a • e‖ < ε := by sorry

end OMA.S_mo_470615
