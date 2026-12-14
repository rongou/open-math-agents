import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic

/-! Source: https://mathoverflow.net/questions/376513 -/

namespace OMA.S_mo_376513

open MeasureTheory

/-- The logarithmic form of the characteristic-function formula uses the
continuous logarithm normalized at zero. It is defined exactly for nonvanishing
characteristic functions, and equality to that logarithm is equivalent to the
exponentiated formula for any continuous exponent normalized at zero. -/
theorem main :
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ t : ℝ, charFun μ t ≠ 0) ↔
        ∃! ψ : C(ℝ, ℂ), ψ 0 = 0 ∧ Complex.exp ∘ ψ = charFun μ) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (ψ : C(ℝ, ℂ)), ψ 0 = 0 →
      (Complex.exp ∘ ψ = charFun μ ↔
        ∃! χ : C(ℝ, ℂ), (χ 0 = 0 ∧ Complex.exp ∘ χ = charFun μ) ∧ χ = ψ)) ∧
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ t : ℝ, charFun μ t = 0) := by sorry

end OMA.S_mo_376513
