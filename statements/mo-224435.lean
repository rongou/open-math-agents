import Mathlib

/-!
# The endpoint dual of the first-order Sobolev space

MathOverflow question 224435, https://mathoverflow.net/questions/224435.
The proposed endpoint identification would represent every continuous functional on
the closure of smooth compactly supported functions in the first-order supremum norm
by an integrable function plus the distributional derivative of an integrable
function. Here the domain is the real line, with the Sobolev closure modeled by the
closed graph of test functions and their first derivatives in the product supremum norm.
For these continuous test functions the supremum and essential supremum norms agree.
-/

namespace OMA.S_mo_224435

open MeasureTheory
open scoped Distributions

abbrev Tests := 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)
abbrev Bounded := BoundedContinuousFunction ℝ ℝ

noncomputable def jet : Tests →L[ℝ] (Bounded × Bounded) :=
  (TestFunction.toBoundedContinuousFunctionCLM ℝ).prod
    ((TestFunction.toBoundedContinuousFunctionCLM ℝ).comp
      (TestFunction.lineDerivCLM ℝ (1 : ℝ) : Tests →L[ℝ] Tests))

noncomputable def W0 : Submodule ℝ (Bounded × Bounded) :=
  jet.toLinearMap.range.topologicalClosure

noncomputable def testInW0 (φ : Tests) : W0 :=
  ⟨jet φ, Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩

theorem main :
    ∀ T : W0 →L[ℝ] ℝ, ∃ f g : ℝ → ℝ, Integrable f ∧ Integrable g ∧
      ∀ φ : Tests, T (testInW0 φ) = (∫ x, f x * φ x) - ∫ x, g x * deriv φ x := by
  sorry

end OMA.S_mo_224435
