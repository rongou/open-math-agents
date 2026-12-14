import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Logical axioms used in the construction of counterexamples to ISP

Source: https://mathoverflow.net/questions/365481
Credit: @yhay81

The question asks about the logical axioms behind counterexamples to the Invariant
Subspace Problem (ISP), and Comment [3] notes that the ISP is only interesting for
*separable* Banach spaces: on any non-separable normed space `E` over `ℂ`, every
bounded linear operator `T : E →L[ℂ] E` trivially admits a nontrivial proper closed
`T`-invariant subspace (namely the closed linear span of the orbit `{Tⁿ x₀ | n ∈ ℕ}`
of any nonzero vector `x₀ ∈ E`, which is separable and therefore strictly contained in `E`).

We formalize this theorem for all non-separable complex normed spaces `E` and all
continuous linear operators `T : E →L[ℂ] E`.
-/

namespace OMA.S_mo_365481

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E],
      ¬ TopologicalSpace.SeparableSpace E →
      ∀ (T : E →L[ℂ] E),
        ∃ V : Submodule ℂ E,
          IsClosed (V : Set E) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V := by
  sorry

end OMA.S_mo_365481
