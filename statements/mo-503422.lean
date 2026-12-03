import Mathlib

/-!
# Transferring the Wiener–Wintner convergence through ergodic decomposition

Source: https://mathoverflow.net/questions/503422

The question asks whether simultaneous convergence of the Wiener–Wintner
averages on almost every ergodic component implies simultaneous convergence
almost everywhere for the original system, by using its ergodic decomposition.

Formalization notes:
* The probability kernel `κ` gives the ergodic component laws. The equality
  `κ ∘ₘ μ = μ` states the decomposition formula for the original measure.
* `ConvergesForEveryPhase` uses all complex numbers of norm one to represent
  the phases `e(α)` on the circle, with positive time indices 1 through N.
* The componentwise hypothesis places the phase quantifier inside both
  almost-everywhere quantifiers, so a single exceptional set is used for
  every phase within each component. The conclusion has the same simultaneous
  quantifier ordering for the original measure.
* The source asks about transferring the ergodic result. Accordingly the
  convergence on the ergodic components is the hypothesis of the implication.
  A disproof would give a decomposition on which this transfer fails.
-/

namespace OMA.S_mo_503422

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

def ConvergesForEveryPhase {X : Type*} (T : X → X) (f : X → ℂ) (x : X) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∃ l : ℂ,
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, f (T^[n + 1] x) * z ^ (n + 1)) atTop (𝓝 l)

theorem main : ∀ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (f : X → ℂ)
    (κ : Kernel X X) [IsMarkovKernel κ]
    (_ : MeasurePreserving T μ μ) (_ : Integrable f μ),
    κ ∘ₘ μ = μ → (∀ᵐ x ∂μ, Ergodic T (κ x)) →
    (∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, ConvergesForEveryPhase T f y) →
    ∀ᵐ x ∂μ, ConvergesForEveryPhase T f x := by
  sorry

end OMA.S_mo_503422
