import Mathlib

/-!
# Tychonoff nonuniqueness for the spatial fractional heat equation

Source: https://mathoverflow.net/questions/503995

For each order strictly between one and two, the question asks for a nonzero
classical solution on the line with zero initial data. Here the spatial operator
is the symmetric singular integral, with absolute integrability of the second
difference against its kernel at each positive time. Its positive normalization
is absorbed by rescaling time.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_503995

open MeasureTheory

/-- Symmetric difference kernel for the one-dimensional operator of order `α`. -/
noncomputable def fractionalKernel (α : ℝ) (v : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + α)

/-- A signed classical solution with zero initial data and a nonzero positive-time value. -/
theorem main :
    ∀ α : ℝ, 1 < α → α < 2 →
      ∃ u : ℝ → ℝ → ℝ,
        ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2)
          (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ∧
        (∀ x, u 0 x = 0) ∧
        (∃ t > 0, ∃ x, u t x ≠ 0) ∧
        ∀ t > 0, ∀ x,
          Integrable (fractionalKernel α (u t) x) ∧
          deriv (fun s => u s x) t + (∫ h, fractionalKernel α (u t) x h) = 0 := by
  sorry

end OMA.S_mo_503995
