import Mathlib
/-! # Inflating/Deflating diffeomorphism
https://mathoverflow.net/questions/41062 -/
namespace OMA.S_mo_41062
open MeasureTheory Filter Set
open scoped Topology
/-- A smooth real flow on the noncompact line with its standard volume form dx. -/
theorem main : ∃ F : ℝ → ℝ → ℝ,
  ContDiff ℝ ⊤ (fun p : ℝ × ℝ => F p.1 p.2) ∧
  (∀ x, F 0 x = x) ∧ (∀ s t x, F (s+t) x = F s (F t x)) ∧
  ∀ x : ℝ, ∀ r : ℝ, 0 < r →
    Tendsto (fun n : ℕ => volume ((F 1)^[n] '' Metric.ball x r)) atTop (𝓝 (volume (univ : Set ℝ))) ∧
    Tendsto (fun n : ℕ => volume ((F (-1))^[n] '' Metric.ball x r)) atTop (𝓝 0) := by sorry
end OMA.S_mo_41062
