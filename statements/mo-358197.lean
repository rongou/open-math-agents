import Mathlib
/-! # Diffeomorphisms fixing origin and boundary
https://mathoverflow.net/questions/358197

The pullback on smooth scalar observables must be bijective and act as identity on their traces on the marked locus.
-/
namespace OMA.S_mo_358197
open scoped ContDiff
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev D (n : ℕ) := Metric.closedBall (0 : E n) 1
theorem main : ∀ (n : ℕ), 0 < n → ∀ (f : E n → E n), Set.MapsTo f (D n) (D n) →
  ContDiffOn ℝ ∞ f (D n) →
  (((∀ x : E n, x = 0 ∨ ‖x‖ = 1 → f x = x) ∧ ∃ g : E n → E n, Set.MapsTo g (D n) (D n) ∧ ContDiffOn ℝ ∞ g (D n) ∧
    Set.LeftInvOn g f (D n) ∧ Set.RightInvOn g f (D n)) ↔
   ((∀ u : E n → ℝ, ContDiffOn ℝ ∞ u (D n) → ∀ x : E n, x = 0 ∨ ‖x‖ = 1 → u (f x) = u x) ∧
    (∀ u v : E n → ℝ, ContDiffOn ℝ ∞ u (D n) → ContDiffOn ℝ ∞ v (D n) →
       Set.EqOn (u ∘ f) (v ∘ f) (D n) → Set.EqOn u v (D n)) ∧
    (∀ u : E n → ℝ, ContDiffOn ℝ ∞ u (D n) → ∃ v : E n → ℝ,
       ContDiffOn ℝ ∞ v (D n) ∧ Set.EqOn (v ∘ f) u (D n)))) := by sorry
end OMA.S_mo_358197
