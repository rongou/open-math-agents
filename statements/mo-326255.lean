import Mathlib
/-! # About Pogorelov-Nadirashvili-Yuan's local isometric embedding counterexample
https://mathoverflow.net/questions/326255

Rectangle estimate, in coordinates with the tangent plane along the base subtracted.
-/
namespace OMA.S_mo_326255
open Set

theorem main : ∀ (h : ℝ → ℝ → ℝ) (c b m M : ℝ), 0 < c → 0 < b →
  (∀ x ∈ Icc (-c) c, h x 0 = 0 ∧ deriv (h x) 0 = 0) →
  (∀ x ∈ Icc (-c) c, ∀ y ∈ Icc 0 b, DifferentiableAt ℝ (h x) y ∧
    DifferentiableAt ℝ (deriv (h x)) y ∧ m ≤ deriv (deriv (h x)) y ∧ deriv (deriv (h x)) y ≤ M) →
  (∀ x ∈ Icc (-c) c, DifferentiableAt ℝ (fun z => h z b) x ∧ DifferentiableAt ℝ (deriv (fun z => h z b)) x) →
  ∃ x ∈ Icc (-c) c, deriv (deriv (fun z => h z b)) x ≤ (M-m)*b^2/c^2 := by sorry
end OMA.S_mo_326255
