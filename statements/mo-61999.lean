import Mathlib

/-! # Iteration of a nonlinear map
Source: https://mathoverflow.net/questions/61999

A discrete variation-of-constants formula for arbitrary perturbations, and a stability criterion: a contracting linear part remains attracting if the perturbation is small relative to the distance from the origin.
-/
namespace OMA.S_mo_61999
open scoped BigOperators
abbrev E (n : ℕ) := Fin n → ℝ

theorem main : ∀ (n : ℕ) (T : E n →ₗ[ℝ] E n) (f : E n → E n) (x : E n),
  let S := fun y => T y + f y
  (∀ k : ℕ, S^[k] x = (T ^ k) x + ∑ i ∈ Finset.range k,
    (T ^ (k-1-i)) (f (S^[i] x))) ∧
  (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b < 1 →
    (∀ y, ‖T y‖ ≤ a * ‖y‖) → (∀ y, ‖f y‖ ≤ b * ‖y‖) →
    Filter.Tendsto (fun k : ℕ => S^[k] x) Filter.atTop (nhds 0)) := by sorry
end OMA.S_mo_61999
