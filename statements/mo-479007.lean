import Mathlib
/-! # Is the Pythagorean exponent the degree of the algebraic closure?
https://mathoverflow.net/questions/479007

Counterexample on the plane over the 3-adic field with its normalized absolute value.
-/
namespace OMA.S_mo_479007
abbrev K := ℚ_[3]
abbrev V := K × K
noncomputable def length (p : ℕ) (v : V) : ℝ := (‖v.1‖ ^ p + ‖v.2‖ ^ p) ^ (1 / (p : ℝ))
def TransitiveSphere (p : ℕ) : Prop := ∀ x y : V, length p x = 1 → length p y = 1 → ∃ g : V ≃ₗ[K] V, (∀ v, length p (g v) = length p v) ∧ g x = y
 theorem main : TransitiveSphere 1 ∧ TransitiveSphere 2 := by sorry
end OMA.S_mo_479007
