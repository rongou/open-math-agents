import Mathlib
/-! # Finiteness of degree-zero divisor classes (smooth curve case)
https://mathoverflow.net/questions/296365

Use the divisor description of a smooth projective curve. The two curve inputs are finiteness of closed points of bounded degree and the Riemann–Roch inequality in its effective-representative form. -/
namespace OMA.S_mo_296365
open scoped BigOperators
noncomputable def degree {P : Type*} (d : P → ℕ) (D : P →₀ ℤ) : ℤ := D.sum (fun p n => n * d p)
theorem main : ∀ {P : Type*} [Nonempty P] (d : P → ℕ), (∀ p, 0 < d p) → (∀ n : ℕ, Set.Finite {p | d p ≤ n}) → ∀ (principal : AddSubgroup (P →₀ ℤ)) (g : ℕ), (∀ D, (g : ℤ) ≤ degree d D → ∃ E : P →₀ ℤ, (∀ p, 0 ≤ E p) ∧ degree d E = degree d D ∧ D - E ∈ principal) → Set.Finite ((fun D : P →₀ ℤ => QuotientAddGroup.mk' principal D) '' {D | degree d D = 0}) := by sorry
end OMA.S_mo_296365
