import Mathlib
/-! # Cell decomposition for a variety not necessarily complete?
https://mathoverflow.net/questions/93229

Counterexample: the smooth affine plane with the diagonal weights (1,-1).
The two signs are parametrized by the action and its inverse. Orbit extensions
on the affine line into the plane are pairs of coordinate polynomials.
-/
namespace OMA.S_mo_93229
abbrev Plane := ℂ × ℂ
def act (t : ℂˣ) (p : Plane) : Plane := ((t : ℂ) * p.1, (↑t⁻¹ : ℂ) * p.2)
def fixed : Set Plane := {p | ∀ t, act t p = p}
def basin (neg : Bool) (q : Plane) : Set Plane := {p | ∃ f g : Polynomial ℂ,
  (f.eval 0, g.eval 0) = q ∧ ∀ t : ℂˣ, (f.eval (t : ℂ), g.eval (t : ℂ)) = act (if neg then t⁻¹ else t) p}
theorem main : (∀ p, act 1 p = p) ∧ (∀ s t p, act (s*t) p = act s (act t p)) ∧
  fixed = {(0,0)} ∧ ∀ neg, (⋃ q ∈ fixed, basin neg q) ≠ Set.univ := by sorry
end OMA.S_mo_93229
