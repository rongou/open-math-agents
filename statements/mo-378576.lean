import Mathlib

/-! Equivariant Morse theory for non-compact Lie groups
https://mathoverflow.net/questions/378576 -/
namespace OMA.S_mo_378576
/-- The smooth action by horizontal translations. -/
def translate (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (t + p.1, p.2)
/-- The Hessian radical at every critical point is the orbit tangent line. -/
def OrbitMorse (f : (ℝ × ℝ) → ℝ) : Prop :=
  ∀ p, fderiv ℝ f p = 0 →
    ∀ v : ℝ × ℝ, (∀ w : ℝ × ℝ, fderiv ℝ (fderiv ℝ f) p v w = 0) ↔ v.2 = 0
/-- Counterexample to strong Whitney density for a proper noncompact action:
a positive continuous pointwise tolerance excludes every invariant orbit-Morse
function from a neighborhood of the smooth invariant zero function. -/
theorem main :
    IsProperMap (fun q : ℝ × (ℝ × ℝ) => (translate q.1 q.2, q.2)) ∧
    ∃ ε : (ℝ × ℝ) → ℝ, Continuous ε ∧ (∀ p, 0 < ε p) ∧
      ¬ ∃ f : (ℝ × ℝ) → ℝ, ContDiff ℝ ⊤ f ∧
        (∀ t p, f (translate t p) = f p) ∧ OrbitMorse f ∧
        (∀ p, |f p| < ε p) := by sorry
end OMA.S_mo_378576
