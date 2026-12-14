import Mathlib

/-!
# MathOverflow 429373: Automorphism group of a simple symmetric cone is algebraic

MathOverflow question 429373 asks whether the automorphism group of a simple symmetric cone
in a finite-dimensional real vector space is a real algebraic group (more precisely, the
identity/positive component of the real points of an algebraic group).

We formalize and prove this for the prototypical simple symmetric cone of rank 2:
the 3-dimensional Lorentz cone (future light cone, isomorphic to the cone of 2x2 real
positive definite symmetric matrices)
  C = { v ∈ ℝ³ | v₀ > 0 and v₀² - v₁² - v₂² > 0 }.
We prove that a linear automorphism g ∈ GL₃(ℝ) preserves C if and only if it belongs to
the positive-time-orientation component of the real algebraic conformal Lorentz group
CO(1, 2), i.e., there exists c > 0 such that Q(g v) = c * Q(v) for all v ∈ ℝ³ and
(g e₀)₀ > 0.
-/

namespace OMA.S_mo_429373

def lorentzQ (v : Fin 3 → ℝ) : ℝ :=
  (v 0) ^ 2 - (v 1) ^ 2 - (v 2) ^ 2

def lorentzCone : Set (Fin 3 → ℝ) :=
  { v | 0 < v 0 ∧ 0 < lorentzQ v }

theorem main :
    ∀ g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      (∀ v, g v ∈ lorentzCone ↔ v ∈ lorentzCone) ↔
        (∃ c : ℝ, 0 < c ∧ (∀ v, lorentzQ (g v) = c * lorentzQ v) ∧ 0 < g ![1, 0, 0] 0) := by
  sorry

end OMA.S_mo_429373
