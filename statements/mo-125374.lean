import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

/-!
# Cubic interpolation and the discrete flat acceleration functional

Source: https://mathoverflow.net/questions/125374

For the Euclidean zero-field case, cubic Hermite interpolation gives an
exact energy gap. Local stationarity of the discrete quadratic forces
piecewise affine secant differences away from the pinned nodes.
-/

namespace OMA.S_mo_125374

def hermite (s l r u : ℝ) : ℝ :=
  l * u + (3*s-2*l-r)*u^2 + (l+r-2*s)*u^3

def hermiteSlope (s l r u : ℝ) : ℝ :=
  l + 2*(3*s-2*l-r)*u + 3*(l+r-2*s)*u^2

def accel (s l r u : ℝ) : ℝ :=
  2*(3*s-2*l-r) + 6*(l+r-2*s)*u

def localEnergy (a b c t : ℝ) : ℝ := (a+t)^2+(b-2*t)^2+(c+t)^2

theorem main :
    (∀ s l r : ℝ,
      hermite s l r 0 = 0 ∧ hermite s l r 1 = s ∧
        hermiteSlope s l r 0 = l ∧ hermiteSlope s l r 1 = r) ∧
    (∀ s l r u : ℝ, HasDerivAt (hermite s l r) (hermiteSlope s l r u) u ∧
      HasDerivAt (hermiteSlope s l r) (accel s l r u) u) ∧
    (∀ (n : ℕ) (s d : ℕ → ℝ), d 0 = 0 → d n = 0 →
      (∑ i ∈ range n,
        (∫ x in (0:ℝ)..1, (accel (s i) (s i-d i/2) (s i+d (i+1)/2) x)^2)) =
      (∑ i ∈ range n, (d i)^2) + (∑ i ∈ range n, (d (i+1)-d i)^2)/2) ∧
    (∀ a b c : ℝ,
      (∀ t : ℝ, localEnergy a b c 0 ≤ localEnergy a b c t) ↔ a-2*b+c = 0) := by
  sorry

end OMA.S_mo_125374
