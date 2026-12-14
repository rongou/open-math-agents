import Mathlib

/-!
# A holomorphic square root of a real-modular function is modular up to a unit constant
Source: https://mathoverflow.net/questions/345048
The asker has a real function `Z(tau)` with `Z(tau+1) = Z(tau)` and `Z(-1/tau) = |tau|^k Z(tau)` and
asks, in the case `N = 1` of `Z = |f|^2` with `f` holomorphic on the upper half plane, whether `f` can be
anything other than a modular form of weight `k/2` (he believes it cannot).
Claim: if `f` is holomorphic on the upper half plane, not identically zero, and `Z = |f|^2` has the two
transformation laws, then `f(tau+1) = c1 f(tau)` and `f(-1/tau) = c2 tau^(k/2) f(tau)` with constants
`c1, c2` of modulus one. So `f` is a modular form of weight `k/2` exactly up to a unitary multiplier
system (which cannot be removed in general: the Dedekind eta function has such a multiplier).
-/

namespace OMA.S_mo_345048

theorem main : ∀ (k : ℝ) (Z : ℂ → ℝ) (f : ℂ → ℂ),
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
    (∃ z : ℂ, 0 < z.im ∧ f z ≠ 0) →
    (∀ z : ℂ, 0 < z.im → Z z = ‖f z‖ ^ 2) →
    (∀ z : ℂ, 0 < z.im → Z (z + 1) = Z z) →
    (∀ z : ℂ, 0 < z.im → Z (-1 / z) = ‖z‖ ^ k * Z z) →
    ∃ c₁ c₂ : ℂ, ‖c₁‖ = 1 ∧ ‖c₂‖ = 1 ∧
      ∀ z : ℂ, 0 < z.im →
        f (z + 1) = c₁ * f z ∧ f (-1 / z) = c₂ * z ^ ((k / 2 : ℝ) : ℂ) * f z := by
  sorry

end OMA.S_mo_345048
