import Mathlib
/-! # Pullback of Poincaré bundle
Source: https://mathoverflow.net/questions/282435

Counterexample presentation: the square complex elliptic curve E=C/(Z+iZ).
In theta coordinates on its Jacobian, the normalized Poincaré bundle has
multipliers 1 and exp(-2πix) in the Jacobian variable w at the point x.
These come from m*Theta ⊗ pr₁*Theta⁻¹ ⊗ pr₂*Theta⁻¹, where the theta
multipliers are 1 and exp(π-2πiz). The following is the proposed identity
in this explicit factor-of-automorphy presentation: an isomorphism is a
nowhere-zero entire gauge intertwining the two generating multipliers.
The translation on the Jacobian lifts to w ↦ w+(y-x). Its sign depends on
the choice of principal polarization and is immaterial to this disproof,
since these multipliers are independent of w. Disproving this necessary
special case disproves the universal identity in the question.
-/
namespace OMA.S_mo_282435
noncomputable def mult (p : Bool) (x _w : ℂ) : ℂ := if p then Complex.exp (-(2 * Real.pi * Complex.I * x)) else 1

theorem main : ∀ x y : ℂ, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ w, f w ≠ 0) ∧ ∀ (p : Bool) (w : ℂ), f (w + (if p then Complex.I else 1)) * mult p x (w + (y-x)) = mult p y w * f w := by sorry
end OMA.S_mo_282435
