import Mathlib.Algebra.Module.Pi

/-!
# Lie Algebroid Structure on `A_M × I → M × I`

Source: https://mathoverflow.net/questions/265408
Credit: @yhay81

Given a Lie algebroid `A_M → M` and a parameter space `I` (such as `I = [0, 1]`), the
question asks for the induced Lie algebroid structure on the pullback bundle
`A_M × I → M × I`. In algebraic (Lie-Rinehart) terms, where `R = C^∞(M)` and
`A = Γ(A_M)`, sections of `A_M × I → M × I` are `I`-parametrized families `I → A`
over the ring of functions `I → R`, equipped with the pointwise-in-`t` bracket
`[X, Y]_I(t) = [X t, Y t]` and fiberwise anchor `ρ_I(X)(f)(t) = ρ(X t)(f t)`.

We prove that for every Lie-Rinehart algebra (algebraic Lie algebroid) `(R, A)` and
every parameter type `I`, the pointwise bracket and fiberwise anchor define a Lie
algebroid structure on `(I → R, I → A)` satisfying all axioms (bilinearity,
alternatingness, Jacobi identity, derivation anchor, Lie-homomorphism anchor, and
`(I → R)`-Leibniz rule).
-/

namespace OMA.S_mo_265408

/-- An algebraic Lie algebroid (Lie-Rinehart algebra) over a commutative ring `R`. -/
structure LieAlgebroid (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  bracket : A → A → A
  anchor : A → R → R
  bracket_add_left : ∀ X Y Z : A, bracket (X + Y) Z = bracket X Z + bracket Y Z
  bracket_add_right : ∀ X Y Z : A, bracket X (Y + Z) = bracket X Y + bracket X Z
  bracket_self : ∀ X : A, bracket X X = 0
  jacobi : ∀ X Y Z : A,
    bracket X (bracket Y Z) + bracket Y (bracket Z X) + bracket Z (bracket X Y) = 0
  anchor_add_left : ∀ (X Y : A) (r : R), anchor (X + Y) r = anchor X r + anchor Y r
  anchor_smul_left : ∀ (r s : R) (X : A), anchor (r • X) s = r * anchor X s
  anchor_add_right : ∀ (X : A) (r s : R), anchor X (r + s) = anchor X r + anchor X s
  anchor_mul_right : ∀ (X : A) (r s : R), anchor X (r * s) = anchor X r * s + r * anchor X s
  leibniz : ∀ (X Y : A) (r : R), bracket X (r • Y) = r • bracket X Y + anchor X r • Y
  anchor_bracket : ∀ (X Y : A) (r : R),
    anchor (bracket X Y) r = anchor X (anchor Y r) - anchor Y (anchor X r)

/-- Pointwise-in-`I` Lie algebroid structure on `(I → R, I → A)` induced by any
Lie algebroid `(R, A)`. -/
theorem main :
    ∀ {R A I : Type*} [CommRing R] [AddCommGroup A] [Module R A] (L : LieAlgebroid R A),
      ∃ L' : LieAlgebroid (I → R) (I → A),
        (∀ (X Y : I → A) (t : I), L'.bracket X Y t = L.bracket (X t) (Y t)) ∧
        (∀ (X : I → A) (f : I → R) (t : I), L'.anchor X f t = L.anchor (X t) (f t)) := by
  sorry

end OMA.S_mo_265408
