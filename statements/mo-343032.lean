import Mathlib

/-! # Definition of discrepancy
https://mathoverflow.net/questions/343032

Coordinate-ring counterexample: both varieties are affine planes. The outer
polynomial variable is u, the inner one t. The ring map sends x to u and y
to ut. In the factorial coordinate rings a height-one point is an irreducible
up to associates. It is contracted to the origin precisely when it divides
both pulled-back coordinates (its prime ideal lies over the maximal ideal
(x,y)). On each smooth coordinate plane rational top forms are coefficients
times the coordinate volume form, which freely generates the canonical sheaf.
-/
namespace OMA.S_mo_343032
open Polynomial
abbrev A := Polynomial (Polynomial ℚ)
noncomputable def x : A := X
noncomputable def y : A := C X
noncomputable def pull : A →+* A :=
  eval₂RingHom (eval₂RingHom (C.comp C) (x*y)) x

def overOrigin (p : A) : Prop := p ∣ pull x ∧ p ∣ pull y
noncomputable def E (p : A) : ℤ := by
  classical
  exact if overOrigin p then 1 else 0

/-- Rational top form (num/den) du∧dt in the standard trivialization. -/
structure Form where
  num : A
  den : A
  hn : num ≠ 0
  hd : den ≠ 0
noncomputable def canonicalDiv (w : Form) (p : A) : ℤ :=
  (multiplicity p w.num : ℤ) - multiplicity p w.den

/-- For D=0, m=1 and the base coordinate volume form (K_X=0), two
canonical representatives give distinct multiples of the contracted prime.
Birationality is expressed by numerators in the image with denominator a
power of the common coordinate x (equality after inverting x). -/
theorem main : Function.Injective pull ∧
    (∀ f : A, ∃ n : ℕ, ∃ g : A, pull g = x^n * f) ∧
    Irreducible x ∧ overOrigin x ∧
    ∃ w v : Form, ∃ a b : ℤ, a ≠ b ∧
      ∀ p : A, Irreducible p → canonicalDiv w p = a * E p ∧ canonicalDiv v p = b * E p := by sorry
end OMA.S_mo_343032
