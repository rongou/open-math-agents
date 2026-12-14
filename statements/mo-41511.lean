import Mathlib

/-!
Source: https://mathoverflow.net/questions/41511

The question proposes obtaining a Hilbert class field generator in the form `√(η β)`,
where `η` is a unit and `β` generates the square of an ideal in the nontrivial class.
It asks for a way to find such an `η β` that is a square modulo `4`.

We test this existence claim on the instance raised in the comments. For the field
of discriminant `-20`, the ring of integers is `ℤ[√(-5)]` and the prime above `2`
is `𝔭 = (2, 1 + √(-5))`. The concrete claim is that, if `𝔭` is nonprincipal, then
for every generator `β` of `𝔭²` there are a unit `η` and integers `x, y` of this
field with `η β = x² + 4 y`. This is the restricted radicand construction in the
question.
-/

namespace OMA.S_mo_41511

abbrev R := Zsqrtd (-5)

def primeAboveTwo : Ideal R :=
  Ideal.span ({(2 : R), (⟨1, 1⟩ : R)} : Set R)

theorem main :
    ¬ primeAboveTwo.IsPrincipal →
    ∀ β : R, Ideal.span ({β} : Set R) = primeAboveTwo ^ 2 →
      ∃ (η : Rˣ) (x y : R), (η : R) * β = x ^ 2 + 4 * y := by
  sorry

end OMA.S_mo_41511
