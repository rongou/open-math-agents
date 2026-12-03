import Mathlib

/-!
# Epimorphisms splitting the invertible and zero loci of an element

Source: https://mathoverflow.net/questions/360080
Credit: @marcusbuffett
-/

namespace OMA.S_mo_360080

/-- Sending an element to a unit in one factor and to zero in the other
is an epimorphism from any commutative ring. For a local ring with two
nonzero factors this gives a genuinely nonsurjective epimorphism. -/
theorem main :
    ∀ {R : Type*} [CommRing R] (a : R),
      let S := Localization.Away a
      let Q := R ⧸ Ideal.span {a}
      let f : R →+* S × Q := (algebraMap R S).prod (Ideal.Quotient.mk (Ideal.span {a}))
      (∀ {T : Type*} [CommRing T] (u v : S × Q →+* T), u.comp f = v.comp f → u = v) ∧
      (∀ [IsLocalRing R] [Nontrivial S] [Nontrivial Q], ¬ Function.Surjective f) := by
  sorry

end OMA.S_mo_360080
