import Mathlib.RingTheory.Localization.FractionRing

/-!
# Universal property and functoriality of the total ring of fractions

Source: https://mathoverflow.net/questions/119098 (comment on the question).

In discussing functoriality of Cuntz–Li ring `C*`-algebras, a comment notes that functoriality
with respect to ring homomorphisms preserving regular elements follows from the universal property.

This formalization states the corresponding universal property and functoriality for the total
ring of fractions `Localization (nonZeroDivisors R)` of a commutative ring `R`:
1. Any ring homomorphism `f : R →+* S` sending every regular element (`x ∈ nonZeroDivisors R`) to
   a unit in `S` factors uniquely through `algebraMap R (Localization (nonZeroDivisors R))`.
2. In particular, any ring homomorphism `f : R →+* S` preserving regular elements
   (`∀ x ∈ nonZeroDivisors R, f x ∈ nonZeroDivisors S`) induces a unique ring homomorphism
   `Localization (nonZeroDivisors R) →+* Localization (nonZeroDivisors S)` compatible with the
   canonical localization maps.

Credit: @yhay81

Not stated here: the main question on functoriality of Cuntz–Li ring `C*`-algebras and multiplier
algebras.
-/

namespace OMA.S_mo_119098

/-- Universal property of the total ring of fractions `Localization (nonZeroDivisors R)` and its
induced functoriality on ring homomorphisms preserving regular elements. -/
theorem main :
    (∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      (∀ x ∈ nonZeroDivisors R, IsUnit (f x)) →
      ∃! g : Localization (nonZeroDivisors R) →+* S,
        g.comp (algebraMap R (Localization (nonZeroDivisors R))) = f) ∧
    (∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      (∀ x ∈ nonZeroDivisors R, f x ∈ nonZeroDivisors S) →
      ∃! g : Localization (nonZeroDivisors R) →+* Localization (nonZeroDivisors S),
        g.comp (algebraMap R (Localization (nonZeroDivisors R))) =
          (algebraMap S (Localization (nonZeroDivisors S))).comp f) := by
  sorry

end OMA.S_mo_119098
