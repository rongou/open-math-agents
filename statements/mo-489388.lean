import Mathlib

/-!
# Does the category of light condensed abelian groups have enough projectives?

Source: https://mathoverflow.net/questions/489388
Credit: @bufoproover

The IHES lectures on analytic stacks exhibit the product of copies of ℤ indexed
by ℕ as a compact projective generator of the category of solid abelian groups.
The source asks whether the category of light condensed abelian groups has
enough projectives, motivated by the question of how to form the left derived
functor of solidification without enough projectives.

The answer formalized here is no. Light condensed abelian groups are represented
by `LightCondMod ℤ`. Having enough projectives means that every object receives
an epimorphism from a projective object, where projectivity is the categorical
lifting property against epimorphisms in this same category. The question about
derived solidification is motivation, not part of the statement.
-/

namespace OMA.S_mo_489388

theorem main : ¬ CategoryTheory.EnoughProjectives (LightCondMod ℤ) := by
  sorry

end OMA.S_mo_489388
