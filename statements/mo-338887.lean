import Mathlib

/-!
# Finding a generator of the cubic ring class field extension

Source: https://mathoverflow.net/questions/338887

For K = ℚ(√−3) and p prime congruent to 8 modulo 9, take F = H_p and
E = H_{3p}. The question supplies [E : F] = 3 and asks for a generator
or a way to find one. We give a uniform method for every extension of
that degree. In a relative vector space presentation, take any two
distinct basis vectors and divide the first by the second. No test for
membership in the base field is needed. A relative basis always exists
and can be extracted from spanning data by linear elimination.

The first assertion characterizes all generators via the actual image
of the base field. The second gives the construction with any basis.
-/

namespace OMA.S_mo_338887

open Module IntermediateField

theorem main :
    ∀ (F E : Type*) [Field F] [Field E] [Algebra F E], finrank F E = 3 →
      (∀ x : E, F⟮x⟯ = ⊤ ↔ x ∉ Set.range (algebraMap F E)) ∧
      Nonempty (Basis (Fin 3) F E) ∧
      ∀ (b : Basis (Fin 3) F E) (i j : Fin 3), i ≠ j →
        F⟮b i / b j⟯ = ⊤ := by sorry

end OMA.S_mo_338887
