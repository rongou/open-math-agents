import Mathlib

/-!
# Consistency of the altered theory of concatenation

Source: https://mathoverflow.net/questions/224992

Question 2 asks whether the theory obtained by retaining TC1–TC4, dropping TC5,
and adding TC5a is consistent.

Formalization notes:
* Consistency is stated as existence of a nonempty model. Its carrier is a type,
  its concatenation is a binary operation, and the two letter constants are
  elements of the carrier. They may coincide because TC5 is dropped.
* The first four conjuncts interpret TC1–TC4 in order. The last conjunct
  interprets TC5a, with the arguments of the new relation and the occurrences of
  both existentially bound variables as printed in the source.
* The source gives positive integers with addition and both constants equal to
  one as a model of TC1–TC4. The altered theory requires an interpretation of
  the new relation on the same carrier.
-/

namespace OMA.S_mo_224992

theorem main : ∃ (M : Type) (cat : M → M → M) (a b : M) (subtext : M → M → Prop),
    (∀ x y z, cat x (cat y z) = cat (cat x y) z) ∧
    (∀ x y z w, cat x y = cat z w →
      (x = z ∧ y = w) ∨ ∃ u,
        (cat x u = z ∧ y = cat u w) ∨ (x = cat z u ∧ cat u y = w)) ∧
    (∀ x y, a ≠ cat x y) ∧
    (∀ x y, b ≠ cat x y) ∧
    (∀ x y, subtext x y ↔ y = x ∨ ∃ z w,
      x = cat y z ∨ x = cat z y ∨ x = cat (cat z y) w) := by
  sorry

end OMA.S_mo_224992
