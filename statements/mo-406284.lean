import Mathlib

namespace OMA.S_mo_406284

/-- For the associative fusion rules of `ZMod 2`, a normalized F-symbol (associator)
`ω : ZMod 2 → ZMod 2 → ZMod 2 → ℚˣ` satisfies the pentagon (Biedenharn-Elliott) identity
if and only if `ω 1 1 1 ^ 2 = 1`. In particular, the pentagon condition is strictly stronger
than associativity of the fusion rules. -/
theorem main :
    (∀ ω : ZMod 2 → ZMod 2 → ZMod 2 → ℚˣ,
      (∀ y z, ω 0 y z = 1) →
      (∀ x z, ω x 0 z = 1) →
      (∀ x y, ω x y 0 = 1) →
      ((∀ a b c d : ZMod 2,
          ω a b c * ω a (b + c) d * ω b c d = ω (a + b) c d * ω a b (c + d)) ↔
        ω 1 1 1 ^ 2 = 1)) ∧
    (∃ ω : ZMod 2 → ZMod 2 → ZMod 2 → ℚˣ,
      (∀ y z, ω 0 y z = 1) ∧
      (∀ x z, ω x 0 z = 1) ∧
      (∀ x y, ω x y 0 = 1) ∧
      ¬ (∀ a b c d : ZMod 2,
          ω a b c * ω a (b + c) d * ω b c d = ω (a + b) c d * ω a b (c + d))) := by
  sorry

end OMA.S_mo_406284
