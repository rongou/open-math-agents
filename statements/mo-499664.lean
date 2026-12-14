import Mathlib

/-!
# Algebraic structures determined by their automorphism groups

Source: https://mathoverflow.net/questions/499664
Credit: @marcusbuffett

Finite fields of any one fixed prime characteristic give an example.
The automorphism group has order equal to the extension degree, and
therefore determines the field even though it is much smaller than
the underlying set as the extension degree grows.
-/

namespace OMA.S_mo_499664

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K L : Type*)
    [Field K] [Field L] [Fintype K] [Fintype L]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L],
    Fintype.card K = p ^ Nat.card (K ≃+* K) ∧
    (Nonempty ((K ≃+* K) ≃* (L ≃+* L)) ↔ Nonempty (K ≃+* L)) := by
  sorry

end OMA.S_mo_499664
