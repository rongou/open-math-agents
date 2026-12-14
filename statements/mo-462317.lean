import Mathlib

/-!
# Logical content of Gauss's Lemma (arithmetic)

Source: https://mathoverflow.net/questions/462317
Credit: @marcusbuffett

Under the divisibility reading of implication, the logical rule is that if
a and b imply false and a implies b or c, then a implies c. This is the
distributive lattice rule with gcd as conjunction and lcm as disjunction.
For coprime integers a and b, the hypotheses that a divides the product bc
and that a divides the lcm of b and c are equivalent.
-/

namespace OMA.S_mo_462317



theorem main :
  (∀ {L : Type*} [DistribLattice L] [OrderBot L] (a b c : L),
    a ⊓ b = ⊥ → a ≤ b ⊔ c → a ≤ c) ∧
  (∀ a b c : ℤ, Int.gcd a b = 1 →
    (a ∣ b * c ↔ a ∣ (Int.lcm b c : ℤ)) ∧
    (a ∣ b * c → a ∣ c)) := by
  sorry

end OMA.S_mo_462317
