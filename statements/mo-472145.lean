import Mathlib

/-!
# An element of prime-power order fixing exactly one point

Source: https://mathoverflow.net/questions/472145
Reference: Fein, Kantor and Schacher, Relative Brauer groups II,
https://pages.uoregon.edu/kantor/PAPERS/BrauerGroups.pdf

For an action of degree at least three, the stabilizer of any chosen
point is transitive on the other points. Applying the prime-power
derangement theorem on that complement gives the stated conclusion.
The source asks for a proof without the classification of finite
simple groups. The theorem below records the mathematical conclusion.
-/

namespace OMA.S_mo_472145

theorem main :
    ∀ (G X : Type) [Group G] [Finite G] [Finite X] [MulAction G X],
      3 ≤ Nat.card X →
      (∀ a b c d : X, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d) →
      ∀ a : X, ∃ (g : G) (p k : ℕ), p.Prime ∧ 0 < k ∧
        orderOf g = p ^ k ∧ ∀ b : X, g • b = b ↔ b = a := by
  sorry

end OMA.S_mo_472145
