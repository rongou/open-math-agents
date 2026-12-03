import Mathlib

/-!
# Horizontal separation of integral points on elliptic curves

Source: https://mathoverflow.net/questions/504306

The proposed uniformly bounded partition is represented by a coloring.
A threshold for each prescribed separation expresses that the separation
within the parts can be chosen to tend to infinity with the model height.
-/

namespace OMA.S_mo_504306

def IntegralPoints (A B : ℤ) : Set (ℤ × ℤ) :=
  {P | P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B}

theorem main :
    ∃ k : ℕ, 0 < k ∧
      ∀ D : ℕ, ∃ H : ℕ,
        ∀ A B : ℤ, H ≤ max A.natAbs B.natAbs →
          4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
          (∀ p : ℕ, p.Prime → ((p : ℤ) ^ 4 ∣ A) → ¬ ((p : ℤ) ^ 6 ∣ B)) →
          ∃ color : IntegralPoints A B → Fin k,
            ∀ (P Q : IntegralPoints A B), P ≠ Q → color P = color Q →
              D ≤ (P.val.1 - Q.val.1).natAbs := by
  sorry

end OMA.S_mo_504306
