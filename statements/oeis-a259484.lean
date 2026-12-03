import Mathlib

/-!
# A259484: Smallest nonprime number having least positive primitive root n, or 0 if no such root exists.

Source: https://oeis.org/A259484
Credit: @gawydion

The sequence searches nonprime moduli k in increasing order and records the first k whose
least positive primitive root is n, or 0 when no such k exists. OEIS gives a(n) = 0 exactly
for the perfect powers n = 1, 4, 8, 9, 16, ..., so 1 and 9 are not populated; this is why the
conjecture below is restricted to odd n that are not perfect powers. A zero at an even
neighbour likewise means that neighbour is never populated, so the odd value is earlier than
it; the strict comparison is only required when the neighbour has a witness.
-/

namespace OMA.S_oeis_a259484

def isPerfectPower (n : ℕ) : Prop :=
  ∃ a k : ℕ, 2 ≤ k ∧ a ^ k = n

/-- The exceptional convention of the OEIS program: 1 has least primitive root 0. -/
def hasLeastPrimRoot (k n : ℕ) : Prop :=
  (k = 1 ∧ n = 0) ∨
    (2 ≤ k ∧ ¬ Nat.Prime k ∧
      Nat.Coprime n k ∧
      orderOf (n : ZMod k) = Nat.totient k ∧
      ∀ m : ℕ, 1 ≤ m → m < n → orderOf (m : ZMod k) ≠ Nat.totient k)

def populated (n : ℕ) : Prop :=
  ∃ k : ℕ, hasLeastPrimRoot k n

noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : populated n then Nat.find h else 0

theorem main :
    ∀ n : ℕ, Odd n → ¬ isPerfectPower n →
      populated n ∧
      (populated (n - 1) → a n < a (n - 1)) ∧
      (populated (n + 1) → a n < a (n + 1)) := by
  sorry

end OMA.S_oeis_a259484
