import OMAReductions.R_oeis_a344146_R1_H1_R2
import Mathlib

/-! Repartition the same certified degrees into fewer submission files. -/

namespace OMA.R_oeis_a344146_R1_H1_R2_H2_R2

open OMAPentanomialCertificate

/-- Degrees 2541 through 2976. -/
def H1 : Prop :=
  ∀ n : Nat, 2541 ≤ n → n < 2977 → 4 ≤ n → n ≤ 5000 →
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 2977 through 3348. -/
def H2 : Prop :=
  ∀ n : Nat, 2977 ≤ n → n < 3349 → 4 ≤ n → n ≤ 5000 →
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 3349 through 3522. -/
def H3 : Prop :=
  ∀ n : Nat, 3349 ≤ n → n < 3523 → 4 ≤ n → n ≤ 5000 →
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 3523 through 3566. -/
def H4 : Prop :=
  ∀ n : Nat, 3523 ≤ n → n < 3567 → 4 ≤ n → n ≤ 5000 →
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a344146_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4
  exact (joinRanges (joinRanges h1 h2) (joinRanges h3 h4))

end OMA.R_oeis_a344146_R1_H1_R2_H2_R2
