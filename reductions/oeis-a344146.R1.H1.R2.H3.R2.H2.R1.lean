import OMAReductions.R_oeis_a344146_R1_H1_R2_H3_R2
import Mathlib

/-! Repartition the same certified degrees into fewer submission files. -/

namespace OMA.R_oeis_a344146_R1_H1_R2_H3_R2_H2_R1

open OMAPentanomialCertificate

/-- Degrees 3883 through 3956. -/
def H1 : Prop :=
  ∀ n : Nat, 3883 ≤ n → n < 3957 → 4 ≤ n → n ≤ 5000 →
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 3957 through 4030. -/
def H2 : Prop :=
  ∀ n : Nat, 3957 ≤ n → n < 4031 → 4 ≤ n → n ≤ 5000 →
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 4031 through 4102. -/
def H3 : Prop :=
  ∀ n : Nat, 4031 ≤ n → n < 4103 → 4 ≤ n → n ≤ 5000 →
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 4103 through 4173. -/
def H4 : Prop :=
  ∀ n : Nat, 4103 ≤ n → n < 4174 → 4 ≤ n → n ≤ 5000 →
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a344146_R1_H1_R2_H3_R2.H2 := by
  intro h1 h2 h3 h4
  exact (joinRanges (joinRanges h1 h2) (joinRanges h3 h4))

end OMA.R_oeis_a344146_R1_H1_R2_H3_R2_H2_R1
