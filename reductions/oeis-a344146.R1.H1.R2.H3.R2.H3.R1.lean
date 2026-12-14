import OMAReductions.R_oeis_a344146_R1_H1_R2_H3_R2
import Mathlib

/-! Repartition the same certified degrees into fewer submission files. -/

namespace OMA.R_oeis_a344146_R1_H1_R2_H3_R2_H3_R1

open OMAPentanomialCertificate

/-- Degrees 4174 through 4241. -/
def H1 : Prop :=
  ∀ n : Nat, 4174 ≤ n → n < 4242 → 4 ≤ n → n ≤ 5000 →
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

/-- Degrees 4242 through 4311. -/
def H2 : Prop :=
  ∀ n : Nat, 4242 ≤ n → n < 4312 → 4 ≤ n → n ≤ 5000 →
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1_H1_R2_H3_R2.H3 := by
  intro h1 h2
  exact (joinRanges h1 h2)

end OMA.R_oeis_a344146_R1_H1_R2_H3_R2_H3_R1
