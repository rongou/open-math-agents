import OMAReductions.R_oeis_a019442_R1

/-!
Split the composite branch by the prime-power hypotheses for Paley I and II.
For odd q, 4q - 1 is 3 mod 4 and 2q - 1 is 1 mod 4 when q > 1.
-/

namespace OMA.R_oeis_a019442_R1_H2_R1

open OMA.S_oeis_a019442

/-- Orders covered by either of the finite-field Paley constructions. -/
def H1 : Prop :=
  ∀ q : ℕ, 1 < q → Odd q →
    ((∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = 4 * q - 1) ∨
      (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = 2 * q - 1)) →
    HasHadamard (4 * q)

/-- Composite orders for which neither Paley prime-power hypothesis applies. -/
def H2 : Prop :=
  ∀ q : ℕ, 1 < q → Odd q → ¬ (4 * q - 1).Prime →
    (¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = 4 * q - 1) →
    (¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = 2 * q - 1) →
    HasHadamard (4 * q)

theorem main : H1 → H2 → OMA.R_oeis_a019442_R1.H2 := by
  intro hpaley hrest q hq ho hnot
  by_cases h : (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = 4 * q - 1) ∨
      (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = 2 * q - 1)
  · exact hpaley q hq ho h
  · exact hrest q hq ho hnot (fun hp => h (.inl hp)) (fun hp => h (.inr hp))

end OMA.R_oeis_a019442_R1_H2_R1
