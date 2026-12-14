import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3_H2_R1

-- Bound the exponent of two on the exceptional family.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    padicValNat 2 n ≤ A

-- Each odd prime-power component contributes an even factor to the unitary divisor sum.
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ padicValNat 2 n + 2

-- With at most k prime powers, the balance equation has only finitely many solutions.
-- Indeed, after fixing an initial segment in increasing prime-power order,
-- the remaining factors must attain a fixed ratio greater than one.
-- This bounds the smallest remaining prime power at every stage.
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ k → n ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3.H2 := by
  rintro ⟨A, hA⟩ hcount hsize
  obtain ⟨B, hB⟩ := hsize (A + 2)
  refine ⟨B, ?_⟩
  intro n hn hsq S hS hbad ha hdvd
  have he := hA n hn hsq S hS hbad ha hdvd
  have hk := (hcount n hn).trans (Nat.add_le_add_right he 2)
  exact (Nat.div_le_self _ _).trans (hB n hn hk)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3_H2_R1
