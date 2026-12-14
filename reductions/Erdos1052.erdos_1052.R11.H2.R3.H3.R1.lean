import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1

-- Choosing either the full prime power or one gives each unitary divisor once.
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n

-- Each odd prime power contributes an even factor to the product.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n →
    n.primeFactors.card ≤ padicValNat 2 n + 2

-- The remaining arithmetic problem concerns the possible exponents of two.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, ¬ 5 ∣ n →
    4 ≤ padicValNat 2 n → padicValNat 2 n % 4 ≠ 2 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4) →
    (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n →
    padicValNat 2 n ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R11_H2_R3.H3 := by
  rintro hprod hcard ⟨B, hB⟩
  refine ⟨B + 2, ?_⟩
  intro n hn h5 ha hr hp
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun h => h5 (h ▸ dvd_zero 5)
  have heq := hprod n hnpos hn
  exact (hcard n hnpos heq).trans (Nat.add_le_add_right (hB n h5 ha hr hp heq) 2)

end OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1
