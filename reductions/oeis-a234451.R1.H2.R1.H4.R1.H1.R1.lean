import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1

-- Reduction oeis-a234451.R1.H2.R1.H4.R1.H1.R1 of step oeis-a234451.R1.H2.R1.H4.R1.H1
-- Each Hi is a separate proof leaf (φ/witness tables or ECPP prime bundles).

namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1

open OMA.R_oeis_a234451_R1_H2_R1_H4_R1

/-- Witness band 15001–18750 (indices `i ≤ 3749`). -/
def H1 : Prop :=
  ∀ n : ℕ, 15000 < n → n ≤ 18750 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- Witness band 18751–22500. -/
def H2 : Prop :=
  ∀ n : ℕ, 18750 < n → n ≤ 22500 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- Witness band 22501–25000. -/
def H3 : Prop :=
  ∀ n : ℕ, 22500 < n → n ≤ 25000 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- Pocklington + eight large ECPP primes used by the witness table. -/
def H4 : Prop :=
  Nat.Prime (2 ^ 784 + 3) ∧
    Nat.Prime (2 ^ 1110 + 3) ∧
      Nat.Prime (2 ^ 2008 + 3) ∧
        Nat.Prime (2 ^ 1704 + 3) ∧
          Nat.Prime (2 ^ 2139 + 3) ∧
            Nat.Prime (2 ^ 2191 + 3) ∧
              Nat.Prime (2 ^ 2367 + 3) ∧
                Nat.Prime (2 ^ 2370 + 3) ∧
                  Nat.Prime (2 ^ 4002 + 3) ∧
                    Nat.Prime (2 ^ 4060 + 3) ∧
                      Nat.Prime (2 ^ 4062 + 3)

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_oeis_a234451_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases hn1 : n ≤ 18750
  · exact h1 n hlo hn1
  by_cases hn2 : n ≤ 22500
  · exact h2 n (by omega) hn2
  · exact h3 n (by omega) hhi

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H1_R1