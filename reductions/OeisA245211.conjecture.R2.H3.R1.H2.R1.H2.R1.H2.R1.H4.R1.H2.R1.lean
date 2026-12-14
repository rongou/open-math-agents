import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Separate the counts 145, 159 and 215 from the remaining counts from 99 on

For r = 145, 159 and 215, the number 2^r + 1 has at most six prime factors
counted with multiplicity, so some block of 17 consecutive positions of the
prime cycle carries only unit multipliers. Modulo 3, 5, 11, 13 and 19 that
block must start at minus one, and a finite closed table of products and
residues then excludes the cycle. H1 covers these three counts; H2 is the
parent hypothesis for the other counts.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

/-- No squarefree fixed point with 145, 159 or 215 prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n →
    (n.primeFactors.card = 145 ∨ n.primeFactors.card = 159 ∨
      n.primeFactors.card = 215) →
    OeisA245211.a n ≠ n

/-- The remaining counts from 99 on. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
    n.primeFactors.card ≠ 145 → n.primeFactors.card ≠ 159 →
    n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
    n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
    n.primeFactors.card ≠ 209 → n.primeFactors.card ≠ 215 →
    n.primeFactors.card ≠ 221 → n.primeFactors.card ≠ 295 →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hs h99 hodd hnp hex h115 h133 h161 h185 h187 h205 h209 h221 h295
  by_cases hc : n.primeFactors.card = 145 ∨ n.primeFactors.card = 159 ∨
      n.primeFactors.card = 215
  · exact h1 n hs hc
  · push_neg at hc
    exact h2 n hs h99 hodd hnp hex h115 h133 hc.1 hc.2.1 h161 h185 h187 h205 h209 hc.2.2
      h221 h295

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
