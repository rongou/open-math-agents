import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H1.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H1
-- Credit: @tic-top

/-!
Split the second-prime-five case by the third prime `r`.

For `r ≥ 43` every allowed exponent bucket has a dense seed `3^a₀ · 5^b₀ · r`. From that seed the
divisor-coverage engine of the merged sibling steps (…R1.H3.R1.H3 and …R1.H3.R1.H4) closes every
exponent with a five-prime dynamic tail: about 19k tail nodes, with no density-lift failure.
`H2` keeps the rest. For `r ≤ 31` the lift fails at small powers of three (for example at the
core `3 · 5 · 7` with first tail prime `11`). For `r ∈ {37, 41}` with `5 ∥ n`, the bases
`3^a · 5 · r` have subset-sum holes above 66 (71 and 108 for `r = 37`).
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1

/-- The second prime is five and the third prime is at least 43. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 5 :: r :: ps → 43 ≤ r →
    n.factorization 3 ≤ 28 → n.factorization 5 ≤ 19 →
    r ≤ (match min (n.factorization 3) 5, min (n.factorization 5) 3 with
      | 1, 1 => 17 | 1, 2 => 19 | 1, _ => 23
      | 2, 1 => 31 | 2, 2 => 43 | 2, _ => 47
      | 3, 1 => 41 | 3, 2 => 59 | 3, _ => 67
      | 4, 1 => 43 | 4, 2 => 67 | 4, _ => 73
      | _, 1 => 43 | _, 2 => 71 | _, _ => 79) →
    n.Pseudoperfect

/-- The second prime is five and the third prime is below 43. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →
    n.primeFactors.sort = 3 :: 5 :: r :: ps → r < 43 →
    n.factorization 3 ≤ 28 → n.factorization 5 ≤ 19 →
    r ≤ (match min (n.factorization 3) 5, min (n.factorization 5) 3 with
      | 1, 1 => 17 | 1, 2 => 19 | 1, _ => 23
      | 2, 1 => 31 | 2, 2 => 43 | 2, _ => 47
      | 3, 1 => 41 | 3, 2 => 59 | 3, _ => 67
      | 4, 1 => 43 | 4, 2 => 67 | 4, _ => 73
      | _, 1 => 43 | _, 2 => 71 | _, _ => 79) →
    (7 ∣ n → n.factorization 3 ≤ 2 ∧
      (2 ≤ n.factorization 3 → n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧
        ∀ p ∈ n.primeFactors, 7 < p → 104 < p)) →
    (7 ∣ n → 11 ∣ n → ∀ p ∈ n.primeFactors, 11 < p → 384 < p) →
    n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 n r ps hn ho ha hp hc hs h3 h5 hr h7 h11
  by_cases hr43 : 43 ≤ r
  · exact h1 n r ps hn ho ha hp hc hs hr43 h3 h5 hr
  · exact h2 n r ps hn ho ha hp hc hs (by omega) h3 h5 hr h7 h11

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1
