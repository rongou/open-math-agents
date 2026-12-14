import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H3.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H3
-- Credit: @tic-top

/-!
The step splits by the third prime factor `p`. The box-certificate search of the sibling step
`…R1.H1` grows quickly as `p` decreases: for `p ∈ {29, 31}` it has about the size of that
sibling's certificate, while each smaller range of `p` is several times larger and needs its own
certificate (or a further split by the exponent of three).
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n p q r s : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → ¬ 7 ∣ n →
    n.primeFactors.sort = [3, 5, p, q, r, s] →
    3 ≤ n.factorization 3 → n.factorization 3 ≤ 32 → n.factorization 5 = 1 →
    29 ≤ p → p ≤ 31 → (n.factorization 3 ≤ 4 → p ≤ 29) → n.Pseudoperfect

def H2 : Prop :=
  ∀ n p q r s : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → ¬ 7 ∣ n →
    n.primeFactors.sort = [3, 5, p, q, r, s] →
    3 ≤ n.factorization 3 → n.factorization 3 ≤ 32 → n.factorization 5 = 1 →
    17 ≤ p → p < 29 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n p q r s : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → ¬ 7 ∣ n →
    n.primeFactors.sort = [3, 5, p, q, r, s] →
    3 ≤ n.factorization 3 → n.factorization 3 ≤ 32 → n.factorization 5 = 1 →
    13 ≤ p → p < 17 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n p q r s : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → ¬ 7 ∣ n →
    n.primeFactors.sort = [3, 5, p, q, r, s] →
    3 ≤ n.factorization 3 → n.factorization 3 ≤ 32 → n.factorization 5 = 1 →
    11 ≤ p → p < 13 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n p q r s hn ho ha hprim h7 hs h3lo h3hi h5 hp11 hp31 hp29
  by_cases hA : 29 ≤ p
  · exact h1 n p q r s hn ho ha hprim h7 hs h3lo h3hi h5 hA hp31 hp29
  by_cases hB : 17 ≤ p
  · exact h2 n p q r s hn ho ha hprim h7 hs h3lo h3hi h5 hB (by omega)
  by_cases hC : 13 ≤ p
  · exact h3 n p q r s hn ho ha hprim h7 hs h3lo h3hi h5 hC (by omega)
  · exact h4 n p q r s hn ho ha hprim h7 hs h3lo h3hi h5 hp11 (by omega)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1_H3_R1
