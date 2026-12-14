import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1

/-! Separate early and late third primes in the lower valuation range. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    2 ≤ n.factorization 3 → n.factorization 3 < 16 → n.factorization 3 % 4 ≠ 3 →
    (∀ p ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), ¬ p ∣ n) →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    2 ≤ n.factorization 3 → n.factorization 3 < 16 → n.factorization 3 % 4 ≠ 3 →
    (∃ p ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), p ∣ n) →
    n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1.H3 := by
  intro hlate hearly n hn ho ha hp h3 hc h5 h7 hlo hhi hmod
  by_cases hcand : ∃ p ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), p ∣ n
  · exact hearly n hn ho ha hp h3 hc h5 h7 hlo hhi hmod hcand
  · exact hlate n hn ho ha hp h3 hc h5 h7 hlo hhi hmod (fun p hm hp => hcand ⟨p, hm, hp⟩)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1
