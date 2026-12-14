import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1

/-! Separate the two highest middle valuations at three. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    n.factorization 3 = 16 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    n.factorization 3 = 17 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    2 ≤ n.factorization 3 → n.factorization 3 < 16 → n.factorization 3 % 4 ≠ 3 →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1.H2 := by
  intro hv16 hv17 hrest n hn ho ha hp h3 hc h5 h7 hlo hhi hmod
  by_cases h16 : n.factorization 3 = 16
  · exact hv16 n hn ho ha hp h3 hc h5 h7 h16
  by_cases h17 : n.factorization 3 = 17
  · exact hv17 n hn ho ha hp h3 hc h5 h7 h17
  · exact hrest n hn ho ha hp h3 hc h5 h7 hlo (by omega) hmod

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1
