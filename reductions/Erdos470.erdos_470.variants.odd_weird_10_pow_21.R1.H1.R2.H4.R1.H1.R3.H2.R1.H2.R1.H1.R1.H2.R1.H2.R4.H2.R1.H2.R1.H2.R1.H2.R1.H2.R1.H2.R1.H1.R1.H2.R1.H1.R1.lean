import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → 25 ∣ n → ¬ 15625 ∣ n → ¬ 11 ∣ n → 13 ∣ n → n.factorization 5 = 2 → 17 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → 25 ∣ n → ¬ 15625 ∣ n → ¬ 11 ∣ n → 13 ∣ n → n.factorization 5 = 2 → ¬ 17 ∣ n → 19 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → 25 ∣ n → ¬ 15625 ∣ n → ¬ 11 ∣ n → 13 ∣ n → n.factorization 5 = 2 → ¬ 17 ∣ n → ¬ 19 ∣ n → 23 ∣ n → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → 25 ∣ n → ¬ 15625 ∣ n → ¬ 11 ∣ n → 13 ∣ n → n.factorization 5 = 2 → ¬ 17 ∣ n → ¬ 19 ∣ n → ¬ 23 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hcase1 hcase2 hcase3 hcase4 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim h11 h13 he
  by_cases h17 : 17 ∣ n
  · exact hcase1 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim h11 h13 he h17
  by_cases h19 : 19 ∣ n
  · exact hcase2 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim h11 h13 he h17 h19
  by_cases h23 : 23 ∣ n
  · exact hcase3 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim h11 h13 he h17 h19 h23
  exact hcase4 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim h11 h13 he h17 h19 h23

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
