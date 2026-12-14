import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-! Split the four low valuations left in the earlier third-prime branch. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    n.factorization 3 = 2 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    n.factorization 3 = 4 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    n.factorization 3 = 5 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    n.factorization 3 = 6 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro hv2 hv4 hv5 hv6 n hn ho ha hp h3 hc h5 h7 hlo hhi hnot3 _
  have hcases : n.factorization 3 = 2 ∨ n.factorization 3 = 4 ∨
      n.factorization 3 = 5 ∨ n.factorization 3 = 6 := by omega
  rcases hcases with he | he | he | he
  · exact hv2 n hn ho ha hp h3 hc h5 h7 he
  · exact hv4 n hn ho ha hp h3 hc h5 h7 he
  · exact hv5 n hn ho ha hp h3 hc h5 h7 he
  · exact hv6 n hn ho ha hp h3 hc h5 h7 he

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
