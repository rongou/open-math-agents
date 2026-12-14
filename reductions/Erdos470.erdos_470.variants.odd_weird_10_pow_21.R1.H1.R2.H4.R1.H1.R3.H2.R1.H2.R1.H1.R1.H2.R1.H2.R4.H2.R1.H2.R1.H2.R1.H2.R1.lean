import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1

/-! Separate the raised-five inputs without any other prime below thirty-three. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → 25 ∣ n → ¬ 15625 ∣ n → (¬ 11 ∣ n ∧ ¬ 13 ∣ n ∧ ¬ 17 ∣ n ∧ ¬ 19 ∣ n ∧ ¬ 23 ∣ n ∧ ¬ 29 ∣ n ∧ ¬ 31 ∣ n) → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → 25 ∣ n → ¬ 15625 ∣ n → (11 ∣ n ∨ 13 ∣ n ∨ 17 ∣ n ∨ 19 ∣ n ∨ 23 ∣ n ∨ 29 ∣ n ∨ 31 ∣ n) → n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro hcase1 hcase2 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim
  by_cases hs : 11 ∣ n ∨ 13 ∣ n ∨ 17 ∣ n ∨ 19 ∣ n ∨ 23 ∣ n ∨ 29 ∣ n ∨ 31 ∣ n
  · exact hcase2 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim hs
  · exact hcase1 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim (by tauto)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1
