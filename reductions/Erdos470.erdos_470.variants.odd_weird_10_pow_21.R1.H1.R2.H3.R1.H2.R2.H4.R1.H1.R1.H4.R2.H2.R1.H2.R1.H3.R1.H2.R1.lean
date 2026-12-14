import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1

/-! Separate valuations twelve through fourteen in the early third-prime case. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    n.factorization 3 = 14 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    n.factorization 3 = 13 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    n.factorization 3 = 12 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 7 → 5 ∣ n → ¬ 7 ∣ n →
    2 ≤ n.factorization 3 → n.factorization 3 < 12 → n.factorization 3 % 4 ≠ 3 →
    (∃ p ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), p ∣ n) →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1.H2 := by
  intro hv14 hv13 hv12 hrest n hn ho ha hp h3 hc h5 h7 hlo hhi hmod hprime
  by_cases he14 : n.factorization 3 = 14
  · exact hv14 n hn ho ha hp h3 hc h5 h7 he14
  by_cases he13 : n.factorization 3 = 13
  · exact hv13 n hn ho ha hp h3 hc h5 h7 he13
  by_cases he12 : n.factorization 3 = 12
  · exact hv12 n hn ho ha hp h3 hc h5 h7 he12
  · have hlt : n.factorization 3 < 12 := by
      by_contra hge
      have he15 : n.factorization 3 = 15 := by omega
      exact hmod (by simp [he15])
    exact hrest n hn ho ha hp h3 hc h5 h7 hlo hlt hmod hprime

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1
