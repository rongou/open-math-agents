import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → 25 ∣ n → ¬ 15625 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → 17 ∣ n → n.factorization 5 = 2 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → 25 ∣ n → ¬ 15625 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → 17 ∣ n → n.factorization 5 = 3 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → 25 ∣ n → ¬ 15625 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → 17 ∣ n → n.factorization 5 = 4 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → 25 ∣ n → ¬ 15625 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → 17 ∣ n → n.factorization 5 = 5 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro hcase2 hcase3 hcase4 hcase5 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim h11 h13 h17
  have hp5 : (5 : ℕ).Prime := by decide
  have hlow : 2 ≤ n.factorization 5 := (hp5.pow_dvd_iff_le_factorization ho.pos.ne').mp h25
  have hhigh : ¬ 6 ≤ n.factorization 5 := fun h =>
    hlim ((hp5.pow_dvd_iff_le_factorization ho.pos.ne').mpr h)
  have hcases : n.factorization 5 = 2 ∨ n.factorization 5 = 3 ∨ n.factorization 5 = 4 ∨ n.factorization 5 = 5 := by omega
  rcases hcases with he | he | he | he
  · exact hcase2 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim h11 h13 h17 he
  · exact hcase3 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim h11 h13 h17 he
  · exact hcase4 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim h11 h13 h17 he
  · exact hcase5 n hn ho ha hp h3 hc h9 h5 h7 h25 hlim h11 h13 h17 he

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
