import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.factorization 5 = 1 → n.factorization 7 = 4 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.factorization 5 = 1 → n.factorization 7 = 5 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.factorization 5 = 1 → n.factorization 7 = 6 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.factorization 5 = 1 → n.factorization 7 = 7 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro hcase1 hcase2 hcase3 hcase4 n hn ho ha hp h3 hc h9 h5 h7 h11 he5 he7
  have p7 : (7 : ℕ).Prime := by decide
  have hpos := p7.factorization_pos_of_dvd ho.pos.ne' h7
  have hcases : (n.factorization 5 = 1 ∧ n.factorization 7 = 4) ∨
      (n.factorization 5 = 1 ∧ n.factorization 7 = 5) ∨
      (n.factorization 5 = 1 ∧ n.factorization 7 = 6) ∨
      (n.factorization 5 = 1 ∧ n.factorization 7 = 7) := by omega
  rcases hcases with ⟨hv5, hv7⟩ | ⟨hv5, hv7⟩ | ⟨hv5, hv7⟩ | ⟨hv5, hv7⟩
  · exact hcase1 n hn ho ha hp h3 hc h9 h5 h7 h11 hv5 hv7
  · exact hcase2 n hn ho ha hp h3 hc h9 h5 h7 h11 hv5 hv7
  · exact hcase3 n hn ho ha hp h3 hc h9 h5 h7 h11 hv5 hv7
  · exact hcase4 n hn ho ha hp h3 hc h9 h5 h7 h11 hv5 hv7

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
