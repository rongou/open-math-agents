import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → ¬ 25 ∣ n → 11 ∣ n → n.factorization 5 = 1 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → ¬ 25 ∣ n → ¬ 11 ∣ n → 13 ∣ n → n.factorization 5 = 1 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 10 → ¬ 9 ∣ n → 5 ∣ n → ¬ 7 ∣ n → ¬ 25 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → 17 ∣ n → n.factorization 5 = 1 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1.H3 := by
  intro hcase1 hcase2 hcase3 n hn ho ha hp h3 hc h9 h5 h7 h25 hsome
  have hp5 : (5 : ℕ).Prime := by decide
  have hpos := hp5.factorization_pos_of_dvd ho.pos.ne' h5
  have hlim : ¬ 2 ≤ n.factorization 5 := fun h =>
    h25 ((hp5.pow_dvd_iff_le_factorization ho.pos.ne').mpr h)
  have h5val : n.factorization 5 = 1 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlim)) hpos
  by_cases h11 : 11 ∣ n
  · exact hcase1 n hn ho ha hp h3 hc h9 h5 h7 h25 h11 h5val
  by_cases h13 : 13 ∣ n
  · exact hcase2 n hn ho ha hp h3 hc h9 h5 h7 h25 h11 h13 h5val
  exact hcase3 n hn ho ha hp h3 hc h9 h5 h7 h25 h11 h13 (by tauto) h5val

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1
