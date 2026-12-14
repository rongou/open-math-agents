import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2_H2_R1

/-- Each intermediate order from level two onwards supplies a distinct
prime congruent to one modulo three. The omitted first level allows the
exceptional primitive divisor case for base two. -/
def H1 : Prop :=
  ∀ p e q k : ℕ, Nat.Prime p → Odd e → Nat.Prime q → q ∣ p ^ e + 1 →
    orderOf (p : ZMod q) = 2 * 3 ^ k →
      k ≤ ((p ^ e + 1).primeFactors.filter (fun r => r % 3 = 1)).card + 1

/-- Bound the number of common primes congruent to one modulo three in
a contributing factor and its unitary perfect number. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Odd (n.factorization p) →
      ((n.gcd (p ^ n.factorization p + 1)).primeFactors.filter (fun r => r % 3 = 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2.H2 := by
  rintro hlevels ⟨B, hB⟩
  refine ⟨B + 1, ?_⟩
  intro n hn p hp hr he q k hq hd ho
  have hfac : p ^ n.factorization p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn, Nat.add_comm]
    exact Finset.dvd_prod_of_mem _ hp
  have hsub : (p ^ n.factorization p + 1).primeFactors.filter (fun r => r % 3 = 1) ⊆
      (n.gcd (p ^ n.factorization p + 1)).primeFactors.filter (fun r => r % 3 = 1) := by
    intro r h
    obtain ⟨hm, hmod⟩ := Finset.mem_filter.mp h
    obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hm
    have hodd : ¬ r ∣ 2 := by
      intro htwo
      have := (Nat.dvd_prime Nat.prime_two).mp htwo
      have := hprime.one_lt
      omega
    have hrn := (hprime.dvd_mul.mp (hdvd.trans hfac)).resolve_left hodd
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hprime, Nat.dvd_gcd hrn hdvd, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hn.2)⟩, hmod⟩
  have hcount := (Finset.card_le_card hsub).trans (hB n hn p hp hr he)
  exact (hlevels p _ q k (Nat.prime_of_mem_primeFactors hp) he hq hd ho).trans
    (Nat.add_le_add_right hcount 1)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2_H2_R1
