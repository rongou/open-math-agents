import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2

/-! Bound shifted prime divisors using the bases and exponents that supply them. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

-- Every relevant prime in the class minus one modulo nine has a bounded source base.
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 9 ∣ 1 + p → Odd (n.factorization p) →
      ∃ q ∈ n.primeFactors, q ≤ Q ∧ p ∣ 1 + q ^ n.factorization q

-- For each fixed base, bound the exponents whose shifted power supplies such a prime.
def H2 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    q ∈ n.primeFactors →
    (∃ p ∈ n.primeFactors, 9 ∣ 1 + p ∧ Odd (n.factorization p) ∧
      p ∣ 1 + q ^ n.factorization q) → n.factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2.H2 := by
  rintro ⟨Q, hQ⟩ hE
  choose E hE using hE
  let B := ∑ q ∈ Finset.range (Q + 1), q ^ E q
  refine ⟨B + 3, ?_⟩
  intro n hn p hp _ ho hd
  have h9 : 9 ∣ 1 + p :=
    dvd_trans (pow_dvd_pow 3 (show 2 ≤ B + 3 by omega)) hd
  obtain ⟨q, hq, hle, hdiv⟩ := hQ n hn p hp h9 ho
  have hex := hE q n hn hq ⟨p, hp, h9, ho, hdiv⟩
  have hbase := (Nat.prime_of_mem_primeFactors hq).pos
  have hpow := Nat.pow_le_pow_right hbase hex
  have hsum : q ^ E q ≤ B :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (i ^ E i))
      (Finset.mem_range.mpr (show q < Q + 1 by omega))
  have hpbound := Nat.le_of_dvd (by positivity : 0 < 1 + q ^ n.factorization q) hdiv
  have hlow := Nat.le_of_dvd (by omega : 0 < 1 + p) hd
  have hg : B + 3 < 3 ^ (B + 3) := Nat.lt_pow_self (by decide : 1 < 3)
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
