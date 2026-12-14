import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2

/-! Factor each incoming unitary divisor sum using the odd part of its exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2_H2_R1

/-- Prime divisors of the factor selected by the power of two in the source exponent. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    ∀ q ∈ n.primeFactors, ∀ k m : ℕ, Odd m → n.factorization q = 2 ^ k * m →
    ∀ p : ℕ, p.Prime → Odd (n.factorization p) → p ∣ q ^ (2 ^ k) + 1 →
      padicValNat 3 (p + 1) ≤ B

/-- Prime divisors supplied by the complementary odd-degree quotient. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    ∀ q ∈ n.primeFactors, ∀ k m : ℕ, Odd m → n.factorization q = 2 ^ k * m →
    ∀ p : ℕ, p.Prime → Odd (n.factorization p) → p ∣ (q ^ n.factorization q + 1) / (q ^ (2 ^ k) + 1) →
      padicValNat 3 (p + 1) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hr p hp _ hodd
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 2
  rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hd
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hd
  have he : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp
    (by rw [Nat.support_factorization]; exact hq)
  obtain ⟨k, m, hm, hfac⟩ := Nat.exists_eq_two_pow_mul_odd he
  have hdiv : q ^ (2 ^ k) + 1 ∣ q ^ n.factorization q + 1 := by
    rw [hfac, pow_mul]
    simpa using hm.nat_add_dvd_pow_add_pow (q ^ (2 ^ k)) 1
  rw [Nat.add_comm, ← Nat.div_mul_cancel hdiv] at hdq
  rcases hpr.dvd_mul.mp hdq with hc | hl
  · exact (hB n hn hr q hq k m hm hfac p hpr hodd hc).trans (le_max_right _ _)
  · exact (hA n hn hr q hq k m hm hfac p hpr hodd hl).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2_H2_R1
