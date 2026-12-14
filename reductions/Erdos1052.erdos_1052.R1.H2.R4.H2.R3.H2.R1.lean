import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R1

/-- A bounded set of source primes meets every pair whose shifted prime
powers share an odd prime divisor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∃ S ⊆ n.primeFactors, S.card ≤ A ∧
      ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
        ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + p ^ n.factorization p →
          q ∣ 1 + r ^ n.factorization r → p ∈ S ∨ r ∈ S

/-- For one shifted prime power, bound its odd prime divisors that
occur to even exponent in the perfect number. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, ((n.primeFactors.erase 2).filter fun q =>
      Even (n.factorization q) ∧ q ∣ 1 + p ^ n.factorization p).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn hs => ?_⟩
  obtain ⟨S, hS, hsize, hcover⟩ := hA n hn hs
  let D := fun p : ℕ => (n.primeFactors.erase 2).filter fun q =>
    Even (n.factorization q) ∧ q ∣ 1 + p ^ n.factorization p
  apply (Finset.card_le_card (t := S.biUnion D) ?_).trans
  · calc
      (S.biUnion D).card ≤ ∑ p ∈ S, (D p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S, B := Finset.sum_le_sum fun p hp => hB n hn hs p (hS hp)
      _ ≤ A * B := by simpa using Nat.mul_le_mul_right B hsize
  intro q hq
  obtain ⟨hbase, hk, he⟩ := Finset.mem_filter.mp hq
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hbase
  have hev := (OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3.parity_of_kernel_count hn hne).mpr he
  obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hk
  have source {s : ℕ} (h : s ∈ n.primeFactors.filter fun t =>
      Odd ((1 + t ^ n.factorization t).factorization q)) :
      s ∈ n.primeFactors ∧ q ∣ 1 + s ^ n.factorization s := by
    obtain ⟨hm, ho⟩ := Finset.mem_filter.mp h
    refine ⟨hm, ?_⟩
    by_contra hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at ho
    exact (by simpa using ho : False)
  obtain ⟨hp', hpd⟩ := source hp
  obtain ⟨hr', hrd⟩ := source hr
  rcases hcover p hp' r hr' hpr q (Nat.prime_of_mem_primeFactors hmem) hne hpd hrd with h | h
  · exact Finset.mem_biUnion.mpr ⟨p, h, Finset.mem_filter.mpr ⟨hbase, hev, hpd⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨r, h, Finset.mem_filter.mpr ⟨hbase, hev, hrd⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R1
