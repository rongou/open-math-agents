import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2

/-- Bound the two-adic valuation of the seed exponent. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 →
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ k →
    padicValNat 2 (padicValNat 2 n) ≤ M

/-- Bound the odd primes occurring in the seed exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 →
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ k →
    ∀ r ∈ (padicValNat 2 n).primeFactors, r ≠ 2 → r ≤ M

/-- For a smooth exponent with bounded two-part, bounded seed support bounds
the exponent. Each additional odd prime-power layer supplies a cyclotomic
factor, with primitive divisors apart from the small exceptional indices. -/
def H3 : Prop :=
  ∀ k t M : ℕ, ∃ A : ℕ, ∀ a : ℕ, (2 ^ a + 1).primeFactors.card ≤ k →
    padicValNat 2 a ≤ t → (∀ r ∈ a.primeFactors, r ≠ 2 → r ≤ M) → a ≤ A

lemma support_bound (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have hb := congrArg (fun m : ℕ => m.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2.ucnt1052_formula n hn)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
    (2 * n).factorization 2 at hb
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two] at hb
  have hodd : (n.primeFactors.erase 2).card ≤ ∑ p ∈ n.primeFactors, f p := calc
    _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, f p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      have ho : Odd (p ^ n.factorization p) :=
        ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne).pow
      obtain ⟨u, hu⟩ := ho
      apply (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp
      exact ⟨u + 1, by omega⟩
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  change ∑ p ∈ n.primeFactors, f p = 1 + padicValNat 2 n at hb
  rw [hb] at hodd
  by_cases h : 2 ∈ n.primeFactors
  · rw [Finset.card_erase_of_mem h] at hodd
    omega
  · rw [Finset.erase_eq_of_notMem h] at hodd
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2.H2 := by
  intro ht hp ha k
  obtain ⟨t, ht⟩ := ht k
  obtain ⟨M, hp⟩ := hp k
  obtain ⟨A, ha⟩ := ha k t M
  refine ⟨A + 2, ?_⟩
  intro n P hn hP hmax hd hk
  have h := ha _ hk (ht n P hn hP hmax hd hk) (hp n P hn hP hmax hd hk)
  exact (Finset.card_le_card Finset.sdiff_subset).trans
    ((support_bound n hn).trans (Nat.add_le_add_right h 2))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2
