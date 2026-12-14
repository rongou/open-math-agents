import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1

/-!
# The all-Mersenne fork: a congruence, and two factors or more

This is H2 of the 2-adic split of an all-Mersenne fork. Proved here: the smallest fork prime 2^k - 1 divides 2^k·o + 1 = (2^k - 1)·o + (o + 1), so 2^k - 1 ∣ o + 1.
Then split on the number of fork primes (≥ 2, since the fork is composite and squarefree):
* H1: the fork is a product of exactly two Mersenne primes.
* H2: the fork has at least three (in fact an even number ≥ 4 of) Mersenne prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1

open scoped BigOperators Classical

/-- The all-Mersenne fork has exactly two prime factors. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j ∧ j.Prime ∧ 31 ≤ j) ∧
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k ∧
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2)).card ≤ K

/-- The all-Mersenne fork does not have exactly two prime factors. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j ∧ j.Prime ∧ 31 ≤ j) ∧
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k ∧
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card ≠ 2)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  let M := max M₁ M₂
  refine ⟨M, K₁ + K₂, ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
  set t := a.factorization 2 with ht_def
  let F := 2^(2^t)+1
  let A₁ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₁) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j ∧ j.Prime ∧ 31 ≤ j) ∧
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k ∧
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j ∧ j.Prime ∧ 31 ≤ j) ∧
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k ∧
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card ≠ 2)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have z1 : max c M₁ ≤ max c M := max_le_max_left c (le_max_left M₁ M₂)
  have z2 : max c M₂ ≤ max c M := max_le_max_left c (le_max_right M₁ M₂)
  have m1 : max 29 (max c M₁) ≤ max 29 (max c M) := max_le_max_left 29 z1
  have m2 : max 29 (max c M₂) ≤ max 29 (max c M) := max_le_max_left 29 z2
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (2^k*o+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ s+29-k < j ∧ j.Prime ∧ 31 ≤ j) ∧
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, hall, mrs, kp, ord, p0, p0f, e0⟩ := Finset.mem_filter.mp qh
    have der : (2^k - 1) ∣ o + 1 := by
      have h1 : 2^k*o+1 = p0*o + (o+1) := by
        have : 2^k = p0 + 1 := by omega
        rw [this]; ring
      rw [show 2^k - 1 = p0 by omega]
      have := Nat.dvd_of_mem_primeFactors p0f
      rw [h1] at this
      exact (Nat.dvd_add_right (dvd_mul_right p0 o)).mp this
    by_cases hc2 : (2^k*o+1).primeFactors.card = 2
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m1.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1
