import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# The non-prime half of the prime below the bottom: Mersenne or composite

This is H2 of the parent: the odd half w = ordCompl₂(o + 1) of the bottom is a prime of S, and
its own odd half ordCompl₂(1 + w) is not prime. Split on whether that half is 1.

* H1: the half is 1, so 1 + w = 2^m and w = 2^m - 1 is a Mersenne prime; proved here that the
  exponent m is prime (`Nat.prime_of_pow_sub_one_prime`).
* H2: the half is composite (not 1 and not prime).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

open scoped BigOperators Classical


/-- The half of w is 1: w is a Mersenne prime 2^m - 1 with m prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          (ordCompl[2] (o+1)).Prime ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ordCompl[2] (1+p) = 1 ∧ ∃ m : ℕ, 1+p = 2^m ∧ m.Prime)).card ≤ K

/-- The half of w is composite. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ a.factorization 2 - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          (ordCompl[2] (o+1)).Prime ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ordCompl[2] (1+p) ≠ 1 ∧ ¬ (ordCompl[2] (1+p)).Prime)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₁) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          (ordCompl[2] (o+1)).Prime ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₁ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ordCompl[2] (1+p) = 1 ∧ ∃ m : ℕ, 1+p = 2^m ∧ m.Prime)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          (ordCompl[2] (o+1)).Prime ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ordCompl[2] (1+p) ≠ 1 ∧ ¬ (ordCompl[2] (1+p)).Prime)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have l1 : M₁ ≤ M := le_max_left ..
  have l2 : M₂ ≤ M := le_max_right ..
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          (ordCompl[2] (o+1)).Prime ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ¬ (ordCompl[2] (1+p)).Prime) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, s, o, oodd, qo, hs, mlt, six, run, wp, I1, p, pf, np⟩ := Finset.mem_filter.mp qh
    have mm (Mi : ℕ) (h : Mi ≤ M) : max 29 (max c Mi) < 2^s*o :=
      lt_of_le_of_lt (max_le_max_left 29 (max_le_max_left c h)) mlt
    have lift (Mi : ℕ) (h : Mi ≤ M) {y : ℕ} (hy : max c M < y) : max c Mi < y :=
      lt_of_le_of_lt (max_le_max_left c h) hy
    have ext (Mi : ℕ) (h : Mi ≤ M) : (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c Mi < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c Mi < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) :=
      fun p pf => ⟨lift Mi h (I1 p pf).1, (I1 p pf).2.1, (I1 p pf).2.2.1, (I1 p pf).2.2.2.1,
          fun r rf => ⟨lift Mi h ((I1 p pf).2.2.2.2 r rf).1, ((I1 p pf).2.2.2.2 r rf).2⟩⟩
    by_cases h1p : ordCompl[2] (1+p) = 1
    · have pp : p.Prime := Nat.prime_of_mem_primeFactors pf
      have e : 1 + p = 2^((1+p).factorization 2) := by
        have := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
        rw [h1p, mul_one] at this
        exact this.symm
      have pe : p = 2^((1+p).factorization 2) - 1 := by rw [← e, Nat.add_sub_cancel_left]
      have mp : ((1+p).factorization 2).Prime :=
        (Nat.prime_of_pow_sub_one_prime (by intro h0; rw [h0] at pe; norm_num at pe; exact pp.ne_one pe) (pe ▸ pp)).2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs, mm M₁ l1, six, run, wp,
        ext M₁ l1, p, pf, h1p, _, e, mp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs, mm M₂ l2, six, run, wp,
        ext M₂ l2, p, pf, h1p, np⟩)
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2
