import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# The one-step Mersenne leaf: is the half exactly the Mersenne prime?

This is H1 of the parent: a Mersenne prime x = 2^j - 1 of S (j prime) divides
D w = ordCompl₂(1 + w) for the given w = y. Split on whether D w is x itself:
* H1: D w = x, so 1 + w = 2^v · (2^j - 1) for v = v₂(1 + w)
  (`Nat.ordProj_mul_ordCompl_eq_self`).
* H2: D w ≠ x, so x is a proper divisor of D w.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators Classical

/-- The half D w is exactly the Mersenne prime x: 1 + w = 2^v · x. -/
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
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ n : ℕ, 1 ≤ n ∧
            (∀ i ≤ n, ((fun x => ordCompl[2] (1+x))^[i] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[i] p ∈ S ∧
              max c M < (fun x => ordCompl[2] (1+x))^[i] p ∧ ¬ (fun x => ordCompl[2] (1+x))^[i] p ∣ 2^a+1) ∧
            ¬ ((fun x => ordCompl[2] (1+x))^[n+1] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[n+1] p ≠ 1 ∧
            Squarefree ((fun x => ordCompl[2] (1+x))^[n+1] p) ∧
            (∀ r ∈ ((fun x => ordCompl[2] (1+x))^[n+1] p).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
            ∃ y x j : ℕ, j.Prime ∧ 1 + x = 2^j ∧ y ∈ S ∧ max c M < y ∧ ¬ y ∣ 2^a+1 ∧
              y ∣ ordCompl[2] (1+(fun x => ordCompl[2] (1+x))^[n] p) ∧
              x ∈ S ∧ max c M < x ∧ ¬ x ∣ 2^a+1 ∧ x ∣ ordCompl[2] (1+y) ∧
            ordCompl[2] (1+y) = x ∧ ∃ v : ℕ, 1 + y = 2^v * x)).card ≤ K

/-- The Mersenne prime x is a proper divisor of the half D w. -/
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
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ n : ℕ, 1 ≤ n ∧
            (∀ i ≤ n, ((fun x => ordCompl[2] (1+x))^[i] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[i] p ∈ S ∧
              max c M < (fun x => ordCompl[2] (1+x))^[i] p ∧ ¬ (fun x => ordCompl[2] (1+x))^[i] p ∣ 2^a+1) ∧
            ¬ ((fun x => ordCompl[2] (1+x))^[n+1] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[n+1] p ≠ 1 ∧
            Squarefree ((fun x => ordCompl[2] (1+x))^[n+1] p) ∧
            (∀ r ∈ ((fun x => ordCompl[2] (1+x))^[n+1] p).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
            ∃ y x j : ℕ, j.Prime ∧ 1 + x = 2^j ∧ y ∈ S ∧ max c M < y ∧ ¬ y ∣ 2^a+1 ∧
              y ∣ ordCompl[2] (1+(fun x => ordCompl[2] (1+x))^[n] p) ∧
              x ∈ S ∧ max c M < x ∧ ¬ x ∣ 2^a+1 ∧ x ∣ ordCompl[2] (1+y) ∧
            ordCompl[2] (1+y) ≠ x)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₁ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ n : ℕ, 1 ≤ n ∧
            (∀ i ≤ n, ((fun x => ordCompl[2] (1+x))^[i] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[i] p ∈ S ∧
              max c M₁ < (fun x => ordCompl[2] (1+x))^[i] p ∧ ¬ (fun x => ordCompl[2] (1+x))^[i] p ∣ 2^a+1) ∧
            ¬ ((fun x => ordCompl[2] (1+x))^[n+1] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[n+1] p ≠ 1 ∧
            Squarefree ((fun x => ordCompl[2] (1+x))^[n+1] p) ∧
            (∀ r ∈ ((fun x => ordCompl[2] (1+x))^[n+1] p).primeFactors, max c M₁ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
            ∃ y x j : ℕ, j.Prime ∧ 1 + x = 2^j ∧ y ∈ S ∧ max c M₁ < y ∧ ¬ y ∣ 2^a+1 ∧
              y ∣ ordCompl[2] (1+(fun x => ordCompl[2] (1+x))^[n] p) ∧
              x ∈ S ∧ max c M₁ < x ∧ ¬ x ∣ 2^a+1 ∧ x ∣ ordCompl[2] (1+y) ∧
            ordCompl[2] (1+y) = x ∧ ∃ v : ℕ, 1 + y = 2^v * x)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o k : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          1 ≤ k ∧ k ≤ s ∧ (∀ e : ℕ, k < e → e ≤ s+29 → 2^e*o+1 ∈ S) ∧
          ¬ (2^k*o+1).Prime ∧ Squarefree (2^k*o+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ n : ℕ, 1 ≤ n ∧
            (∀ i ≤ n, ((fun x => ordCompl[2] (1+x))^[i] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[i] p ∈ S ∧
              max c M₂ < (fun x => ordCompl[2] (1+x))^[i] p ∧ ¬ (fun x => ordCompl[2] (1+x))^[i] p ∣ 2^a+1) ∧
            ¬ ((fun x => ordCompl[2] (1+x))^[n+1] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[n+1] p ≠ 1 ∧
            Squarefree ((fun x => ordCompl[2] (1+x))^[n+1] p) ∧
            (∀ r ∈ ((fun x => ordCompl[2] (1+x))^[n+1] p).primeFactors, max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
            ∃ y x j : ℕ, j.Prime ∧ 1 + x = 2^j ∧ y ∈ S ∧ max c M₂ < y ∧ ¬ y ∣ 2^a+1 ∧
              y ∣ ordCompl[2] (1+(fun x => ordCompl[2] (1+x))^[n] p) ∧
              x ∈ S ∧ max c M₂ < x ∧ ¬ x ∣ 2^a+1 ∧ x ∣ ordCompl[2] (1+y) ∧
            ordCompl[2] (1+y) ≠ x)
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
            (∀ n : ℕ, 1 ≤ n → n ≤ s+29-k → ¬ p ∣ 2^n-1) ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (2^k*o+1).primeFactors, (ordCompl[2] (1+p)).Prime) ∧
          ∃ p ∈ (2^k*o+1).primeFactors, ∃ n : ℕ, 1 ≤ n ∧
            (∀ i ≤ n, ((fun x => ordCompl[2] (1+x))^[i] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[i] p ∈ S ∧
              max c M < (fun x => ordCompl[2] (1+x))^[i] p ∧ ¬ (fun x => ordCompl[2] (1+x))^[i] p ∣ 2^a+1) ∧
            ¬ ((fun x => ordCompl[2] (1+x))^[n+1] p).Prime ∧ (fun x => ordCompl[2] (1+x))^[n+1] p ≠ 1 ∧
            Squarefree ((fun x => ordCompl[2] (1+x))^[n+1] p) ∧
            (∀ r ∈ ((fun x => ordCompl[2] (1+x))^[n+1] p).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
            ∃ y x j : ℕ, j.Prime ∧ 1 + x = 2^j ∧ y ∈ S ∧ max c M < y ∧ ¬ y ∣ 2^a+1 ∧
              y ∣ ordCompl[2] (1+(fun x => ordCompl[2] (1+x))^[n] p) ∧
              x ∈ S ∧ max c M < x ∧ ¬ x ∣ 2^a+1 ∧ x ∣ ordCompl[2] (1+y)) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, hprime, p, pf, n, n1, data, npr, ne1, sqf, cln, y, x, j, jp, e, ys, yM, yn, ydv, xs, xM, xn, xdv⟩ := Finset.mem_filter.mp qh
    by_cases hD : ordCompl[2] (1+y) = x
    · apply Finset.mem_union_left
      have hv : 1 + y = 2^((1 + y).factorization 2) * x := by
        rw [← hD]
        exact (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m1.trans_lt hlt, six, k1, ks, above, np, sf,
        fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2.1,
          (fork p pf).2.2.2.1, (fork p pf).2.2.2.2.1,
          fun r hr => ⟨z1.trans_lt ((fork p pf).2.2.2.2.2 r hr).1, ((fork p pf).2.2.2.2.2 r hr).2⟩⟩, hprime,
        p, pf, n, n1,
        fun i hi => ⟨(data i hi).1, (data i hi).2.1, z1.trans_lt (data i hi).2.2.1, (data i hi).2.2.2⟩,
        npr, ne1, sqf, fun r hr => ⟨z1.trans_lt (cln r hr).1, (cln r hr).2⟩,
        y, x, j, jp, e, ys, z1.trans_lt yM, yn, ydv, xs, z1.trans_lt xM, xn, xdv, hD, _, hv⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt hlt, six, k1, ks, above, np, sf,
        fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2.1, (fork p pf).2.2.1,
          (fork p pf).2.2.2.1, (fork p pf).2.2.2.2.1,
          fun r hr => ⟨z2.trans_lt ((fork p pf).2.2.2.2.2 r hr).1, ((fork p pf).2.2.2.2.2 r hr).2⟩⟩, hprime,
        p, pf, n, n1,
        fun i hi => ⟨(data i hi).1, (data i hi).2.1, z2.trans_lt (data i hi).2.2.1, (data i hi).2.2.2⟩,
        npr, ne1, sqf, fun r hr => ⟨z2.trans_lt (cln r hr).1, (cln r hr).2⟩,
        y, x, j, jp, e, ys, z2.trans_lt yM, yn, ydv, xs, z2.trans_lt xM, xn, xdv, hD⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
