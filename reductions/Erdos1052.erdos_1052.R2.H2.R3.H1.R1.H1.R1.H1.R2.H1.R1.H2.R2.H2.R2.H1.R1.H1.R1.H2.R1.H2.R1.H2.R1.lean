import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Mersenne factors of an all-Mersenne fork modulo 5

This is H2 of the parent: the fork N = 2^k*o+1 is squarefree and all its prime factors are
Mersenne primes 2^j - 1 with j > 4. Proved here (`mers_mod5`, `mod5_count`): each such factor is
≡ 1 or 2 (mod 5) (j ≡ 0 gives 5 ∣ p and j ≡ 2 (mod 4) gives 3 ∣ p), so N ≡ 2^T (mod 5) where
T is the number of factors ≡ 2 (mod 5). As 5 divides N - 1 (six-congruence condition), 4 ∣ T.
* H1: T = 0, i.e. every Mersenne factor is ≡ 1 (mod 5) (exponent ≡ 1 mod 4).
* H2: T ≥ 4 and 4 ∣ T.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Classical

/-- All Mersenne factors of the fork are ≡ 1 mod 5. -/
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
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card ≠ 2 ∧
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card ≥ 6 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card = 0)).card ≤ K

/-- At least four (and a multiple of four) Mersenne factors of the fork are ≡ 2 mod 5. -/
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
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card ≠ 2 ∧
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card ≥ 6 ∧
            4 ≤ ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card ∧ 4 ∣ ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card)).card ≤ K


theorem pw5' (n : ℕ) : (2:ZMod 5)^n = 2^(n%4) := by
  have h16 : (2:ZMod 5)^4 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h16, one_pow, one_mul]

theorem mers_mod5 {p j : ℕ} (pp : p.Prime) (b : 5 < p) (hj : 1 + p = 2^j) :
    p % 5 = 1 ∨ p % 5 = 2 := by
  have hz : ((p:ℕ) : ZMod 5) = 2^(j%4) - 1 := by
    rw [← pw5']
    have : ((1 + p : ℕ) : ZMod 5) = ((2^j : ℕ) : ZMod 5) := by rw [hj]
    push_cast at this
    linear_combination this
  have hm : ((p:ℕ) : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := by
    rw [ZMod.natCast_mod]
  have h4 : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h5 : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have h3 : ¬ (j % 4 = 2) := by
    intro h2
    have e : j = 2 * (j / 2) := by omega
    have d : 3 ∣ 2^j - 1 := by
      rw [e, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2^2) (j/2)
    have : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp this
    omega
  have h0 : ¬ (p % 5 = 0) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five pp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  rw [hm] at hz
  interval_cases hr : p % 5 <;> interval_cases hs : j % 4 <;> simp_all <;> revert hz <;> decide

theorem mod5_count {N : ℕ} (sf : Squarefree N) (h1 : N % 5 = 1)
    (hall : ∀ p ∈ N.primeFactors, ∃ j : ℕ, 1 + p = 2^j) (big : ∀ p ∈ N.primeFactors, 5 < p) :
    4 ∣ (N.primeFactors.filter (fun p => p % 5 = 2)).card := by
  classical
  have hN : ∏ p ∈ N.primeFactors, p = N := Nat.prod_primeFactors_of_squarefree sf
  have key : ((N:ℕ) : ZMod 5) = ∏ p ∈ N.primeFactors, (if p % 5 = 2 then (2:ZMod 5) else 1) := by
    conv_lhs => rw [← hN]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨j, hj⟩ := hall p hp
    have c := mers_mod5 (Nat.prime_of_mem_primeFactors hp) (big p hp) hj
    rw [← ZMod.natCast_mod p 5]
    rcases c with c | c <;> rw [c] <;> simp
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one] at key
  rw [← ZMod.natCast_mod N 5, h1, pw5'] at key
  have h4 := Nat.mod_lt (N.primeFactors.filter (fun p => p % 5 = 2)).card (show 0 < 4 by norm_num)
  apply Nat.dvd_of_mod_eq_zero
  interval_cases hc : (N.primeFactors.filter (fun p => p % 5 = 2)).card % 4 <;> revert key <;> decide

theorem n5 {x : ℕ} (h : 5 ∣ x) : (x + 1) % 5 = 1 := by omega

theorem big5 {p j : ℕ} (pp : p.Prime) (hj : 1 + p = 2^j) (h3 : ¬ p ∣ 2^2 - 1)
    (h5 : ¬ p ∣ 2^4 - 1) : 5 < p := by
  by_contra hc
  have p2 := pp.two_le
  interval_cases p
  · rcases j with _ | _ | j
    · simp at hj
    · simp at hj
    · rw [pow_succ, pow_succ] at hj; omega
  · exact h3 (by norm_num)
  · exact absurd pp (by norm_num)
  · exact h5 (by norm_num)

theorem le4 {k s : ℕ} (ks : k ≤ s) : 4 ≤ s + 29 - k := by omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card ≠ 2 ∧
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card ≥ 6 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card = 0)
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
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card ≠ 2 ∧
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card ≥ 6 ∧
            4 ≤ ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card ∧ 4 ∣ ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card)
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
          k.Prime ∧ s + 29 < 2*k ∧ ∃ p ∈ (2^k*o+1).primeFactors, 1 + p = 2^k ∧
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card ≠ 2 ∧
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card ≥ 6) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, x1, x2⟩ := Finset.mem_filter.mp qh
    have c4 : 4 ∣ ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card :=
      mod5_count sf (n5 (Dvd.dvd.mul_left (six 5 (by simp)) _)) hall (fun p pf => by
        obtain ⟨jj, hjj⟩ := hall p pf
        exact big5 (Nat.prime_of_mem_primeFactors pf) hjj ((fork p pf).2.2.2 2 (by norm_num) (le_trans (by norm_num) (le4 ks)))
          ((fork p pf).2.2.2 4 (by norm_num) (le4 ks)))
    rcases Nat.eq_zero_or_pos ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card with g0 | g0
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m1.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, x1, x2, g0⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, x1, x2, Nat.le_of_dvd g0 c4, c4⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
