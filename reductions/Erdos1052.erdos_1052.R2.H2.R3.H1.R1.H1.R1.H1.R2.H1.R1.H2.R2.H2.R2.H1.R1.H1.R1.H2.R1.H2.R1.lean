import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1

/-!
# An all-Mersenne fork has an even number of prime factors

This is H2 of the card split: the all-Mersenne fork N = (2^k*o+1) does not have exactly two prime
factors. Proved here (`fork_mersenne2`, `mers_key2`): with 2^j₀ - 1 the smallest factor, the
other r - 1 factors are ≡ -1 mod 2^(j₀+1), so N ≡ (-1)^(r-1)·(2^j₀ - 1) mod 2^(j₀+1). Since
4 ∣ N - 1 here, this forces N - 1 = 2^j₀·(odd) with r - 1 odd: r is even. As r ≠ 0, 2:
* H1: the fork has exactly four Mersenne prime factors.
* H2: the fork has an even number ≥ 6 of Mersenne prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators Classical

/-- The all-Mersenne fork has exactly four prime factors. -/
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
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card = 4)).card ≤ K

/-- The all-Mersenne fork has an even number ≥ 6 of prime factors. -/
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
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card ≥ 6)).card ≤ K


theorem mers_prod (j0 : ℕ) : ∀ U : Finset ℕ, (∀ p ∈ U, ∃ j, j0 < j ∧ 1 + p = 2^j) →
    ∃ W : ℤ, (∏ p ∈ U, (p:ℤ)) = (-1)^U.card + 2^(j0+1) * W := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; exact ⟨0, by simp⟩
  | insert p U hpU ih =>
    intro h
    obtain ⟨W, hW⟩ := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    obtain ⟨j, hj, e⟩ := h p (Finset.mem_insert_self p U)
    obtain ⟨d, rfl⟩ : ∃ d, j = j0 + 1 + d := ⟨j - (j0+1), by omega⟩
    have ep : (p:ℤ) = 2^(j0+1) * 2^d - 1 := by
      have : ((1 + p : ℕ) : ℤ) = ((2^(j0+1+d) : ℕ) : ℤ) := by rw [e]
      push_cast at this
      rw [pow_add] at this
      linarith
    refine ⟨2^d * (-1)^U.card + (2^(j0+1) * 2^d - 1) * W, ?_⟩
    rw [Finset.prod_insert hpU, Finset.card_insert_of_notMem hpU, hW, ep, pow_succ]
    ring

theorem mers_key (m j0 c : ℕ) (W : ℤ) (j2 : 2 ≤ j0)
    (h : ((m:ℤ) + 1) = (2^j0 - 1) * ((-1)^c + 2^(j0+1) * W)) :
    ¬ (4:ℤ) ∣ m ∨ ∃ Y : ℤ, Odd Y ∧ (m:ℤ) = 2^j0 * Y := by
  obtain ⟨e, rfl⟩ : ∃ e, j0 = e + 2 := ⟨j0 - 2, by omega⟩
  rcases Nat.even_or_odd c with ce | co
  · left
    rw [ce.neg_one_pow] at h
    rintro ⟨B, hB⟩
    have : (4:ℤ) ∣ 2 := ⟨2^e + 2*2^e*W*(4*2^e-1) - B, by
      rw [pow_add, pow_succ] at h
      linear_combination h - hB⟩
    norm_num at this
  · right
    rw [co.neg_one_pow] at h
    refine ⟨2*W*(2^(e+2)-1) - 1, ⟨W*(2^(e+2)-1) - 1, by ring⟩, ?_⟩
    rw [pow_succ] at h
    linear_combination h

theorem two_adic_eq {k j : ℕ} {o Y : ℤ} (ho : Odd o) (hY : Odd Y)
    (h : (2:ℤ)^k * o = 2^j * Y) : k = j := by
  rcases lt_trichotomy k j with hl | he | hg
  · obtain ⟨d, rfl⟩ : ∃ d, j = k + 1 + d := ⟨j - (k+1), by omega⟩
    have : o = 2 * (2^d * Y) := by
      rw [pow_add, pow_add] at h
      have h2 : (2:ℤ)^k ≠ 0 := pow_ne_zero _ two_ne_zero
      apply mul_left_cancel₀ h2
      linear_combination h
    obtain ⟨r, hr⟩ := ho
    generalize 2^d * Y = Z at this
    omega
  · exact he
  · obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - (j+1), by omega⟩
    have : Y = 2 * (2^d * o) := by
      rw [pow_add, pow_add] at h
      have h2 : (2:ℤ)^j ≠ 0 := pow_ne_zero _ two_ne_zero
      apply mul_left_cancel₀ h2
      linear_combination -h
    obtain ⟨r, hr⟩ := hY
    generalize 2^d * o = Z at this
    omega

theorem mers_key2 (m j0 c : ℕ) (W : ℤ) (j2 : 2 ≤ j0)
    (h : ((m:ℤ) + 1) = (2^j0 - 1) * ((-1)^c + 2^(j0+1) * W)) :
    ¬ (4:ℤ) ∣ m ∨ (Odd c ∧ ∃ Y : ℤ, Odd Y ∧ (m:ℤ) = 2^j0 * Y) := by
  rcases Nat.even_or_odd c with ce | co
  · left
    rcases mers_key m j0 c W j2 h with h1 | ⟨Y, hY, hm⟩
    · exact h1
    · exfalso
      obtain ⟨e, rfl⟩ : ∃ e, j0 = e + 2 := ⟨j0 - 2, by omega⟩
      rw [ce.neg_one_pow, hm] at h
      obtain ⟨r, hr⟩ := hY
      have h4 : (2:ℤ)^(e+2) = 4*2^e := by rw [pow_add]; ring
      have h8 : (2:ℤ)^(e+2+1) = 8*2^e := by rw [pow_add, pow_add]; ring
      rw [hr, h4, h8] at h
      have : (4:ℤ) ∣ 2 := ⟨-2*2^e*r + 2*2^e*W*(4*2^e-1), by linear_combination h⟩
      norm_num at this
  · rcases mers_key m j0 c W j2 h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨co, h2⟩

theorem fork_mersenne2 (n : ℕ) (n2 : 2 ≤ n) (sf : Squarefree n)
    (hall : ∀ p ∈ n.primeFactors, ∃ j : ℕ, 1 + p = 2^j)
    (big : ∀ p ∈ n.primeFactors, ∀ j : ℕ, 1 + p = 2^j → 2 ≤ j) :
    ∃ p ∈ n.primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧
      (¬ (4:ℤ) ∣ (n:ℤ) - 1 ∨ (Even n.primeFactors.card ∧ ∃ Y : ℤ, Odd Y ∧ (n:ℤ) - 1 = 2^j * Y)) := by
  have ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  set p0 := n.primeFactors.min' ne with hp0
  have p0f : p0 ∈ n.primeFactors := Finset.min'_mem _ _
  obtain ⟨j0, e0⟩ := hall p0 p0f
  refine ⟨p0, p0f, j0, e0, ?_⟩
  have hU : ∀ q ∈ n.primeFactors.erase p0, ∃ j, j0 < j ∧ 1 + q = 2^j := by
    intro q hq
    obtain ⟨qne, qf⟩ := Finset.mem_erase.mp hq
    have le : p0 ≤ q := Finset.min'_le _ _ qf
    obtain ⟨j, ej⟩ := hall q qf
    refine ⟨j, ?_, ej⟩
    have : 2^j0 < 2^j := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  obtain ⟨W, hW⟩ := mers_prod j0 _ hU
  have prod : n = p0 * ∏ q ∈ n.primeFactors.erase p0, q := by
    rw [Finset.mul_prod_erase _ (fun q => q) p0f]
    exact (Nat.prod_primeFactors_of_squarefree sf).symm
  have hp : (p0:ℤ) = 2^j0 - 1 := by
    have : ((1 + p0 : ℕ) : ℤ) = ((2^j0 : ℕ) : ℤ) := by rw [e0]
    push_cast at this
    linarith
  have h : (((n - 1 : ℕ) : ℤ) + 1) = (2^j0 - 1) * ((-1)^(n.primeFactors.erase p0).card + 2^(j0+1) * W) := by
    rw [← hp, ← hW]
    have : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by push_cast [show 1 ≤ n by omega]; ring
    rw [this]
    conv_lhs => rw [prod]
    push_cast
    rfl
  have hn : ((n - 1 : ℕ) : ℤ) = (n:ℤ) - 1 := by push_cast [show 1 ≤ n by omega]; ring
  rcases mers_key2 (n-1) j0 _ W (big p0 p0f j0 e0) h with h1 | ⟨co, Y, hY, hYe⟩
  · left; rwa [hn] at h1
  · right
    refine ⟨?_, Y, hY, by rw [← hn, hYe]⟩
    rw [← Finset.card_erase_add_one p0f]
    exact co.add_one

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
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
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card = 4)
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
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card ≥ 6)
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
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card ≠ 2) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, hall, mrs, kp, ord, p0, p0f, e0, der, hc2⟩ := Finset.mem_filter.mp qh
    have big : ∀ p ∈ (2^k*o+1).primeFactors, ∀ j : ℕ, 1 + p = 2^j → 2 ≤ j := by
      intro p pf j e
      have := (hp p (fork p pf).2.1).1.two_le
      by_contra hj
      interval_cases j <;> simp at e <;> omega
    have n2 : 2 ≤ (2^k*o+1) := by have := Nat.one_le_two_pow (n := k); have := oodd.pos; nlinarith
    have ne : (2^k*o+1).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have c0 : (2^k*o+1).primeFactors.card ≠ 0 := (Finset.card_pos.mpr ne).ne'
    obtain ⟨_, _, _, _, h4 | ⟨ev, _⟩⟩ := fork_mersenne2 _ n2 sf hall big
    · push_cast at h4
      exfalso
      apply h4
      obtain ⟨e', he⟩ : ∃ e', k = e' + 2 := ⟨k - 2, by have := kp.two_le; omega⟩
      subst he
      exact ⟨2^e' * o, by push_cast; ring⟩
    have ge : (2^k*o+1).primeFactors.card = 4 ∨ (2^k*o+1).primeFactors.card ≥ 6 := by
      obtain ⟨r, hr⟩ := ev
      omega
    rcases ge with g | g
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m1.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, ev, g⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, ev, g⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
