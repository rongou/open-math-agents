import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1

/-!
# A fork that is a product of two Mersenne primes is explicit

This is H1 of the card split: the all-Mersenne fork has exactly two prime factors, the
smallest-exponent one 2^k - 1 and another 2^l - 1 (l prime, `Nat.Prime.of_mersenne`). Proved here
(`two_fac`, using `two_adic_eq`): 2^k·o + 1 = (2^k - 1)(2^l - 1) with l ≠ k, hence l > k and o = 2^l - 2^(l-k) - 1. So the bottom of the run is determined by (k, l).
Then split on the size of l:
* H1: k < l ≤ 2k.
* H2: l > 2k.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators Classical

/-- Two-Mersenne fork with k < l ≤ 2k, explicit bottom. -/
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
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ k < l ∧ l ≤ 2*k ∧ (o:ℤ) = 2^l - 2^(l-k) - 1)).card ≤ K

/-- Two-Mersenne fork with l > 2k, explicit bottom. -/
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
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ k < l ∧ 2*k < l ∧ (o:ℤ) = 2^l - 2^(l-k) - 1)).card ≤ K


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

theorem two_fac {k l : ℕ} {o : ℤ} (oo : Odd o) (hk : 1 ≤ k) (hne : k ≠ l)
    (h : (2:ℤ)^k * o + 1 = (2^k - 1) * (2^l - 1)) :
    k < l ∧ o = 2^l - 2^(l-k) - 1 := by
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨d, rfl⟩ : ∃ d, l = k + 1 + d := ⟨l - (k+1), by omega⟩
    refine ⟨hl, ?_⟩
    have e : k + 1 + d - k = d + 1 := by omega
    rw [e]
    have h2 : (2:ℤ)^k ≠ 0 := pow_ne_zero _ two_ne_zero
    apply mul_left_cancel₀ h2
    rw [pow_add, pow_add] at h ⊢
    linear_combination h
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d, k = l + 1 + d := ⟨k - (l+1), by omega⟩
    have hY : Odd ((2:ℤ)^(l+1+d) - 2^(d+1) - 1) :=
      ⟨2^(l+d) - 2^d - 1, by rw [show l+1+d = (l+d)+1 by omega, pow_succ, pow_succ]; ring⟩
    have e1 : (2:ℤ)^(l+1+d) = 2^l * 2 * 2^d := by rw [pow_add, pow_add, pow_one]
    have e2 : (2:ℤ)^(d+1) = 2 * 2^d := by rw [pow_succ]; ring
    have key : (2:ℤ)^(l+1+d) * o = 2^l * (2^(l+1+d) - 2^(d+1) - 1) := by
      rw [e1, e2]
      rw [e1] at h
      linear_combination h
    have := two_adic_eq oo hY key
    omega

theorem mersenne_exp_prime {x j : ℕ} (hx : x.Prime) (e : 1 + x = 2^j) : j.Prime := by
  have hform : x = mersenne j := by unfold mersenne; omega
  exact Nat.Prime.of_mersenne (hform ▸ hx)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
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
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ k < l ∧ l ≤ 2*k ∧ (o:ℤ) = 2^l - 2^(l-k) - 1)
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
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ k < l ∧ 2*k < l ∧ (o:ℤ) = 2^l - 2^(l-k) - 1)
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
            (2^k - 1) ∣ o + 1 ∧ (2^k*o+1).primeFactors.card = 2) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, hall, mrs, kp, ord, p0, p0f, e0, der, hc2⟩ := Finset.mem_filter.mp qh
    obtain ⟨x, y, hxy, hpf⟩ := Finset.card_eq_two.mp hc2
    have prod : (2^k*o+1) = x * y := by
      have := Nat.prod_primeFactors_of_squarefree sf
      rw [hpf, Finset.prod_pair hxy] at this
      exact this.symm
    have ex : ∃ p1 ∈ (2^k*o+1).primeFactors, p1 ≠ p0 ∧ (2^k*o+1) = p0 * p1 := by
      have hp0 : p0 ∈ ({x, y} : Finset ℕ) := by rw [← hpf]; exact p0f
      rcases Finset.mem_insert.mp hp0 with h | h
      · subst h
        exact ⟨y, by rw [hpf]; simp, fun h' => hxy h'.symm, prod⟩
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨x, by rw [hpf]; simp, hxy, by rw [prod, mul_comm]⟩
    obtain ⟨p1, p1f, p10, prod2⟩ := ex
    obtain ⟨l, e1⟩ := hall p1 p1f
    have kl : k ≠ l := by
      rintro rfl
      omega
    have hz : (2:ℤ)^k * (o:ℤ) + 1 = (2^k - 1) * (2^l - 1) := by
      have hp0 : (p0:ℤ) = 2^k - 1 := by
        have : ((1 + p0 : ℕ) : ℤ) = ((2^k : ℕ) : ℤ) := by rw [e0]
        push_cast at this
        linarith
      have hp1 : (p1:ℤ) = 2^l - 1 := by
        have : ((1 + p1 : ℕ) : ℤ) = ((2^l : ℕ) : ℤ) := by rw [e1]
        push_cast at this
        linarith
      have : ((2^k*o+1 : ℕ) : ℤ) = ((p0*p1 : ℕ) : ℤ) := by rw [prod2]
      push_cast at this
      rw [this, hp0, hp1]
    obtain ⟨lt, ho⟩ := two_fac ((Int.odd_coe_nat o).mpr oodd) k1 kl hz
    have lp := mersenne_exp_prime (hp p1 (fork p1 p1f).2.1).1 e1
    by_cases hl2 : l ≤ 2*k
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m1.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, l, lp, lt, hl2, ho⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, l, lp, lt, by omega, ho⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
