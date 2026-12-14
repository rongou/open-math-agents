import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# The two Mersenne exponents are ≡ 1 mod 4

This is H1 of the two-Mersenne fork: the bottom is explicit in the two prime exponents
j < l. Proved here (`mod5_exps`, via 2^4 = 1 in ZMod 5): 5 ∣ m = 2^j·Y (six-congruence condition), so 5 ∣ Y = 2^l - 2^(l-j) - 1; as j and l are odd,
2^l ≡ 2 or 3 and 2^(l-j) ≡ 1 or 4 (mod 5), and 2^l - 2^(l-j) ≡ 1 (mod 5) forces
l ≡ 1 and l - j ≡ 0 (mod 4). So j ≡ l ≡ 1 (mod 4). Then split l mod 8:
* H1: l ≡ 1 (mod 8).
* H2: l ≡ 5 (mod 8).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open scoped BigOperators Classical

/-- Two-Mersenne fork with j ≡ 1 mod 4 and l ≡ 1 mod 8. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (a.factorization 2 - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧ 31 ≤ j) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧
            ∃ Y : ℤ, Odd Y ∧ (m:ℤ) = 2^j * Y ∧
            ((2:ℤ)^j - 1) ∣ Y + 1 ∧ (m+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ j < l ∧ l ≤ 2*j ∧ Y = 2^l - 2^(l-j) - 1 ∧
            j % 4 = 1 ∧ l % 8 = 1)).card ≤ K

/-- Two-Mersenne fork with j ≡ 1 mod 4 and l ≡ 5 mod 8. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (a.factorization 2 - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧ 31 ≤ j) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧
            ∃ Y : ℤ, Odd Y ∧ (m:ℤ) = 2^j * Y ∧
            ((2:ℤ)^j - 1) ∣ Y + 1 ∧ (m+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ j < l ∧ l ≤ 2*j ∧ Y = 2^l - 2^(l-j) - 1 ∧
            j % 4 = 1 ∧ l % 8 = 5)).card ≤ K


theorem pw5 (n : ℕ) : (2:ZMod 5)^n = 2^(n%4) := by
  have h16 : (2:ZMod 5)^4 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h16, one_pow, one_mul]

theorem mod5_exps {k l : ℕ} (hl : Odd l) (hk : Odd k) (hkl : k < l)
    (h5 : (5:ℤ) ∣ 2^l - 2^(l-k) - 1) : l % 4 = 1 ∧ k % 4 = 1 := by
  have hz : ((2^l - 2^(l-k) - 1 : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5
  push_cast at hz
  rw [pw5 l, pw5 (l-k)] at hz
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hk
  have h1 : l % 4 = 1 ∨ l % 4 = 3 := by omega
  have h2 : (l-k) % 4 = 0 ∨ (l-k) % 4 = 2 := by omega
  have key : l % 4 = 1 ∧ (l-k) % 4 = 0 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hz <;>
      first | exact ⟨h1, h2⟩ | (exfalso; revert hz; decide)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₁) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧ 31 ≤ j) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧
            ∃ Y : ℤ, Odd Y ∧ (m:ℤ) = 2^j * Y ∧
            ((2:ℤ)^j - 1) ∣ Y + 1 ∧ (m+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ j < l ∧ l ≤ 2*j ∧ Y = 2^l - 2^(l-j) - 1 ∧
            j % 4 = 1 ∧ l % 8 = 1)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₂) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧ 31 ≤ j) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧
            ∃ Y : ℤ, Odd Y ∧ (m:ℤ) = 2^j * Y ∧
            ((2:ℤ)^j - 1) ∣ Y + 1 ∧ (m+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ j < l ∧ l ≤ 2*j ∧ Y = 2^l - 2^(l-j) - 1 ∧
            j % 4 = 1 ∧ l % 8 = 5)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have z1 : max c M₁ ≤ max c M := max_le_max_left c (le_max_left M₁ M₂)
  have z2 : max c M₂ ≤ max c M := max_le_max_left c (le_max_right M₁ M₂)
  have m1 : max 29 (max c M₁) ≤ max 29 (max c M) := max_le_max_left 29 z1
  have m2 : max 29 (max c M₂) ≤ max 29 (max c M) := max_le_max_left 29 z2
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∀ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j) ∧
(∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧ 31 ≤ j) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧
            ∃ Y : ℤ, Odd Y ∧ (m:ℤ) = 2^j * Y ∧
            ((2:ℤ)^j - 1) ∣ Y + 1 ∧ (m+1).primeFactors.card = 2 ∧
            ∃ l : ℕ, l.Prime ∧ j < l ∧ l ≤ 2*j ∧ Y = 2^l - 2^(l-j) - 1) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, m, qm, hdv, hlt, chain, six, np, sf, fork, hall, mrs, p0, p0f, j, e0, j29, jp, Y, hY, hm, der, hc2, l, lp, lt, rel, ho⟩ := Finset.mem_filter.mp qh
    have h5 : (5:ℤ) ∣ 2^l - 2^(l-j) - 1 := by
      rw [← ho]
      have d5 : (5:ℤ) ∣ (m:ℤ) := Int.natCast_dvd_natCast.mpr (six 5 (by simp))
      rw [hm] at d5
      have p5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      rcases p5.dvd_or_dvd d5 with h | h
      · exfalso
        have := p5.dvd_of_dvd_pow h
        omega
      · exact h
    have ko : Odd j := jp.odd_of_ne_two (by omega)
    have lo : Odd l := lp.odd_of_ne_two (by omega)
    obtain ⟨r1, r2⟩ := mod5_exps lo ko lt h5
    rcases (show l % 8 = 1 ∨ l % 8 = 5 by omega) with g | g
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, m1.trans_lt hlt, chain, six, np, sf,
          fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, p0, p0f, j, e0, j29, jp, Y, hY, hm, der, hc2, l, lp, lt, rel, ho, r2, g⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, m2.trans_lt hlt, chain, six, np, sf,
          fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, p0, p0f, j, e0, j29, jp, Y, hY, hm, der, hc2, l, lp, lt, rel, ho, r2, g⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
