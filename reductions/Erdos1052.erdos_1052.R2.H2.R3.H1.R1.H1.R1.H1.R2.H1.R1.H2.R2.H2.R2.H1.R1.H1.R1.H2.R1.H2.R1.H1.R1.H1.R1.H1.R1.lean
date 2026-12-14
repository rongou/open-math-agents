import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Mersenne factors of an all-Mersenne fork modulo 11

This is H1 of the parent: the fork N = 2^k*o+1 is squarefree, all its prime factors are
Mersenne primes 2^j - 1 with j ≡ 1 (mod 4) (all ≡ 1 mod 5), and none equals 31.
Proved here (`mers_mod11`, `mod11_count`): 5 ∤ j, so j ≡ 1, 3, 7, 9 (mod 10) and each factor is
≡ 1, 7, 6 or 5 (mod 11). Taking fifth powers (x^5 = ±1 in ZMod 11, = -1 exactly for 6 and 7),
N^5 ≡ (-1)^T (mod 11) with T the number of factors ≡ 6 or 7 (mod 11). As 11 divides N - 1
(six-congruence condition), T is even.
* H1: T = 0.
* H2: T ≥ 2 and T is even.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open scoped BigOperators Classical

/-- No Mersenne factor of the fork is ≡ 6 or 7 mod 11. -/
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
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card = 4 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card = 0 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 13 = 5)).card = 0 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 11 = 6 ∨ p % 11 = 7)).card = 0)).card ≤ K

/-- A positive even number of Mersenne factors of the fork are ≡ 6 or 7 mod 11. -/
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
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card = 4 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card = 0 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 13 = 5)).card = 0 ∧
            2 ≤ ((2^k*o+1).primeFactors.filter (fun p => p % 11 = 6 ∨ p % 11 = 7)).card ∧ Even ((2^k*o+1).primeFactors.filter (fun p => p % 11 = 6 ∨ p % 11 = 7)).card)).card ≤ K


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

theorem pw13 (n : ℕ) : (2:ZMod 13)^n = 2^(n%12) := by
  have h : (2:ZMod 13)^12 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod n 12, pow_add, pow_mul, h, one_pow, one_mul]

theorem mers_mod13 {p j : ℕ} (pp : p.Prime) (b : 7 < p) (hj : 1 + p = 2^j) (h5 : p % 5 = 1) :
    p % 13 = 1 ∨ p % 13 = 5 := by
  have e : ((1 + p : ℕ) : ZMod 5) = ((2^j : ℕ) : ZMod 5) := by rw [hj]
  push_cast at e
  rw [pw5', ← ZMod.natCast_mod p 5, h5] at e
  have j4 : j % 4 = 1 := by
    have := Nat.mod_lt j (show 0 < 4 by norm_num)
    interval_cases hs : j % 4 <;> first | rfl | (revert e; decide)
  have j3 : j % 3 ≠ 0 := by
    intro h0
    have ej : j = 3 * (j / 3) := by omega
    have d : 7 ∣ 2^j - 1 := by
      rw [ej, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2^3) (j/3)
    have : 7 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) pp).mp this
    omega
  have e13 : ((1 + p : ℕ) : ZMod 13) = ((2^j : ℕ) : ZMod 13) := by rw [hj]
  push_cast at e13
  rw [pw13, ← ZMod.natCast_mod p 13] at e13
  have j12 : j % 12 = 1 ∨ j % 12 = 5 := by omega
  have h13 := Nat.mod_lt p (show 0 < 13 by norm_num)
  rcases j12 with g | g <;> rw [g] at e13 <;> interval_cases hr : p % 13 <;> first | (left; rfl) | (right; rfl) | (exfalso; revert e13; decide)

theorem mod13_count {N : ℕ} (sf : Squarefree N) (h1 : N % 13 = 1)
    (hall : ∀ p ∈ N.primeFactors, ∃ j : ℕ, 1 + p = 2^j) (big : ∀ p ∈ N.primeFactors, 7 < p)
    (h5 : ∀ p ∈ N.primeFactors, p % 5 = 1) :
    4 ∣ (N.primeFactors.filter (fun p => p % 13 = 5)).card := by
  classical
  have hN : ∏ p ∈ N.primeFactors, p = N := Nat.prod_primeFactors_of_squarefree sf
  have key : ((N:ℕ) : ZMod 13) = ∏ p ∈ N.primeFactors, (if p % 13 = 5 then (5:ZMod 13) else 1) := by
    conv_lhs => rw [← hN]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨j, hj⟩ := hall p hp
    have c := mers_mod13 (Nat.prime_of_mem_primeFactors hp) (big p hp) hj (h5 p hp)
    rw [← ZMod.natCast_mod p 13]
    rcases c with c | c <;> rw [c] <;> simp
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one] at key
  rw [← ZMod.natCast_mod N 13, h1] at key
  have h4 : (5:ZMod 13)^4 = 1 := by decide
  rw [← Nat.div_add_mod (N.primeFactors.filter (fun p => p % 13 = 5)).card 4, pow_add, pow_mul,
    h4, one_pow, one_mul] at key
  have h4 := Nat.mod_lt (N.primeFactors.filter (fun p => p % 13 = 5)).card (show 0 < 4 by norm_num)
  apply Nat.dvd_of_mod_eq_zero
  interval_cases hc : (N.primeFactors.filter (fun p => p % 13 = 5)).card % 4 <;> revert key <;> decide

theorem all5 {N : ℕ} (hall : ∀ p ∈ N.primeFactors, ∃ j : ℕ, 1 + p = 2^j)
    (big : ∀ p ∈ N.primeFactors, 5 < p)
    (h0 : (N.primeFactors.filter (fun p => p % 5 = 2)).card = 0) :
    ∀ p ∈ N.primeFactors, p % 5 = 1 := by
  intro p hp
  obtain ⟨j, hj⟩ := hall p hp
  rcases mers_mod5 (Nat.prime_of_mem_primeFactors hp) (big p hp) hj with c | c
  · exact c
  · exfalso
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 hp c

theorem big7 {p j : ℕ} (pp : p.Prime) (hj : 1 + p = 2^j) (h3 : ¬ p ∣ 2^2 - 1)
    (h5 : ¬ p ∣ 2^4 - 1) (h7 : ¬ p ∣ 2^3 - 1) : 7 < p := by
  have := big5 pp hj h3 h5
  by_contra hc
  interval_cases p
  · exact absurd pp (by norm_num)
  · exact h7 (by norm_num)

theorem n13 {x : ℕ} (h : 13 ∣ x) : (x + 1) % 13 = 1 := by omega

theorem pw11 (n : ℕ) : (2:ZMod 11)^n = 2^(n%10) := by
  have h : (2:ZMod 11)^10 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod n 10, pow_add, pow_mul, h, one_pow, one_mul]

theorem mers_mod11 {p j : ℕ} (pp : p.Prime) (b : 7 < p) (hj : 1 + p = 2^j) (h5 : p % 5 = 1)
    (h31 : ¬ p ∣ 2^5 - 1) : p % 11 = 1 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 7 := by
  have e : ((1 + p : ℕ) : ZMod 5) = ((2^j : ℕ) : ZMod 5) := by rw [hj]
  push_cast at e
  rw [pw5', ← ZMod.natCast_mod p 5, h5] at e
  have j4 : j % 4 = 1 := by
    have := Nat.mod_lt j (show 0 < 4 by norm_num)
    interval_cases hs : j % 4 <;> first | rfl | (revert e; decide)
  have j5 : j % 5 ≠ 0 := by
    intro h0
    have ej : j = 5 * (j / 5) := by omega
    have d : 31 ∣ 2^j - 1 := by
      rw [ej, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2^5) (j/5)
    have : p ∣ 31 := by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) pp).mp (by omega : 31 ∣ p)
      rw [this]
    exact h31 (by simpa using this)
  have e11 : ((1 + p : ℕ) : ZMod 11) = ((2^j : ℕ) : ZMod 11) := by rw [hj]
  push_cast at e11
  rw [pw11, ← ZMod.natCast_mod p 11] at e11
  have j10 : j % 10 = 1 ∨ j % 10 = 3 ∨ j % 10 = 7 ∨ j % 10 = 9 := by omega
  have h11 := Nat.mod_lt p (show 0 < 11 by norm_num)
  rcases j10 with g | g | g | g <;> rw [g] at e11 <;> interval_cases hr : p % 11 <;>
    first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) | (right; right; right; rfl) |
      (exfalso; revert e11; decide)

theorem tri11 {N : ℕ} (sf : Squarefree N) (h1 : N % 11 = 1) (c3 : N.primeFactors.card = 3)
    (cls : ∀ p ∈ N.primeFactors, p % 11 = 1 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 7) :
    (∀ p ∈ N.primeFactors, p % 11 = 1) ∨ (∀ p ∈ N.primeFactors, p % 11 ≠ 1) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := Finset.card_eq_three.mp c3
  have hN : ∏ p ∈ N.primeFactors, p = N := Nat.prod_primeFactors_of_squarefree sf
  rw [he, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_insert (by simp [hyz]),
    Finset.prod_singleton] at hN
  have m : (x % 11) * ((y % 11) * (z % 11)) % 11 = 1 := by
    rw [← h1, ← hN, Nat.mul_mod x (y * z), Nat.mul_mod y z]
    simp [Nat.mul_mod, Nat.mod_mod]
  have cx := cls x (by rw [he]; simp)
  have cy := cls y (by rw [he]; simp)
  have cz := cls z (by rw [he]; simp)
  rw [he]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  rcases cx with hx | hx | hx | hx <;> rcases cy with hy | hy | hy | hy <;>
    rcases cz with hz | hz | hz | hz <;> rw [hx, hy, hz] at m <;> norm_num at m <;> omega

theorem n11 {x : ℕ} (h : 11 ∣ x) : (x + 1) % 11 = 1 := by omega

theorem mod11_count {N : ℕ} (sf : Squarefree N) (h1 : N % 11 = 1)
    (cls : ∀ p ∈ N.primeFactors, p % 11 = 1 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 7) :
    Even (N.primeFactors.filter (fun p => p % 11 = 6 ∨ p % 11 = 7)).card := by
  classical
  have hN : ∏ p ∈ N.primeFactors, p = N := Nat.prod_primeFactors_of_squarefree sf
  have key : ((N:ℕ) : ZMod 11)^5 =
      ∏ p ∈ N.primeFactors, (if p % 11 = 6 ∨ p % 11 = 7 then (-1:ZMod 11) else 1) := by
    conv_lhs => rw [← hN]
    push_cast
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← ZMod.natCast_mod p 11]
    rcases cls p hp with c | c | c | c <;> rw [c] <;> decide
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one] at key
  rw [← ZMod.natCast_mod N 11, h1] at key
  rcases Nat.even_or_odd (N.primeFactors.filter (fun p => p % 11 = 6 ∨ p % 11 = 7)).card with e | o
  · exact e
  · rw [o.neg_one_pow] at key
    exact absurd key (by decide)

theorem two_le_of {n : ℕ} (h : 0 < n) (e : Even n) : 2 ≤ n := by
  obtain ⟨r, hr⟩ := e
  omega

theorem le5 {k s : ℕ} (ks : k ≤ s) : 5 ≤ s + 29 - k := by omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card = 4 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card = 0 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 13 = 5)).card = 0 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 11 = 6 ∨ p % 11 = 7)).card = 0)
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
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card = 4 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card = 0 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 13 = 5)).card = 0 ∧
            2 ≤ ((2^k*o+1).primeFactors.filter (fun p => p % 11 = 6 ∨ p % 11 = 7)).card ∧ Even ((2^k*o+1).primeFactors.filter (fun p => p % 11 = 6 ∨ p % 11 = 7)).card)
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
            Even (2^k*o+1).primeFactors.card ∧ (2^k*o+1).primeFactors.card = 4 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 5 = 2)).card = 0 ∧
            ((2^k*o+1).primeFactors.filter (fun p => p % 13 = 5)).card = 0) ⊆ A₁ ∪ A₂ := by
    intro q qh
    obtain ⟨qs, qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, x1, x2, y1, w1⟩ := Finset.mem_filter.mp qh
    have a5 := all5 hall (fun p pf => by
          obtain ⟨jj, hjj⟩ := hall p pf
          exact big5 (Nat.prime_of_mem_primeFactors pf) hjj ((fork p pf).2.2.2 2 (by norm_num) (le_trans (by norm_num) (le4 ks))) ((fork p pf).2.2.2 4 (by norm_num) (le4 ks))) y1
    have cl : ∀ p ∈ (2^k*o+1).primeFactors, p % 11 = 1 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 7 := by
      intro p pf
      obtain ⟨jj, hjj⟩ := hall p pf
      exact mers_mod11 (Nat.prime_of_mem_primeFactors pf) (big7 (Nat.prime_of_mem_primeFactors pf) hjj ((fork p pf).2.2.2 2 (by norm_num) (le_trans (by norm_num) (le4 ks))) ((fork p pf).2.2.2 4 (by norm_num) (le4 ks)) ((fork p pf).2.2.2 3 (by norm_num) (le_trans (by norm_num) (le4 ks)))) hjj (a5 p pf)
        ((fork p pf).2.2.2 5 (by norm_num) (le5 ks))
    have ev := mod11_count sf (n11 (Dvd.dvd.mul_left (six 11 (by simp)) _)) cl
    rcases Nat.eq_zero_or_pos ((2^k*o+1).primeFactors.filter (fun p => p % 11 = 6 ∨ p % 11 = 7)).card with g0 | g0
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m1.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, x1, x2, y1, w1, g0⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨qs, qf, s, o, k, oodd, qo, hs, m2.trans_lt hlt, six, k1, ks, above, np, sf,
          fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2⟩, hall, mrs, kp, ord, p0, p0f, e0, der, hc2, x1, x2, y1, w1, two_le_of g0 ev, ev⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
