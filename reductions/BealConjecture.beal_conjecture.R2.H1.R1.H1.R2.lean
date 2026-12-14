import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Reduction BealConjecture.beal_conjecture.R2.H1.R1.H1.R2 of step BealConjecture.beal_conjecture.R2.H1.R1.H1
-- Credit: @njridings
-- Reduces all exponents (x, y, z) to {4} union {odd primes} while preserving coprimality,
-- distinct prime divisors p, q | c, and non-power-of-two bases; kills both (4, 4, 4) via
-- fermatLastTheoremFour and (3, 3, 3) via fermatLastTheoremThree directly in main;
-- proves full pairwise coprimality (a.Coprime c, b.Coprime c), 6 <= c unconditionally,
-- and 15 <= c whenever c is odd; and splits cleanly into three disjoint families:
--   H1: Unit-base / Catalan boundary (a = 1 or b = 1), normalized to 1 + u^e != c^z with 3 <= u, 6 <= c.
--   H2: Non-unit bases (3 <= a, 3 <= b) with 2 | c (6 <= c, a, b odd, 8 | a^x + b^y).
--   H3: Non-unit bases (3 <= a, 3 <= b) with c odd (15 <= c, opposite parity of a, b, 8 | even term).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2

private theorem reduced_exponent {n : ℕ} (hn : 2 < n) :
    ∃ e k : ℕ, 0 < k ∧ n = k * e ∧ (e = 4 ∨ (2 < e ∧ e.Prime)) := by
  by_cases h4 : 4 ∣ n
  · obtain ⟨k, hk⟩ := h4
    exact ⟨4, k, by omega, by omega, Or.inl rfl⟩
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, hm⟩ := h2
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hpne : p ≠ 2 := by
      rintro rfl
      obtain ⟨j, hj⟩ := hpm
      exact h4 ⟨j, by omega⟩
    obtain ⟨j, hj⟩ := hpm
    have hjpos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, mul_zero] at hj
      omega
    refine ⟨p, 2 * j, by omega, ?_, Or.inr ⟨lt_of_le_of_ne hp.two_le (Ne.symm hpne), hp⟩⟩
    rw [hm, hj]
    ring
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hpne : p ≠ 2 := by
      rintro rfl
      exact h2 hpn
    obtain ⟨j, hj⟩ := hpn
    have hjpos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, mul_zero] at hj
      omega
    exact ⟨p, j, hjpos, hj.trans (Nat.mul_comm _ _),
      Or.inr ⟨lt_of_le_of_ne hp.two_le (Ne.symm hpne), hp⟩⟩

private theorem eq_pow_two_of_prime_dvd_eq_two :
    ∀ n : ℕ, 0 < n → (∀ r : ℕ, r.Prime → r ∣ n → r = 2) → ∃ t : ℕ, n = 2 ^ t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h2
    by_cases hn1 : n = 1
    · exact ⟨0, by rw [hn1]; rfl⟩
    · set r := n.minFac
      have hrp : r.Prime := Nat.minFac_prime hn1
      have hrn : r ∣ n := Nat.minFac_dvd n
      have hr2 : r = 2 := h2 r hrp hrn
      obtain ⟨d, hd⟩ := hrn
      rw [hr2] at hd
      have hdpos : 0 < d := by omega
      have hdlt : d < n := by omega
      have hd2 : ∀ l : ℕ, l.Prime → l ∣ d → l = 2 :=
        fun l hl hld => h2 l hl (dvd_trans hld ⟨2, by rw [hd, mul_comm]⟩)
      obtain ⟨t, ht⟩ := ih d hdlt hdpos hd2
      exact ⟨t + 1, by rw [hd, ht, pow_succ']⟩

private theorem not_pow_two_of_pow {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hnot2 : ¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) : ¬ ∃ j : ℕ, 0 < j ∧ a ^ m = 2 ^ j := by
  rintro ⟨j, hj, heq⟩
  have h2 : ∀ r : ℕ, r.Prime → r ∣ a → r = 2 := by
    intro r hr hra
    have hr2j : r ∣ 2 ^ j := by rw [← heq]; exact dvd_pow hra (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hr2j)
  obtain ⟨t, ht⟩ := eq_pow_two_of_prime_dvd_eq_two a ha h2
  by_cases ht0 : t = 0
  · rw [ht, ht0, pow_zero, one_pow] at heq
    have h2j : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  · exact hnot2 ⟨t, by omega, ht⟩

private theorem pairwise_coprime_of_eq {a b c x y z : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hab : a.Coprime b) (heq : a ^ x + b ^ y = c ^ z) :
    a.Coprime c ∧ b.Coprime c := by
  refine ⟨Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_⟩
  · intro r hr hra hrc
    have hrax : r ∣ a ^ x := dvd_pow hra hx
    have hrcz : r ∣ c ^ z := dvd_pow hrc hz
    rw [← heq] at hrcz
    have hrby : r ∣ b ^ y := (Nat.dvd_add_right hrax).mp hrcz
    have hrb : r ∣ b := hr.dvd_of_dvd_pow hrby
    have hrg : r ∣ a.gcd b := Nat.dvd_gcd hra hrb
    rw [hab.gcd_eq_one] at hrg
    exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
  · intro r hr hrb hrc
    have hrby : r ∣ b ^ y := dvd_pow hrb hy
    have hrcz : r ∣ c ^ z := dvd_pow hrc hz
    rw [← heq] at hrcz
    have hrax : r ∣ a ^ x := (Nat.dvd_add_left hrby).mp hrcz
    have hra : r ∣ a := hr.dvd_of_dvd_pow hrax
    have hrg : r ∣ a.gcd b := Nat.dvd_gcd hra hrb
    rw [hab.gcd_eq_one] at hrg
    exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)

private theorem six_le_of_two_primes {c p q : ℕ} (hc : 0 < c) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpc : p ∣ c) (hqc : q ∣ c) : 6 ≤ c := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hpqc : p * q ∣ c := hcop.mul_dvd_of_dvd_of_dvd hpc hqc
  have hle : p * q ≤ c := Nat.le_of_dvd hc hpqc
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have h6 : 6 ≤ p * q := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hq3 : 3 ≤ q := by omega
      nlinarith
    · have hp3 : 3 ≤ p := by omega
      nlinarith
  omega

private theorem fifteen_le_of_two_odd_primes {c p q : ℕ} (hc : 0 < c) (hco : c % 2 = 1)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpc : p ∣ c) (hqc : q ∣ c) : 15 ≤ c := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hpqc : p * q ∣ c := hcop.mul_dvd_of_dvd_of_dvd hpc hqc
  have hle : p * q ≤ c := Nat.le_of_dvd hc hpqc
  have hpne2 : p ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hpc
    omega
  have hqne2 : q ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqc
    omega
  have hpne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
  have hqne4 : q ≠ 4 := fun h => by subst h; norm_num at hq
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h15 : 15 ≤ p * q := by
    by_cases hp3e : p = 3
    · have hq5 : 5 ≤ q := by omega
      nlinarith
    · have hp5 : 5 ≤ p := by omega
      nlinarith
  omega

private theorem pow_mod2 {x n : ℕ} (hn : n ≠ 0) : x ^ n % 2 = x % 2 := by
  by_cases hx : x % 2 = 0
  · rw [Nat.pow_mod, hx, zero_pow hn]
    rfl
  · have hx1 : x % 2 = 1 := by omega
    rw [Nat.pow_mod, hx1, one_pow]
    rfl

def H1 : Prop :=
  ∀ u c e z p q : ℕ, 3 ≤ u → 6 ≤ c →
    (e = 4 ∨ (2 < e ∧ e.Prime)) → (z = 4 ∨ (2 < z ∧ z.Prime)) →
    u.Coprime c → (¬ ∃ j : ℕ, 0 < j ∧ u = 2 ^ j) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    1 + u ^ e ≠ c ^ z

def H2 : Prop :=
  ∀ a b c x y z p q : ℕ, 3 ≤ a → 3 ≤ b → 6 ≤ c →
    (x = 4 ∨ (2 < x ∧ x.Prime)) → (y = 4 ∨ (2 < y ∧ y.Prime)) →
    (z = 4 ∨ (2 < z ∧ z.Prime)) →
    ¬ (x = 4 ∧ y = 4 ∧ z = 4) → ¬ (x = 3 ∧ y = 3 ∧ z = 3) →
    a.Coprime b → a.Coprime c → b.Coprime c →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    2 ∣ c → a % 2 = 1 → b % 2 = 1 → 8 ∣ a ^ x + b ^ y →
    a ^ x + b ^ y ≠ c ^ z

def H3 : Prop :=
  ∀ a b c x y z p q : ℕ, 3 ≤ a → 3 ≤ b → 15 ≤ c →
    (x = 4 ∨ (2 < x ∧ x.Prime)) → (y = 4 ∨ (2 < y ∧ y.Prime)) →
    (z = 4 ∨ (2 < z ∧ z.Prime)) →
    ¬ (x = 4 ∧ y = 4 ∧ z = 4) → ¬ (x = 3 ∧ y = 3 ∧ z = 3) →
    a.Coprime b → a.Coprime c → b.Coprime c →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    c % 2 = 1 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ 8 ∣ a ^ x) ∨ (2 ∣ b ∧ a % 2 = 1 ∧ 8 ∣ b ^ y)) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 h3 a b c x y z p q ha hb hc hx hy hz hab ha2 hb2 hp hq hpq hpc hqc heq
  obtain ⟨x', mx, hmx, hxeq, hx'⟩ := reduced_exponent hx
  obtain ⟨y', my, hmy, hyeq, hy'⟩ := reduced_exponent hy
  obtain ⟨z', mz, hmz, hzeq, hz'⟩ := reduced_exponent hz
  set A := a ^ mx
  set B := b ^ my
  set C := c ^ mz
  have hApos : 0 < A := pow_pos ha mx
  have hBpos : 0 < B := pow_pos hb my
  have hCpos : 0 < C := pow_pos hc mz
  have heq' : A ^ x' + B ^ y' = C ^ z' := by
    dsimp only [A, B, C]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← hxeq, ← hyeq, ← hzeq]
    exact heq
  have hx'3 : 3 ≤ x' := by rcases hx' with rfl | ⟨h, _⟩ <;> omega
  have hy'3 : 3 ≤ y' := by rcases hy' with rfl | ⟨h, _⟩ <;> omega
  have hz'3 : 3 ≤ z' := by rcases hz' with rfl | ⟨h, _⟩ <;> omega
  have hAB : A.Coprime B := (hab.pow_left mx).pow_right my
  have ⟨hAC, hBC⟩ := pairwise_coprime_of_eq (by omega) (by omega) (by omega) hAB heq'
  have hA2 : ¬ ∃ j : ℕ, 0 < j ∧ A = 2 ^ j := not_pow_two_of_pow ha hmx ha2
  have hB2 : ¬ ∃ j : ℕ, 0 < j ∧ B = 2 ^ j := not_pow_two_of_pow hb hmy hb2
  have hpC : p ∣ C := dvd_pow hpc (by omega)
  have hqC : q ∣ C := dvd_pow hqc (by omega)
  have hC6 : 6 ≤ C := six_le_of_two_primes hCpos hp hq hpq hpC hqC
  have hno444 : ¬ (x' = 4 ∧ y' = 4 ∧ z' = 4) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact fermatLastTheoremFour A B C (by omega) (by omega) (by omega) heq'
  have hno333 : ¬ (x' = 3 ∧ y' = 3 ∧ z' = 3) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact fermatLastTheoremThree A B C (by omega) (by omega) (by omega) heq'
  by_cases hA1 : A = 1
  · have hBne1 : B ≠ 1 := by
      intro hB1
      rw [hA1, hB1, one_pow, one_pow] at heq'
      have hCz : 6 ≤ C ^ z' := by
        calc 6 ≤ C := hC6
          _ = C ^ 1 := (pow_one C).symm
          _ ≤ C ^ z' := Nat.pow_le_pow_right hCpos (by omega)
      omega
    have hBne2 : B ≠ 2 := fun h => hB2 ⟨1, by decide, by rw [h]; rfl⟩
    have hB3 : 3 ≤ B := by omega
    rw [hA1, one_pow] at heq'
    exact h1 B C y' z' p q hB3 hC6 hy' hz' hBC hB2 hp hq hpq hpC hqC heq'
  · by_cases hB1 : B = 1
    · have hAne2 : A ≠ 2 := fun h => hA2 ⟨1, by decide, by rw [h]; rfl⟩
      have hA3 : 3 ≤ A := by omega
      rw [hB1, one_pow, add_comm] at heq'
      exact h1 A C x' z' p q hA3 hC6 hx' hz' hAC hA2 hp hq hpq hpC hqC heq'
    · have hAne2 : A ≠ 2 := fun h => hA2 ⟨1, by decide, by rw [h]; rfl⟩
      have hBne2 : B ≠ 2 := fun h => hB2 ⟨1, by decide, by rw [h]; rfl⟩
      have hA3 : 3 ≤ A := by omega
      have hB3 : 3 ≤ B := by omega
      by_cases h2C : 2 ∣ C
      · have hAodd : A % 2 = 1 := by
          by_contra hAe
          have h2A : 2 ∣ A := Nat.dvd_of_mod_eq_zero (by omega)
          have h2g : 2 ∣ A.gcd C := Nat.dvd_gcd h2A h2C
          rw [hAC.gcd_eq_one] at h2g
          omega
        have hBodd : B % 2 = 1 := by
          by_contra hBe
          have h2B : 2 ∣ B := Nat.dvd_of_mod_eq_zero (by omega)
          have h2g : 2 ∣ B.gcd C := Nat.dvd_gcd h2B h2C
          rw [hBC.gcd_eq_one] at h2g
          omega
        have h8sum : 8 ∣ A ^ x' + B ^ y' := by
          rw [heq']
          exact dvd_trans (by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow 2 hz'3)
            (pow_dvd_pow_of_dvd h2C z')
        exact h2 A B C x' y' z' p q hA3 hB3 hC6 hx' hy' hz' hno444 hno333
          hAB hAC hBC hA2 hB2 hp hq hpq hpC hqC h2C hAodd hBodd h8sum heq'
      · have hCodd : C % 2 = 1 := by
          have : C % 2 ≠ 0 := fun h => h2C (Nat.dvd_of_mod_eq_zero h)
          omega
        have hC15 : 15 ≤ C := fifteen_le_of_two_odd_primes hCpos hCodd hp hq hpq hpC hqC
        have hsum2 : (A + B) % 2 = 1 := by
          have h2 := congrArg (· % 2) heq'
          rw [Nat.add_mod, pow_mod2 (x := A) (n := x') (by omega),
            pow_mod2 (x := B) (n := y') (by omega), ← Nat.add_mod,
            pow_mod2 (x := C) (n := z') (by omega), hCodd] at h2
          exact h2
        have hpar : (2 ∣ A ∧ B % 2 = 1 ∧ 8 ∣ A ^ x') ∨ (2 ∣ B ∧ A % 2 = 1 ∧ 8 ∣ B ^ y') := by
          by_cases hA2e : A % 2 = 0
          · left
            have h2A : 2 ∣ A := Nat.dvd_of_mod_eq_zero hA2e
            have h8A : 8 ∣ A ^ x' :=
              dvd_trans (by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow 2 hx'3)
                (pow_dvd_pow_of_dvd h2A x')
            exact ⟨h2A, by omega, h8A⟩
          · right
            have h2B : 2 ∣ B := Nat.dvd_of_mod_eq_zero (by omega)
            have h8B : 8 ∣ B ^ y' :=
              dvd_trans (by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow 2 hy'3)
                (pow_dvd_pow_of_dvd h2B y')
            exact ⟨h2B, by omega, h8B⟩
        exact h3 A B C x' y' z' p q hA3 hB3 hC15 hx' hy' hz' hno444 hno333
          hAB hAC hBC hA2 hB2 hp hq hpq hpC hqC hCodd hpar heq'

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2
