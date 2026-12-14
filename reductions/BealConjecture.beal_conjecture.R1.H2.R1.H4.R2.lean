import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H4.R2 of step BealConjecture.beal_conjecture.R1.H2.R1.H4
-- Credit: @njridings
-- Unconditionally strips non-coprime solutions in main (via common prime factor), proves
-- full pairwise coprimality (A.Coprime B, A.Coprime C, B.Coprime C), normalizes p <= q by
-- symmetry, proves 2 <= C, exact mod-3 classification ((3 | C and (A + B) % 3 = 0) or
-- (not 3 | C and (A + B) % 3 = 1)), and exact mod-8 / mod-16 parity obstructions,
-- splitting cleanly into three disjoint primitive Diophantine families:
--   H1: Equal odd prime exponents p = q (A^p + B^p != C^4, A != B, p = 3 or 5 <= p).
--   H2: Distinct odd primes p < q with 2 | C (A, B odd, A % 8 + B % 8 = 8, 8 | A + B, 16 | A^p + B^q).
--   H3: Distinct odd primes p < q with C odd (3 <= C, C^4 % 16 = 1, sharp mod-8 / mod-16 dichotomy
--       forcing B % 8 = 1 when 2 | A and A % 16 = 1 with 16 | B^q when 2 | B).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2

private theorem odd_sq_mod_eight {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem odd_pow_odd_mod_eight {x n : ℕ} (hx : x % 2 = 1) (hn : Odd n) :
    x ^ n % 8 = x % 8 := by
  obtain ⟨m, rfl⟩ := hn
  have hsq : x ^ 2 % 8 = 1 := odd_sq_mod_eight hx
  calc x ^ (2 * m + 1) % 8 = ((x ^ 2) ^ m * x) % 8 := by rw [pow_succ, pow_mul]
    _ = (((x ^ 2) ^ m % 8) * (x % 8)) % 8 := Nat.mul_mod _ _ 8
    _ = (((x ^ 2 % 8) ^ m % 8) * (x % 8)) % 8 := by rw [Nat.pow_mod]
    _ = ((1 ^ m % 8) * (x % 8)) % 8 := by rw [hsq]
    _ = (1 * (x % 8)) % 8 := by rw [one_pow, show 1 % 8 = 1 by decide]
    _ = x % 8 := by rw [one_mul, Nat.mod_mod]

private theorem odd_pow4_mod_sixteen {x : ℕ} (hx : x % 2 = 1) : x ^ 4 % 16 = 1 := by
  have h16 : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨
      x % 16 = 9 ∨ x % 16 = 11 ∨ x % 16 = 13 ∨ x % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem pow_odd_mod16_of_mod8_one {x n : ℕ} (hx : x % 8 = 1) (hn : Odd n) :
    x ^ n % 16 = x % 16 := by
  have h16 : x % 16 = 1 ∨ x % 16 = 9 := by omega
  rcases h16 with h | h
  · rw [Nat.pow_mod, h, one_pow]
    decide
  · obtain ⟨m, rfl⟩ := hn
    have hsq : x ^ 2 % 16 = 1 := by
      rw [Nat.pow_mod, h]
    calc x ^ (2 * m + 1) % 16 = ((x ^ 2) ^ m * x) % 16 := by rw [pow_succ, pow_mul]
      _ = (((x ^ 2) ^ m % 16) * (x % 16)) % 16 := Nat.mul_mod _ _ 16
      _ = (((x ^ 2 % 16) ^ m % 16) * (x % 16)) % 16 := by rw [Nat.pow_mod]
      _ = ((1 ^ m % 16) * (x % 16)) % 16 := by rw [hsq]
      _ = (1 * (x % 16)) % 16 := by rw [one_pow, show 1 % 16 = 1 by decide]
      _ = x % 16 := by rw [one_mul, Nat.mod_mod]

private theorem pow_odd_mod_three (x : ℕ) {n : ℕ} (hn : Odd n) : x ^ n % 3 = x % 3 := by
  obtain ⟨m, rfl⟩ := hn
  have h3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h3 with h | h | h
  · rw [Nat.pow_mod, h, zero_pow (by omega : 2 * m + 1 ≠ 0)]
    decide
  · rw [Nat.pow_mod, h, one_pow]
    decide
  · have hsq : x ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, h]
    calc x ^ (2 * m + 1) % 3 = ((x ^ 2) ^ m * x) % 3 := by rw [pow_succ, pow_mul]
      _ = (((x ^ 2) ^ m % 3) * (x % 3)) % 3 := Nat.mul_mod _ _ 3
      _ = (((x ^ 2 % 3) ^ m % 3) * (x % 3)) % 3 := by rw [Nat.pow_mod]
      _ = ((1 ^ m % 3) * (x % 3)) % 3 := by rw [hsq]
      _ = (1 * (x % 3)) % 3 := by rw [one_pow, show 1 % 3 = 1 by decide]
      _ = x % 3 := by rw [one_mul, Nat.mod_mod]

private theorem mod_three_class {A B C p q : ℕ} (hp_odd : Odd p) (hq_odd : Odd q)
    (heq : A ^ p + B ^ q = C ^ 4) :
    (3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1) := by
  have heq3 : (A + B) % 3 = C ^ 4 % 3 := by
    have h := congrArg (· % 3) heq
    rwa [Nat.add_mod, pow_odd_mod_three A hp_odd, pow_odd_mod_three B hq_odd, ← Nat.add_mod] at h
  by_cases h3C : 3 ∣ C
  · left
    have h3C4 : 3 ∣ C ^ 4 := dvd_pow h3C (by decide : (4 : ℕ) ≠ 0)
    have hC0 : C ^ 4 % 3 = 0 := Nat.mod_eq_zero_of_dvd h3C4
    exact ⟨h3C, heq3.trans hC0⟩
  · right
    have hCne0 : C % 3 ≠ 0 := fun h => h3C (Nat.dvd_of_mod_eq_zero h)
    have hC12 : C % 3 = 1 ∨ C % 3 = 2 := by omega
    have hC1 : C ^ 4 % 3 = 1 := by
      rcases hC12 with h | h <;> rw [Nat.pow_mod, h]
    exact ⟨h3C, heq3.trans hC1⟩

private theorem pairwise_coprime_of_sum_pow4 {A B C p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hAB : A.Coprime B) (heq : A ^ p + B ^ q = C ^ 4) :
    A.Coprime C ∧ B.Coprime C := by
  refine ⟨Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_⟩
  · intro r hr hrA hrC
    have hrAp : r ∣ A ^ p := dvd_pow hrA hp
    have hrC4 : r ∣ C ^ 4 := dvd_pow hrC (by decide : (4 : ℕ) ≠ 0)
    rw [← heq] at hrC4
    have hrBq : r ∣ B ^ q := (Nat.dvd_add_right hrAp).mp hrC4
    have hrB : r ∣ B := hr.dvd_of_dvd_pow hrBq
    have hrg : r ∣ A.gcd B := Nat.dvd_gcd hrA hrB
    rw [hAB.gcd_eq_one] at hrg
    exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
  · intro r hr hrB hrC
    have hrBq : r ∣ B ^ q := dvd_pow hrB hq
    have hrC4 : r ∣ C ^ 4 := dvd_pow hrC (by decide : (4 : ℕ) ≠ 0)
    rw [← heq] at hrC4
    have hrAp : r ∣ A ^ p := (Nat.dvd_add_left hrBq).mp hrC4
    have hrA : r ∣ A := hr.dvd_of_dvd_pow hrAp
    have hrg : r ∣ A.gcd B := Nat.dvd_gcd hrA hrB
    rw [hAB.gcd_eq_one] at hrg
    exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)

private theorem even_base_mod16 {A B C p q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq_odd : Odd q) (h2A : 2 ∣ A) (hB8 : B % 8 = 1) (hC_odd : C % 2 = 1)
    (heq : A ^ p + B ^ q = C ^ 4) :
    (16 ∣ A ^ p ∧ B % 16 = 1) ∨ (p = 3 ∧ A % 4 = 2 ∧ B % 16 = 9) := by
  have hC16 : C ^ 4 % 16 = 1 := odd_pow4_mod_sixteen hC_odd
  have hBq16 : B ^ q % 16 = B % 16 := pow_odd_mod16_of_mod8_one hB8 hq_odd
  have heq16 : (A ^ p + B ^ q) % 16 = 1 := by rw [heq, hC16]
  by_cases h16 : 16 ∣ A ^ p
  · left
    have hA0 : A ^ p % 16 = 0 := Nat.mod_eq_zero_of_dvd h16
    rw [Nat.add_mod, hA0, zero_add, Nat.mod_mod, hBq16] at heq16
    exact ⟨h16, heq16⟩
  · right
    have hp3 : p = 3 := by
      by_contra hne
      have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hp
      have hp5 : 5 ≤ p := by omega
      have h16d : 16 ∣ A ^ p :=
        dvd_trans (by rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact pow_dvd_pow 2 (by omega))
          (pow_dvd_pow_of_dvd h2A p)
      exact h16 h16d
    have hA4 : A % 4 = 2 := by
      by_contra hne
      have hA2 : A % 2 = 0 := Nat.mod_eq_zero_of_dvd h2A
      have h4A : 4 ∣ A := Nat.dvd_of_mod_eq_zero (by omega)
      have h64 : 64 ∣ A ^ p := by
        rw [hp3, show (64 : ℕ) = 4 ^ 3 by decide]
        exact pow_dvd_pow_of_dvd h4A 3
      exact h16 (dvd_trans (by decide : 16 ∣ 64) h64)
    have hA3_16 : A ^ 3 % 16 = 8 := by
      have h16c : A % 16 = 2 ∨ A % 16 = 6 ∨ A % 16 = 10 ∨ A % 16 = 14 := by omega
      rcases h16c with h | h | h | h <;> rw [Nat.pow_mod, h]
    rw [hp3, Nat.add_mod, hA3_16, hBq16] at heq16
    exact ⟨hp3, hA4, by omega⟩

private theorem odd_c_parity_and_mod8 {A B C p q : ℕ} (hp2 : 2 < p) (hq2 : 2 < q)
    (hp_odd : Odd p) (hq_odd : Odd q) (hC_odd : C % 2 = 1) (heq : A ^ p + B ^ q = C ^ 4) :
    (2 ∣ A ∧ B % 2 = 1 ∧ B % 8 = 1) ∨ (2 ∣ B ∧ A % 2 = 1 ∧ A % 8 = 1) := by
  have hC8 : C ^ 4 % 8 = 1 := by
    have h16 := odd_pow4_mod_sixteen hC_odd
    omega
  have heq8 : (A ^ p + B ^ q) % 8 = 1 := by rw [heq, hC8]
  have hodd_pow2 : ∀ x n : ℕ, n ≠ 0 → x ^ n % 2 = x % 2 := by
    intro x n hn
    by_cases hx : x % 2 = 0
    · rw [Nat.pow_mod, hx, zero_pow hn]
      rfl
    · have hx1 : x % 2 = 1 := by omega
      rw [Nat.pow_mod, hx1, one_pow]
      rfl
  have hsum2 : (A + B) % 2 = 1 := by
    have h2 : (A ^ p + B ^ q) % 2 = 1 := by omega
    rwa [Nat.add_mod, hodd_pow2 A p (by omega), hodd_pow2 B q (by omega), ← Nat.add_mod] at h2
  by_cases hA2 : A % 2 = 0
  · left
    have h2A : 2 ∣ A := Nat.dvd_of_mod_eq_zero hA2
    have hB1 : B % 2 = 1 := by omega
    have h8A : 8 ∣ A ^ p :=
      dvd_trans (by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow 2 (by omega))
        (pow_dvd_pow_of_dvd h2A p)
    have hA0 : A ^ p % 8 = 0 := Nat.mod_eq_zero_of_dvd h8A
    rw [Nat.add_mod, hA0, zero_add, Nat.mod_mod, odd_pow_odd_mod_eight hB1 hq_odd] at heq8
    exact ⟨h2A, hB1, heq8⟩
  · right
    have hA1 : A % 2 = 1 := by omega
    have h2B : 2 ∣ B := Nat.dvd_of_mod_eq_zero (by omega)
    have h8B : 8 ∣ B ^ q :=
      dvd_trans (by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact pow_dvd_pow 2 (by omega))
        (pow_dvd_pow_of_dvd h2B q)
    have hB0 : B ^ q % 8 = 0 := Nat.mod_eq_zero_of_dvd h8B
    rw [Nat.add_mod, hB0, add_zero, Nat.mod_mod, odd_pow_odd_mod_eight hA1 hp_odd] at heq8
    exact ⟨h2B, hA1, heq8⟩

def H1 : Prop :=
  ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → 2 ≤ C → p.Prime → 3 ≤ p → (p = 3 ∨ 5 ≤ p) →
    A.Coprime B → A.Coprime C → B.Coprime C → A ≠ B →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    ((2 ∣ C ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ A % 8 + B % 8 = 8 ∧ 8 ∣ A + B ∧ 16 ∣ A ^ p + B ^ p) ∨
      (C % 2 = 1 ∧ 3 ≤ C ∧ C ^ 4 % 16 = 1 ∧
        ((2 ∣ A ∧ B % 2 = 1 ∧ B % 8 = 1) ∨ (2 ∣ B ∧ A % 2 = 1 ∧ A % 8 = 1)))) →
    A ^ p + B ^ p ≠ C ^ 4

def H2 : Prop :=
  ∀ A B C p q : ℕ, A ≠ 0 → B ≠ 0 → 2 ≤ C → p.Prime → q.Prime →
    3 ≤ p → p < q → 5 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    2 ∣ C → A % 2 = 1 → B % 2 = 1 → A % 8 + B % 8 = 8 → 8 ∣ A + B →
    16 ∣ A ^ p + B ^ q →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ p + B ^ q ≠ C ^ 4

def H3 : Prop :=
  ∀ A B C p q : ℕ, A ≠ 0 → B ≠ 0 → 3 ≤ C → p.Prime → q.Prime →
    3 ≤ p → p < q → 5 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    ((2 ∣ A ∧ B % 2 = 1 ∧ B % 8 = 1 ∧
        ((16 ∣ A ^ p ∧ B % 16 = 1) ∨ (p = 3 ∧ A % 4 = 2 ∧ B % 16 = 9))) ∨
      (2 ∣ B ∧ A % 2 = 1 ∧ A % 8 = 1 ∧ 16 ∣ B ^ q ∧ A % 16 = 1)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ p + B ^ q ≠ C ^ 4

section Helpers

private theorem solve_ordered (h1 : H1) (h2 : H2) (h3 : H3)
    {A B C p q : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hp2 : 2 < p) (hp : p.Prime) (hq2 : 2 < q) (hq : q.Prime) (hpq : p ≤ q)
    (hAB : A.Coprime B) (heq : A ^ p + B ^ q = C ^ 4) : False := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have ⟨hAC, hBC⟩ := pairwise_coprime_of_sum_pow4 (by omega) (by omega) hAB heq
  have hC2 : 2 ≤ C := by
    by_contra hlt
    have hC1 : C = 1 := by omega
    have hAp : 1 ≤ A ^ p := Nat.one_le_pow p A (by omega)
    have hBq : 1 ≤ B ^ q := Nat.one_le_pow q B (by omega)
    rw [hC1, one_pow] at heq
    omega
  have hmod3 := mod_three_class hp_odd hq_odd heq
  by_cases hpeq : p = q
  · subst hpeq
    have hAneB : A ≠ B := by
      intro hABeq
      subst hABeq
      have hg : A.gcd A = A := Nat.gcd_self A
      rw [hAB.gcd_eq_one] at hg
      rw [← hg, one_pow] at heq
      have hC4 : 16 ≤ C ^ 4 := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ C ^ 4 := Nat.pow_le_pow_left hC2 4
      omega
    have hp35 : p = 3 ∨ 5 ≤ p := by
      by_cases h3 : p = 3
      · exact Or.inl h3
      · right
        have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hp
        omega
    have hpar : (2 ∣ C ∧ A % 2 = 1 ∧ B % 2 = 1 ∧ A % 8 + B % 8 = 8 ∧ 8 ∣ A + B ∧
          16 ∣ A ^ p + B ^ p) ∨
        (C % 2 = 1 ∧ 3 ≤ C ∧ C ^ 4 % 16 = 1 ∧
          ((2 ∣ A ∧ B % 2 = 1 ∧ B % 8 = 1) ∨ (2 ∣ B ∧ A % 2 = 1 ∧ A % 8 = 1))) := by
      by_cases h2C : 2 ∣ C
      · left
        have h16sum : 16 ∣ A ^ p + B ^ p := by
          rw [heq, show (16 : ℕ) = 2 ^ 4 by decide]
          exact pow_dvd_pow_of_dvd h2C 4
        have hAodd : A % 2 = 1 := by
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
        have h8sum : 8 ∣ A + B := by
          have h8p : 8 ∣ A ^ p + B ^ p := dvd_trans (by decide : 8 ∣ 16) h16sum
          have h0 : (A ^ p + B ^ p) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8p
          rw [Nat.add_mod, odd_pow_odd_mod_eight hAodd hp_odd,
            odd_pow_odd_mod_eight hBodd hp_odd, ← Nat.add_mod] at h0
          exact Nat.dvd_of_mod_eq_zero h0
        have h8add : A % 8 + B % 8 = 8 := by
          have h0 : (A + B) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8sum
          omega
        exact ⟨h2C, hAodd, hBodd, h8add, h8sum, h16sum⟩
      · right
        have hCodd : C % 2 = 1 := by
          have : C % 2 ≠ 0 := fun h => h2C (Nat.dvd_of_mod_eq_zero h)
          omega
        exact ⟨hCodd, by omega, odd_pow4_mod_sixteen hCodd,
          odd_c_parity_and_mod8 hp2 hp2 hp_odd hp_odd hCodd heq⟩
    exact h1 A B C p hA hB hC2 hp (by omega) hp35 hAB hAC hBC hAneB hmod3 hpar heq
  · have hpltq : p < q := by omega
    have hq5 : 5 ≤ q := by
      have hq4 : q ≠ 4 := fun h => by subst h; norm_num at hq
      omega
    by_cases h2C : 2 ∣ C
    · have h16sum : 16 ∣ A ^ p + B ^ q := by
        rw [heq, show (16 : ℕ) = 2 ^ 4 by decide]
        exact pow_dvd_pow_of_dvd h2C 4
      have hAodd : A % 2 = 1 := by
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
      have h8sum : 8 ∣ A + B := by
        have h8p : 8 ∣ A ^ p + B ^ q := dvd_trans (by decide : 8 ∣ 16) h16sum
        have h0 : (A ^ p + B ^ q) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8p
        rw [Nat.add_mod, odd_pow_odd_mod_eight hAodd hp_odd,
          odd_pow_odd_mod_eight hBodd hq_odd, ← Nat.add_mod] at h0
        exact Nat.dvd_of_mod_eq_zero h0
      have h8add : A % 8 + B % 8 = 8 := by
        have h0 : (A + B) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8sum
        omega
      exact h2 A B C p q hA hB hC2 hp hq (by omega) hpltq hq5 hAB hAC hBC h2C
        hAodd hBodd h8add h8sum h16sum hmod3 heq
    · have hCodd : C % 2 = 1 := by
        have : C % 2 ≠ 0 := fun h => h2C (Nat.dvd_of_mod_eq_zero h)
        omega
      have hC16 : C ^ 4 % 16 = 1 := odd_pow4_mod_sixteen hCodd
      have hpar_odd : (2 ∣ A ∧ B % 2 = 1 ∧ B % 8 = 1 ∧
            ((16 ∣ A ^ p ∧ B % 16 = 1) ∨ (p = 3 ∧ A % 4 = 2 ∧ B % 16 = 9))) ∨
          (2 ∣ B ∧ A % 2 = 1 ∧ A % 8 = 1 ∧ 16 ∣ B ^ q ∧ A % 16 = 1) := by
        rcases odd_c_parity_and_mod8 hp2 hq2 hp_odd hq_odd hCodd heq with
          ⟨h2A, hBodd, hB8⟩ | ⟨h2B, hAodd, hA8⟩
        · left
          exact ⟨h2A, hBodd, hB8, even_base_mod16 hp hp2 hq_odd h2A hB8 hCodd heq⟩
        · right
          have h16B : 16 ∣ B ^ q :=
            dvd_trans (by rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact pow_dvd_pow 2 (by omega))
              (pow_dvd_pow_of_dvd h2B q)
          have hA16 : A % 16 = 1 := by
            have heq16 : (A ^ p + B ^ q) % 16 = 1 := by rw [heq, hC16]
            have hB0 : B ^ q % 16 = 0 := Nat.mod_eq_zero_of_dvd h16B
            rw [Nat.add_mod, hB0, add_zero, Nat.mod_mod,
              pow_odd_mod16_of_mod8_one hA8 hp_odd] at heq16
            exact heq16
          exact ⟨h2B, hAodd, hA8, h16B, hA16⟩
      exact h3 A B C p q hA hB (by omega) hp hq (by omega) hpltq hq5 hAB hAC hBC
        hCodd hC16 hpar_odd hmod3 heq

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1.H4 := by
  intro h1 h2 h3 A B C p q hA hB hC hp2 hp hq2 hq heq
  by_cases hAB : A.Coprime B
  · exfalso
    rcases le_total p q with hpq | hqp
    · exact solve_ordered h1 h2 h3 hA hB hC hp2 hp hq2 hq hpq hAB heq
    · exact solve_ordered h1 h2 h3 hB hA hC hq2 hq hp2 hp hqp hAB.symm
        (by rw [add_comm]; exact heq)
  · have hg : Nat.gcd A B ≠ 1 := hAB
    obtain ⟨r, hrp, hrg⟩ := Nat.exists_prime_and_dvd hg
    have hrA : r ∣ A := dvd_trans hrg (Nat.gcd_dvd_left A B)
    have hrB : r ∣ B := dvd_trans hrg (Nat.gcd_dvd_right A B)
    have hrC4 : r ∣ C ^ 4 := by
      rw [← heq]
      exact dvd_add (dvd_pow hrA (by omega)) (dvd_pow hrB (by omega))
    exact ⟨r, hrp, hrA, hrB, hrp.dvd_of_dvd_pow hrC4⟩

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2
