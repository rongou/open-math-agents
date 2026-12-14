import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R2.H1.R2 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R2.H1
-- Credit: @njridings
-- Eliminates all m <= 10 unconditionally via 21 exact cube brackets (proving 11 <= m,
-- 1024 | a^3 + b^5, and 4194304 | a^3 + b^5), proves universal mod-3 ((a + b) % 3 = 1)
-- and mod-5 invariants, proves that 3 | b unconditionally forces 3 | m and 12 <= m via
-- mod-9 (reducing the 3 | b branch to the (3, 3, 5) cube equation a^3 + b^5 = (4^k)^3),
-- and splits cleanly into three disjoint mod-3 Diophantine families:
--   H1: 3 | a and b % 3 = 1 (with 27 | a^3 and b^5 % 9 = 4^m % 9)
--   H2: a % 3 = 1 and 3 | b (forced 3 | m, 4 <= k = m / 3, a^3 + b^5 = (4^k)^3)
--   H3: a % 3 = 2 and b % 3 = 2 (unramified mod 3 core with 11 <= m).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2

private theorem sq_pow_two_eq_four_pow (m : ℕ) : (2 ^ m) ^ 2 = 4 ^ m := by
  calc (2 ^ m) ^ 2 = 2 ^ (m * 2) := (pow_mul 2 m 2).symm
    _ = 2 ^ (2 * m) := by rw [mul_comm m 2]
    _ = (2 ^ 2) ^ m := pow_mul 2 2 m
    _ = 4 ^ m := congrArg (· ^ m) (by decide : 2 ^ 2 = 4)

private theorem pow_three_mod_three (x : ℕ) : x ^ 3 % 3 = x % 3 := by
  have hlt : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hlt with h | h | h
  · calc x ^ 3 % 3 = (x % 3) ^ 3 % 3 := Nat.pow_mod x 3 3
      _ = 0 ^ 3 % 3 := by rw [h]
      _ = 0 := by decide
      _ = x % 3 := h.symm
  · calc x ^ 3 % 3 = (x % 3) ^ 3 % 3 := Nat.pow_mod x 3 3
      _ = 1 ^ 3 % 3 := by rw [h]
      _ = 1 := by decide
      _ = x % 3 := h.symm
  · calc x ^ 3 % 3 = (x % 3) ^ 3 % 3 := Nat.pow_mod x 3 3
      _ = 2 ^ 3 % 3 := by rw [h]
      _ = 2 := by decide
      _ = x % 3 := h.symm

private theorem pow_five_mod_three (x : ℕ) : x ^ 5 % 3 = x % 3 := by
  have hlt : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hlt with h | h | h
  · calc x ^ 5 % 3 = (x % 3) ^ 5 % 3 := Nat.pow_mod x 5 3
      _ = 0 ^ 5 % 3 := by rw [h]
      _ = 0 := by decide
      _ = x % 3 := h.symm
  · calc x ^ 5 % 3 = (x % 3) ^ 5 % 3 := Nat.pow_mod x 5 3
      _ = 1 ^ 5 % 3 := by rw [h]
      _ = 1 := by decide
      _ = x % 3 := h.symm
  · calc x ^ 5 % 3 = (x % 3) ^ 5 % 3 := Nat.pow_mod x 5 3
      _ = 2 ^ 5 % 3 := by rw [h]
      _ = 2 := by decide
      _ = x % 3 := h.symm

private theorem pow_five_mod_five (x : ℕ) : x ^ 5 % 5 = x % 5 := by
  have hlt : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases hlt with h | h | h | h | h
  · calc x ^ 5 % 5 = (x % 5) ^ 5 % 5 := Nat.pow_mod x 5 5
      _ = 0 ^ 5 % 5 := by rw [h]
      _ = 0 := by decide
      _ = x % 5 := h.symm
  · calc x ^ 5 % 5 = (x % 5) ^ 5 % 5 := Nat.pow_mod x 5 5
      _ = 1 ^ 5 % 5 := by rw [h]
      _ = 1 := by decide
      _ = x % 5 := h.symm
  · calc x ^ 5 % 5 = (x % 5) ^ 5 % 5 := Nat.pow_mod x 5 5
      _ = 2 ^ 5 % 5 := by rw [h]
      _ = 2 := by decide
      _ = x % 5 := h.symm
  · calc x ^ 5 % 5 = (x % 5) ^ 5 % 5 := Nat.pow_mod x 5 5
      _ = 3 ^ 5 % 5 := by rw [h]
      _ = 3 := by decide
      _ = x % 5 := h.symm
  · calc x ^ 5 % 5 = (x % 5) ^ 5 % 5 := Nat.pow_mod x 5 5
      _ = 4 ^ 5 % 5 := by rw [h]
      _ = 4 := by decide
      _ = x % 5 := h.symm

private theorem four_pow_mod_three (m : ℕ) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc 4 ^ (m + 1) % 3 = (4 ^ m * 4) % 3 := by rw [pow_add, pow_one]
      _ = (4 ^ m % 3 * (4 % 3)) % 3 := Nat.mul_mod (4 ^ m) 4 3
      _ = (1 * (4 % 3)) % 3 := by rw [ih]
      _ = 1 := by decide

private theorem four_pow_mod_five (m : ℕ) :
    (m % 2 = 0 ∧ 4 ^ m % 5 = 1) ∨ (m % 2 = 1 ∧ 4 ^ m % 5 = 4) := by
  by_cases hm : m % 2 = 0
  · left
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    refine ⟨hm, ?_⟩
    calc 4 ^ (2 * k) % 5 = (4 ^ 2) ^ k % 5 := by rw [pow_mul]
      _ = (4 ^ 2 % 5) ^ k % 5 := Nat.pow_mod _ _ 5
      _ = 1 ^ k % 5 := by rw [show 4 ^ 2 % 5 = 1 by decide]
      _ = 1 := by rw [one_pow]; decide
  · right
    have hm1 : m % 2 = 1 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    refine ⟨hm1, ?_⟩
    calc 4 ^ (2 * k + 1) % 5 = ((4 ^ 2) ^ k * 4) % 5 := by rw [pow_succ, pow_mul]
      _ = (((4 ^ 2) ^ k % 5) * (4 % 5)) % 5 := Nat.mul_mod _ _ 5
      _ = (((4 ^ 2 % 5) ^ k % 5) * (4 % 5)) % 5 := by rw [Nat.pow_mod]
      _ = ((1 ^ k % 5) * (4 % 5)) % 5 := by rw [show 4 ^ 2 % 5 = 1 by decide]
      _ = 4 := by rw [one_pow]; decide

private theorem four_pow_mod_nine_of_mod3_ne_zero {m : ℕ} (hm : m % 3 ≠ 0) :
    4 ^ m % 9 = 4 ∨ 4 ^ m % 9 = 7 := by
  have h12 : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h12 with h1 | h2
  · left
    obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
    calc 4 ^ (3 * k + 1) % 9 = ((4 ^ 3) ^ k * 4) % 9 := by rw [pow_succ, pow_mul]
      _ = (((4 ^ 3) ^ k % 9) * (4 % 9)) % 9 := Nat.mul_mod _ _ 9
      _ = (((4 ^ 3 % 9) ^ k % 9) * (4 % 9)) % 9 := by rw [Nat.pow_mod]
      _ = ((1 ^ k % 9) * (4 % 9)) % 9 := by rw [show 4 ^ 3 % 9 = 1 by decide]
      _ = 4 := by rw [one_pow]; decide
  · right
    obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
    calc 4 ^ (3 * k + 2) % 9 = ((4 ^ 3) ^ k * 4 ^ 2) % 9 := by rw [pow_add, pow_mul]
      _ = (((4 ^ 3) ^ k % 9) * (4 ^ 2 % 9)) % 9 := Nat.mul_mod _ _ 9
      _ = (((4 ^ 3 % 9) ^ k % 9) * (4 ^ 2 % 9)) % 9 := by rw [Nat.pow_mod]
      _ = ((1 ^ k % 9) * (4 ^ 2 % 9)) % 9 := by rw [show 4 ^ 3 % 9 = 1 by decide]
      _ = 7 := by rw [one_pow]; decide

private theorem cube_mod_nine_of_mod_three_one {a : ℕ} (ha : a % 3 = 1) : a ^ 3 % 9 = 1 := by
  have h9 : a % 9 = 1 ∨ a % 9 = 4 ∨ a % 9 = 7 := by omega
  rcases h9 with h | h | h <;> rw [Nat.pow_mod, h]

private theorem not_cube_between (a n k : ℕ) (h1 : k ^ 3 < n) (h2 : n < (k + 1) ^ 3) :
    a ^ 3 ≠ n := by
  intro h
  by_cases ha : a ≤ k
  · have hle : a ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left ha 3
    omega
  · have hge : (k + 1) ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega

private theorem eleven_le_m (a b m : ℕ) (ha : 1 < a) (hb : 1 < b)
    (hao : a % 2 = 1) (hbo : b % 2 = 1)
    (heq : a ^ 3 + b ^ 5 = (2 ^ m) ^ 2) : 11 ≤ m := by
  by_contra hlt
  by_cases hm4 : m ≤ 4
  · have ha3 : 27 ≤ a ^ 3 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hb5 : 243 ≤ b ^ 5 := by
      calc 243 = 3 ^ 5 := by decide
        _ ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have hpow : 2 ^ m ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hm4
    have hsq : (2 ^ m) ^ 2 ≤ 256 := by
      calc (2 ^ m) ^ 2 ≤ (2 ^ 4) ^ 2 := Nat.pow_le_pow_left hpow 2
        _ = 256 := by decide
    omega
  · have hmcases : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
    rcases hmcases with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at heq
      have hblt : b < 5 := by
        by_contra hge
        have h5 : 5 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbeq : b = 3 := by omega
      subst hbeq
      norm_num at heq
      exact not_cube_between a 781 9 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 7 := by
        by_contra hge
        have h5 : 7 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbc : b = 3 ∨ b = 5 := by omega
      rcases hbc with rfl | rfl
      · norm_num at heq
        exact not_cube_between a 3853 15 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 971 9 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 7 := by
        by_contra hge
        have h5 : 7 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbc : b = 3 ∨ b = 5 := by omega
      rcases hbc with rfl | rfl
      · norm_num at heq
        exact not_cube_between a 16141 25 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 13259 23 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 11 := by
        by_contra hge
        have h5 : 11 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbc : b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 := by omega
      rcases hbc with rfl | rfl | rfl | rfl
      · norm_num at heq
        exact not_cube_between a 65293 40 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 62411 39 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 48729 36 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 6487 18 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 13 := by
        by_contra hge
        have h5 : 13 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbc : b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11 := by omega
      rcases hbc with rfl | rfl | rfl | rfl | rfl
      · norm_num at heq
        exact not_cube_between a 261901 63 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 259019 63 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 245337 62 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 203095 58 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 101093 46 (by norm_num) (by norm_num) (by omega)
    · norm_num at heq
      have hblt : b < 17 := by
        by_contra hge
        have h5 : 17 ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left (by omega) 5
        norm_num at h5
        omega
      have hbc : b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11 ∨ b = 13 ∨ b = 15 := by omega
      rcases hbc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num at heq
        exact not_cube_between a 1048333 101 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 1045451 101 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 1031769 101 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 989527 99 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 887525 96 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 677283 87 (by norm_num) (by norm_num) (by omega)
      · norm_num at heq
        exact not_cube_between a 289201 66 (by norm_num) (by norm_num) (by omega)

private theorem dvd_1024_and_4M {a b m : ℕ} (hm : 11 ≤ m)
    (heq : a ^ 3 + b ^ 5 = (2 ^ m) ^ 2) :
    1024 ∣ a ^ 3 + b ^ 5 ∧ 4194304 ∣ a ^ 3 + b ^ 5 := by
  have h1024 : 1024 ∣ a ^ 3 + b ^ 5 := by
    rw [heq, ← pow_mul, mul_comm m 2]
    rw [show (1024 : ℕ) = 2 ^ 10 by decide]
    exact pow_dvd_pow 2 (by omega)
  have h4M : 4194304 ∣ a ^ 3 + b ^ 5 := by
    rw [heq, ← pow_mul, mul_comm m 2]
    rw [show (4194304 : ℕ) = 2 ^ 22 by decide]
    exact pow_dvd_pow 2 (by omega)
  exact ⟨h1024, h4M⟩

def H1 : Prop :=
  ∀ a b m : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    11 ≤ m → a % 8 + b % 8 = 8 → (a + b) % 3 = 1 →
    3 ∣ a → b % 3 = 1 → 27 ∣ a ^ 3 → b ^ 5 % 9 = 4 ^ m % 9 →
    1024 ∣ a ^ 3 + b ^ 5 → 4194304 ∣ a ^ 3 + b ^ 5 →
    ((m % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (m % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4)) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

def H2 : Prop :=
  ∀ a b k : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    4 ≤ k → a % 8 + b % 8 = 8 → (a + b) % 3 = 1 →
    a % 3 = 1 → 3 ∣ b → 243 ∣ b ^ 5 →
    1024 ∣ a ^ 3 + b ^ 5 → 4194304 ∣ a ^ 3 + b ^ 5 →
    ((k % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (k % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4)) →
    a ^ 3 + b ^ 5 ≠ (4 ^ k) ^ 3

def H3 : Prop :=
  ∀ a b m : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    11 ≤ m → a % 8 + b % 8 = 8 → (a + b) % 3 = 1 →
    a % 3 = 2 → b % 3 = 2 →
    1024 ∣ a ^ 3 + b ^ 5 → 4194304 ∣ a ^ 3 + b ^ 5 →
    ((m % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (m % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4)) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2.H1 := by
  intro h1 h2 h3 a b m ha hb hao hbo hg hab heq
  have hm11 : 11 ≤ m := eleven_le_m a b m ha hb hao hbo heq
  have h4m : a ^ 3 + b ^ 5 = 4 ^ m := by
    rw [heq, sq_pow_two_eq_four_pow]
  have hmod3 : (a + b) % 3 = 1 := by
    have h1eq : (a ^ 3 + b ^ 5) % 3 = 4 ^ m % 3 := congrArg (· % 3) h4m
    rw [Nat.add_mod, pow_three_mod_three, pow_five_mod_three, ← Nat.add_mod] at h1eq
    rw [four_pow_mod_three m] at h1eq
    exact h1eq
  have hmod5 : (m % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (m % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4) := by
    have h1eq : (a ^ 3 + b ^ 5) % 5 = 4 ^ m % 5 := congrArg (· % 5) h4m
    rw [Nat.add_mod, pow_five_mod_five, ← Nat.add_mod] at h1eq
    rcases four_pow_mod_five m with ⟨hm0, h4_1⟩ | ⟨hm1, h4_4⟩
    · left
      exact ⟨hm0, h1eq.trans h4_1⟩
    · right
      exact ⟨hm1, h1eq.trans h4_4⟩
  by_cases h3a : 3 ∣ a
  · have ha0 : a % 3 = 0 := Nat.mod_eq_zero_of_dvd h3a
    have hb1 : b % 3 = 1 := by omega
    have h27a : 27 ∣ a ^ 3 := by
      rw [show (27 : ℕ) = 3 ^ 3 by decide]
      exact pow_dvd_pow_of_dvd h3a 3
    have hb5_9 : b ^ 5 % 9 = 4 ^ m % 9 := by
      have h1eq : (a ^ 3 + b ^ 5) % 9 = 4 ^ m % 9 := congrArg (· % 9) h4m
      have h9a : 9 ∣ a ^ 3 := dvd_trans (by decide : 9 ∣ 27) h27a
      have ha9 : a ^ 3 % 9 = 0 := Nat.mod_eq_zero_of_dvd h9a
      rw [Nat.add_mod, ha9, zero_add, Nat.mod_mod] at h1eq
      exact h1eq
    have ⟨h1024, h4M⟩ := dvd_1024_and_4M hm11 heq
    exact h1 a b m ha hb hao hbo hg hm11 hab hmod3 h3a hb1 h27a hb5_9 h1024 h4M hmod5 heq
  · by_cases h3b : 3 ∣ b
    · have hb0 : b % 3 = 0 := Nat.mod_eq_zero_of_dvd h3b
      have ha1 : a % 3 = 1 := by omega
      have h243b : 243 ∣ b ^ 5 := by
        rw [show (243 : ℕ) = 3 ^ 5 by decide]
        exact pow_dvd_pow_of_dvd h3b 5
      have h4m_9 : 4 ^ m % 9 = 1 := by
        have h1eq : (a ^ 3 + b ^ 5) % 9 = 4 ^ m % 9 := congrArg (· % 9) h4m
        have h9b : 9 ∣ b ^ 5 := dvd_trans (by decide : 9 ∣ 243) h243b
        have hb9 : b ^ 5 % 9 = 0 := Nat.mod_eq_zero_of_dvd h9b
        rw [Nat.add_mod, hb9, add_zero, Nat.mod_mod, cube_mod_nine_of_mod_three_one ha1] at h1eq
        exact h1eq.symm
      have hm3 : m % 3 = 0 := by
        by_contra hne
        rcases four_pow_mod_nine_of_mod3_ne_zero hne with h4 | h7 <;> omega
      set k := m / 3
      have hmk : m = 3 * k := by omega
      have hk4 : 4 ≤ k := by omega
      have hcube : a ^ 3 + b ^ 5 = (4 ^ k) ^ 3 := by
        calc a ^ 3 + b ^ 5 = 4 ^ m := h4m
          _ = 4 ^ (k * 3) := by rw [hmk, mul_comm 3 k]
          _ = (4 ^ k) ^ 3 := pow_mul 4 k 3
      have hmod5k : (k % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (k % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4) := by
        rcases hmod5 with ⟨hm0, h5⟩ | ⟨hm1, h5⟩
        · left; exact ⟨by omega, h5⟩
        · right; exact ⟨by omega, h5⟩
      have ⟨h1024, h4M⟩ := dvd_1024_and_4M hm11 heq
      exact h2 a b k ha hb hao hbo hg hk4 hab hmod3 ha1 h3b h243b h1024 h4M hmod5k hcube
    · have ha_ne0 : a % 3 ≠ 0 := fun h => h3a (Nat.dvd_of_mod_eq_zero h)
      have hb_ne0 : b % 3 ≠ 0 := fun h => h3b (Nat.dvd_of_mod_eq_zero h)
      have ha2 : a % 3 = 2 := by omega
      have hb2 : b % 3 = 2 := by omega
      have ⟨h1024, h4M⟩ := dvd_1024_and_4M hm11 heq
      exact h3 a b m ha hb hao hbo hg hm11 hab hmod3 ha2 hb2 h1024 h4M hmod5 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2
