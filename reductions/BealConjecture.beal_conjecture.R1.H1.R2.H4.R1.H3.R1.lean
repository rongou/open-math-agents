import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H4.R1.H3.R1 of step BealConjecture.beal_conjecture.R1.H1.R2.H4.R1.H3
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Small-Base Elimination, Exact Mod-9 Cubic-Reciprocity Locks, Mod-16/32/128
Parity Dichotomies, and Signature Stratification Reduction of
`BealConjecture.beal_conjecture.R1.H1.R2.H4.R1.H3`
(`a ^ x + b ^ y ≠ c ^ z` for pairwise coprime `a, b, c` and distinct odd primes `3 ≤ x < y`,
`3 ≤ z`, `z ≠ x`, `z ≠ y`).

Proves unconditionally inside `Helpers`:
1. **Universal `2 ≤ max a b` bound** (`(a, b) ≠ (1, 1)` since `2 < 8 ≤ c ^ z`).
2. **Exact mod-16 odd-power law (`u ^ p ≡ u ^ (p % 4) [MOD 16]` for odd `u`, odd `p`)** and
   higher `2`-adic upgrades (`32 ∣ even ^ p` for `5 ≤ p`, `128 ∣ even ^ p` for `7 ≤ p`), yielding
   sharp mod-16/32/128 locks across all three parity branches (`2 ∣ a`, `2 ∣ b`, `2 ∣ c`).
3. **Exact mod-9 cubic-reciprocity law (`u ^ p % 9 = 1 ↔ u % 9 = 1` and
   `u ^ p % 9 = 8 ↔ u % 9 = 8` for every prime `5 ≤ p` and `3 ∤ u`)**, yielding sharp mod-9 and
   mod-27 locks whenever `3 ∈ {x, y, z}`.
4. **Unconditional small-`c` eliminations & clean 4-way signature split:**
   * `H1` (`(3, 5, z)`, prime `7 ≤ z`): `128 ∣ c ^ z` when `2 ∣ c`, `32 ∣ b ^ 5` when `2 ∣ b`,
     exact mod-16 `(a + b)` dichotomy, and exact mod-9/27 locks.
   * `H2` (`(3, y, 5)`, prime `7 ≤ y`): unconditionally eliminates `c ∈ {2, 3, 4}` (**`5 ≤ c`**),
     proves `128 ∣ b ^ y` when `2 ∣ b`, `32 ∣ c ^ 5` when `2 ∣ c`, exact mod-16 laws, and mod-9/27 locks.
   * `H3` (`(5, y, 3)`, prime `7 ≤ y`): unconditionally eliminates ALL `c ≤ 12` (**`13 ≤ c`**;
     and `2 ∣ c → 14 ≤ c`), proves `32 ∣ a ^ 5` when `2 ∣ a`, `128 ∣ b ^ y` when `2 ∣ b`, and
     exact mod-9/27 locks.
   * `H4` (remaining distinct odd-prime triples, forcing `7 ≤ y`, `x = 3 → 7 ≤ z`, and
     `z = 3 → 7 ≤ x ∧ 11 ≤ y ∧ 7 ≤ c`): sharp mod-16/32/128 parity trichotomy and mod-9 locks.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1

/-- Signature `(3, 5, z)` (`7 ≤ z` prime): `a ^ 3 + b ^ 5 ≠ c ^ z` with exact 2-adic/32-adic/128-adic
parity trichotomy, exact mod-16 `(a + b)` dichotomy when `2 ∣ c`, and exact mod-9/27 locks. -/
def H1 : Prop :=
  ∀ {a b c z : ℕ}, 0 < a → 0 < b → 2 ≤ c → 2 ≤ max a b →
    a.Coprime b → a.Coprime c → b.Coprime c →
    z.Prime → 7 ≤ z →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ 3) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 32 ∣ b ^ 5 ∧ a ^ 3 % 32 = c ^ z % 32) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 128 ∣ c ^ z ∧ 128 ∣ a ^ 3 + b ^ 5 ∧
       ((a % 8 = 1 ∨ a % 8 = 7) → 16 ∣ a + b) ∧
       ((a % 8 = 3 ∨ a % 8 = 5) → (a + b) % 16 = 8))) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 5 % 27 = c ^ z % 27) →
    (3 ∣ b → (a % 3 = 1 → c % 9 = 1) ∧ (a % 3 = 2 → c % 9 = 8)) →
    (3 ∣ c → (a % 3 = 1 → b % 9 = 8) ∧ (a % 3 = 2 → b % 9 = 1)) →
    a ^ 3 + b ^ 5 ≠ c ^ z

/-- Signature `(3, y, 5)` (`7 ≤ y` prime): `a ^ 3 + b ^ y ≠ c ^ 5` with unconditional `5 ≤ c`,
exact 2-adic/32-adic/128-adic parity trichotomy, exact mod-16 laws, and exact mod-9/27 locks. -/
def H2 : Prop :=
  ∀ {a b c y : ℕ}, 0 < a → 0 < b → 5 ≤ c → 2 ≤ max a b →
    a.Coprime b → a.Coprime c → b.Coprime c →
    y.Prime → 7 ≤ y →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ 3) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 128 ∣ b ^ y ∧ a ^ 3 % 128 = c ^ 5 % 128 ∧
       ((a % 8 = 1 ∨ a % 8 = 7) → a % 16 = c % 16) ∧
       ((a % 8 = 3 ∨ a % 8 = 5) → (a + 8) % 16 = c % 16)) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 32 ∣ c ^ 5 ∧ 32 ∣ a ^ 3 + b ^ y ∧
       (y % 4 = 3 → 16 ∣ a + b) ∧
       (y % 4 = 1 → ((a % 8 = 1 ∨ a % 8 = 7) → 16 ∣ a + b) ∧
         ((a % 8 = 3 ∨ a % 8 = 5) → (a + b) % 16 = 8)))) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ y % 27 = c ^ 5 % 27) →
    (3 ∣ b → (a % 3 = 1 → c % 9 = 1) ∧ (a % 3 = 2 → c % 9 = 8)) →
    (3 ∣ c → (a % 3 = 1 → b % 9 = 8) ∧ (a % 3 = 2 → b % 9 = 1)) →
    a ^ 3 + b ^ y ≠ c ^ 5

/-- Signature `(5, y, 3)` (`7 ≤ y` prime): `a ^ 5 + b ^ y ≠ c ^ 3` with unconditional `13 ≤ c`
(and `2 ∣ c → 14 ≤ c`), exact 2-adic/32-adic/128-adic parity trichotomy, and exact mod-9/27 locks. -/
def H3 : Prop :=
  ∀ {a b c y : ℕ}, 0 < a → 0 < b → 13 ≤ c → 2 ≤ max a b →
    a.Coprime b → a.Coprime c → b.Coprime c →
    y.Prime → 7 ≤ y →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 32 ∣ a ^ 5 ∧ b ^ y % 32 = c ^ 3 % 32) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 128 ∣ b ^ y ∧ a ^ 5 % 128 = c ^ 3 % 128 ∧
       ((a % 8 = 1 ∨ a % 8 = 7) → a % 16 = c % 16) ∧
       ((a % 8 = 3 ∨ a % 8 = 5) → (a + 8) % 16 = c % 16)) ∨
     (2 ∣ c ∧ 14 ≤ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ 3)) →
    (3 ∣ a → (c % 3 = 1 → b % 9 = 1) ∧ (c % 3 = 2 → b % 9 = 8)) →
    (3 ∣ b → (c % 3 = 1 → a % 9 = 1) ∧ (c % 3 = 2 → a % 9 = 8)) →
    (3 ∣ c → 27 ∣ c ^ 3 ∧ 27 ∣ a ^ 5 + b ^ y) →
    a ^ 5 + b ^ y ≠ c ^ 3

/-- Remaining distinct odd-prime signatures (`7 ≤ y`, `x = 3 → 7 ≤ z`,
`z = 3 → 7 ≤ x ∧ 11 ≤ y ∧ 7 ≤ c`): sharp mod-16/32/128 parity trichotomy and mod-9 locks. -/
def H4 : Prop :=
  ∀ {a b c x y z : ℕ}, 0 < a → 0 < b → 2 ≤ c → 2 ≤ max a b →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 < x → x.Prime → x < y → 7 ≤ y → y.Prime → 2 < z → z.Prime → z ≠ x → z ≠ y →
    (x = 3 → 7 ≤ z) → (z = 3 → 7 ≤ x ∧ 11 ≤ y ∧ 7 ≤ c) →
    2 ∣ a * b * c → (a + b) % 3 = c % 3 →
    ((2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 2 ^ x ∣ a ^ x ∧
       (5 ≤ x → 32 ∣ a ^ x ∧ b ^ y % 32 = c ^ z % 32)) ∨
     (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 128 ∣ b ^ y ∧ a ^ x % 128 = c ^ z % 128) ∨
     (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 2 ^ z ∣ c ^ z ∧
       (5 ≤ z → 32 ∣ c ^ z ∧ 32 ∣ a ^ x + b ^ y ∧ (x % 4 = y % 4 → 16 ∣ a + b)))) →
    (x = 3 → 3 ∣ b → (a % 3 = 1 → c % 9 = 1) ∧ (a % 3 = 2 → c % 9 = 8)) →
    (x = 3 → 3 ∣ c → (a % 3 = 1 → b % 9 = 8) ∧ (a % 3 = 2 → b % 9 = 1)) →
    (z = 3 → 3 ∣ a → (c % 3 = 1 → b % 9 = 1) ∧ (c % 3 = 2 → b % 9 = 8)) →
    (z = 3 → 3 ∣ b → (c % 3 = 1 → a % 9 = 1) ∧ (c % 3 = 2 → a % 9 = 8)) →
    a ^ x + b ^ y ≠ c ^ z

section Helpers

private theorem odd_pow4_zmod16 (u : ℕ) (hu : u % 2 = 1) : (u : ZMod 16) ^ 4 = 1 := by
  have h16 : u % 16 = 1 ∨ u % 16 = 3 ∨ u % 16 = 5 ∨ u % 16 = 7 ∨
      u % 16 = 9 ∨ u % 16 = 11 ∨ u % 16 = 13 ∨ u % 16 = 15 := by omega
  rw [← ZMod.natCast_mod u 16]
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem odd_pow_zmod16 {u p : ℕ} (hu : u % 2 = 1) (hp : p % 2 = 1) :
    (p % 4 = 1 → (u : ZMod 16) ^ p = (u : ZMod 16)) ∧
    (p % 4 = 3 → (u : ZMod 16) ^ p = (u : ZMod 16) ^ 3) := by
  have h4 := odd_pow4_zmod16 u hu
  constructor
  · intro hp1
    have hsplit : p = 4 * (p / 4) + 1 := by omega
    rw [hsplit, pow_add, pow_mul, h4, one_pow, one_mul, pow_one]
  · intro hp3
    have hsplit : p = 4 * (p / 4) + 3 := by omega
    rw [hsplit, pow_add, pow_mul, h4, one_pow, one_mul]

private theorem zmod16_sum_same_mod4 :
    ∀ a b : ZMod 16,
      (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15) →
      (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11 ∨ b = 13 ∨ b = 15) →
      (a + b = 0 ∨ a ^ 3 + b ^ 3 = 0) → a + b = 0 := by decide

private theorem zmod16_sum_diff_mod4 :
    ∀ a b : ZMod 16,
      (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15) →
      (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11 ∨ b = 13 ∨ b = 15) →
      a ^ 3 + b = 0 →
      ((a = 1 ∨ a = 7 ∨ a = 9 ∨ a = 15) → a + b = 0) ∧
      ((a = 3 ∨ a = 5 ∨ a = 11 ∨ a = 13) → a + b = 8) := by decide

private theorem zmod16_eq_diff_mod4 :
    ∀ a c : ZMod 16,
      (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15) →
      (c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 9 ∨ c = 11 ∨ c = 13 ∨ c = 15) →
      (a ^ 3 = c ∨ a = c ^ 3) →
      ((a = 1 ∨ a = 7 ∨ a = 9 ∨ a = 15) → a = c) ∧
      ((a = 3 ∨ a = 5 ∨ a = 11 ∨ a = 13) → a + 8 = c) := by decide

private theorem odd_zmod16_mem {u : ℕ} (hu : u % 2 = 1) :
    (u : ZMod 16) = 1 ∨ (u : ZMod 16) = 3 ∨ (u : ZMod 16) = 5 ∨ (u : ZMod 16) = 7 ∨
    (u : ZMod 16) = 9 ∨ (u : ZMod 16) = 11 ∨ (u : ZMod 16) = 13 ∨ (u : ZMod 16) = 15 := by
  have h16 : u % 16 = 1 ∨ u % 16 = 3 ∨ u % 16 = 5 ∨ u % 16 = 7 ∨
      u % 16 = 9 ∨ u % 16 = 11 ∨ u % 16 = 13 ∨ u % 16 = 15 := by omega
  rw [← ZMod.natCast_mod u 16]
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem zmod16_a_mod8_split {a : ℕ} :
    ((a % 8 = 1 ∨ a % 8 = 7) →
      (a : ZMod 16) = 1 ∨ (a : ZMod 16) = 7 ∨ (a : ZMod 16) = 9 ∨ (a : ZMod 16) = 15) ∧
    ((a % 8 = 3 ∨ a % 8 = 5) →
      (a : ZMod 16) = 3 ∨ (a : ZMod 16) = 5 ∨ (a : ZMod 16) = 11 ∨ (a : ZMod 16) = 13) := by
  constructor
  · intro h
    have h16 : a % 16 = 1 ∨ a % 16 = 7 ∨ a % 16 = 9 ∨ a % 16 = 15 := by omega
    rw [← ZMod.natCast_mod a 16]
    rcases h16 with h' | h' | h' | h' <;> rw [h'] <;> decide
  · intro h
    have h16 : a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13 := by omega
    rw [← ZMod.natCast_mod a 16]
    rcases h16 with h' | h' | h' | h' <;> rw [h'] <;> decide

private theorem mod16_sum_laws {a b x y : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h16 : 16 ∣ a ^ x + b ^ y) :
    (x % 4 = y % 4 → 16 ∣ a + b) ∧
    (x % 4 = 3 → y % 4 = 1 →
      ((a % 8 = 1 ∨ a % 8 = 7) → 16 ∣ a + b) ∧
      ((a % 8 = 3 ∨ a % 8 = 5) → (a + b) % 16 = 8)) := by
  have hz : (a : ZMod 16) ^ x + (b : ZMod 16) ^ y = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (a ^ x + b ^ y) 16).mpr h16
    push_cast at h0; exact h0
  have ham := odd_zmod16_mem ha
  have hbm := odd_zmod16_mem hb
  constructor
  · intro hxy
    have hsum0 : (a : ZMod 16) + (b : ZMod 16) = 0 := by
      have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
      rcases hx4 with hx1 | hx3
      · have hy1 : y % 4 = 1 := by omega
        rw [(odd_pow_zmod16 ha hx).1 hx1, (odd_pow_zmod16 hb hy).1 hy1] at hz
        exact zmod16_sum_same_mod4 _ _ ham hbm (Or.inl hz)
      · have hy3 : y % 4 = 3 := by omega
        rw [(odd_pow_zmod16 ha hx).2 hx3, (odd_pow_zmod16 hb hy).2 hy3] at hz
        exact zmod16_sum_same_mod4 _ _ ham hbm (Or.inr hz)
    exact (ZMod.natCast_eq_zero_iff (a + b) 16).mp (by push_cast; exact hsum0)
  · intro hx3 hy1
    rw [(odd_pow_zmod16 ha hx).2 hx3, (odd_pow_zmod16 hb hy).1 hy1] at hz
    have hlaw := zmod16_sum_diff_mod4 _ _ ham hbm hz
    constructor
    · intro ha8
      have h0 := hlaw.1 (zmod16_a_mod8_split.1 ha8)
      exact (ZMod.natCast_eq_zero_iff (a + b) 16).mp (by push_cast; exact h0)
    · intro ha8
      have h8 := hlaw.2 (zmod16_a_mod8_split.2 ha8)
      have hd : (16 : ℤ) ∣ ((a + b : ℕ) : ℤ) - 8 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
        push_cast; rw [show (a : ZMod 16) + (b : ZMod 16) = 8 from h8, sub_self]
      obtain ⟨k, hk⟩ := hd; omega

private theorem mod16_eq_diff_laws {a c : ℕ}
    (ha : a % 2 = 1) (hc : c % 2 = 1)
    (heq : a ^ 3 % 16 = c ^ 5 % 16 ∨ a ^ 5 % 16 = c ^ 3 % 16) :
    ((a % 8 = 1 ∨ a % 8 = 7) → a % 16 = c % 16) ∧
    ((a % 8 = 3 ∨ a % 8 = 5) → (a + 8) % 16 = c % 16) := by
  have ham := odd_zmod16_mem ha
  have hcm := odd_zmod16_mem hc
  have hz : (a : ZMod 16) ^ 3 = (c : ZMod 16) ∨ (a : ZMod 16) = (c : ZMod 16) ^ 3 := by
    rcases heq with h | h
    · left
      have h1 : ((a ^ 3 : ℕ) : ZMod 16) = ((c ^ 5 : ℕ) : ZMod 16) := by
        rw [← ZMod.natCast_mod (a ^ 3) 16, ← ZMod.natCast_mod (c ^ 5) 16, h]
      push_cast at h1
      rw [(odd_pow_zmod16 hc (by decide : 5 % 2 = 1)).1 (by decide)] at h1
      exact h1
    · right
      have h1 : ((a ^ 5 : ℕ) : ZMod 16) = ((c ^ 3 : ℕ) : ZMod 16) := by
        rw [← ZMod.natCast_mod (a ^ 5) 16, ← ZMod.natCast_mod (c ^ 3) 16, h]
      push_cast at h1
      rw [(odd_pow_zmod16 ha (by decide : 5 % 2 = 1)).1 (by decide)] at h1
      exact h1
  have hlaw := zmod16_eq_diff_mod4 _ _ ham hcm hz
  constructor
  · intro ha8
    have he := hlaw.1 (zmod16_a_mod8_split.1 ha8)
    have hd : (16 : ℤ) ∣ (a : ℤ) - (c : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
      push_cast; rw [he, sub_self]
    obtain ⟨k, hk⟩ := hd; omega
  · intro ha8
    have he := hlaw.2 (zmod16_a_mod8_split.2 ha8)
    have hd : (16 : ℤ) ∣ (a : ℤ) + 8 - (c : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp
      push_cast; rw [he, sub_self]
    obtain ⟨k, hk⟩ := hd; omega

private theorem pow_prime_mod9_one_eight {u p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h3u : ¬ 3 ∣ u) :
    ((u : ZMod 9) ^ p = 1 → u % 9 = 1) ∧ ((u : ZMod 9) ^ p = 8 → u % 9 = 8) := by
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h3 : p % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    omega
  have hu6 : (u : ZMod 9) ^ 6 = 1 := by
    have h9 : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
    rw [← ZMod.natCast_mod u 9]
    rcases h9 with h | h | h | h | h | h <;> rw [h] <;> decide
  have hreduce : (u : ZMod 9) ^ p = (u : ZMod 9) ∨ (u : ZMod 9) ^ p = (u : ZMod 9) ^ 5 := by
    rcases hp6 with h1 | h5
    · left
      rw [show p = 6 * (p / 6) + 1 by omega, pow_add, pow_mul, hu6, one_pow, one_mul, pow_one]
    · right
      rw [show p = 6 * (p / 6) + 5 by omega, pow_add, pow_mul, hu6, one_pow, one_mul]
  constructor
  · intro h1
    have huz : (u : ZMod 9) = 1 := by
      rcases hreduce with hr | hr
      · rw [hr] at h1; exact h1
      · rw [hr] at h1
        have hchk : ∀ z : ZMod 9, z ^ 5 = 1 → z = 1 := by decide
        exact hchk (u : ZMod 9) h1
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) - 1) 9).mp
      (by push_cast; rw [huz, sub_self])
    omega
  · intro h8
    have huz : (u : ZMod 9) = 8 := by
      rcases hreduce with hr | hr
      · rw [hr] at h8; exact h8
      · rw [hr] at h8
        have hchk : ∀ z : ZMod 9, z ^ 5 = 8 → z = 8 := by decide
        exact hchk (u : ZMod 9) h8
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) - 8) 9).mp
      (by push_cast; rw [huz, sub_self])
    omega

private theorem mod9_cube_locks_x3 {a b c y z : ℕ}
    (_hab : a.Coprime b) (_hac : a.Coprime c) (hbc : b.Coprime c)
    (hyp : y.Prime) (hy5 : 5 ≤ y) (hzp : z.Prime) (hz5 : 5 ≤ z)
    (heq : a ^ 3 + b ^ y = c ^ z) :
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ y % 27 = c ^ z % 27) ∧
    (3 ∣ b → (a % 3 = 1 → c % 9 = 1) ∧ (a % 3 = 2 → c % 9 = 8)) ∧
    (3 ∣ c → (a % 3 = 1 → b % 9 = 8) ∧ (a % 3 = 2 → b % 9 = 1)) := by
  have hcube9 : ∀ u : ℕ, (u % 3 = 1 → (u : ZMod 9) ^ 3 = 1) ∧ (u % 3 = 2 → (u : ZMod 9) ^ 3 = 8) := by
    intro u
    constructor
    · intro h1
      have h9 : u % 9 = 1 ∨ u % 9 = 4 ∨ u % 9 = 7 := by omega
      rw [← ZMod.natCast_mod u 9]; rcases h9 with h | h | h <;> rw [h] <;> decide
    · intro h2
      have h9 : u % 9 = 2 ∨ u % 9 = 5 ∨ u % 9 = 8 := by omega
      rw [← ZMod.natCast_mod u 9]; rcases h9 with h | h | h <;> rw [h] <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro h3a
    have h27 : 27 ∣ a ^ 3 := by
      obtain ⟨k, hk⟩ := h3a; exact ⟨k ^ 3, by rw [hk]; ring⟩
    refine ⟨h27, ?_⟩
    obtain ⟨m, hm⟩ := h27
    rw [hm] at heq; omega
  · intro h3b
    have h9b : 9 ∣ b ^ y := dvd_trans (by decide : 9 ∣ 3 ^ 2)
      (dvd_trans (pow_dvd_pow 3 (by omega : 2 ≤ y)) (pow_dvd_pow_of_dvd h3b y))
    have h9bz : ((b : ZMod 9) ^ y) = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff (b ^ y) 9).mpr h9b
      push_cast at h0; exact h0
    have h3nc : ¬ 3 ∣ c := fun h3c => by
      have hg := Nat.dvd_gcd h3b h3c; rw [hbc.gcd_eq_one] at hg; exact absurd hg (by decide)
    have hz9 := congrArg (Nat.cast (R := ZMod 9)) heq
    push_cast at hz9; rw [h9bz, add_zero] at hz9
    exact ⟨fun ha1 => (pow_prime_mod9_one_eight hzp hz5 h3nc).1 (by rw [← hz9, (hcube9 a).1 ha1]),
      fun ha2 => (pow_prime_mod9_one_eight hzp hz5 h3nc).2 (by rw [← hz9, (hcube9 a).2 ha2])⟩
  · intro h3c
    have h9c : 9 ∣ c ^ z := dvd_trans (by decide : 9 ∣ 3 ^ 2)
      (dvd_trans (pow_dvd_pow 3 (by omega : 2 ≤ z)) (pow_dvd_pow_of_dvd h3c z))
    have h9cz : ((c : ZMod 9) ^ z) = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff (c ^ z) 9).mpr h9c
      push_cast at h0; exact h0
    have h3nb : ¬ 3 ∣ b := fun h3b => by
      have hg := Nat.dvd_gcd h3b h3c; rw [hbc.gcd_eq_one] at hg; exact absurd hg (by decide)
    have hz9 := congrArg (Nat.cast (R := ZMod 9)) heq
    push_cast at hz9; rw [h9cz] at hz9
    constructor
    · intro ha1
      have hby : (b : ZMod 9) ^ y = 8 := by
        rw [(hcube9 a).1 ha1] at hz9
        have hchk : ∀ w : ZMod 9, 1 + w = 0 → w = 8 := by decide
        exact hchk _ hz9
      exact (pow_prime_mod9_one_eight hyp hy5 h3nb).2 hby
    · intro ha2
      have hby : (b : ZMod 9) ^ y = 1 := by
        rw [(hcube9 a).2 ha2] at hz9
        have hchk : ∀ w : ZMod 9, 8 + w = 0 → w = 1 := by decide
        exact hchk _ hz9
      exact (pow_prime_mod9_one_eight hyp hy5 h3nb).1 hby

private theorem mod9_cube_locks_z3 {a b c x y : ℕ}
    (hab : a.Coprime b) (_hac : a.Coprime c) (_hbc : b.Coprime c)
    (hxp : x.Prime) (hx5 : 5 ≤ x) (hyp : y.Prime) (hy5 : 5 ≤ y)
    (heq : a ^ x + b ^ y = c ^ 3) :
    (3 ∣ a → (c % 3 = 1 → b % 9 = 1) ∧ (c % 3 = 2 → b % 9 = 8)) ∧
    (3 ∣ b → (c % 3 = 1 → a % 9 = 1) ∧ (c % 3 = 2 → a % 9 = 8)) ∧
    (3 ∣ c → 27 ∣ c ^ 3 ∧ 27 ∣ a ^ x + b ^ y) := by
  have hcube9 : ∀ u : ℕ, (u % 3 = 1 → (u : ZMod 9) ^ 3 = 1) ∧ (u % 3 = 2 → (u : ZMod 9) ^ 3 = 8) := by
    intro u
    constructor
    · intro h1
      have h9 : u % 9 = 1 ∨ u % 9 = 4 ∨ u % 9 = 7 := by omega
      rw [← ZMod.natCast_mod u 9]; rcases h9 with h | h | h <;> rw [h] <;> decide
    · intro h2
      have h9 : u % 9 = 2 ∨ u % 9 = 5 ∨ u % 9 = 8 := by omega
      rw [← ZMod.natCast_mod u 9]; rcases h9 with h | h | h <;> rw [h] <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro h3a
    have h9a : 9 ∣ a ^ x := dvd_trans (by decide : 9 ∣ 3 ^ 2)
      (dvd_trans (pow_dvd_pow 3 (by omega : 2 ≤ x)) (pow_dvd_pow_of_dvd h3a x))
    have h9az : ((a : ZMod 9) ^ x) = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff (a ^ x) 9).mpr h9a
      push_cast at h0; exact h0
    have h3nb : ¬ 3 ∣ b := fun h3b => by
      have hg := Nat.dvd_gcd h3a h3b; rw [hab.gcd_eq_one] at hg; exact absurd hg (by decide)
    have hz9 := congrArg (Nat.cast (R := ZMod 9)) heq
    push_cast at hz9; rw [h9az, zero_add] at hz9
    exact ⟨fun hc1 => (pow_prime_mod9_one_eight hyp hy5 h3nb).1 (by rw [hz9, (hcube9 c).1 hc1]),
      fun hc2 => (pow_prime_mod9_one_eight hyp hy5 h3nb).2 (by rw [hz9, (hcube9 c).2 hc2])⟩
  · intro h3b
    have h9b : 9 ∣ b ^ y := dvd_trans (by decide : 9 ∣ 3 ^ 2)
      (dvd_trans (pow_dvd_pow 3 (by omega : 2 ≤ y)) (pow_dvd_pow_of_dvd h3b y))
    have h9bz : ((b : ZMod 9) ^ y) = 0 := by
      have h0 := (ZMod.natCast_eq_zero_iff (b ^ y) 9).mpr h9b
      push_cast at h0; exact h0
    have h3na : ¬ 3 ∣ a := fun h3a => by
      have hg := Nat.dvd_gcd h3a h3b; rw [hab.gcd_eq_one] at hg; exact absurd hg (by decide)
    have hz9 := congrArg (Nat.cast (R := ZMod 9)) heq
    push_cast at hz9; rw [h9bz, add_zero] at hz9
    exact ⟨fun hc1 => (pow_prime_mod9_one_eight hxp hx5 h3na).1 (by rw [hz9, (hcube9 c).1 hc1]),
      fun hc2 => (pow_prime_mod9_one_eight hxp hx5 h3na).2 (by rw [hz9, (hcube9 c).2 hc2])⟩
  · intro h3c
    have h27 : 27 ∣ c ^ 3 := by
      obtain ⟨k, hk⟩ := h3c; exact ⟨k ^ 3, by rw [hk]; ring⟩
    exact ⟨h27, heq.symm ▸ h27⟩

private theorem two_le_max_ab {a b c x y z : ℕ}
    (hc2 : 2 ≤ c) (hz : 2 < z) (heq : a ^ x + b ^ y = c ^ z) : 2 ≤ max a b := by
  by_contra hlt
  have ha1 : a ≤ 1 := by omega
  have hb1 : b ≤ 1 := by omega
  have hax : a ^ x ≤ 1 := by
    have : a ^ x ≤ 1 ^ x := Nat.pow_le_pow_left ha1 x
    simpa using this
  have hby : b ^ y ≤ 1 := by
    have : b ^ y ≤ 1 ^ y := Nat.pow_le_pow_left hb1 y
    simpa using this
  have hcz : 8 ≤ c ^ z :=
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ c ^ z := Nat.pow_le_pow_left hc2 z
  omega

private theorem two_pow_dvd_of_even {u k : ℕ} (hu : 2 ∣ u) : 2 ^ k ∣ u ^ k :=
  pow_dvd_pow_of_dvd hu k

private theorem dvd32_of_even_ge5 {u k : ℕ} (hu : 2 ∣ u) (hk : 5 ≤ k) : 32 ∣ u ^ k :=
  dvd_trans (by decide : 32 ∣ 2 ^ 5) (dvd_trans (pow_dvd_pow 2 hk) (pow_dvd_pow_of_dvd hu k))

private theorem dvd128_of_even_ge7 {u k : ℕ} (hu : 2 ∣ u) (hk : 7 ≤ k) : 128 ∣ u ^ k :=
  dvd_trans (by decide : 128 ∣ 2 ^ 7) (dvd_trans (pow_dvd_pow 2 hk) (pow_dvd_pow_of_dvd hu k))

private theorem kill_3y5_small_c {a b c y : ℕ}
    (_ha : 0 < a) (hb : 0 < b) (hc2 : 2 ≤ c) (hyp : y.Prime) (hy7 : 7 ≤ y)
    (heq : a ^ 3 + b ^ y = c ^ 5) : 5 ≤ c := by
  by_contra hlt
  have hc5 : c ^ 5 ≤ 1024 :=
    calc c ^ 5 ≤ 4 ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ = 1024 := by decide
  have hb_lt3 : b < 3 := by
    by_contra hb3
    have hbig : 2187 ≤ b ^ y :=
      calc 2187 = 3 ^ 7 := by decide
        _ ≤ 3 ^ y := Nat.pow_le_pow_right (by decide) hy7
        _ ≤ b ^ y := Nat.pow_le_pow_left (by omega) y
    omega
  have hb12 : b = 1 ∨ b = 2 := by omega
  rcases hb12 with rfl | rfl
  · rw [one_pow] at heq
    have hc_cases : c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases hc_cases with rfl | rfl | rfl
    · have : a ≤ 3 ∨ 4 ≤ a := by omega
      rcases this with h | h
      · have : a ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left h 3; omega
      · have : 4 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left h 3; omega
    · have : a ≤ 6 ∨ 7 ≤ a := by omega
      rcases this with h | h
      · have : a ^ 3 ≤ 6 ^ 3 := Nat.pow_le_pow_left h 3; omega
      · have : 7 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left h 3; omega
    · have : a ≤ 10 ∨ 11 ≤ a := by omega
      rcases this with h | h
      · have : a ^ 3 ≤ 10 ^ 3 := Nat.pow_le_pow_left h 3; omega
      · have : 11 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left h 3; omega
  · have hy_eq7 : y = 7 := by
      by_contra hne
      have hy11 : 11 ≤ y := by
        have : y ≠ 8 := fun h => by subst h; exact absurd hyp (by decide)
        have : y ≠ 9 := fun h => by subst h; exact absurd hyp (by decide)
        have : y ≠ 10 := fun h => by subst h; exact absurd hyp (by decide)
        omega
      have hbig : 2048 ≤ 2 ^ y :=
        calc 2048 = 2 ^ 11 := by decide
          _ ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) hy11
      omega
    subst hy_eq7
    have hc_cases : c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases hc_cases with rfl | rfl | rfl
    · omega
    · have : a ≤ 4 ∨ 5 ≤ a := by omega
      rcases this with h | h
      · have : a ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left h 3; omega
      · have : 5 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left h 3; omega
    · have : a ≤ 9 ∨ 10 ≤ a := by omega
      rcases this with h | h
      · have : a ^ 3 ≤ 9 ^ 3 := Nat.pow_le_pow_left h 3; omega
      · have : 10 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left h 3; omega

private theorem kill_5y3_small_c {a b c y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc2 : 2 ≤ c) (hyp : y.Prime) (hy7 : 7 ≤ y)
    (hwall : (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ 5) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ y) ∨
      (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ 3))
    (heq : a ^ 5 + b ^ y = c ^ 3) : 13 ≤ c ∧ (2 ∣ c → 14 ≤ c) := by
  have heven_c : 2 ∣ c → 14 ≤ c := by
    intro h2c
    by_contra hlt
    have hc12 : c ≤ 12 := by obtain ⟨k, hk⟩ := h2c; omega
    have hc3 : c ^ 3 ≤ 1728 :=
      calc c ^ 3 ≤ 12 ^ 3 := Nat.pow_le_pow_left hc12 3
        _ = 1728 := by decide
    have h8sum : (a + b) % 8 = 0 ∧ a % 2 = 1 ∧ b % 2 = 1 := by
      rcases hwall with ⟨_, _, hc1, _, _⟩ | ⟨_, _, hc1, _, _⟩ | ⟨_, ha1, hb1, h8, _⟩
      · obtain ⟨k, hk⟩ := h2c; omega
      · obtain ⟨k, hk⟩ := h2c; omega
      · exact ⟨h8, ha1, hb1⟩
    by_cases hb3 : 3 ≤ b
    · have hbig : 2187 ≤ b ^ y :=
        calc 2187 = 3 ^ 7 := by decide
          _ ≤ 3 ^ y := Nat.pow_le_pow_right (by decide) hy7
          _ ≤ b ^ y := Nat.pow_le_pow_left hb3 y
      omega
    · have hb1 : b = 1 := by omega
      have ha7 : 7 ≤ a := by omega
      have hbig : 16807 ≤ a ^ 5 :=
        calc 16807 = 7 ^ 5 := by decide
          _ ≤ a ^ 5 := Nat.pow_le_pow_left ha7 5
      omega
  refine ⟨?_, heven_c⟩
  by_contra hlt
  have hcodd : c % 2 = 1 := by
    by_contra hne
    have h2c : 2 ∣ c := Nat.dvd_of_mod_eq_zero (by omega)
    have := heven_c h2c; omega
  have hc11 : c ≤ 11 := by omega
  have hc3 : c ^ 3 ≤ 1331 :=
    calc c ^ 3 ≤ 11 ^ 3 := Nat.pow_le_pow_left hc11 3
      _ = 1331 := by decide
  have hb_lt3 : b < 3 := by
    by_contra hb3
    have hbig : 2187 ≤ b ^ y :=
      calc 2187 = 3 ^ 7 := by decide
        _ ≤ 3 ^ y := Nat.pow_le_pow_right (by decide) hy7
        _ ≤ b ^ y := Nat.pow_le_pow_left (by omega) y
    omega
  have hb12 : b = 1 ∨ b = 2 := by omega
  have hc_cases : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 9 ∨ c = 11 := by omega
  rcases hb12 with rfl | rfl
  · rw [one_pow] at heq
    have h2a : 2 ∣ a := by
      rcases hwall with ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩
      · exact h
      · exact absurd h (by decide)
      · obtain ⟨k, hk⟩ := h; omega
    have ha_lt5 : a < 5 := by
      by_contra ha5
      have : 3125 ≤ a ^ 5 :=
        calc 3125 = 5 ^ 5 := by decide
          _ ≤ a ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    have ha24 : a = 2 ∨ a = 4 := by obtain ⟨k, hk⟩ := h2a; omega
    rcases ha24 with rfl | rfl <;> rcases hc_cases with rfl | rfl | rfl | rfl | rfl <;> omega
  · have hy_eq7 : y = 7 := by
      by_contra hne
      have hy11 : 11 ≤ y := by
        have : y ≠ 8 := fun h => by subst h; exact absurd hyp (by decide)
        have : y ≠ 9 := fun h => by subst h; exact absurd hyp (by decide)
        have : y ≠ 10 := fun h => by subst h; exact absurd hyp (by decide)
        omega
      have hbig : 2048 ≤ 2 ^ y :=
        calc 2048 = 2 ^ 11 := by decide
          _ ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) hy11
      omega
    subst hy_eq7
    have ha_odd : a % 2 = 1 := by
      rcases hwall with ⟨_, hb1, _, _, _⟩ | ⟨_, ha1, _, _, _⟩ | ⟨h2c, _, _, _, _⟩
      · omega
      · exact ha1
      · obtain ⟨k, hk⟩ := h2c; omega
    have ha_lt5 : a < 5 := by
      by_contra ha5
      have : 3125 ≤ a ^ 5 :=
        calc 3125 = 5 ^ 5 := by decide
          _ ≤ a ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    have ha13 : a = 1 ∨ a = 3 := by omega
    rcases ha13 with rfl | rfl <;> rcases hc_cases with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem branch_35z (hH1 : H1)
    {a b c z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc2 : 2 ≤ c) (hmax : 2 ≤ max a b)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hzp : z.Prime) (hz7 : 7 ≤ z) (h2abc : 2 ∣ a * b * c) (hmod3 : (a + b) % 3 = c % 3)
    (hwall : (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ 3) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ 5) ∨
      (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ z))
    (heq : a ^ 3 + b ^ 5 = c ^ z) : False := by
  obtain ⟨hm9a, hm9b, hm9c⟩ := mod9_cube_locks_x3 hab hac hbc (by decide) (by omega) hzp (by omega) heq
  have hwall' :
      (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ 3) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 32 ∣ b ^ 5 ∧ a ^ 3 % 32 = c ^ z % 32) ∨
      (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 128 ∣ c ^ z ∧ 128 ∣ a ^ 3 + b ^ 5 ∧
        ((a % 8 = 1 ∨ a % 8 = 7) → 16 ∣ a + b) ∧
        ((a % 8 = 3 ∨ a % 8 = 5) → (a + b) % 16 = 8)) := by
    rcases hwall with h | ⟨h2b, ha1, hc1, h8, _⟩ | ⟨h2c, ha1, hb1, h8, _⟩
    · exact Or.inl h
    · right; left
      have h32 : 32 ∣ b ^ 5 := dvd32_of_even_ge5 h2b (by omega)
      obtain ⟨k, hk⟩ := h32
      exact ⟨h2b, ha1, hc1, h8, ⟨k, hk⟩, by rw [hk] at heq; omega⟩
    · right; right
      have h128 : 128 ∣ c ^ z := dvd128_of_even_ge7 h2c hz7
      have h128_sum : 128 ∣ a ^ 3 + b ^ 5 := heq.symm ▸ h128
      have h16_sum : 16 ∣ a ^ 3 + b ^ 5 := dvd_trans (by decide : 16 ∣ 128) h128_sum
      have hlaw := (mod16_sum_laws ha1 hb1 (by decide) (by decide) h16_sum).2 (by decide) (by decide)
      exact ⟨h2c, ha1, hb1, h8, h128, h128_sum, hlaw.1, hlaw.2⟩
  exact hH1 ha hb hc2 hmax hab hac hbc hzp hz7 h2abc hmod3 hwall' hm9a hm9b hm9c heq

private theorem branch_3y5 (hH2 : H2)
    {a b c y : ℕ} (ha : 0 < a) (hb : 0 < b) (hc2 : 2 ≤ c) (hmax : 2 ≤ max a b)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hyp : y.Prime) (hy7 : 7 ≤ y) (h2abc : 2 ∣ a * b * c) (hmod3 : (a + b) % 3 = c % 3)
    (hwall : (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ 3) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ y) ∨
      (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ 5))
    (heq : a ^ 3 + b ^ y = c ^ 5) : False := by
  have hc5 : 5 ≤ c := kill_3y5_small_c ha hb hc2 hyp hy7 heq
  obtain ⟨hm9a, hm9b, hm9c⟩ := mod9_cube_locks_x3 hab hac hbc hyp (by omega) (by decide) (by omega) heq
  have hy_odd : y % 2 = 1 := hyp.eq_two_or_odd.resolve_left (by omega)
  have hwall' :
      (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ 3) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 128 ∣ b ^ y ∧ a ^ 3 % 128 = c ^ 5 % 128 ∧
        ((a % 8 = 1 ∨ a % 8 = 7) → a % 16 = c % 16) ∧
        ((a % 8 = 3 ∨ a % 8 = 5) → (a + 8) % 16 = c % 16)) ∨
      (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 32 ∣ c ^ 5 ∧ 32 ∣ a ^ 3 + b ^ y ∧
        (y % 4 = 3 → 16 ∣ a + b) ∧
        (y % 4 = 1 → ((a % 8 = 1 ∨ a % 8 = 7) → 16 ∣ a + b) ∧
          ((a % 8 = 3 ∨ a % 8 = 5) → (a + b) % 16 = 8))) := by
    rcases hwall with h | ⟨h2b, ha1, hc1, h8, _⟩ | ⟨h2c, ha1, hb1, h8, _⟩
    · exact Or.inl h
    · right; left
      have h128 : 128 ∣ b ^ y := dvd128_of_even_ge7 h2b hy7
      obtain ⟨k, hk⟩ := h128
      have hmod128 : a ^ 3 % 128 = c ^ 5 % 128 := by rw [hk] at heq; omega
      have hmod16 : a ^ 3 % 16 = c ^ 5 % 16 := by omega
      have hlaw := mod16_eq_diff_laws ha1 hc1 (Or.inl hmod16)
      exact ⟨h2b, ha1, hc1, h8, ⟨k, hk⟩, hmod128, hlaw.1, hlaw.2⟩
    · right; right
      have h32 : 32 ∣ c ^ 5 := dvd32_of_even_ge5 h2c (by omega)
      have h32_sum : 32 ∣ a ^ 3 + b ^ y := heq.symm ▸ h32
      have h16_sum : 16 ∣ a ^ 3 + b ^ y := dvd_trans (by decide : 16 ∣ 32) h32_sum
      have hlaws := mod16_sum_laws ha1 hb1 (by decide) hy_odd h16_sum
      exact ⟨h2c, ha1, hb1, h8, h32, h32_sum, fun hy3 => hlaws.1 (by omega),
        fun hy1 => hlaws.2 (by decide) hy1⟩
  exact hH2 ha hb hc5 hmax hab hac hbc hyp hy7 h2abc hmod3 hwall' hm9a hm9b hm9c heq

private theorem branch_5y3 (hH3 : H3)
    {a b c y : ℕ} (ha : 0 < a) (hb : 0 < b) (hc2 : 2 ≤ c) (hmax : 2 ≤ max a b)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hyp : y.Prime) (hy7 : 7 ≤ y) (h2abc : 2 ∣ a * b * c) (hmod3 : (a + b) % 3 = c % 3)
    (hwall : (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ 5) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ y) ∨
      (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ 3))
    (heq : a ^ 5 + b ^ y = c ^ 3) : False := by
  obtain ⟨hc13, hc14⟩ := kill_5y3_small_c ha hb hc2 hyp hy7 hwall heq
  obtain ⟨hm9a, hm9b, hm9c⟩ := mod9_cube_locks_z3 hab hac hbc (by decide) (by omega) hyp (by omega) heq
  have hwall' :
      (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 32 ∣ a ^ 5 ∧ b ^ y % 32 = c ^ 3 % 32) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 128 ∣ b ^ y ∧ a ^ 5 % 128 = c ^ 3 % 128 ∧
        ((a % 8 = 1 ∨ a % 8 = 7) → a % 16 = c % 16) ∧
        ((a % 8 = 3 ∨ a % 8 = 5) → (a + 8) % 16 = c % 16)) ∨
      (2 ∣ c ∧ 14 ≤ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ 3) := by
    rcases hwall with ⟨h2a, hb1, hc1, h8, _⟩ | ⟨h2b, ha1, hc1, h8, _⟩ | ⟨h2c, ha1, hb1, h8, h8c⟩
    · left
      have h32 : 32 ∣ a ^ 5 := dvd32_of_even_ge5 h2a (by omega)
      obtain ⟨k, hk⟩ := h32
      exact ⟨h2a, hb1, hc1, h8, ⟨k, hk⟩, by rw [hk] at heq; omega⟩
    · right; left
      have h128 : 128 ∣ b ^ y := dvd128_of_even_ge7 h2b hy7
      obtain ⟨k, hk⟩ := h128
      have hmod128 : a ^ 5 % 128 = c ^ 3 % 128 := by rw [hk] at heq; omega
      have hmod16 : a ^ 5 % 16 = c ^ 3 % 16 := by omega
      have hlaw := mod16_eq_diff_laws ha1 hc1 (Or.inr hmod16)
      exact ⟨h2b, ha1, hc1, h8, ⟨k, hk⟩, hmod128, hlaw.1, hlaw.2⟩
    · right; right
      exact ⟨h2c, hc14 h2c, ha1, hb1, h8, h8c⟩
  exact hH3 ha hb hc13 hmax hab hac hbc hyp hy7 h2abc hmod3 hwall' hm9a hm9b hm9c heq

private theorem branch_remaining (hH4 : H4)
    {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc2 : 2 ≤ c) (hmax : 2 ≤ max a b)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hx2 : 2 < x) (hxp : x.Prime) (hxy : x < y) (hyp : y.Prime) (hz2 : 2 < z) (hzp : z.Prime)
    (hzx : z ≠ x) (hzy : z ≠ y)
    (hn35 : ¬ (x = 3 ∧ y = 5)) (hn3_5 : ¬ (x = 3 ∧ z = 5)) (hn5_3 : ¬ (x = 5 ∧ z = 3))
    (h2abc : 2 ∣ a * b * c) (hmod3 : (a + b) % 3 = c % 3)
    (hwall : (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ x) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ y) ∨
      (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ z))
    (heq : a ^ x + b ^ y = c ^ z) : False := by
  have hx_odd : x % 2 = 1 := hxp.eq_two_or_odd.resolve_left (by omega)
  have hy_odd : y % 2 = 1 := hyp.eq_two_or_odd.resolve_left (by omega)
  have hz_odd : z % 2 = 1 := hzp.eq_two_or_odd.resolve_left (by omega)
  have hy7 : 7 ≤ y := by
    by_contra hlt
    have hy5 : y = 5 := by omega
    have hx3 : x = 3 := by omega
    exact hn35 ⟨hx3, hy5⟩
  have hx3_z7 : x = 3 → 7 ≤ z := by
    intro hx3
    by_contra hlt
    have hz5 : z = 5 := by omega
    exact hn3_5 ⟨hx3, hz5⟩
  have hz3_bounds : z = 3 → 7 ≤ x ∧ 11 ≤ y ∧ 7 ≤ c := by
    intro hz3
    have hx7 : 7 ≤ x := by
      by_contra hlt
      have hx5 : x = 5 := by omega
      exact hn5_3 ⟨hx5, hz3⟩
    have hy11 : 11 ≤ y := by
      have : y ≠ 8 := fun h => by subst h; exact absurd hyp (by decide)
      have : y ≠ 9 := fun h => by subst h; exact absurd hyp (by decide)
      have : y ≠ 10 := fun h => by subst h; exact absurd hyp (by decide)
      omega
    have hc7 : 7 ≤ c := by
      subst hz3
      by_contra hlt
      have hc3 : c ^ 3 ≤ 216 :=
        calc c ^ 3 ≤ 6 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 216 := by decide
      rcases hwall with ⟨h2a, _, _, _, _⟩ | ⟨h2b, _, _, _, _⟩ | ⟨h2c, ha1, hb1, h8, _⟩
      · have ha2 : 2 ≤ a := Nat.le_of_dvd ha h2a
        have h128 : 128 ≤ a ^ x :=
          calc 128 = 2 ^ 7 := by decide
            _ ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) hx7
            _ ≤ a ^ x := Nat.pow_le_pow_left ha2 x
        have hby_lt : b ^ y < 89 := by omega
        have hb1 : b = 1 := by
          by_contra hb2
          have hbig : 2048 ≤ b ^ y :=
            calc 2048 = 2 ^ 11 := by decide
              _ ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) hy11
              _ ≤ b ^ y := Nat.pow_le_pow_left (by omega) y
          omega
        rw [hb1, one_pow] at heq
        have ha_eq2 : a = 2 := by
          by_contra ha3
          have : 2187 ≤ a ^ x :=
            calc 2187 = 3 ^ 7 := by decide
              _ ≤ 3 ^ x := Nat.pow_le_pow_right (by decide) hx7
              _ ≤ a ^ x := Nat.pow_le_pow_left (by omega) x
          omega
        subst ha_eq2
        have hx_eq7 : x = 7 := by
          by_contra hne
          have hx11 : 11 ≤ x := by
            have : x ≠ 8 := fun h => by subst h; exact absurd hxp (by decide)
            have : x ≠ 9 := fun h => by subst h; exact absurd hxp (by decide)
            have : x ≠ 10 := fun h => by subst h; exact absurd hxp (by decide)
            omega
          have : 2048 ≤ 2 ^ x :=
            calc 2048 = 2 ^ 11 := by decide
              _ ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) hx11
          omega
        subst hx_eq7
        have hc_cases : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
        rcases hc_cases with rfl | rfl | rfl | rfl | rfl <;> omega
      · have hb2 : 2 ≤ b := Nat.le_of_dvd hb h2b
        have hbig : 2048 ≤ b ^ y :=
          calc 2048 = 2 ^ 11 := by decide
            _ ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) hy11
            _ ≤ b ^ y := Nat.pow_le_pow_left hb2 y
        omega
      · by_cases hb3 : 3 ≤ b
        · have hbig : 177147 ≤ b ^ y :=
            calc 177147 = 3 ^ 11 := by decide
              _ ≤ 3 ^ y := Nat.pow_le_pow_right (by decide) hy11
              _ ≤ b ^ y := Nat.pow_le_pow_left hb3 y
          omega
        · have hb1 : b = 1 := by omega
          have ha7 : 7 ≤ a := by omega
          have hbig : 823543 ≤ a ^ x :=
            calc 823543 = 7 ^ 7 := by decide
              _ ≤ 7 ^ x := Nat.pow_le_pow_right (by decide) hx7
              _ ≤ a ^ x := Nat.pow_le_pow_left ha7 x
          omega
    exact ⟨hx7, hy11, hc7⟩
  have hwall' :
      (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 2 ^ x ∣ a ^ x ∧
        (5 ≤ x → 32 ∣ a ^ x ∧ b ^ y % 32 = c ^ z % 32)) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 128 ∣ b ^ y ∧ a ^ x % 128 = c ^ z % 128) ∨
      (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 2 ^ z ∣ c ^ z ∧
        (5 ≤ z → 32 ∣ c ^ z ∧ 32 ∣ a ^ x + b ^ y ∧ (x % 4 = y % 4 → 16 ∣ a + b))) := by
    rcases hwall with ⟨h2a, hb1, hc1, h8, _⟩ | ⟨h2b, ha1, hc1, h8, _⟩ | ⟨h2c, ha1, hb1, h8, _⟩
    · left
      refine ⟨h2a, hb1, hc1, h8, two_pow_dvd_of_even h2a, fun hx5 => ?_⟩
      have h32 : 32 ∣ a ^ x := dvd32_of_even_ge5 h2a hx5
      obtain ⟨k, hk⟩ := h32
      exact ⟨⟨k, hk⟩, by rw [hk] at heq; omega⟩
    · right; left
      have h128 : 128 ∣ b ^ y := dvd128_of_even_ge7 h2b hy7
      obtain ⟨k, hk⟩ := h128
      exact ⟨h2b, ha1, hc1, h8, ⟨k, hk⟩, by rw [hk] at heq; omega⟩
    · right; right
      refine ⟨h2c, ha1, hb1, h8, two_pow_dvd_of_even h2c, fun hz5 => ?_⟩
      have h32 : 32 ∣ c ^ z := dvd32_of_even_ge5 h2c hz5
      have h32_sum : 32 ∣ a ^ x + b ^ y := heq.symm ▸ h32
      have h16_sum : 16 ∣ a ^ x + b ^ y := dvd_trans (by decide : 16 ∣ 32) h32_sum
      exact ⟨h32, h32_sum, (mod16_sum_laws ha1 hb1 hx_odd hy_odd h16_sum).1⟩
  have hm9_x3b : x = 3 → 3 ∣ b → (a % 3 = 1 → c % 9 = 1) ∧ (a % 3 = 2 → c % 9 = 8) := by
    intro hx3 h3b
    have hz5 : 5 ≤ z := by have := hx3_z7 hx3; omega
    subst hx3
    exact (mod9_cube_locks_x3 hab hac hbc hyp (by omega) hzp hz5 heq).2.1 h3b
  have hm9_x3c : x = 3 → 3 ∣ c → (a % 3 = 1 → b % 9 = 8) ∧ (a % 3 = 2 → b % 9 = 1) := by
    intro hx3 h3c
    have hz5 : 5 ≤ z := by have := hx3_z7 hx3; omega
    subst hx3
    exact (mod9_cube_locks_x3 hab hac hbc hyp (by omega) hzp hz5 heq).2.2 h3c
  have hm9_z3a : z = 3 → 3 ∣ a → (c % 3 = 1 → b % 9 = 1) ∧ (c % 3 = 2 → b % 9 = 8) := by
    intro hz3 h3a
    have hx5 : 5 ≤ x := by have := (hz3_bounds hz3).1; omega
    subst hz3
    exact (mod9_cube_locks_z3 hab hac hbc hxp hx5 hyp (by omega) heq).1 h3a
  have hm9_z3b : z = 3 → 3 ∣ b → (c % 3 = 1 → a % 9 = 1) ∧ (c % 3 = 2 → a % 9 = 8) := by
    intro hz3 h3b
    have hx5 : 5 ≤ x := by have := (hz3_bounds hz3).1; omega
    subst hz3
    exact (mod9_cube_locks_z3 hab hac hbc hxp hx5 hyp (by omega) heq).2.1 h3b
  exact hH4 ha hb hc2 hmax hab hac hbc hx2 hxp hxy hy7 hyp hz2 hzp hzx hzy hx3_z7 hz3_bounds
    h2abc hmod3 hwall' hm9_x3b hm9_x3c hm9_z3a hm9_z3b heq

private theorem dispatch_H3 (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4)
    {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc2 : 2 ≤ c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hx2 : 2 < x) (hxp : x.Prime) (hxy : x < y) (hyp : y.Prime) (hz2 : 2 < z) (hzp : z.Prime)
    (hzx : z ≠ x) (hzy : z ≠ y) (h2abc : 2 ∣ a * b * c) (hmod3 : (a + b) % 3 = c % 3)
    (hwall : (2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ b % 8 = c % 8 ∧ 8 ∣ a ^ x) ∨
      (2 ∣ b ∧ a % 2 = 1 ∧ c % 2 = 1 ∧ a % 8 = c % 8 ∧ 8 ∣ b ^ y) ∨
      (2 ∣ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b) % 8 = 0 ∧ 8 ∣ c ^ z))
    (heq : a ^ x + b ^ y = c ^ z) : False := by
  have hmax : 2 ≤ max a b := two_le_max_ab hc2 hz2 heq
  by_cases h35 : x = 3 ∧ y = 5
  · obtain ⟨rfl, rfl⟩ := h35
    have hz7 : 7 ≤ z := by
      have hz_odd : z % 2 = 1 := hzp.eq_two_or_odd.resolve_left (by omega)
      omega
    exact branch_35z hH1 ha hb hc2 hmax hab hac hbc hzp hz7 h2abc hmod3 hwall heq
  · by_cases h3_5 : x = 3 ∧ z = 5
    · obtain ⟨rfl, rfl⟩ := h3_5
      have hy7 : 7 ≤ y := by
        have hy_odd : y % 2 = 1 := hyp.eq_two_or_odd.resolve_left (by omega)
        omega
      exact branch_3y5 hH2 ha hb hc2 hmax hab hac hbc hyp hy7 h2abc hmod3 hwall heq
    · by_cases h5_3 : x = 5 ∧ z = 3
      · obtain ⟨rfl, rfl⟩ := h5_3
        have hy7 : 7 ≤ y := by
          have hy_odd : y % 2 = 1 := hyp.eq_two_or_odd.resolve_left (by omega)
          omega
        exact branch_5y3 hH3 ha hb hc2 hmax hab hac hbc hyp hy7 h2abc hmod3 hwall heq
      · exact branch_remaining hH4 ha hb hc2 hmax hab hac hbc hx2 hxp hxy hyp hz2 hzp
          hzx hzy h35 h3_5 h5_3 h2abc hmod3 hwall heq

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1.H3 := by
  intro hH1 hH2 hH3 hH4 a b c x y z ha hb hc2 hab hac hbc hx2 hxp hxy hyp hz2 hzp hzx hzy
    h2abc hmod3 hwall heq
  exact dispatch_H3 hH1 hH2 hH3 hH4 ha hb hc2 hab hac hbc hx2 hxp hxy hyp hz2 hzp hzx hzy
    h2abc hmod3 hwall heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H3_R1
