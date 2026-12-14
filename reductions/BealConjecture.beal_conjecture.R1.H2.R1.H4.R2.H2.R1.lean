import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H4.R2.H2.R1
-- of step BealConjecture.beal_conjecture.R1.H2.R1.H4.R2.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Small-`C` Eliminations, Sharp Mod-16 Dichotomy, Mod-9 / Mod-5 Locks, and Exponent Split for `A^p + B^q ≠ C^4` (`2 ∣ C`)
Reduction of `BealConjecture.beal_conjecture.R1.H2.R1.H4.R2.H2`

For the distinct odd-prime even-`C` Beal wall `A^p + B^q = C^4` (`3 ≤ p < q`, `5 ≤ q`,
`2 ∣ C`, `A, B` odd, `A % 8 + B % 8 = 8`, `8 ∣ A + B`, `16 ∣ A^p + B^q`):
1. **Unconditional small-`C` eliminations (`8 ≤ C` for all `(p, q)`, and `10 ≤ C` for `5 ≤ p`):**
   Eliminates `C = 2` (`C^4 = 16`), `C = 4` (`C^4 = 256`), `C = 6` (`C^4 = 1296`) unconditionally,
   and eliminates `C = 8` (`C^4 = 4096`) for all `5 ≤ p < q` (`7 ≤ q`) in 3 parity branches.
2. **Exact mod-16 dichotomy on `A + B`:**
   * If `p % 4 = q % 4`: forces **`16 ∣ A + B`** (`A % 16 + B % 16 = 16`).
   * If `p % 4 ≠ q % 4`: forces **`(A % 8 = 1 ∨ A % 8 = 7) → 16 ∣ A + B`** and
     **`(A % 8 = 3 ∨ A % 8 = 5) → (A + B) % 16 = 8`**.
3. **Exact mod-9 lock when `p = 3` and `3 ∣ C`:**
   Since `81 ∣ C^4`, proves `A^3 + B^q ≡ 0 (mod 9)` forces **`(A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1)`**
   for every prime `q ≥ 5`.
4. **3-way disjoint exponent split (`H1`–`H3`):**
   * `H1`: `(3, 5, 4)` (`A^3 + B^5 ≠ C^4`, `8 ≤ C`, mod-16 dichotomy, mod-9 lock, plus mod-5 lock
     `(5 ∣ C ∧ (A^3 + B) % 5 = 0 ∧ 625 ∣ A^3 + B^5) ∨ (¬ 5 ∣ C ∧ (A^3 + B) % 5 = 1)`).
   * `H2`: `(3, q, 4)` with `7 ≤ q` (`A^3 + B^q ≠ C^4`, `8 ≤ C`, mod-16 dichotomy, mod-9 lock).
   * `H3`: `(p, q, 4)` with `5 ≤ p < q`, `7 ≤ q` (`A^p + B^q ≠ C^4`, **`10 ≤ C`**, mod-16 dichotomy,
     `3 ∣ C → 81 ∣ A^p + B^q`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H2_R1

/-- Signature `(3, 5, 4)` even-`C` branch `A^3 + B^5 ≠ C^4` with `8 ≤ C`, sharp mod-16 dichotomy,
mod-9 lock when `3 ∣ C`, and exact mod-5 classification. -/
def H1 : Prop :=
  ∀ A B C : ℕ, A ≠ 0 → B ≠ 0 → 8 ≤ C →
    A.Coprime B → A.Coprime C → B.Coprime C →
    2 ∣ C → A % 2 = 1 → B % 2 = 1 → A % 8 + B % 8 = 8 → 8 ∣ A + B →
    16 ∣ A ^ 3 + B ^ 5 →
    ((A % 8 = 1 ∨ A % 8 = 7) → 16 ∣ A + B) →
    ((A % 8 = 3 ∨ A % 8 = 5) → (A + B) % 16 = 8) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ 5 ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    ((5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
      (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1)) →
    A ^ 3 + B ^ 5 ≠ C ^ 4

/-- Signature `(3, q, 4)` (`7 ≤ q` prime) even-`C` branch `A^3 + B^q ≠ C^4` with `8 ≤ C`,
sharp mod-16 dichotomy, and mod-9 lock when `3 ∣ C`. -/
def H2 : Prop :=
  ∀ A B C q : ℕ, A ≠ 0 → B ≠ 0 → 8 ≤ C → q.Prime → 7 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    2 ∣ C → A % 2 = 1 → B % 2 = 1 → A % 8 + B % 8 = 8 → 8 ∣ A + B →
    16 ∣ A ^ 3 + B ^ q →
    (q % 4 = 3 → 16 ∣ A + B) →
    (q % 4 = 1 → ((A % 8 = 1 ∨ A % 8 = 7) → 16 ∣ A + B) ∧
      ((A % 8 = 3 ∨ A % 8 = 5) → (A + B) % 16 = 8)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ 3 + B ^ q ≠ C ^ 4

/-- Signature `(p, q, 4)` (`5 ≤ p < q`, `7 ≤ q` primes) even-`C` branch `A^p + B^q ≠ C^4`
with `10 ≤ C`, sharp mod-16 dichotomy, and `3 ∣ C → 81 ∣ A^p + B^q`. -/
def H3 : Prop :=
  ∀ A B C p q : ℕ, A ≠ 0 → B ≠ 0 → 10 ≤ C → p.Prime → q.Prime →
    5 ≤ p → p < q → 7 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    2 ∣ C → A % 2 = 1 → B % 2 = 1 → A % 8 + B % 8 = 8 → 8 ∣ A + B →
    16 ∣ A ^ p + B ^ q →
    (p % 4 = q % 4 → 16 ∣ A + B) →
    (p % 4 ≠ q % 4 → ((A % 8 = 1 ∨ A % 8 = 7) → 16 ∣ A + B) ∧
      ((A % 8 = 3 ∨ A % 8 = 5) → (A + B) % 16 = 8)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ p + B ^ q) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ p + B ^ q ≠ C ^ 4

section Helpers

private theorem odd_pow_zmod16 {x n : ℕ} (hx : x % 2 = 1) (hn : n % 2 = 1) :
    (x : ZMod 16) ^ n = if n % 4 = 1 then (x : ZMod 16) else (x : ZMod 16) ^ 3 := by
  have hx4 : (x : ZMod 16) ^ 4 = 1 := by
    have h := (by decide : ∀ a : ZMod 16, a.val % 2 = 1 → a ^ 4 = 1) x
      (by rw [ZMod.val_natCast]; omega)
    exact h
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  rw [hdiv, pow_add, pow_mul, hx4, one_pow, one_mul]
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h1 | h3
  · simp [h1]
  · simp [h3]

private theorem mod16_dichotomy {A B p q : ℕ} (hA : A % 2 = 1) (hB : B % 2 = 1)
    (hp : p % 2 = 1) (hq : q % 2 = 1) (h8 : A % 8 + B % 8 = 8) (h16 : 16 ∣ A ^ p + B ^ q) :
    (p % 4 = q % 4 → 16 ∣ A + B) ∧
    (p % 4 ≠ q % 4 → ((A % 8 = 1 ∨ A % 8 = 7) → 16 ∣ A + B) ∧
      ((A % 8 = 3 ∨ A % 8 = 5) → (A + B) % 16 = 8)) := by
  have hZ : (A : ZMod 16) ^ p + (B : ZMod 16) ^ q = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (A ^ p + B ^ q) 16).mpr h16
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  rw [odd_pow_zmod16 hA hp, odd_pow_zmod16 hB hq] at hZ
  have hA8 : (A : ZMod 16).val % 8 = A % 8 := by rw [ZMod.val_natCast]; omega
  have hB8 : (B : ZMod 16).val % 8 = B % 8 := by rw [ZMod.val_natCast]; omega
  have h8Z : (A : ZMod 16).val % 8 + (B : ZMod 16).val % 8 = 8 := by omega
  have hAB16 : ((A : ZMod 16) + (B : ZMod 16) = 0 ↔ 16 ∣ A + B) := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  have hAB8 : ((A : ZMod 16) + (B : ZMod 16) = 8 ↔ (A + B) % 16 = 8) := by
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [← Nat.cast_add, ZMod.val_natCast] at hv
      exact hv.trans (by decide)
    · intro h
      rw [← Nat.cast_add]
      have hdiv := Nat.div_add_mod (A + B) 16
      rw [h] at hdiv
      have hc := congrArg (Nat.cast : ℕ → ZMod 16) hdiv.symm
      simpa [show (16 : ZMod 16) = 0 by decide] using hc
  constructor
  · intro heq
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
    · rw [if_pos h1, if_pos (by omega)] at hZ
      exact hAB16.mp hZ
    · rw [if_neg (by omega), if_neg (by omega)] at hZ
      have h0 := (by decide : ∀ a b : ZMod 16, a.val % 2 = 1 → b.val % 2 = 1 →
        a ^ 3 + b ^ 3 = 0 → a + b = 0) A B
        (by rw [ZMod.val_natCast]; omega) (by rw [ZMod.val_natCast]; omega) hZ
      exact hAB16.mp h0
  · intro hne
    have hdiff : ((A : ZMod 16).val % 8 = 1 ∨ (A : ZMod 16).val % 8 = 7 →
        (A : ZMod 16) + (B : ZMod 16) = 0) ∧
        ((A : ZMod 16).val % 8 = 3 ∨ (A : ZMod 16).val % 8 = 5 →
        (A : ZMod 16) + (B : ZMod 16) = 8) := by
      rcases (by omega : (p % 4 = 1 ∧ q % 4 = 3) ∨ (p % 4 = 3 ∧ q % 4 = 1)) with ⟨h1, h3⟩ | ⟨h3, h1⟩
      · rw [if_pos h1, if_neg (by omega)] at hZ
        exact (by decide : ∀ a b : ZMod 16, a.val % 2 = 1 → b.val % 2 = 1 →
          a.val % 8 + b.val % 8 = 8 → a + b ^ 3 = 0 →
          ((a.val % 8 = 1 ∨ a.val % 8 = 7 → a + b = 0) ∧
           (a.val % 8 = 3 ∨ a.val % 8 = 5 → a + b = 8))) A B
          (by rw [ZMod.val_natCast]; omega) (by rw [ZMod.val_natCast]; omega) h8Z hZ
      · rw [if_neg (by omega), if_pos h1] at hZ
        exact (by decide : ∀ a b : ZMod 16, a.val % 2 = 1 → b.val % 2 = 1 →
          a.val % 8 + b.val % 8 = 8 → a ^ 3 + b = 0 →
          ((a.val % 8 = 1 ∨ a.val % 8 = 7 → a + b = 0) ∧
           (a.val % 8 = 3 ∨ a.val % 8 = 5 → a + b = 8))) A B
          (by rw [ZMod.val_natCast]; omega) (by rw [ZMod.val_natCast]; omega) h8Z hZ
    exact ⟨fun h => hAB16.mp (hdiff.1 (by omega)), fun h => hAB8.mp (hdiff.2 (by omega))⟩

private theorem mod9_lock_p3 {A B C q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hAC : A.Coprime C) (hBC : B.Coprime C) (h3C : 3 ∣ C) (heq : A ^ 3 + B ^ q = C ^ 4) :
    81 ∣ A ^ 3 + B ^ q ∧ ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1)) := by
  have h81 : 81 ∣ A ^ 3 + B ^ q := by
    rw [heq, show (81 : ℕ) = 3 ^ 4 by decide]; exact pow_dvd_pow_of_dvd h3C 4
  have h9 : 9 ∣ A ^ 3 + B ^ q := dvd_trans (by decide : 9 ∣ 81) h81
  have h3nA : ¬ 3 ∣ A := fun h =>
    (by decide : ¬ 3 ∣ 1) (hAC.gcd_eq_one ▸ Nat.dvd_gcd h h3C)
  have h3nB : ¬ 3 ∣ B := fun h =>
    (by decide : ¬ 3 ∣ 1) (hBC.gcd_eq_one ▸ Nat.dvd_gcd h h3C)
  have hZ : (A : ZMod 9) ^ 3 + (B : ZMod 9) ^ q = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (A ^ 3 + B ^ q) 9).mpr h9
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  have hq6 : q % 6 = 1 ∨ q % 6 = 5 := by
    have h2 : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
    have h3 : q % 3 ≠ 0 := fun h0 => by
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have : q = 3 := (hq.dvd_iff_eq (by decide)).mp h3q
      omega
    omega
  have hB6 : (B : ZMod 9) ^ 6 = 1 :=
    (by decide : ∀ b : ZMod 9, b.val % 3 ≠ 0 → b ^ 6 = 1) B
      (by rw [ZMod.val_natCast]; omega)
  have hBq : (B : ZMod 9) ^ q = (B : ZMod 9) ∨ (B : ZMod 9) ^ q = (B : ZMod 9) ^ 5 := by
    have hdiv : q = 6 * (q / 6) + q % 6 := (Nat.div_add_mod q 6).symm
    rw [hdiv, pow_add, pow_mul, hB6, one_pow, one_mul]
    rcases hq6 with h1 | h5
    · left; rw [h1, pow_one]
    · right; rw [h5]
  have hlock : ((A : ZMod 9).val % 3 = 1 ∧ (B : ZMod 9).val = 8) ∨
      ((A : ZMod 9).val % 3 = 2 ∧ (B : ZMod 9).val = 1) := by
    rcases hBq with h1 | h5
    · rw [h1] at hZ
      exact (by decide : ∀ a b : ZMod 9, a.val % 3 ≠ 0 → b.val % 3 ≠ 0 →
        a ^ 3 + b = 0 → (a.val % 3 = 1 ∧ b.val = 8) ∨ (a.val % 3 = 2 ∧ b.val = 1)) A B
        (by rw [ZMod.val_natCast]; omega) (by rw [ZMod.val_natCast]; omega) hZ
    · rw [h5] at hZ
      exact (by decide : ∀ a b : ZMod 9, a.val % 3 ≠ 0 → b.val % 3 ≠ 0 →
        a ^ 3 + b ^ 5 = 0 → (a.val % 3 = 1 ∧ b.val = 8) ∨ (a.val % 3 = 2 ∧ b.val = 1)) A B
        (by rw [ZMod.val_natCast]; omega) (by rw [ZMod.val_natCast]; omega) hZ
  rw [ZMod.val_natCast, ZMod.val_natCast] at hlock
  exact ⟨h81, by omega⟩

private theorem mod5_lock_q5 {A B C : ℕ} (heq : A ^ 3 + B ^ 5 = C ^ 4) :
    (5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
    (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1) := by
  have hB5 : B ^ 5 % 5 = B % 5 := by
    rw [Nat.pow_mod]
    rcases (by omega : B % 5 = 0 ∨ B % 5 = 1 ∨ B % 5 = 2 ∨ B % 5 = 3 ∨ B % 5 = 4) with
      h | h | h | h | h <;> rw [h]
  have hsum5 : (A ^ 3 + B) % 5 = C ^ 4 % 5 := by
    have h := congrArg (· % 5) heq
    rw [Nat.add_mod, hB5, ← Nat.add_mod] at h
    exact h
  by_cases h5C : 5 ∣ C
  · left
    have h625 : 625 ∣ A ^ 3 + B ^ 5 := by
      rw [heq, show (625 : ℕ) = 5 ^ 4 by decide]; exact pow_dvd_pow_of_dvd h5C 4
    have hC0 : C ^ 4 % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow h5C (by decide))
    exact ⟨h5C, hsum5.trans hC0, h625⟩
  · right
    have hCne : C % 5 ≠ 0 := fun h => h5C (Nat.dvd_of_mod_eq_zero h)
    have hC1 : C ^ 4 % 5 = 1 := by
      rw [Nat.pow_mod]
      rcases (by omega : C % 5 = 1 ∨ C % 5 = 2 ∨ C % 5 = 3 ∨ C % 5 = 4) with
        h | h | h | h <;> rw [h]
    exact ⟨h5C, hsum5.trans hC1⟩

private theorem elim_small_C {A B C p q : ℕ} (hC2 : 2 ≤ C) (hp3 : 3 ≤ p) (hq5 : 5 ≤ q)
    (hBC : B.Coprime C) (h2C : 2 ∣ C) (hAodd : A % 2 = 1) (hBodd : B % 2 = 1)
    (h8 : A % 8 + B % 8 = 8)
    (hmod3 : (3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1))
    (heq : A ^ p + B ^ q = C ^ 4) : 8 ≤ C := by
  by_contra hlt
  have hC246 : C = 2 ∨ C = 4 ∨ C = 6 := by obtain ⟨k, rfl⟩ := h2C; omega
  rcases hC246 with rfl | rfl | rfl
  · norm_num at heq
    by_cases hA1 : A = 1
    · have hB7 : 7 ≤ B := by omega
      have hBq : 16807 ≤ B ^ q :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 7) hq5) (Nat.pow_le_pow_left hB7 q)
      omega
    · have hA3 : 3 ≤ A := by omega
      have hAp : 27 ≤ A ^ p :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) hp3) (Nat.pow_le_pow_left hA3 p)
      omega
  · norm_num at heq
    rcases (by omega : B = 1 ∨ B = 3 ∨ 5 ≤ B) with rfl | rfl | hB5
    · have hA7 : 7 ≤ A := by omega
      have hAp : 343 ≤ A ^ p :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 7) hp3) (Nat.pow_le_pow_left hA7 p)
      rw [one_pow] at heq; omega
    · have hA5 : 5 ≤ A := by omega
      have hAp : 125 ≤ A ^ p :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hp3) (Nat.pow_le_pow_left hA5 p)
      have hBq : 243 ≤ 3 ^ q := Nat.pow_le_pow_right (by decide : 0 < 3) hq5
      omega
    · have hBq : 3125 ≤ B ^ q :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hq5) (Nat.pow_le_pow_left hB5 q)
      omega
  · norm_num at heq
    have h3nB : ¬ 3 ∣ B := fun h =>
      (by decide : ¬ 3 ∣ 1) (hBC.gcd_eq_one ▸ Nat.dvd_gcd h (by decide : 3 ∣ 6))
    rcases (by omega : B = 1 ∨ 5 ≤ B) with rfl | hB5
    · have hA3 : (A + 1) % 3 = 0 := by
        rcases hmod3 with ⟨_, h0⟩ | ⟨hn3, _⟩
        · exact h0
        · exact absurd (by decide : 3 ∣ 6) hn3
      have hA23 : 23 ≤ A := by omega
      have hAp : 12167 ≤ A ^ p :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 23) hp3) (Nat.pow_le_pow_left hA23 p)
      rw [one_pow] at heq; omega
    · have hBq : 3125 ≤ B ^ q :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hq5) (Nat.pow_le_pow_left hB5 q)
      omega

private theorem elim_C8_p5 {A B C p q : ℕ} (hC8 : 8 ≤ C) (hp5 : 5 ≤ p) (hq7 : 7 ≤ q)
    (h2C : 2 ∣ C) (hAodd : A % 2 = 1) (hBodd : B % 2 = 1) (h8 : A % 8 + B % 8 = 8)
    (heq : A ^ p + B ^ q = C ^ 4) : 10 ≤ C := by
  by_contra hlt
  have hCeq : C = 8 := by obtain ⟨k, rfl⟩ := h2C; omega
  subst hCeq
  norm_num at heq
  rcases (by omega : B = 1 ∨ B = 3 ∨ 5 ≤ B) with rfl | rfl | hB5
  · have hA7 : 7 ≤ A := by omega
    have hAp : 16807 ≤ A ^ p :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 7) hp5) (Nat.pow_le_pow_left hA7 p)
    rw [one_pow] at heq; omega
  · have hA5 : 5 ≤ A := by omega
    have hAp : 3125 ≤ A ^ p :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hp5) (Nat.pow_le_pow_left hA5 p)
    have hBq : 2187 ≤ 3 ^ q := Nat.pow_le_pow_right (by decide : 0 < 3) hq7
    omega
  · have hBq : 78125 ≤ B ^ q :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hq7) (Nat.pow_le_pow_left hB5 q)
    omega

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2.H2 := by
  intro h1 h2 h3 A B C p q hA hB hC2 hp hq hp3 hpq hq5 hAB hAC hBC h2C hAodd hBodd h8 h8sum
    h16sum hmod3 heq
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hC8 : 8 ≤ C := elim_small_C hC2 hp3 hq5 hBC h2C hAodd hBodd h8 hmod3 heq
  obtain ⟨hmod16_eq, hmod16_ne⟩ := mod16_dichotomy hAodd hBodd hp_odd hq_odd h8 h16sum
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    have hmod3_enr : (3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
        (¬ 3 ∣ C ∧ (A + B) % 3 = 1) := by
      rcases hmod3 with ⟨h3C, h0⟩ | ⟨hn3, h1'⟩
      · obtain ⟨h81, h9⟩ := mod9_lock_p3 hq hq5 hAC hBC h3C heq
        exact Or.inl ⟨h3C, h0, h81, h9⟩
      · exact Or.inr ⟨hn3, h1'⟩
    by_cases hq_eq5 : q = 5
    · subst hq_eq5
      obtain ⟨h16_17, h16_35⟩ := hmod16_ne (by decide)
      exact h1 A B C hA hB hC8 hAB hAC hBC h2C hAodd hBodd h8 h8sum h16sum
        h16_17 h16_35 hmod3_enr (mod5_lock_q5 heq) heq
    · have hq7 : 7 ≤ q := by
        have hq6 : q ≠ 6 := fun h => by subst h; norm_num at hq
        omega
      exact h2 A B C q hA hB hC8 hq hq7 hAB hAC hBC h2C hAodd hBodd h8 h8sum h16sum
        (fun h3' => hmod16_eq (by omega)) (fun h1' => hmod16_ne (by omega)) hmod3_enr heq
  · have hp5 : 5 ≤ p := by
      have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hp
      omega
    have hq7 : 7 ≤ q := by
      have hq6 : q ≠ 6 := fun h => by subst h; norm_num at hq
      omega
    have hC10 : 10 ≤ C := elim_C8_p5 hC8 hp5 hq7 h2C hAodd hBodd h8 heq
    have hmod3_81 : (3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ p + B ^ q) ∨
        (¬ 3 ∣ C ∧ (A + B) % 3 = 1) := by
      rcases hmod3 with ⟨h3C, h0⟩ | ⟨hn3, h1'⟩
      · left
        refine ⟨h3C, h0, ?_⟩
        rw [heq, show (81 : ℕ) = 3 ^ 4 by decide]; exact pow_dvd_pow_of_dvd h3C 4
      · exact Or.inr ⟨hn3, h1'⟩
    exact h3 A B C p q hA hB hC10 hp hq hp5 hpq hq7 hAB hAC hBC h2C hAodd hBodd h8 h8sum
      h16sum hmod16_eq hmod16_ne hmod3_81 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H2_R1
