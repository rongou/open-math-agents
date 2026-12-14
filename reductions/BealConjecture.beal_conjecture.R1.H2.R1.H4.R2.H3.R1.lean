import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H4.R2.H3.R1
-- of step BealConjecture.beal_conjecture.R1.H2.R1.H4.R2.H3
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Small-`C` Eliminations, Mod-32 / `64 ∣ A^3` / `128 ∣ B^q` Upgrades, Mod-9 / Mod-5 Locks, and 3-Way Split for `A^p + B^q ≠ C^4` (`C` odd)
Reduction of `BealConjecture.beal_conjecture.R1.H2.R1.H4.R2.H3`

For the distinct odd-prime odd-`C` Beal wall `A^p + B^q = C^4` (`3 ≤ p < q`, `5 ≤ q`, `C % 2 = 1`,
`C^4 % 16 = 1`, pairwise coprime):
1. **Unconditional small-`C` eliminations (`7 ≤ C` for all `(p, q)`, and `11 ≤ C` for `5 ≤ p`):**
   Eliminates `C = 3` (`C^4 = 81`) and `C = 5` (`C^4 = 625`) unconditionally across all parity
   branches, and eliminates `C = 7` (`C^4 = 2401`) and `C = 9` (`C^4 = 6561`, via `5 ∣ 6560` vs `2^n`)
   for all `5 ≤ p < q` (`7 ≤ q`).
2. **Exact mod-32 upgrades (`B % 32 = C^4 % 32` / `A % 32 = C^4 % 32`):**
   * Whenever `p = 3` and `16 ∣ A^3`, upgrades to **`4 ∣ A ∧ 64 ∣ A^3`** and **`B % 32 = C^4 % 32`**.
   * Whenever `2 ∣ B`, upgrades `16 ∣ B^q` to **`32 ∣ B^q`** (`128 ∣ B^q` for `7 ≤ q`) and
     **`A % 32 = C^4 % 32`**.
   * Whenever `5 ≤ p` and `2 ∣ A`, upgrades to **`32 ∣ A^p`** and **`B % 32 = C^4 % 32`**.
3. **Exact mod-9 lock at `p = 3` (`3 ∣ C → (A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1)`),
   plus exact mod-5 classification at `q = 5`.**
4. **3-way disjoint split (`H1`–`H3`):**
   * `H1`: Exceptional `p = 3`, `A % 4 = 2`, `B % 16 = 9` (`2 ∥ A`, `8 ∥ A^3`) branch with `7 ≤ C`,
     mod-9 lock when `3 ∣ C`, and mod-5 lock when `q = 5`.
   * `H2`: `p = 3` mod-32 locked branch (`(4 ∣ A ∧ 64 ∣ A^3 ∧ B % 32 = C^4 % 32) ∨ (2 ∣ B ∧ 32 ∣ B^q ∧ A % 32 = C^4 % 32)`)
     with `7 ≤ C`, mod-9 lock when `3 ∣ C`, and mod-5 lock when `q = 5`.
   * `H3`: `5 ≤ p < q`, `7 ≤ q` branch with **`11 ≤ C`**, full mod-32 lock
     (`(2 ∣ A ∧ 32 ∣ A^p ∧ B % 32 = C^4 % 32) ∨ (2 ∣ B ∧ 128 ∣ B^q ∧ A % 32 = C^4 % 32)`),
     and `3 ∣ C → 81 ∣ A^p + B^q`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H3_R1

/-- Exceptional `p = 3`, `A % 4 = 2`, `B % 16 = 9` odd-`C` branch `A^3 + B^q ≠ C^4` (`5 ≤ q` prime)
with `7 ≤ C`, mod-9 lock when `3 ∣ C`, and mod-5 classification when `q = 5`. -/
def H1 : Prop :=
  ∀ A B C q : ℕ, A ≠ 0 → B ≠ 0 → 7 ≤ C → q.Prime → 5 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    2 ∣ A → A % 4 = 2 → B % 16 = 9 →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    (q = 5 → (5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
      (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1)) →
    A ^ 3 + B ^ q ≠ C ^ 4

/-- Mod-32 locked `p = 3` odd-`C` branch `A^3 + B^q ≠ C^4` (`5 ≤ q` prime) with `7 ≤ C`,
`(4 ∣ A ∧ 64 ∣ A^3 ∧ B % 16 = 1 ∧ B % 32 = C^4 % 32) ∨ (2 ∣ B ∧ 32 ∣ B^q ∧ A % 16 = 1 ∧ A % 32 = C^4 % 32)`,
mod-9 lock when `3 ∣ C`, and mod-5 classification when `q = 5`. -/
def H2 : Prop :=
  ∀ A B C q : ℕ, A ≠ 0 → B ≠ 0 → 7 ≤ C → q.Prime → 5 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    ((4 ∣ A ∧ 64 ∣ A ^ 3 ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
      (2 ∣ B ∧ 32 ∣ B ^ q ∧ A % 16 = 1 ∧ A % 32 = C ^ 4 % 32)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    (q = 5 → (5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
      (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1)) →
    A ^ 3 + B ^ q ≠ C ^ 4

/-- Distinct odd-prime `5 ≤ p < q` (`7 ≤ q`) odd-`C` branch `A^p + B^q ≠ C^4` with `11 ≤ C`,
full mod-32 lock (`32 ∣ A^p` / `128 ∣ B^q`), and `3 ∣ C → 81 ∣ A^p + B^q`. -/
def H3 : Prop :=
  ∀ A B C p q : ℕ, A ≠ 0 → B ≠ 0 → 11 ≤ C → p.Prime → q.Prime →
    5 ≤ p → p < q → 7 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    ((2 ∣ A ∧ 32 ∣ A ^ p ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
      (2 ∣ B ∧ 128 ∣ B ^ q ∧ A % 16 = 1 ∧ A % 32 = C ^ 4 % 32)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ p + B ^ q) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ p + B ^ q ≠ C ^ 4

section Helpers

private theorem pow_odd_mod32_of_mod16_one {x n : ℕ} (hx : x % 16 = 1) (hn : Odd n) :
    x ^ n % 32 = x % 32 := by
  have hx2 : (x : ZMod 32) ^ 2 = 1 :=
    (by decide : ∀ a : ZMod 32, a.val % 16 = 1 → a ^ 2 = 1) x (by rw [ZMod.val_natCast]; omega)
  obtain ⟨m, rfl⟩ := hn
  have hZ : (x : ZMod 32) ^ (2 * m + 1) = (x : ZMod 32) := by
    rw [pow_succ, pow_mul, hx2, one_pow, one_mul]
  have hv := congrArg ZMod.val hZ
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hv

private theorem mod32_of_dvd32_left {A B C p q : ℕ} (hq : Odd q) (h32 : 32 ∣ A ^ p)
    (hB16 : B % 16 = 1) (heq : A ^ p + B ^ q = C ^ 4) : B % 32 = C ^ 4 % 32 := by
  have h := congrArg (· % 32) heq
  have hA0 : A ^ p % 32 = 0 := Nat.mod_eq_zero_of_dvd h32
  rw [Nat.add_mod, hA0, zero_add, Nat.mod_mod, pow_odd_mod32_of_mod16_one hB16 hq] at h
  exact h

private theorem mod32_of_dvd32_right {A B C p q : ℕ} (hp : Odd p) (h32 : 32 ∣ B ^ q)
    (hA16 : A % 16 = 1) (heq : A ^ p + B ^ q = C ^ 4) : A % 32 = C ^ 4 % 32 := by
  have h := congrArg (· % 32) heq
  have hB0 : B ^ q % 32 = 0 := Nat.mod_eq_zero_of_dvd h32
  rw [Nat.add_mod, hB0, add_zero, Nat.mod_mod, pow_odd_mod32_of_mod16_one hA16 hp] at h
  exact h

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

private theorem not_five_dvd_two_pow (n : ℕ) : ¬ 5 ∣ 2 ^ n := fun h =>
  (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)

private theorem elim_C3_C5 {A B C p q : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC3 : 3 ≤ C)
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hCodd : C % 2 = 1)
    (hpar : (2 ∣ A ∧ B % 2 = 1 ∧ B % 8 = 1 ∧
        ((16 ∣ A ^ p ∧ B % 16 = 1) ∨ (p = 3 ∧ A % 4 = 2 ∧ B % 16 = 9))) ∨
      (2 ∣ B ∧ A % 2 = 1 ∧ A % 8 = 1 ∧ 16 ∣ B ^ q ∧ A % 16 = 1))
    (hmod3 : (3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1))
    (heq : A ^ p + B ^ q = C ^ 4) : 7 ≤ C := by
  by_contra hlt
  have hC35 : C = 3 ∨ C = 5 := by omega
  rcases hC35 with rfl | rfl
  · norm_num at heq
    have hAplusB : (A + B) % 3 = 0 := by
      rcases hmod3 with ⟨_, h0⟩ | ⟨hn3, _⟩
      · exact h0
      · exact absurd (by decide : 3 ∣ 3) hn3
    rcases hpar with ⟨h2A, _, hB8, _⟩ | ⟨h2B, _, _, _, hA16⟩
    · rcases (by omega : B = 1 ∨ 9 ≤ B) with rfl | hB9
      · rcases (by omega : A = 2 ∨ 8 ≤ A) with rfl | hA8
        · rw [one_pow] at heq; exact not_five_dvd_two_pow p ⟨16, by omega⟩
        · have hAp : 512 ≤ A ^ p :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 8) hp3) (Nat.pow_le_pow_left hA8 p)
          exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 59049 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 9) hq5) (Nat.pow_le_pow_left hB9 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
    · rcases (by omega : B = 2 ∨ 4 ≤ B) with rfl | hB4
      · rcases (by omega : A = 1 ∨ 17 ≤ A) with rfl | hA17
        · rw [one_pow] at heq; exact not_five_dvd_two_pow q ⟨16, by omega⟩
        · have hAp : 4913 ≤ A ^ p :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hp3) (Nat.pow_le_pow_left hA17 p)
          exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 1024 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) hq5) (Nat.pow_le_pow_left hB4 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
  · norm_num at heq
    have hAplusB : (A + B) % 3 = 1 := by
      rcases hmod3 with ⟨h3, _⟩ | ⟨_, h1⟩
      · exact absurd h3 (by decide)
      · exact h1
    rcases hpar with ⟨h2A, _, hB8, _⟩ | ⟨h2B, _, _, _, hA16⟩
    · rcases (by omega : B = 1 ∨ 9 ≤ B) with rfl | hB9
      · rcases (by omega : A = 6 ∨ 12 ≤ A) with rfl | hA12
        · rcases (by omega : p = 3 ∨ 4 ≤ p) with rfl | hp4
          · norm_num at heq
          · have hAp : 1296 ≤ 6 ^ p := Nat.pow_le_pow_right (by decide : 0 < 6) hp4
            exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
        · have hAp : 1728 ≤ A ^ p :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 12) hp3) (Nat.pow_le_pow_left hA12 p)
          exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 59049 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 9) hq5) (Nat.pow_le_pow_left hB9 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
    · rcases (by omega : B = 2 ∨ 4 ≤ B) with rfl | hB4
      · have hA17 : 17 ≤ A := by omega
        have hAp : 4913 ≤ A ^ p :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hp3) (Nat.pow_le_pow_left hA17 p)
        exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 1024 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) hq5) (Nat.pow_le_pow_left hB4 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)

private theorem elim_C7_C9_p5 {A B C p q : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC7 : 7 ≤ C)
    (hp5 : 5 ≤ p) (hq7 : 7 ≤ q) (hCodd : C % 2 = 1)
    (hpar : (2 ∣ A ∧ B % 16 = 1) ∨ (2 ∣ B ∧ A % 16 = 1))
    (hmod3 : (3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1))
    (heq : A ^ p + B ^ q = C ^ 4) : 11 ≤ C := by
  by_contra hlt
  have hC79 : C = 7 ∨ C = 9 := by omega
  rcases hC79 with rfl | rfl
  · norm_num at heq
    have hAplusB : (A + B) % 3 = 1 := by
      rcases hmod3 with ⟨h3, _⟩ | ⟨_, h1⟩
      · exact absurd h3 (by decide)
      · exact h1
    rcases hpar with ⟨h2A, hB16⟩ | ⟨h2B, hA16⟩
    · rcases (by omega : B = 1 ∨ 17 ≤ B) with rfl | hB17
      · have hA6 : 6 ≤ A := by omega
        have hAp : 7776 ≤ A ^ p :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 6) hp5) (Nat.pow_le_pow_left hA6 p)
        exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 17 ^ 7 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hq7) (Nat.pow_le_pow_left hB17 q)
        have h17 : 2402 ≤ 17 ^ 7 := by decide
        exact absurd (Nat.le_trans h17 (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _))) (by decide)
    · rcases (by omega : B = 2 ∨ 4 ≤ B) with rfl | hB4
      · have hA17 : 17 ≤ A := by omega
        have hAp : 17 ^ 5 ≤ A ^ p :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hp5) (Nat.pow_le_pow_left hA17 p)
        have h17 : 2402 ≤ 17 ^ 5 := by decide
        exact absurd (Nat.le_trans h17 (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _))) (by decide)
      · have hBq : 16384 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) hq7) (Nat.pow_le_pow_left hB4 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
  · norm_num at heq
    have hAplusB : (A + B) % 3 = 0 := by
      rcases hmod3 with ⟨_, h0⟩ | ⟨hn3, _⟩
      · exact h0
      · exact absurd (by decide : 3 ∣ 9) hn3
    rcases hpar with ⟨h2A, hB16⟩ | ⟨h2B, hA16⟩
    · rcases (by omega : B = 1 ∨ 17 ≤ B) with rfl | hB17
      · rcases (by omega : A = 2 ∨ 8 ≤ A) with rfl | hA8
        · rw [one_pow] at heq; exact not_five_dvd_two_pow p ⟨1312, by omega⟩
        · have hAp : 32768 ≤ A ^ p :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 8) hp5) (Nat.pow_le_pow_left hA8 p)
          exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 17 ^ 7 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hq7) (Nat.pow_le_pow_left hB17 q)
        have h17 : 6562 ≤ 17 ^ 7 := by decide
        exact absurd (Nat.le_trans h17 (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _))) (by decide)
    · rcases (by omega : B = 2 ∨ 4 ≤ B) with rfl | hB4
      · rcases (by omega : A = 1 ∨ 17 ≤ A) with rfl | hA17
        · rw [one_pow] at heq; exact not_five_dvd_two_pow q ⟨1312, by omega⟩
        · have hAp : 17 ^ 5 ≤ A ^ p :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hp5) (Nat.pow_le_pow_left hA17 p)
          have h17 : 6562 ≤ 17 ^ 5 := by decide
          exact absurd (Nat.le_trans h17 (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _))) (by decide)
      · have hBq : 16384 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) hq7) (Nat.pow_le_pow_left hB4 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2.H3 := by
  intro h1 h2 h3 A B C p q hA hB hC3 hp hq hp3 hpq hq5 hAB hAC hBC hCodd hC16 hpar hmod3 heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hC7 : 7 ≤ C := elim_C3_C5 hA hB hC3 hp3 hq5 hCodd hpar hmod3 heq
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    have hmod3_enr : (3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ 3 + B ^ q ∧
        ((A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
        (¬ 3 ∣ C ∧ (A + B) % 3 = 1) := by
      rcases hmod3 with ⟨h3C, h0⟩ | ⟨hn3, h1'⟩
      · obtain ⟨h81, h9⟩ := mod9_lock_p3 hq hq5 hAC hBC h3C heq
        exact Or.inl ⟨h3C, h0, h81, h9⟩
      · exact Or.inr ⟨hn3, h1'⟩
    have hq5_lock : q = 5 → (5 ∣ C ∧ (A ^ 3 + B) % 5 = 0 ∧ 625 ∣ A ^ 3 + B ^ 5) ∨
        (¬ 5 ∣ C ∧ (A ^ 3 + B) % 5 = 1) := fun hq5eq => by
      subst hq5eq; exact mod5_lock_q5 heq
    rcases hpar with ⟨h2A, _, _, ⟨h16A, hB16⟩ | ⟨_, hA4, hB16⟩⟩ | ⟨h2B, _, _, _, hA16⟩
    · have h4A : 4 ∣ A := by
        by_contra h4
        have hA2 : A % 4 = 2 := by obtain ⟨k, rfl⟩ := h2A; omega
        have hA3_16 : A ^ 3 % 16 = 8 := by
          rw [Nat.pow_mod]
          rcases (by omega : A % 16 = 2 ∨ A % 16 = 6 ∨ A % 16 = 10 ∨ A % 16 = 14) with
            h | h | h | h <;> rw [h]
        have h0 := Nat.mod_eq_zero_of_dvd h16A
        omega
      have h64A : 64 ∣ A ^ 3 := by
        rw [show (64 : ℕ) = 4 ^ 3 by decide]; exact pow_dvd_pow_of_dvd h4A 3
      have h32A : 32 ∣ A ^ 3 := dvd_trans (by decide : 32 ∣ 64) h64A
      have hB32 : B % 32 = C ^ 4 % 32 := mod32_of_dvd32_left hq_odd h32A hB16 heq
      exact h2 A B C q hA hB hC7 hq hq5 hAB hAC hBC hCodd hC16
        (Or.inl ⟨h4A, h64A, hB16, hB32⟩) hmod3_enr hq5_lock heq
    · exact h1 A B C q hA hB hC7 hq hq5 hAB hAC hBC hCodd hC16 h2A hA4 hB16
        hmod3_enr hq5_lock heq
    · have h32B : 32 ∣ B ^ q :=
        dvd_trans (by rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact pow_dvd_pow 2 hq5)
          (pow_dvd_pow_of_dvd h2B q)
      have hA32 : A % 32 = C ^ 4 % 32 := mod32_of_dvd32_right hp_odd h32B hA16 heq
      exact h2 A B C q hA hB hC7 hq hq5 hAB hAC hBC hCodd hC16
        (Or.inr ⟨h2B, h32B, hA16, hA32⟩) hmod3_enr hq5_lock heq
  · have hp5 : 5 ≤ p := by
      have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hp
      omega
    have hq7 : 7 ≤ q := by
      have hq6 : q ≠ 6 := fun h => by subst h; norm_num at hq
      omega
    have hpar_simple : (2 ∣ A ∧ B % 16 = 1) ∨ (2 ∣ B ∧ A % 16 = 1) := by
      rcases hpar with ⟨h2A, _, _, ⟨_, hB16⟩ | ⟨hp3eq, _, _⟩⟩ | ⟨h2B, _, _, _, hA16⟩
      · exact Or.inl ⟨h2A, hB16⟩
      · omega
      · exact Or.inr ⟨h2B, hA16⟩
    have hC11 : 11 ≤ C := elim_C7_C9_p5 hA hB hC7 hp5 hq7 hCodd hpar_simple hmod3 heq
    have hmod3_81 : (3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ p + B ^ q) ∨
        (¬ 3 ∣ C ∧ (A + B) % 3 = 1) := by
      rcases hmod3 with ⟨h3C, h0⟩ | ⟨hn3, h1'⟩
      · left
        refine ⟨h3C, h0, ?_⟩
        rw [heq, show (81 : ℕ) = 3 ^ 4 by decide]; exact pow_dvd_pow_of_dvd h3C 4
      · exact Or.inr ⟨hn3, h1'⟩
    have hpar32 : (2 ∣ A ∧ 32 ∣ A ^ p ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
        (2 ∣ B ∧ 128 ∣ B ^ q ∧ A % 16 = 1 ∧ A % 32 = C ^ 4 % 32) := by
      rcases hpar_simple with ⟨h2A, hB16⟩ | ⟨h2B, hA16⟩
      · left
        have h32A : 32 ∣ A ^ p :=
          dvd_trans (by rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact pow_dvd_pow 2 hp5)
            (pow_dvd_pow_of_dvd h2A p)
        exact ⟨h2A, h32A, hB16, mod32_of_dvd32_left hq_odd h32A hB16 heq⟩
      · right
        have h128B : 128 ∣ B ^ q :=
          dvd_trans (by rw [show (128 : ℕ) = 2 ^ 7 by decide]; exact pow_dvd_pow 2 hq7)
            (pow_dvd_pow_of_dvd h2B q)
        have h32B : 32 ∣ B ^ q := dvd_trans (by decide : 32 ∣ 128) h128B
        exact ⟨h2B, h128B, hA16, mod32_of_dvd32_right hp_odd h32B hA16 heq⟩
    exact h3 A B C p q hA hB hC11 hp hq hp5 hpq hq7 hAB hAC hBC hCodd hC16 hpar32 hmod3_81 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R2_H3_R1
