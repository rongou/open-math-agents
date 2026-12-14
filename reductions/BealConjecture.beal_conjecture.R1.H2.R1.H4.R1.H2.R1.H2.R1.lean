import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H4.R1.H2.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R1.H2.R1.H4.R1.H2.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Cyclotomic Descent + Unconditional Mod-16 Kill, `10 ≤ C` / `11 ≤ C` Eliminations, Mod-16/32/9 Locks for `A^p + B^q ≠ C^4` (`2 < p ≤ q`, `(p, q) ≠ (3, 5)`)
Reduction of `BealConjecture.beal_conjecture.R1.H2.R1.H4.R1.H2.R1.H2`

Unconditionally proves pairwise coprimality (`A.Coprime C ∧ B.Coprime C`), `2 ≤ C`, and exact mod-3
classification `((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1))`, then splits cleanly
into three disjoint primitive Diophantine walls (`H1`–`H3`):
1. **`H1` (Equal odd prime exponents `p = q`, `0 < A < B`, `14 ≤ C`):**
   Runs full Barlow–Abel alternating cyclotomic descent `(A + B) * Q = C^4` (`Odd Q`), upgrades
   `2 ∣ C` to `16 ∣ A + B ∧ 2 ∣ u`, proves universal mod-`2p` prime-factor law
   (`∀ r.Prime ∣ v → r % (2 * p) = 1`, `v % (2 * p) = 1`, `2 * p + 1 ≤ v`), AND proves the
   **unconditional mod-16 kill of `2 ∣ C` when `¬ p ∣ C` and `p % 16 ≠ 1`**
   (`¬ p ∣ C → 2 ∣ C → p % 16 = 1`, immediately forcing `C % 2 = 1` for unramified `p ∈ {3, 5, 7, 11, 13, ...}`).
2. **`H2` (Distinct odd primes `3 ≤ p < q`, `7 ≤ q`, even `2 ∣ C`):**
   Unconditionally eliminates `C ∈ {2, 4, 6, 8}` (**`10 ≤ C`** for ALL `p < q`, using `7 ≤ q`
   from `¬ (p = 3 ∧ q = 5)`), proves the exact mod-16 dichotomy on `A + B`, upgrades `3 ∣ C` to
   `81 ∣ A^p + B^q`, and proves the exact mod-9 lock at `p = 3` (`3 ∣ C → (A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1)`).
3. **`H3` (Distinct odd primes `3 ≤ p < q`, `7 ≤ q`, odd `C % 2 = 1`):**
   Unconditionally eliminates `C ∈ {3, 5}` (**`7 ≤ C`** for all `p < q`) and `C ∈ {7, 9}`
   (**`5 ≤ p → 11 ≤ C`**), proves full mod-32 upgrades (`2 ∣ B → 128 ∣ B^q ∧ A % 32 = C^4 % 32`,
   `2 ∣ A ∧ 16 ∣ A^p → 32 ∣ A^p ∧ B % 32 = C^4 % 32`, and `p = 3 ∧ 16 ∣ A^3 → 4 ∣ A ∧ 64 ∣ A^3`),
   and proves the exact mod-9 lock at `p = 3` when `3 ∣ C`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-- Equal odd prime exponents `p = q` (`A^p + B^p ≠ C^4`) with `0 < A < B`, `14 ≤ C`, full
Barlow–Abel cyclotomic descent, universal mod-`2p` prime-factor law, `2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u`,
and unconditional mod-16 kill `¬ p ∣ C → 2 ∣ C → p % 16 = 1`. -/
def H1 : Prop :=
  ∀ A B C p u v : ℕ, 0 < A → A < B → 14 ≤ C → p.Prime → 3 ≤ p →
    A.Coprime B → A.Coprime C → B.Coprime C →
    ((3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    u.Coprime v → Odd v → ¬ p ∣ v → 2 * p + 1 ≤ v →
    (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    (2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u) →
    (¬ 2 ∣ C → Odd u) →
    ((¬ p ∣ C ∧ 2 ≤ u ∧ u * v = C ∧ A + B = u ^ 4 ∧
        (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (v : ℤ) ^ 4 ∧
        (2 ∣ C → p % 16 = 1)) ∨
      (p ∣ C ∧ 1 ≤ u ∧ p * u * v = C ∧ A + B = p ^ 3 * u ^ 4 ∧
        (∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)) = (p : ℤ) * (v : ℤ) ^ 4)) →
    A ^ p + B ^ p ≠ C ^ 4

/-- Distinct odd primes `3 ≤ p < q`, `7 ≤ q` with `2 ∣ C`, `10 ≤ C`, sharp mod-16 dichotomy on
`A + B`, `3 ∣ C → 81 ∣ A^p + B^q`, and mod-9 lock when `p = 3 ∧ 3 ∣ C`. -/
def H2 : Prop :=
  ∀ A B C p q : ℕ, 0 < A → 0 < B → 10 ≤ C → p.Prime → q.Prime →
    3 ≤ p → p < q → 7 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    2 ∣ C → A % 2 = 1 → B % 2 = 1 → A % 8 + B % 8 = 8 → 8 ∣ A + B →
    16 ∣ A ^ p + B ^ q →
    (p % 4 = q % 4 → 16 ∣ A + B) →
    (p % 4 ≠ q % 4 → ((A % 8 = 1 ∨ A % 8 = 7) → 16 ∣ A + B) ∧
      ((A % 8 = 3 ∨ A % 8 = 5) → (A + B) % 16 = 8)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ p + B ^ q ∧
        (p = 3 → (A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ p + B ^ q ≠ C ^ 4

/-- Distinct odd primes `3 ≤ p < q`, `7 ≤ q` with `C % 2 = 1`, `7 ≤ C` (`5 ≤ p → 11 ≤ C`),
mod-32 upgrades (`128 ∣ B^q`, `64 ∣ A^3`, `32 ∣ A^p`), and mod-9 lock when `p = 3 ∧ 3 ∣ C`. -/
def H3 : Prop :=
  ∀ A B C p q : ℕ, 0 < A → 0 < B → 7 ≤ C → (5 ≤ p → 11 ≤ C) → p.Prime → q.Prime →
    3 ≤ p → p < q → 7 ≤ q →
    A.Coprime B → A.Coprime C → B.Coprime C →
    C % 2 = 1 → C ^ 4 % 16 = 1 →
    ((2 ∣ A ∧ B % 2 = 1 ∧ B % 8 = 1 ∧
        ((32 ∣ A ^ p ∧ (p = 3 → 4 ∣ A ∧ 64 ∣ A ^ 3) ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
          (p = 3 ∧ A % 4 = 2 ∧ B % 16 = 9))) ∨
      (2 ∣ B ∧ A % 2 = 1 ∧ A % 8 = 1 ∧ 128 ∣ B ^ q ∧ A % 16 = 1 ∧ A % 32 = C ^ 4 % 32)) →
    ((3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ p + B ^ q ∧
        (p = 3 → (A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
      (¬ 3 ∣ C ∧ (A + B) % 3 = 1)) →
    A ^ p + B ^ q ≠ C ^ 4

section Helpers

private theorem pairwise_coprime_of_pow4 {A B C p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hAB : A.Coprime B) (heq : A ^ p + B ^ q = C ^ 4) :
    A.Coprime C ∧ B.Coprime C := by
  refine ⟨Nat.coprime_of_dvd fun r hr hrA hrC => ?_, Nat.coprime_of_dvd fun r hr hrB hrC => ?_⟩
  · have hrBq : r ∣ B ^ q :=
      (Nat.dvd_add_right (dvd_pow hrA hp)).mp (heq ▸ dvd_pow hrC (by decide))
    exact hr.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd hrA (hr.dvd_of_dvd_pow hrBq))
  · have hrAp : r ∣ A ^ p :=
      (Nat.dvd_add_left (dvd_pow hrB hq)).mp (heq ▸ dvd_pow hrC (by decide))
    exact hr.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd (hr.dvd_of_dvd_pow hrAp) hrB)

private theorem pow_odd_mod_three (x : ℕ) {n : ℕ} (hn : Odd n) : x ^ n % 3 = x % 3 := by
  obtain ⟨m, rfl⟩ := hn
  have hZ : (x : ZMod 3) ^ (2 * m + 1) = (x : ZMod 3) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, ih]
      exact (by decide : ∀ a : ZMod 3, a * a ^ 2 = a) x
  have hv := congrArg ZMod.val hZ
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hv

private theorem mod_three_class {A B C p q : ℕ} (hp_odd : Odd p) (hq_odd : Odd q)
    (heq : A ^ p + B ^ q = C ^ 4) :
    (3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1) := by
  have heq3 : (A + B) % 3 = C ^ 4 % 3 := by
    have h := congrArg (· % 3) heq
    rwa [Nat.add_mod, pow_odd_mod_three A hp_odd, pow_odd_mod_three B hq_odd, ← Nat.add_mod] at h
  by_cases h3C : 3 ∣ C
  · left
    exact ⟨h3C, heq3.trans (Nat.mod_eq_zero_of_dvd (dvd_pow h3C (by decide)))⟩
  · right
    have hCne : C % 3 ≠ 0 := fun h => h3C (Nat.dvd_of_mod_eq_zero h)
    have hC1 : C ^ 4 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases (by omega : C % 3 = 1 ∨ C % 3 = 2) with h | h <;> rw [h]
    exact ⟨h3C, heq3.trans hC1⟩

private theorem odd_pow4_mod16 {x : ℕ} (hx : x % 2 = 1) : x ^ 4 % 16 = 1 := by
  have hZ : (x : ZMod 16) ^ 4 = 1 :=
    (by decide : ∀ a : ZMod 16, a.val % 2 = 1 → a ^ 4 = 1) x (by rw [ZMod.val_natCast]; omega)
  have hv := congrArg ZMod.val hZ
  rw [← Nat.cast_pow, ZMod.val_natCast] at hv
  exact hv.trans (by decide)

private theorem odd_pow_zmod16 {x n : ℕ} (hx : x % 2 = 1) (hn : n % 2 = 1) :
    (x : ZMod 16) ^ n = if n % 4 = 1 then (x : ZMod 16) else (x : ZMod 16) ^ 3 := by
  have hx4 : (x : ZMod 16) ^ 4 = 1 :=
    (by decide : ∀ a : ZMod 16, a.val % 2 = 1 → a ^ 4 = 1) x (by rw [ZMod.val_natCast]; omega)
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  rw [hdiv, pow_add, pow_mul, hx4, one_pow, one_mul]
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h1 | h3
  · simp [h1]
  · simp [h3]

private theorem pow_odd_mod16_of_mod8_one {x n : ℕ} (hx : x % 8 = 1) (hn : Odd n) :
    x ^ n % 16 = x % 16 := by
  have hx2 : (x : ZMod 16) ^ 2 = 1 :=
    (by decide : ∀ a : ZMod 16, a.val % 8 = 1 → a ^ 2 = 1) x (by rw [ZMod.val_natCast]; omega)
  obtain ⟨m, rfl⟩ := hn
  have hZ : (x : ZMod 16) ^ (2 * m + 1) = (x : ZMod 16) := by
    rw [pow_succ, pow_mul, hx2, one_pow, one_mul]
  have hv := congrArg ZMod.val hZ
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hv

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

private theorem mod9_lock_p3 {A B C q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hAC : A.Coprime C) (hBC : B.Coprime C) (h3C : 3 ∣ C) (heq : A ^ 3 + B ^ q = C ^ 4) :
    (A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1) := by
  have h9 : 9 ∣ A ^ 3 + B ^ q := by
    rw [heq]
    exact dvd_trans (by decide : 9 ∣ 3 ^ 4) (pow_dvd_pow_of_dvd h3C 4)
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
  omega

private theorem coprime_mul_eq_pow4 {a b c : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ 4) : ∃ u v : ℕ, a = u ^ 4 ∧ b = v ^ 4 := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

private theorem not_even_and_odd {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  obtain ⟨k, hk⟩ := he; obtain ⟨m, hm⟩ := ho; omega

private theorem alt_phi_mul_add (a b : ℕ) {p : ℕ} (hpodd : Odd p) :
    ((a : ℤ) + (b : ℤ)) * (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) =
    (a : ℤ) ^ p + (b : ℤ) ^ p := by
  have hp1 : 1 ≤ p := by obtain ⟨m, rfl⟩ := hpodd; omega
  have hgen : ∀ n : ℕ, 1 ≤ n →
      ((a : ℤ) + (b : ℤ)) * (∑ k ∈ Finset.range n, (a : ℤ) ^ k * (-(b : ℤ)) ^ (n - 1 - k)) =
      (a : ℤ) ^ n - (-(b : ℤ)) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one, pow_one]
        ring
      · have ih' := ih (by omega)
        have hstep : (∑ k ∈ Finset.range (m + 1), (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - k)) =
            (-(b : ℤ)) * (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) +
            (a : ℤ) ^ m := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
          ring
        rw [show m + 1 - 1 = m by omega, hstep]
        linear_combination (-(b : ℤ)) * ih'
  have h1 := hgen p hp1
  rw [hpodd.neg_pow] at h1
  linear_combination h1

private theorem alt_phi_odd {a b p : ℕ} (hab : a.Coprime b) (hpodd : Odd p) :
    (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) % 2 = 1 := by
  have hstep : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - k)) =
      (-(b : ℤ)) * (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) +
      (a : ℤ) ^ m := by
    intro m
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
    ring
  have hp1 : 1 ≤ p := by obtain ⟨m, rfl⟩ := hpodd; omega
  have hp2 : (p : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hpodd
  have hnot_both : ¬ (a % 2 = 0 ∧ b % 2 = 0) := fun ⟨ha2, hb2⟩ => by
    have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
    rw [hab] at h2g; omega
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha2 | ha2 <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb2 | hb2
  · omega
  · have hbZ : (-(b : ℤ)) % 2 = 1 := by omega
    have haux : ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.range n, (a : ℤ) ^ k * (-(b : ℤ)) ^ (n - 1 - k)) % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one]
          norm_num
        · have ham : ((a : ℤ) ^ m) % 2 = 0 := by
            obtain ⟨q, hq⟩ : ∃ q : ℕ, a = 2 * q := ⟨a / 2, by omega⟩
            obtain ⟨t, ht⟩ : 2 ∣ a ^ m := dvd_pow ⟨q, hq⟩ hm0
            have : (a : ℤ) ^ m = 2 * (t : ℤ) := by exact_mod_cast ht
            omega
          have hih := ih (by omega)
          have hmul : ((-(b : ℤ)) *
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) % 2 = 1 := by
            have h1 := Int.mul_emod (-(b : ℤ))
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) 2
            rw [hbZ, hih] at h1
            omega
          rw [show m + 1 - 1 = m by omega, hstep m]
          have h2 := Int.add_emod ((-(b : ℤ)) *
            (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) ((a : ℤ) ^ m) 2
          rw [hmul, ham] at h2
          omega
    exact haux p hp1
  · have hbZ : (-(b : ℤ)) % 2 = 0 := by omega
    have haux : ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.range n, (a : ℤ) ^ k * (-(b : ℤ)) ^ (n - 1 - k)) % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one]
          norm_num
        · have ham : ((a : ℤ) ^ m) % 2 = 1 := by
            have : (a ^ m) % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr ha2).pow (n := m))
            exact_mod_cast this
          have hmul : ((-(b : ℤ)) *
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) % 2 = 0 := by
            have h1 := Int.mul_emod (-(b : ℤ))
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) 2
            rw [hbZ, zero_mul] at h1
            omega
          rw [show m + 1 - 1 = m by omega, hstep m]
          have h2 := Int.add_emod ((-(b : ℤ)) *
            (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) ((a : ℤ) ^ m) 2
          rw [hmul, ham] at h2
          omega
    exact haux p hp1
  · have hbZ : (-(b : ℤ)) % 2 = 1 := by omega
    have haux : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, (a : ℤ) ^ k * (-(b : ℤ)) ^ (n - 1 - k)) % 2 = (n : ℤ) % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have ham : ((a : ℤ) ^ m) % 2 = 1 := by
            have : (a ^ m) % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr ha2).pow (n := m))
            exact_mod_cast this
          have hmul : ((-(b : ℤ)) *
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) % 2 = (m : ℤ) % 2 := by
            have h1 := Int.mul_emod (-(b : ℤ))
              (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) 2
            rw [hbZ, ih] at h1
            omega
          rw [show m + 1 - 1 = m by omega, hstep m]
          have h2 := Int.add_emod ((-(b : ℤ)) *
            (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) ((a : ℤ) ^ m) 2
          rw [hmul, ham] at h2
          push_cast; omega
    rw [haux p, hp2]

private theorem alt_phi_binom {a b p : ℕ} (ha : 0 < a) (hp : p.Prime) (hpodd : Odd p) (hp3 : 3 ≤ p) :
    ∃ T : ℤ,
      (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) =
        (p : ℤ) * (b : ℤ) ^ (p - 1) + ((a : ℤ) + (b : ℤ)) * T ∧
      ((p : ℤ) ∣ (a : ℤ) + (b : ℤ) → (p : ℤ) ∣ T) ∧
      ((p : ℤ) ∣ (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) ↔
        (p : ℤ) ∣ (a : ℤ) + (b : ℤ)) := by
  set d : ℤ := (a : ℤ) + (b : ℤ)
  set Phi : ℤ := ∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)
  have hd_ne : d ≠ 0 := by dsimp only [d]; omega
  have ha_eq : (a : ℤ) = d + (-(b : ℤ)) := by dsimp only [d]; ring
  have hbin : (a : ℤ) ^ p =
      ∑ r ∈ Finset.range (p + 1), d ^ r * (-(b : ℤ)) ^ (p - r) * (p.choose r : ℤ) := by
    rw [ha_eq]; exact add_pow d (-(b : ℤ)) p
  have hpeel1 : (a : ℤ) ^ p + (b : ℤ) ^ p =
      ∑ r ∈ Finset.range p, d ^ (r + 1) * (-(b : ℤ)) ^ (p - (r + 1)) * (p.choose (r + 1) : ℤ) := by
    rw [hbin, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, hpodd.neg_pow]
    ring
  have hp1_even : Even (p - 1) := by obtain ⟨k, rfl⟩ := hpodd; exact ⟨k, by omega⟩
  have hnb_even : (-(b : ℤ)) ^ (p - 1) = (b : ℤ) ^ (p - 1) := by
    obtain ⟨k, hk⟩ := hp1_even
    rw [hk, show k + k = 2 * k by omega, pow_mul, pow_mul, show (-(b : ℤ)) ^ 2 = (b : ℤ) ^ 2 by ring]
  have hpeel2 :
      (∑ r ∈ Finset.range p, d ^ (r + 1) * (-(b : ℤ)) ^ (p - (r + 1)) * (p.choose (r + 1) : ℤ)) =
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)) +
      d * ((p : ℤ) * (b : ℤ) ^ (p - 1)) := by
    have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right, hnb_even]
    ring
  set T : ℤ := ∑ r ∈ Finset.range (p - 1), d ^ r * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)
  have htail :
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)) =
      d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hPhi_mul : d * Phi = (a : ℤ) ^ p + (b : ℤ) ^ p := alt_phi_mul_add a b hpodd
  have hPhi_eq : Phi = (p : ℤ) * (b : ℤ) ^ (p - 1) + d * T := by
    apply mul_left_cancel₀ hd_ne
    rw [hPhi_mul, hpeel1, hpeel2, htail]
    ring
  have hT_dvd : (p : ℤ) ∣ d → (p : ℤ) ∣ T := fun hpd => by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < p
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) hlast)) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hpd (Nat.ne_of_gt hr_pos)) _) _
  have hPhi_iff : (p : ℤ) ∣ Phi ↔ (p : ℤ) ∣ d := by
    set Smid : ℤ :=
      ∑ r ∈ Finset.range (p - 2), d ^ r * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)
    have hSmid_dvd : (p : ℤ) ∣ Smid := by
      apply Finset.dvd_sum
      intro r hr
      have hr_lt : r < p - 2 := Finset.mem_range.mp hr
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) (by omega))) _
    have hT_peel : T = Smid + d ^ (p - 2) := by
      dsimp only [T, Smid]
      have hrg : Finset.range (p - 1) = Finset.range ((p - 2) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ, show p - 2 + 2 = p by omega, Nat.sub_self, pow_zero,
        mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    have hPhi_split : Phi = (p : ℤ) * (b : ℤ) ^ (p - 1) + d * Smid + d ^ (p - 1) := by
      have hd_pow : d * d ^ (p - 2) = d ^ (p - 1) := by
        rw [mul_comm, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
      rw [hPhi_eq, hT_peel, mul_add, hd_pow, add_assoc]
    have hpref_dvd : (p : ℤ) ∣ (p : ℤ) * (b : ℤ) ^ (p - 1) + d * Smid :=
      dvd_add (dvd_mul_right (p : ℤ) _) (dvd_mul_of_dvd_right hSmid_dvd d)
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    constructor
    · intro hpPhi
      have hpd_pow : (p : ℤ) ∣ d ^ (p - 1) := by
        have hsub : d ^ (p - 1) = Phi - ((p : ℤ) * (b : ℤ) ^ (p - 1) + d * Smid) := by
          linear_combination -hPhi_split
        rw [hsub]; exact dvd_sub hpPhi hpref_dvd
      exact hpZ.dvd_of_dvd_pow hpd_pow
    · intro hpd
      rw [hPhi_split]
      exact dvd_add hpref_dvd (dvd_pow hpd (by omega))
  exact ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩

private theorem prime_dvd_alt_phi_mod2p {a b p r : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hra : ¬ r ∣ a) (hrb : ¬ r ∣ b) (hrab : ¬ r ∣ a + b)
    (hd : r ∣ a ^ p + b ^ p) : r % (2 * p) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have ha0 : (a : ZMod r) ≠ 0 := fun h0 => hra ((ZMod.natCast_eq_zero_iff a r).mp h0)
  have hb0 : (b : ZMod r) ≠ 0 := fun h0 => hrb ((ZMod.natCast_eq_zero_iff b r).mp h0)
  have hnb0 : -(b : ZMod r) ≠ 0 := neg_ne_zero.mpr hb0
  have hsum : (a : ZMod r) ^ p + (b : ZMod r) ^ p = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (a ^ p + b ^ p) r).mpr hd
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  set w : ZMod r := (a : ZMod r) / (-(b : ZMod r))
  have hw0 : w ≠ 0 := div_ne_zero ha0 hnb0
  have hw1 : w ≠ 1 := fun h1 => by
    have habZ : (a : ZMod r) = -(b : ZMod r) := (div_eq_one_iff_eq hnb0).mp h1
    have h0 : ((a + b : ℕ) : ZMod r) = 0 := by push_cast; linear_combination habZ
    exact hrab ((ZMod.natCast_eq_zero_iff (a + b) r).mp h0)
  have hwp : w ^ p = 1 := by
    dsimp only [w]
    rw [div_pow, hpodd.neg_pow]
    have ha_eq : (a : ZMod r) ^ p = -((b : ZMod r) ^ p) := by linear_combination hsum
    rw [ha_eq]
    exact div_self (neg_ne_zero.mpr (pow_ne_zero p hb0))
  have hord : orderOf w = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hwp) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hw1
    · exact h
  have hp_dvd : p ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hw0
  have h2_dvd : 2 ∣ r - 1 := by
    obtain ⟨k, hk⟩ := hr.odd_of_ne_two hr2
    exact ⟨k, by omega⟩
  have h2p_dvd : 2 * p ∣ r - 1 :=
    (Nat.coprime_two_left.mpr hpodd).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  obtain ⟨k, hk⟩ := h2p_dvd
  have hr2_le : 2 ≤ r := hr.two_le
  have hp2_le : 2 ≤ p := hp.two_le
  have hr_eq : r = 2 * p * k + 1 := by omega
  rw [hr_eq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mod_eq_one_of_prime_dvd_mod_eq_one {m : ℕ} (hm : 2 ≤ m) :
    ∀ v : ℕ, 0 < v → (∀ r : ℕ, r.Prime → r ∣ v → r % m = 1) → v % m = 1 := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv hpr
    by_cases hv1 : v = 1
    · rw [hv1]; exact Nat.mod_eq_of_lt (by omega)
    · set r := v.minFac
      have hrp : r.Prime := Nat.minFac_prime hv1
      have hrv : r ∣ v := Nat.minFac_dvd v
      obtain ⟨d, hd⟩ := hrv
      have hd_pos : 0 < d := by
        by_contra h0; have : d = 0 := by omega
        rw [this, mul_zero] at hd; omega
      have hd_lt : d < v := by
        have hr2 : 2 ≤ r := hrp.two_le
        nlinarith only [hd, hd_pos, hr2]
      have hr1 : r % m = 1 := hpr r hrp ⟨d, hd⟩
      have hd1 : d % m = 1 :=
        ih d hd_lt hd_pos (fun l hl hld => hpr l hl (dvd_trans hld ⟨r, by rw [hd, mul_comm]⟩))
      rw [hd, Nat.mul_mod, hr1, hd1, mul_one]
      exact Nat.mod_eq_of_lt (by omega)

private theorem v_gt_one_ramified {a b p Q : ℕ} (hab_lt : a < b) (hp3 : 3 ≤ p)
    (hp3_ab : p ^ 3 ∣ a + b) (hQ_mul : (a + b) * Q = a ^ p + b ^ p) : p < Q := by
  have hab_pos : 0 < a + b := by omega
  have hp3_le : p ^ 3 ≤ a + b := Nat.le_of_dvd hab_pos hp3_ab
  have h2b : p ^ 3 < 2 * b := by omega
  have hp2 : 9 ≤ p ^ 2 := by nlinarith only [hp3]
  have hp3_ge : 9 * p ≤ p ^ 3 := by nlinarith only [hp2, hp3]
  have hb_ge : 4 * p ≤ b := by omega
  have hb2 : 2 * p < b ^ 2 := by nlinarith only [hp3, hb_ge]
  have hb3_le : b ^ 3 ≤ b ^ p := Nat.pow_le_pow_right (by omega) hp3
  have hb3_gt : p * (a + b) < b ^ 3 := by
    have h1 : p * (a + b) < p * (2 * b) := by nlinarith only [hp3, hab_lt]
    have h2 : p * (2 * b) = (2 * p) * b := by ring
    have h3 : (2 * p) * b < b ^ 2 * b := Nat.mul_lt_mul_of_pos_right hb2 (by omega)
    have h4 : b ^ 2 * b = b ^ 3 := by ring
    omega
  have hQ_gt : (a + b) * p < (a + b) * Q := by rw [hQ_mul, mul_comm]; omega
  exact Nat.lt_of_mul_lt_mul_left hQ_gt

private theorem v_gt_one_unramified {a b p Q : ℕ} (ha : 0 < a) (hab_lt : a < b) (hp3 : 3 ≤ p)
    (hQ_mul : (a + b) * Q = a ^ p + b ^ p) : 1 < Q := by
  have hb2 : 2 ≤ b := by omega
  have hb2_sq : 4 ≤ b ^ 2 := by nlinarith only [hb2]
  have hb3_gt : b < b ^ 3 := by nlinarith only [hb2, hb2_sq]
  have hb3_le : b ^ 3 ≤ b ^ p := Nat.pow_le_pow_right (by omega) hp3
  have ha1_le : a ≤ a ^ p := Nat.le_self_pow (by omega) a
  have hgt : a + b < a ^ p + b ^ p := by omega
  have hQ_gt : (a + b) * 1 < (a + b) * Q := by rw [mul_one, hQ_mul]; exact hgt
  exact Nat.lt_of_mul_lt_mul_left hQ_gt

private theorem lb_of_gt_one_mod {p v : ℕ} (_hp3 : 3 ≤ p) (hv1 : 1 < v)
    (hv_mod : v % (2 * p) = 1) : 2 * p + 1 ≤ v := by
  have hdiv := Nat.div_add_mod v (2 * p)
  rw [hv_mod] at hdiv
  have hq1 : 1 ≤ v / (2 * p) := by
    by_contra h0
    have h0' : v / (2 * p) = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [h0', mul_zero, zero_add] at hdiv; omega
  nlinarith only [hdiv, hq1]

/-- Unconditional mod-16 obstruction for unramified `A^p + B^p = C^4` when `2 ∣ C`:
since `16 ∣ A + B`, `v^4 = Q ≡ p * B^(p - 1) (mod 16)` with `v, B` odd forces `p % 16 = 1`. -/
private theorem unramified_even_c_mod16 {A B p v : ℕ} {T : ℤ}
    (hpodd : Odd p) (hBodd : B % 2 = 1) (hvodd : Odd v) (h16 : 16 ∣ A + B)
    (hPhi : (v : ℤ) ^ 4 = (p : ℤ) * (B : ℤ) ^ (p - 1) + ((A : ℤ) + (B : ℤ)) * T) :
    p % 16 = 1 := by
  have h16Z : ((A + B : ℕ) : ZMod 16) = 0 := (ZMod.natCast_eq_zero_iff (A + B) 16).mpr h16
  have hABZ : (A : ZMod 16) + (B : ZMod 16) = 0 := by simpa only [Nat.cast_add] using h16Z
  have hZ : (v : ZMod 16) ^ 4 = (p : ZMod 16) * (B : ZMod 16) ^ (p - 1) := by
    have h0 := congrArg (Int.cast : ℤ → ZMod 16) hPhi
    simpa [hABZ] using h0
  have hv4 : (v : ZMod 16) ^ 4 = 1 :=
    (by decide : ∀ x : ZMod 16, x.val % 2 = 1 → x ^ 4 = 1) v
      (by rw [ZMod.val_natCast]; have := Nat.odd_iff.mp hvodd; omega)
  rw [hv4] at hZ
  have hB4 : (B : ZMod 16) ^ 4 = 1 :=
    (by decide : ∀ x : ZMod 16, x.val % 2 = 1 → x ^ 4 = 1) B (by rw [ZMod.val_natCast]; omega)
  have hB2_19 : (B : ZMod 16) ^ 2 = 1 ∨ (B : ZMod 16) ^ 2 = 9 :=
    (by decide : ∀ x : ZMod 16, x.val % 2 = 1 → x ^ 2 = 1 ∨ x ^ 2 = 9) B
      (by rw [ZMod.val_natCast]; omega)
  have hp_odd1 : p % 2 = 1 := Nat.odd_iff.mp hpodd
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · have hdiv : p - 1 = 4 * ((p - 1) / 4) := by omega
    rw [hdiv, pow_mul, hB4, one_pow, mul_one] at hZ
    have hv := congrArg ZMod.val hZ.symm
    rw [ZMod.val_natCast] at hv
    exact hv.trans (by decide)
  · have hdiv : p - 1 = 4 * ((p - 1) / 4) + 2 := by omega
    rw [hdiv, pow_add, pow_mul, hB4, one_pow, one_mul] at hZ
    have hp4_1 : (p : ZMod 16).val % 4 = 1 := by
      rcases hB2_19 with h9 | h9 <;> rw [h9] at hZ
      · exact (by decide : ∀ x : ZMod 16, 1 = x * 1 → x.val % 4 = 1) p hZ
      · exact (by decide : ∀ x : ZMod 16, 1 = x * 9 → x.val % 4 = 1) p hZ
    rw [ZMod.val_natCast] at hp4_1
    omega

private theorem solve_equal_ordered (h1 : H1)
    {A B C p : ℕ} (hA : 0 < A) (hAB_lt : A < B) (hC2 : 2 ≤ C)
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (hAB : A.Coprime B) (hAC : A.Coprime C) (hBC : B.Coprime C)
    (hmod3 : (3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1))
    (heq : A ^ p + B ^ p = C ^ 4) : False := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  set PhiZ : ℤ := ∑ k ∈ Finset.range p, (A : ℤ) ^ k * (-(B : ℤ)) ^ (p - 1 - k)
  have hmulZ : ((A : ℤ) + (B : ℤ)) * PhiZ = (C : ℤ) ^ 4 := by
    rw [alt_phi_mul_add A B hpodd]; exact_mod_cast heq
  have hPhi_pos : 0 < PhiZ := by
    have hc4_pos : (0 : ℤ) < (C : ℤ) ^ 4 := pow_pos (by omega) 4
    have hab_pos : (0 : ℤ) < (A : ℤ) + (B : ℤ) := by omega
    nlinarith only [hmulZ, hc4_pos, hab_pos]
  set Q : ℕ := PhiZ.toNat
  have hQZ : (Q : ℤ) = PhiZ := Int.toNat_of_nonneg hPhi_pos.le
  have hQ_pos : 0 < Q := by omega
  have hprod : (A + B) * Q = C ^ 4 := by
    have hZ : (((A + B) * Q : ℕ) : ℤ) = ((C ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [hQZ]; exact hmulZ
    exact_mod_cast hZ
  have hQ_odd : Odd Q := by
    have hPhi_mod : PhiZ % 2 = 1 := alt_phi_odd hAB hpodd
    apply Nat.odd_iff.mpr
    omega
  obtain ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩ := alt_phi_binom hA hp hpodd hp3
  change PhiZ = (p : ℤ) * (B : ℤ) ^ (p - 1) + ((A : ℤ) + (B : ℤ)) * T at hPhi_eq
  change (p : ℤ) ∣ (A : ℤ) + (B : ℤ) → (p : ℤ) ∣ T at hT_dvd
  change (p : ℤ) ∣ PhiZ ↔ (p : ℤ) ∣ (A : ℤ) + (B : ℤ) at hPhi_iff
  have hprime_dvd : ∀ r : ℕ, r.Prime → r ∣ A + B → r ∣ Q → r = p := by
    intro r hr hrab hrQ
    have hrabZ : (r : ℤ) ∣ (A : ℤ) + (B : ℤ) := by exact_mod_cast hrab
    have hrPhiZ : (r : ℤ) ∣ PhiZ := by rw [← hQZ]; exact_mod_cast hrQ
    have hr_pbZ : (r : ℤ) ∣ (p : ℤ) * (B : ℤ) ^ (p - 1) := by
      have : (p : ℤ) * (B : ℤ) ^ (p - 1) = PhiZ - ((A : ℤ) + (B : ℤ)) * T := by
        linear_combination -hPhi_eq
      rw [this]; exact dvd_sub hrPhiZ (dvd_mul_of_dvd_left hrabZ T)
    have hr_pb : r ∣ p * B ^ (p - 1) := by exact_mod_cast hr_pbZ
    rcases hr.dvd_mul.mp hr_pb with hrp | hrb
    · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    · exfalso
      have hrb' : r ∣ B := hr.dvd_of_dvd_pow hrb
      have hra' : r ∣ A := by
        have : A = (A + B) - B := by omega
        rw [this]; exact Nat.dvd_sub hrab hrb'
      exact hr.ne_one (Nat.eq_one_of_dvd_one (hAB ▸ Nat.dvd_gcd hra' hrb'))
  have h2c_ab : 2 ∣ C → 16 ∣ A + B := fun h2c => by
    have h16_dvd : 16 ∣ (A + B) * Q := by
      rw [hprod, show (16 : ℕ) = 2 ^ 4 by decide]; exact pow_dvd_pow_of_dvd h2c 4
    have hcop16 : (16 : ℕ).Coprime Q := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide]
      exact (Nat.coprime_two_left.mpr hQ_odd).pow_left 4
    exact hcop16.dvd_of_dvd_mul_right h16_dvd
  have hprime_v_mod : ∀ {v : ℕ}, v ∣ Q → Odd v → ¬ p ∣ v →
      (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) ∧ v % (2 * p) = 1 := by
    intro v hvQ hv_odd hp_nv
    have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hvQ hQ_pos
    have hpr : ∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1 := fun r hr hrv => by
      have hrQ : r ∣ Q := dvd_trans hrv hvQ
      have hr2 : r ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hv_odd; obtain ⟨t, ht⟩ := hrv; omega
      have hrp : r ≠ p := by rintro rfl; exact hp_nv hrv
      have hrab : ¬ r ∣ A + B := fun h => hrp (hprime_dvd r hr h hrQ)
      have hrc : r ∣ C := hr.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_right hrQ (A + B))
      have hra : ¬ r ∣ A := fun h => hr.ne_one (Nat.eq_one_of_dvd_one (hAC ▸ Nat.dvd_gcd h hrc))
      have hrb : ¬ r ∣ B := fun h => hr.ne_one (Nat.eq_one_of_dvd_one (hBC ▸ Nat.dvd_gcd h hrc))
      have hd : r ∣ A ^ p + B ^ p := by rw [heq]; exact dvd_pow hrc (by decide)
      exact prime_dvd_alt_phi_mod2p hp hpodd hr hr2 hra hrb hrab hd
    exact ⟨hpr, mod_eq_one_of_prime_dvd_mod_eq_one (by omega) v hv_pos hpr⟩
  by_cases hpc : p ∣ C
  · have hp_not_b : ¬ p ∣ B := fun hpb =>
      hp.ne_one (Nat.eq_one_of_dvd_one (hBC ▸ Nat.dvd_gcd hpb hpc))
    have hpab : p ∣ A + B := by
      have hpc4 : p ∣ (A + B) * Q := by rw [hprod]; exact dvd_pow hpc (by decide)
      rcases hp.dvd_mul.mp hpc4 with h | h
      · exact h
      · have hZ : (p : ℤ) ∣ PhiZ := by rw [← hQZ]; exact_mod_cast h
        exact_mod_cast hPhi_iff.mp hZ
    have hpQ : p ∣ Q := by
      have hZ : (p : ℤ) ∣ PhiZ := hPhi_iff.mpr (by exact_mod_cast hpab)
      rw [← hQZ] at hZ; exact_mod_cast hZ
    obtain ⟨Q₁, hQ₁⟩ := hpQ
    have hp_not_Q₁ : ¬ p ∣ Q₁ := fun ⟨Q₂, hQ₂⟩ => by
      have hp2Phi : (p : ℤ) ^ 2 ∣ PhiZ := ⟨(Q₂ : ℤ), by rw [← hQZ, hQ₁, hQ₂]; push_cast; ring⟩
      have hpabZ : (p : ℤ) ∣ (A : ℤ) + (B : ℤ) := by exact_mod_cast hpab
      have hp2_dT : (p : ℤ) ^ 2 ∣ ((A : ℤ) + (B : ℤ)) * T := by
        rw [sq]; exact mul_dvd_mul hpabZ (hT_dvd hpabZ)
      have hp2_pbZ : (p : ℤ) ^ 2 ∣ (p : ℤ) * (B : ℤ) ^ (p - 1) := by
        have : (p : ℤ) * (B : ℤ) ^ (p - 1) = PhiZ - ((A : ℤ) + (B : ℤ)) * T := by
          linear_combination -hPhi_eq
        rw [this]; exact dvd_sub hp2Phi hp2_dT
      have hp2_pb : p ^ 2 ∣ p * B ^ (p - 1) := by exact_mod_cast hp2_pbZ
      obtain ⟨m, hm⟩ := hp2_pb
      have hpb_pow : p ∣ B ^ (p - 1) := ⟨m, by
        have h1 : p * B ^ (p - 1) = p * (p * m) := by rw [hm]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos h1⟩
      exact hp_not_b (hp.dvd_of_dvd_pow hpb_pow)
    obtain ⟨c₁, hc₁⟩ := hpc
    have hdQ₁ : (A + B) * Q₁ = p ^ 3 * c₁ ^ 4 := by
      have h1 : p * ((A + B) * Q₁) = p * (p ^ 3 * c₁ ^ 4) := by
        calc p * ((A + B) * Q₁) = (A + B) * (p * Q₁) := by ring
          _ = (A + B) * Q := by rw [hQ₁]
          _ = C ^ 4 := hprod
          _ = (p * c₁) ^ 4 := by rw [hc₁]
          _ = p * (p ^ 3 * c₁ ^ 4) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    have hcop_p3_Q₁ : (p ^ 3).Coprime Q₁ :=
      (hp.coprime_iff_not_dvd.mpr hp_not_Q₁).pow_left 3
    have hp3_ab : p ^ 3 ∣ A + B := hcop_p3_Q₁.dvd_of_dvd_mul_right ⟨c₁ ^ 4, hdQ₁⟩
    obtain ⟨P, hP⟩ := hp3_ab
    have hPQ₁ : P * Q₁ = c₁ ^ 4 := by
      have h1 : p ^ 3 * (P * Q₁) = p ^ 3 * c₁ ^ 4 := by
        rw [← mul_assoc, ← hP]; exact hdQ₁
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) h1
    have hcop_PQ₁ : P.Coprime Q₁ := Nat.coprime_of_dvd fun r hr hrP hrQ₁ => by
      have hrab : r ∣ A + B := by rw [hP]; exact dvd_mul_of_dvd_right hrP (p ^ 3)
      have hrQ : r ∣ Q := by rw [hQ₁]; exact dvd_mul_of_dvd_right hrQ₁ p
      have hrp : r = p := hprime_dvd r hr hrab hrQ
      rw [hrp] at hrQ₁
      exact hp_not_Q₁ hrQ₁
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow4 hcop_PQ₁ hPQ₁
    have hu_pos : 1 ≤ u := by
      by_contra h0; have : u = 0 := by omega
      rw [this, zero_pow (by decide)] at hu_eq; rw [hu_eq, mul_zero] at hP; omega
    have hv_gt1 : 1 < v := by
      have hQp : p < Q := v_gt_one_ramified hAB_lt hp3 ⟨P, hP⟩ (hprod.trans heq.symm)
      have hv4_gt1 : 1 < v ^ 4 := by
        rw [hQ₁, hv_eq] at hQp
        by_contra hle
        have : p * v ^ 4 ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
        omega
      by_contra hle; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> norm_num at hv4_gt1
    have hv_odd : Odd v := by
      by_contra hne
      obtain ⟨t, ht⟩ := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by decide : 4 ≠ 0)
      exact not_even_and_odd ⟨p * t, by rw [hQ₁, hv_eq, ht]; ring⟩ hQ_odd
    have hp_not_v : ¬ p ∣ v := fun h => hp_not_Q₁ (by rw [hv_eq]; exact dvd_pow h (by decide))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun r hr hru hrv =>
      hr.ne_one (Nat.eq_one_of_dvd_one (hcop_PQ₁ ▸
        Nat.dvd_gcd (hu_eq.symm ▸ dvd_pow hru (by decide)) (hv_eq.symm ▸ dvd_pow hrv (by decide))))
    have hprod_c : p * u * v = C := by
      have hpow : (u * v) ^ 4 = c₁ ^ 4 := by rw [mul_pow, ← hu_eq, ← hv_eq, hPQ₁]
      have huv_c₁ : u * v = c₁ := (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp hpow
      rw [hc₁, ← huv_c₁]; ring
    have hv_dvd_Q : v ∣ Q := by
      rw [hQ₁, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self v (by decide)) p
    obtain ⟨hpr_v, hv_mod⟩ := hprime_v_mod hv_dvd_Q hv_odd hp_not_v
    have hv_lb : 2 * p + 1 ≤ v := lb_of_gt_one_mod hp3 hv_gt1 hv_mod
    have hC14 : 14 ≤ C := by
      have hpu : p ≤ p * u := Nat.le_mul_of_pos_right p hu_pos
      nlinarith only [hprod_c, hpu, hp3, hv_lb]
    have h2c_lock : 2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u := fun h2c => by
      refine ⟨h2c_ab h2c, ?_⟩
      have h2_puv : 2 ∣ p * u * v := by rw [hprod_c]; exact h2c
      have h2_pu : 2 ∣ p * u := (Nat.coprime_two_left.mpr hv_odd).dvd_of_dvd_mul_right h2_puv
      exact (Nat.coprime_two_left.mpr hpodd).dvd_of_dvd_mul_left h2_pu
    have hnc_lock : ¬ 2 ∣ C → Odd u := fun hnc => by
      by_contra hne
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
      exact hnc ⟨p * t * v, by rw [← hprod_c, ht]; ring⟩
    have hPhi_v : PhiZ = (p : ℤ) * (v : ℤ) ^ 4 := by
      rw [← hQZ, hQ₁, hv_eq]; push_cast; rfl
    exact h1 A B C p u v hA hAB_lt hC14 hp hp3 hAB hAC hBC hmod3 hcop_uv hv_odd hp_not_v
      hv_lb hpr_v hv_mod h2c_lock hnc_lock
      (Or.inr ⟨⟨c₁, hc₁⟩, hu_pos, hprod_c, by rw [← hu_eq]; exact hP, hPhi_v⟩) heq
  · have hcop_abQ : (A + B).Coprime Q := Nat.coprime_of_dvd fun r hr hrab hrQ => by
      have hrp : r = p := hprime_dvd r hr hrab hrQ
      rw [hrp] at hrab
      exact hpc (hp.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_left hrab Q))
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow4 hcop_abQ hprod
    have hu_ge2 : 2 ≤ u := by
      by_contra hle; rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> norm_num at hu_eq <;> omega
    have hv_gt1 : 1 < v := by
      have hQ1 : 1 < Q := v_gt_one_unramified hA hAB_lt hp3 (hprod.trans heq.symm)
      rw [hv_eq] at hQ1
      by_contra hle; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> norm_num at hQ1
    have hv_odd : Odd v := by
      by_contra hne
      exact not_even_and_odd
        (hv_eq.symm ▸ (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by decide)) hQ_odd
    have hp_not_v : ¬ p ∣ v := fun h => hpc (hp.dvd_of_dvd_pow
      (by rw [← hprod, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) (A + B)))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun r hr hru hrv =>
      hr.ne_one (Nat.eq_one_of_dvd_one (hcop_abQ ▸
        Nat.dvd_gcd (hu_eq.symm ▸ dvd_pow hru (by decide)) (hv_eq.symm ▸ dvd_pow hrv (by decide))))
    have hprod_c : u * v = C :=
      (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp (by rw [mul_pow, ← hu_eq, ← hv_eq, hprod])
    have hv_dvd_Q : v ∣ Q := by rw [hv_eq]; exact dvd_pow_self v (by decide)
    obtain ⟨hpr_v, hv_mod⟩ := hprime_v_mod hv_dvd_Q hv_odd hp_not_v
    have hv_lb : 2 * p + 1 ≤ v := lb_of_gt_one_mod hp3 hv_gt1 hv_mod
    have hC14 : 14 ≤ C := by nlinarith only [hprod_c, hp3, hu_ge2, hv_lb]
    have h2c_lock : 2 ∣ C → 16 ∣ A + B ∧ 2 ∣ u := fun h2c => by
      refine ⟨h2c_ab h2c, ?_⟩
      have h2_uv : 2 ∣ u * v := by rw [hprod_c]; exact h2c
      exact (Nat.coprime_two_left.mpr hv_odd).dvd_of_dvd_mul_right h2_uv
    have hnc_lock : ¬ 2 ∣ C → Odd u := fun hnc => by
      by_contra hne
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
      exact hnc ⟨t * v, by rw [← hprod_c, ht]; ring⟩
    have hPhi_v : PhiZ = (v : ℤ) ^ 4 := by
      rw [← hQZ, hv_eq]; push_cast; rfl
    have h2c_mod16 : 2 ∣ C → p % 16 = 1 := fun h2c => by
      have hBodd : B % 2 = 1 := by
        by_contra hBe
        have h2B : 2 ∣ B := Nat.dvd_of_mod_eq_zero (by omega)
        exact (by decide : ¬ 2 ∣ 1) (hBC.gcd_eq_one ▸ Nat.dvd_gcd h2B h2c)
      exact unramified_even_c_mod16 hpodd hBodd hv_odd (h2c_ab h2c) (hPhi_v ▸ hPhi_eq)
    exact h1 A B C p u v hA hAB_lt hC14 hp hp3 hAB hAC hBC hmod3 hcop_uv hv_odd hp_not_v
      hv_lb hpr_v hv_mod h2c_lock hnc_lock
      (Or.inl ⟨hpc, hu_ge2, hprod_c, hu_eq, hPhi_v, h2c_mod16⟩) heq

private theorem not_five_dvd_two_pow (n : ℕ) : ¬ 5 ∣ 2 ^ n := fun h =>
  (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)

private theorem elim_even_C_lt10 {A B C p q : ℕ} (hC2 : 2 ≤ C) (hp3 : 3 ≤ p) (hq7 : 7 ≤ q)
    (hBC : B.Coprime C) (h2C : 2 ∣ C) (hAodd : A % 2 = 1) (hBodd : B % 2 = 1)
    (h8 : A % 8 + B % 8 = 8)
    (hmod3 : (3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1))
    (heq : A ^ p + B ^ q = C ^ 4) : 10 ≤ C := by
  by_contra hlt
  have hC2468 : C = 2 ∨ C = 4 ∨ C = 6 ∨ C = 8 := by obtain ⟨k, rfl⟩ := h2C; omega
  rcases hC2468 with rfl | rfl | rfl | rfl
  · by_cases hA1 : A = 1
    · have hB7 : 7 ≤ B := by omega
      have hBq : 7 ^ 7 ≤ B ^ q :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 7) hq7) (Nat.pow_le_pow_left hB7 q)
      exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
    · have hA3 : 3 ≤ A := by omega
      have hAp : 3 ^ 3 ≤ A ^ p :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) hp3) (Nat.pow_le_pow_left hA3 p)
      exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
  · rcases (by omega : B = 1 ∨ B = 3 ∨ 5 ≤ B) with rfl | rfl | hB5
    · have hA7 : 7 ≤ A := by omega
      have hAp : 7 ^ 3 ≤ A ^ p :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 7) hp3) (Nat.pow_le_pow_left hA7 p)
      exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
    · have hBq : 3 ^ 7 ≤ 3 ^ q := Nat.pow_le_pow_right (by decide : 0 < 3) hq7
      exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
    · have hBq : 5 ^ 7 ≤ B ^ q :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hq7) (Nat.pow_le_pow_left hB5 q)
      exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
  · have h3nB : ¬ 3 ∣ B := fun h =>
      (by decide : ¬ 3 ∣ 1) (hBC.gcd_eq_one ▸ Nat.dvd_gcd h (by decide : 3 ∣ 6))
    rcases (by omega : B = 1 ∨ 5 ≤ B) with rfl | hB5
    · have hA3 : (A + 1) % 3 = 0 := by
        rcases hmod3 with ⟨_, h0⟩ | ⟨hn3, _⟩
        · exact h0
        · exact absurd (by decide : 3 ∣ 6) hn3
      have hA23 : 23 ≤ A := by omega
      have hAp : 23 ^ 3 ≤ A ^ p :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 23) hp3) (Nat.pow_le_pow_left hA23 p)
      exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
    · have hBq : 5 ^ 7 ≤ B ^ q :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hq7) (Nat.pow_le_pow_left hB5 q)
      exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
  · have hAplusB : (A + B) % 3 = 1 := by
      rcases hmod3 with ⟨h3, _⟩ | ⟨_, h1⟩
      · exact absurd h3 (by decide)
      · exact h1
    rcases (by omega : B = 1 ∨ B = 3 ∨ 5 ≤ B) with rfl | rfl | hB5
    · rcases (by omega : A = 15 ∨ 39 ≤ A) with rfl | hA39
      · rcases (by omega : p = 3 ∨ 4 ≤ p) with rfl | hp4
        · rw [one_pow] at heq; norm_num at heq
        · have hAp : 15 ^ 4 ≤ 15 ^ p := Nat.pow_le_pow_right (by decide : 0 < 15) hp4
          exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hAp : 39 ^ 3 ≤ A ^ p :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 39) hp3) (Nat.pow_le_pow_left hA39 p)
        exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
    · have hA13 : 13 ≤ A := by omega
      have hAp : 13 ^ 3 ≤ A ^ p :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 13) hp3) (Nat.pow_le_pow_left hA13 p)
      have hBq : 3 ^ 7 ≤ 3 ^ q := Nat.pow_le_pow_right (by decide : 0 < 3) hq7
      exact absurd (heq ▸ Nat.add_le_add hAp hBq) (by decide)
    · have hBq : 5 ^ 7 ≤ B ^ q :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hq7) (Nat.pow_le_pow_left hB5 q)
      exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)

private theorem elim_odd_C3_C5 {A B C p q : ℕ} (hA : 0 < A) (hB : 0 < B) (hC3 : 3 ≤ C)
    (hp3 : 3 ≤ p) (hq7 : 7 ≤ q) (hCodd : C % 2 = 1)
    (hpar : (2 ∣ A ∧ B % 8 = 1) ∨ (2 ∣ B ∧ A % 16 = 1))
    (hmod3 : (3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1))
    (heq : A ^ p + B ^ q = C ^ 4) : 7 ≤ C := by
  by_contra hlt
  have hC35 : C = 3 ∨ C = 5 := by omega
  rcases hC35 with rfl | rfl
  · have hAplusB : (A + B) % 3 = 0 := by
      rcases hmod3 with ⟨_, h0⟩ | ⟨hn3, _⟩
      · exact h0
      · exact absurd (by decide : 3 ∣ 3) hn3
    rcases hpar with ⟨h2A, hB8⟩ | ⟨h2B, hA16⟩
    · rcases (by omega : B = 1 ∨ 9 ≤ B) with rfl | hB9
      · rcases (by omega : A = 2 ∨ 8 ≤ A) with rfl | hA8
        · rw [one_pow] at heq; norm_num at heq
          exact not_five_dvd_two_pow p ⟨16, by omega⟩
        · have hAp : 8 ^ 3 ≤ A ^ p :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 8) hp3) (Nat.pow_le_pow_left hA8 p)
          exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 9 ^ 7 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 9) hq7) (Nat.pow_le_pow_left hB9 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
    · rcases (by omega : B = 2 ∨ 4 ≤ B) with rfl | hB4
      · rcases (by omega : A = 1 ∨ 17 ≤ A) with rfl | hA17
        · rw [one_pow] at heq; norm_num at heq
          exact not_five_dvd_two_pow q ⟨16, by omega⟩
        · have hAp : 17 ^ 3 ≤ A ^ p :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hp3) (Nat.pow_le_pow_left hA17 p)
          exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 4 ^ 7 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) hq7) (Nat.pow_le_pow_left hB4 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
  · have hAplusB : (A + B) % 3 = 1 := by
      rcases hmod3 with ⟨h3, _⟩ | ⟨_, h1⟩
      · exact absurd h3 (by decide)
      · exact h1
    rcases hpar with ⟨h2A, hB8⟩ | ⟨h2B, hA16⟩
    · rcases (by omega : B = 1 ∨ 9 ≤ B) with rfl | hB9
      · rcases (by omega : A = 6 ∨ 12 ≤ A) with rfl | hA12
        · rcases (by omega : p = 3 ∨ 4 ≤ p) with rfl | hp4
          · rw [one_pow] at heq; norm_num at heq
          · have hAp : 6 ^ 4 ≤ 6 ^ p := Nat.pow_le_pow_right (by decide : 0 < 6) hp4
            exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
        · have hAp : 12 ^ 3 ≤ A ^ p :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 12) hp3) (Nat.pow_le_pow_left hA12 p)
          exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 9 ^ 7 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 9) hq7) (Nat.pow_le_pow_left hB9 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
    · rcases (by omega : B = 2 ∨ 4 ≤ B) with rfl | hB4
      · have hA17 : 17 ≤ A := by omega
        have hAp : 17 ^ 3 ≤ A ^ p :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hp3) (Nat.pow_le_pow_left hA17 p)
        exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 4 ^ 7 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) hq7) (Nat.pow_le_pow_left hB4 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)

private theorem elim_odd_C7_C9_p5 {A B C p q : ℕ} (hA : 0 < A) (hB : 0 < B) (hC7 : 7 ≤ C)
    (hp5 : 5 ≤ p) (hq7 : 7 ≤ q) (hCodd : C % 2 = 1)
    (hpar : (2 ∣ A ∧ B % 16 = 1) ∨ (2 ∣ B ∧ A % 16 = 1))
    (hmod3 : (3 ∣ C ∧ (A + B) % 3 = 0) ∨ (¬ 3 ∣ C ∧ (A + B) % 3 = 1))
    (heq : A ^ p + B ^ q = C ^ 4) : 11 ≤ C := by
  by_contra hlt
  have hC79 : C = 7 ∨ C = 9 := by omega
  rcases hC79 with rfl | rfl
  · have hAplusB : (A + B) % 3 = 1 := by
      rcases hmod3 with ⟨h3, _⟩ | ⟨_, h1⟩
      · exact absurd h3 (by decide)
      · exact h1
    rcases hpar with ⟨h2A, hB16⟩ | ⟨h2B, hA16⟩
    · rcases (by omega : B = 1 ∨ 17 ≤ B) with rfl | hB17
      · have hA6 : 6 ≤ A := by omega
        have hAp : 6 ^ 5 ≤ A ^ p :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 6) hp5) (Nat.pow_le_pow_left hA6 p)
        exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 17 ^ 7 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hq7) (Nat.pow_le_pow_left hB17 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
    · rcases (by omega : B = 2 ∨ 4 ≤ B) with rfl | hB4
      · have hA17 : 17 ≤ A := by omega
        have hAp : 17 ^ 5 ≤ A ^ p :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hp5) (Nat.pow_le_pow_left hA17 p)
        exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 4 ^ 7 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) hq7) (Nat.pow_le_pow_left hB4 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
  · have hAplusB : (A + B) % 3 = 0 := by
      rcases hmod3 with ⟨_, h0⟩ | ⟨hn3, _⟩
      · exact h0
      · exact absurd (by decide : 3 ∣ 9) hn3
    rcases hpar with ⟨h2A, hB16⟩ | ⟨h2B, hA16⟩
    · rcases (by omega : B = 1 ∨ 17 ≤ B) with rfl | hB17
      · rcases (by omega : A = 2 ∨ 8 ≤ A) with rfl | hA8
        · rw [one_pow] at heq; norm_num at heq
          exact not_five_dvd_two_pow p ⟨1312, by omega⟩
        · have hAp : 8 ^ 5 ≤ A ^ p :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 8) hp5) (Nat.pow_le_pow_left hA8 p)
          exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 17 ^ 7 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hq7) (Nat.pow_le_pow_left hB17 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)
    · rcases (by omega : B = 2 ∨ 4 ≤ B) with rfl | hB4
      · rcases (by omega : A = 1 ∨ 17 ≤ A) with rfl | hA17
        · rw [one_pow] at heq; norm_num at heq
          exact not_five_dvd_two_pow q ⟨1312, by omega⟩
        · have hAp : 17 ^ 5 ≤ A ^ p :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hp5) (Nat.pow_le_pow_left hA17 p)
          exact absurd (Nat.le_trans hAp (heq ▸ Nat.le_add_right _ _)) (by decide)
      · have hBq : 4 ^ 7 ≤ B ^ q :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 4) hq7) (Nat.pow_le_pow_left hB4 q)
        exact absurd (Nat.le_trans hBq (heq ▸ Nat.le_add_left _ _)) (by decide)

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 A B C p q hA hB hC hAB hp2 hp hq2 hq hpq h35 hmod heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have ⟨hAC, hBC⟩ := pairwise_coprime_of_pow4 (by omega) (by omega) hAB heq
  have hC2 : 2 ≤ C := by
    by_contra hlt
    have hC1 : C = 1 := by omega
    have hAp : 1 ≤ A ^ p := Nat.one_le_pow p A hA
    have hBq : 1 ≤ B ^ q := Nat.one_le_pow q B hB
    rw [hC1, one_pow] at heq
    omega
  have hmod3 := mod_three_class hp_odd hq_odd heq
  by_cases hpeq : p = q
  · subst hpeq
    have hAneB : A ≠ B := by
      intro hABeq
      subst hABeq
      have hg : A = 1 := by rw [← Nat.gcd_self A, hAB.gcd_eq_one]
      subst hg
      rw [one_pow] at heq
      have hC4 : 2 ^ 4 ≤ C ^ 4 := Nat.pow_le_pow_left hC2 4
      exact absurd (heq.symm ▸ hC4) (by decide)
    rcases lt_or_gt_of_ne hAneB with hlt | hgt
    · exact solve_equal_ordered h1 hA hlt hC2 hp (by omega) hAB hAC hBC hmod3 heq
    · exact solve_equal_ordered h1 hB hgt hC2 hp (by omega) hAB.symm hBC hAC
        (by rwa [add_comm B A]) (by rw [add_comm]; exact heq)
  · have hpltq : p < q := by omega
    have hq7 : 7 ≤ q := by
      have hq4 : q ≠ 4 := fun h => by subst h; norm_num at hq
      have hq6 : q ≠ 6 := fun h => by subst h; norm_num at hq
      have hq5 : q ≠ 5 := fun h => by
        have hp4 : p ≠ 4 := fun h' => by subst h'; norm_num at hp
        exact h35 ⟨by omega, h⟩
      omega
    have hmod3_enr : (3 ∣ C ∧ (A + B) % 3 = 0 ∧ 81 ∣ A ^ p + B ^ q ∧
        (p = 3 → (A % 3 = 1 ∧ B % 9 = 8) ∨ (A % 3 = 2 ∧ B % 9 = 1))) ∨
        (¬ 3 ∣ C ∧ (A + B) % 3 = 1) := by
      rcases hmod3 with ⟨h3C, h0⟩ | ⟨hn3, h1'⟩
      · left
        refine ⟨h3C, h0, ?_, fun hp3eq => ?_⟩
        · rw [heq, show (81 : ℕ) = 3 ^ 4 by decide]; exact pow_dvd_pow_of_dvd h3C 4
        · subst hp3eq; exact mod9_lock_p3 hq hq7 hAC hBC h3C heq
      · exact Or.inr ⟨hn3, h1'⟩
    rcases hmod with ⟨h2C, h8sum⟩ | ⟨h2A, hB8⟩ | ⟨h2B, hA8⟩
    · have hAodd : A % 2 = 1 := by
        by_contra hAe
        exact (by decide : ¬ 2 ∣ 1)
          (hAC.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2C)
      have hBodd : B % 2 = 1 := by
        by_contra hBe
        exact (by decide : ¬ 2 ∣ 1)
          (hBC.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2C)
      have h8 : A % 8 + B % 8 = 8 := by
        have h0 := Nat.mod_eq_zero_of_dvd h8sum
        omega
      have h16sum : 16 ∣ A ^ p + B ^ q := by
        rw [heq, show (16 : ℕ) = 2 ^ 4 by decide]; exact pow_dvd_pow_of_dvd h2C 4
      have hC10 : 10 ≤ C :=
        elim_even_C_lt10 hC2 (by omega) hq7 hBC h2C hAodd hBodd h8 hmod3 heq
      obtain ⟨h16eq, h16ne⟩ := mod16_dichotomy hAodd hBodd
        (Nat.odd_iff.mp hp_odd) (Nat.odd_iff.mp hq_odd) h8 h16sum
      exact h2 A B C p q hA hB hC10 hp hq (by omega) hpltq hq7 hAB hAC hBC h2C hAodd hBodd
        h8 h8sum h16sum h16eq h16ne hmod3_enr heq
    · have hCodd : C % 2 = 1 := by
        by_contra hCe
        exact (by decide : ¬ 2 ∣ 1)
          (hAC.gcd_eq_one ▸ Nat.dvd_gcd h2A (Nat.dvd_of_mod_eq_zero (by omega)))
      have hC16 : C ^ 4 % 16 = 1 := odd_pow4_mod16 hCodd
      have hC7 : 7 ≤ C :=
        elim_odd_C3_C5 hA hB (by omega) (by omega) hq7 hCodd (Or.inl ⟨h2A, hB8⟩) hmod3 heq
      have hBq16 : B ^ q % 16 = B % 16 := pow_odd_mod16_of_mod8_one hB8 hq_odd
      have hparA : (32 ∣ A ^ p ∧ (p = 3 → 4 ∣ A ∧ 64 ∣ A ^ 3) ∧ B % 16 = 1 ∧ B % 32 = C ^ 4 % 32) ∨
          (p = 3 ∧ A % 4 = 2 ∧ B % 16 = 9) := by
        by_cases h32A : 32 ∣ A ^ p
        · left
          have h16A : 16 ∣ A ^ p := dvd_trans (by decide : 16 ∣ 32) h32A
          have hB16 : B % 16 = 1 := by
            have h := congrArg (· % 16) heq
            rw [hC16, Nat.add_mod, Nat.mod_eq_zero_of_dvd h16A, zero_add, Nat.mod_mod, hBq16] at h
            exact h
          have hp3_up : p = 3 → 4 ∣ A ∧ 64 ∣ A ^ 3 := fun hp3eq => by
            subst hp3eq
            have h4A : 4 ∣ A := by
              by_contra h4
              have hA2 : A % 4 = 2 := by obtain ⟨k, rfl⟩ := h2A; omega
              have hA3_16 : A ^ 3 % 16 = 8 := by
                rw [Nat.pow_mod]
                rcases (by omega : A % 16 = 2 ∨ A % 16 = 6 ∨ A % 16 = 10 ∨ A % 16 = 14) with
                  h | h | h | h <;> rw [h]
              have h0 := Nat.mod_eq_zero_of_dvd h16A
              omega
            exact ⟨h4A, by rw [show (64 : ℕ) = 4 ^ 3 by decide]; exact pow_dvd_pow_of_dvd h4A 3⟩
          exact ⟨h32A, hp3_up, hB16, mod32_of_dvd32_left hq_odd h32A hB16 heq⟩
        · right
          have hp3eq : p = 3 := by
            by_contra hne
            have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hp
            have hp5 : 5 ≤ p := by omega
            have h32 : 32 ∣ A ^ p :=
              dvd_trans (by rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact pow_dvd_pow 2 hp5)
                (pow_dvd_pow_of_dvd h2A p)
            exact h32A h32
          have hA4 : A % 4 = 2 := by
            by_contra hne
            have hA2 : A % 2 = 0 := Nat.mod_eq_zero_of_dvd h2A
            have h4A : 4 ∣ A := Nat.dvd_of_mod_eq_zero (by omega)
            have h64 : 64 ∣ A ^ p := by
              rw [hp3eq, show (64 : ℕ) = 4 ^ 3 by decide]; exact pow_dvd_pow_of_dvd h4A 3
            exact h32A (dvd_trans (by decide : 32 ∣ 64) h64)
          have hB16 : B % 16 = 9 := by
            have hA3_16 : A ^ 3 % 16 = 8 := by
              rw [Nat.pow_mod]
              rcases (by omega : A % 16 = 2 ∨ A % 16 = 6 ∨ A % 16 = 10 ∨ A % 16 = 14) with
                h | h | h | h <;> rw [h]
            have h := congrArg (· % 16) heq
            rw [hp3eq, hC16, Nat.add_mod, hA3_16, hBq16] at h
            omega
          exact ⟨hp3eq, hA4, hB16⟩
      have hC11 : 5 ≤ p → 11 ≤ C := fun hp5 => by
        have hB16 : B % 16 = 1 := by
          rcases hparA with ⟨_, _, h16, _⟩ | ⟨hp3eq, _, _⟩
          · exact h16
          · omega
        exact elim_odd_C7_C9_p5 hA hB hC7 hp5 hq7 hCodd (Or.inl ⟨h2A, hB16⟩) hmod3 heq
      exact h3 A B C p q hA hB hC7 hC11 hp hq (by omega) hpltq hq7 hAB hAC hBC hCodd hC16
        (Or.inl ⟨h2A, by omega, hB8, hparA⟩) hmod3_enr heq
    · have hCodd : C % 2 = 1 := by
        by_contra hCe
        exact (by decide : ¬ 2 ∣ 1)
          (hBC.gcd_eq_one ▸ Nat.dvd_gcd h2B (Nat.dvd_of_mod_eq_zero (by omega)))
      have hC16 : C ^ 4 % 16 = 1 := odd_pow4_mod16 hCodd
      have h128B : 128 ∣ B ^ q :=
        dvd_trans (by rw [show (128 : ℕ) = 2 ^ 7 by decide]; exact pow_dvd_pow 2 hq7)
          (pow_dvd_pow_of_dvd h2B q)
      have h32B : 32 ∣ B ^ q := dvd_trans (by decide : 32 ∣ 128) h128B
      have h16B : 16 ∣ B ^ q := dvd_trans (by decide : 16 ∣ 32) h32B
      have hA16 : A % 16 = 1 := by
        have h := congrArg (· % 16) heq
        rw [hC16, Nat.add_mod, Nat.mod_eq_zero_of_dvd h16B, add_zero, Nat.mod_mod,
          pow_odd_mod16_of_mod8_one hA8 hp_odd] at h
        exact h
      have hA32 : A % 32 = C ^ 4 % 32 := mod32_of_dvd32_right hp_odd h32B hA16 heq
      have hC7 : 7 ≤ C :=
        elim_odd_C3_C5 hA hB (by omega) (by omega) hq7 hCodd (Or.inr ⟨h2B, hA16⟩) hmod3 heq
      have hC11 : 5 ≤ p → 11 ≤ C := fun hp5 =>
        elim_odd_C7_C9_p5 hA hB hC7 hp5 hq7 hCodd (Or.inr ⟨h2B, hA16⟩) hmod3 heq
      exact h3 A B C p q hA hB hC7 hC11 hp hq (by omega) hpltq hq7 hAB hAC hBC hCodd hC16
        (Or.inr ⟨h2B, by omega, hA8, h128B, hA16, hA32⟩) hmod3_enr heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1
