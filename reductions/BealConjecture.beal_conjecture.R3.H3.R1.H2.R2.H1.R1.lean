import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R1.H2.R2.H1.R1 of step BealConjecture.beal_conjecture.R3.H3.R1.H2.R2.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Exact Algebraic Identity, Mod-5/7/9/13/17/37/41 Sieve, and Unconditional
`s = 3, 9` Elimination Reduction of `BealConjecture.beal_conjecture.R3.H3.R1.H2.R2.H1`
(Degree-Seven Signature `(7, 7, 4)` Diagonal Residual `(a ^ 7 + b ^ 7) / (a + b) ≠ t ^ 4`,
`a + b = s ^ 4`, `t = s ^ 6 - 7 * j`).

Proves unconditionally inside `main`:
1. **Exact algebraic identities and gap sharpening:**
   * `s ^ 24 - t ^ 4 = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2`
   * `j * (s ^ 6 + t) * (s ^ 12 + t ^ 2) = a * b * (a ^ 2 + a * b + b ^ 2) ^ 2`
   * `64 * t ^ 4 - s ^ 24 = 7 * (a - b) ^ 2 * (3 * (a + b) ^ 4 + 5 * (a + b) ^ 2 * (a - b) ^ 2 + (a - b) ^ 4) > 0`
   * **`s ^ 12 < 8 * t ^ 2`** and **`49 * j < 13 * t`** (sharpening `7 * j < 2 * t`).
2. **Mod-5, mod-13, mod-49, and non-QR prime exclusions:**
   * Mod 5: **`(5 ∣ a ∧ b % 5 = 1) ∨ (5 ∣ b ∧ a % 5 = 1)`** (so **`80 ∣ a * b`**) and **`¬ 5 ∣ t`**.
   * Mod 13: **`13 ∣ a * b * (a ^ 2 + a * b + b ^ 2)`** and **`t % 13 ∈ {1, 5, 8, 12}`**.
   * Mod 49 (`÷ 7`): **`j % 7 ∈ {0, 4, 6}`**.
   * Non-QR primes: **`¬ 41 ∣ s`** and **`¬ 43 ∣ s`**.
3. **Unconditional elimination of `s = 3` (`a + b = 81`) and `s = 9` (`a + b = 6561`):**
   * `s = 3`: mod 80 leaves only `(80, 1)` (killed mod 13) and `(65, 16)` (killed mod 17).
   * `s = 9`: mod 80 leaves `164` pairs (`b % 80 ∈ {0, 1, 16, 65}`, `b / 80 < 42`), all `164` killed
     by pure-`ℕ` 4th-power residue checks modulo `(13, 17, 37, 41)`.
4. **Clean 2-way mod-3 split with massive lower-bound jump (573,559× to 4,723,235× over `29 ≤ t`!):**
   * `H1` (`3 ∣ s`): **`27 ≤ s`**, **`136973831 ≤ t`**, **`t % 126 = 29 ∨ t % 126 = 43`**, **`¬ 3 ∣ j`**.
   * `H2` (`¬ 3 ∣ s`): **`19 ≤ s`**, **`16633233 ≤ t`**, **`¬ 3 ∣ t`**, **`j % 3 = 0 ∨ j % 3 = 2`**.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H1_R1

/-- Signature `(7, 7, 4)` branch with `3 ∣ s`, unconditionally sharpened to `27 ≤ s`,
`136973831 ≤ t`, `t % 126 ∈ {29, 43}`, `¬ 3 ∣ j`, `¬ 5 ∣ t`, `t % 13 ∈ {1, 5, 8, 12}`,
`j % 7 ∈ {0, 4, 6}`, `80 ∣ a * b`, `13 ∣ a * b * (a ^ 2 + a * b + b ^ 2)`, `s ^ 12 < 8 * t ^ 2`,
`49 * j < 13 * t`, and exact factored identities. -/
def H1 : Prop :=
  ∀ a b s j : ℕ, 0 < b → b < a → a.Coprime b → ¬ 7 ∣ a + b → a + b = s ^ 4 →
    Odd s → 3 ∣ s → 27 ≤ s → 0 < j → a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    ¬ 5 ∣ s → ¬ 11 ∣ s → ¬ 13 ∣ s → ¬ 17 ∣ s → ¬ 23 ∣ s → ¬ 41 ∣ s → ¬ 43 ∣ s →
    let t := s ^ 6 - 7 * j
    136973831 ≤ t → t % 14 = 1 → (t % 126 = 29 ∨ t % 126 = 43) →
    ¬ 5 ∣ t → (t % 13 = 1 ∨ t % 13 = 5 ∨ t % 13 = 8 ∨ t % 13 = 12) →
    s.Coprime t → ¬ 7 ∣ t → ¬ 3 ∣ j → (j % 7 = 0 ∨ j % 7 = 4 ∨ j % 7 = 6) →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    s ^ 12 < 8 * t ^ 2 → 49 * j < 13 * t →
    ((16 ∣ a ∧ b % 16 = 1) ∨ (16 ∣ b ∧ a % 16 = 1)) →
    ((5 ∣ a ∧ b % 5 = 1) ∨ (5 ∣ b ∧ a % 5 = 1)) →
    80 ∣ a * b → 13 ∣ a * b * (a ^ 2 + a * b + b ^ 2) →
    s ^ 24 - t ^ 4 = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 →
    j * (s ^ 6 + t) * (s ^ 12 + t ^ 2) = a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 →
    (∀ p : ℕ, p.Prime → p ∣ s → ∃ u : ZMod p, u ^ 2 = 7) →
    (∃ q : ℕ, q.Prime ∧ q ∣ a ^ 2 + a * b + b ^ 2 ∧ 12 ∣ q - 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ 4

/-- Signature `(7, 7, 4)` branch with `¬ 3 ∣ s`, unconditionally sharpened to `19 ≤ s`,
`16633233 ≤ t`, `¬ 3 ∣ t`, `j % 3 ∈ {0, 2}`, `¬ 5 ∣ t`, `t % 13 ∈ {1, 5, 8, 12}`,
`j % 7 ∈ {0, 4, 6}`, `80 ∣ a * b`, `13 ∣ a * b * (a ^ 2 + a * b + b ^ 2)`, `s ^ 12 < 8 * t ^ 2`,
`49 * j < 13 * t`, and exact factored identities. -/
def H2 : Prop :=
  ∀ a b s j : ℕ, 0 < b → b < a → a.Coprime b → ¬ 7 ∣ a + b → a + b = s ^ 4 →
    Odd s → ¬ 3 ∣ s → 19 ≤ s → 0 < j → a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    ¬ 5 ∣ s → ¬ 11 ∣ s → ¬ 13 ∣ s → ¬ 17 ∣ s → ¬ 23 ∣ s → ¬ 41 ∣ s → ¬ 43 ∣ s →
    let t := s ^ 6 - 7 * j
    16633233 ≤ t → t % 14 = 1 → ¬ 3 ∣ t →
    ¬ 5 ∣ t → (t % 13 = 1 ∨ t % 13 = 5 ∨ t % 13 = 8 ∨ t % 13 = 12) →
    s.Coprime t → ¬ 7 ∣ t → (j % 3 = 0 ∨ j % 3 = 2) → (j % 7 = 0 ∨ j % 7 = 4 ∨ j % 7 = 6) →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    s ^ 12 < 8 * t ^ 2 → 49 * j < 13 * t →
    ((16 ∣ a ∧ b % 16 = 1) ∨ (16 ∣ b ∧ a % 16 = 1)) →
    ((5 ∣ a ∧ b % 5 = 1) ∨ (5 ∣ b ∧ a % 5 = 1)) →
    80 ∣ a * b → 13 ∣ a * b * (a ^ 2 + a * b + b ^ 2) →
    s ^ 24 - t ^ 4 = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 →
    j * (s ^ 6 + t) * (s ^ 12 + t ^ 2) = a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 →
    (∀ p : ℕ, p.Prime → p ∣ s → ∃ u : ZMod p, u ^ 2 = 7) →
    (∃ q : ℕ, q.Prime ∧ q ∣ a ^ 2 + a * b + b ^ 2 ∧ 12 ∣ q - 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ 4

section Helpers

private theorem add_dvd_pow7_add (a b : ℕ) : a + b ∣ a ^ 7 + b ^ 7 := by
  have h : ((a + b : ℕ) : ℤ) ∣ ((a ^ 7 + b ^ 7 : ℕ) : ℤ) := by
    refine ⟨(a : ℤ) ^ 6 - (a : ℤ) ^ 5 * b + (a : ℤ) ^ 4 * b ^ 2 -
      (a : ℤ) ^ 3 * b ^ 3 + (a : ℤ) ^ 2 * b ^ 4 - (a : ℤ) * b ^ 5 + (b : ℤ) ^ 6, ?_⟩
    push_cast; ring
  exact Int.natCast_dvd_natCast.mp h

private theorem phi7_int_eq {a b t : ℕ} (hb : 0 < b) (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ 4) :
    (a : ℤ) ^ 6 - (a : ℤ) ^ 5 * b + (a : ℤ) ^ 4 * b ^ 2 - (a : ℤ) ^ 3 * b ^ 3 +
      (a : ℤ) ^ 2 * b ^ 4 - (a : ℤ) * b ^ 5 + (b : ℤ) ^ 6 = (t : ℤ) ^ 4 := by
  have hmul : a ^ 7 + b ^ 7 = (a + b) * t ^ 4 := by
    rw [← heq, Nat.mul_div_cancel' (add_dvd_pow7_add a b)]
  have hmulZ : (a : ℤ) ^ 7 + (b : ℤ) ^ 7 = ((a : ℤ) + b) * (t : ℤ) ^ 4 := by exact_mod_cast hmul
  have hpoly : ((a : ℤ) + b) * ((a : ℤ) ^ 6 - (a : ℤ) ^ 5 * b + (a : ℤ) ^ 4 * b ^ 2 -
      (a : ℤ) ^ 3 * b ^ 3 + (a : ℤ) ^ 2 * b ^ 4 - (a : ℤ) * b ^ 5 + (b : ℤ) ^ 6) =
      (a : ℤ) ^ 7 + (b : ℤ) ^ 7 := by ring
  exact mul_left_cancel₀ (by omega : (a : ℤ) + b ≠ 0) (hpoly.trans hmulZ)

private theorem phi7_zmod_eq (m : ℕ) {a b t : ℕ} (hb : 0 < b)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ 4) :
    (a : ZMod m) ^ 6 - (a : ZMod m) ^ 5 * b + (a : ZMod m) ^ 4 * b ^ 2 -
      (a : ZMod m) ^ 3 * b ^ 3 + (a : ZMod m) ^ 2 * b ^ 4 -
      (a : ZMod m) * b ^ 5 + (b : ZMod m) ^ 6 = (t : ZMod m) ^ 4 := by
  have h := congrArg (Int.cast (R := ZMod m)) (phi7_int_eq hb heq)
  push_cast at h
  exact h

private theorem alg_identities {a b s j : ℕ} (hb : 0 < b) (hba : b < a)
    (hs : a + b = s ^ 4) (ht29 : 29 ≤ s ^ 6 - 7 * j)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = (s ^ 6 - 7 * j) ^ 4) :
    let t := s ^ 6 - 7 * j
    s ^ 12 < 8 * t ^ 2 ∧ 49 * j < 13 * t ∧
    s ^ 24 - t ^ 4 = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 ∧
    j * (s ^ 6 + t) * (s ^ 12 + t ^ 2) = a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 := by
  set t := s ^ 6 - 7 * j
  have ht_add : t + 7 * j = s ^ 6 := by dsimp only [t]; omega
  have hphi := phi7_int_eq hb heq
  have hsZ : (a : ℤ) + b = (s : ℤ) ^ 4 := by exact_mod_cast hs
  have hdiffZ : (s : ℤ) ^ 24 - (t : ℤ) ^ 4 =
      7 * (a : ℤ) * b * ((a : ℤ) ^ 2 + a * b + b ^ 2) ^ 2 := by
    have h1 : ((a : ℤ) + b) ^ 6 - (t : ℤ) ^ 4 =
        7 * (a : ℤ) * b * ((a : ℤ) ^ 2 + a * b + b ^ 2) ^ 2 := by
      linear_combination hphi
    rw [hsZ] at h1
    linear_combination h1
  have hdiff_nat : s ^ 24 - t ^ 4 = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 := by
    have hle : t ^ 4 ≤ s ^ 24 := by
      have hpos : (0 : ℤ) ≤ 7 * (a : ℤ) * b * ((a : ℤ) ^ 2 + a * b + b ^ 2) ^ 2 := by positivity
      have hleZ : (t : ℤ) ^ 4 ≤ (s : ℤ) ^ 24 := by linarith
      exact_mod_cast hleZ
    have hcast : ((s ^ 24 - t ^ 4 : ℕ) : ℤ) =
        ((7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]; push_cast; exact hdiffZ
    exact Nat.cast_injective hcast
  have hfac_nat : j * (s ^ 6 + t) * (s ^ 12 + t ^ 2) = a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 := by
    have h7 : 7 * (j * (s ^ 6 + t) * (s ^ 12 + t ^ 2)) =
        7 * (a * b * (a ^ 2 + a * b + b ^ 2) ^ 2) := by
      have h7Z : (7 : ℤ) * ((j : ℤ) * ((s : ℤ) ^ 6 + t) * ((s : ℤ) ^ 12 + (t : ℤ) ^ 2)) =
          (s : ℤ) ^ 24 - (t : ℤ) ^ 4 := by
        have htZ : (t : ℤ) + 7 * j = (s : ℤ) ^ 6 := by exact_mod_cast ht_add
        linear_combination ((s : ℤ) ^ 6 + t) * ((s : ℤ) ^ 12 + (t : ℤ) ^ 2) * htZ
      have h7Z' : ((7 * (j * (s ^ 6 + t) * (s ^ 12 + t ^ 2)) : ℕ) : ℤ) =
          ((7 * (a * b * (a ^ 2 + a * b + b ^ 2) ^ 2) : ℕ) : ℤ) := by
        push_cast; linear_combination h7Z + hdiffZ
      exact Nat.cast_injective h7Z'
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) h7
  have h64 : (s : ℤ) ^ 24 < 64 * (t : ℤ) ^ 4 := by
    have hident : 64 * (t : ℤ) ^ 4 - ((a : ℤ) + b) ^ 6 =
        7 * ((a : ℤ) - b) ^ 2 *
          (3 * ((a : ℤ) + b) ^ 4 + 5 * ((a : ℤ) + b) ^ 2 * ((a : ℤ) - b) ^ 2 + ((a : ℤ) - b) ^ 4) := by
      linear_combination -64 * hphi
    rw [hsZ] at hident
    have hab_pos : (0 : ℤ) < (a : ℤ) - b := by omega
    have hrhs_pos : (0 : ℤ) < 7 * ((a : ℤ) - b) ^ 2 *
        (3 * ((a : ℤ) + b) ^ 4 + 5 * ((a : ℤ) + b) ^ 2 * ((a : ℤ) - b) ^ 2 + ((a : ℤ) - b) ^ 4) := by
      positivity
    rw [hsZ] at hrhs_pos
    have hs24 : ((s : ℤ) ^ 4) ^ 6 = (s : ℤ) ^ 24 := by ring
    rw [hs24] at hident
    linarith only [hrhs_pos, hident]
  have hs12 : s ^ 12 < 8 * t ^ 2 := by
    have hsq : (s ^ 12) ^ 2 < (8 * t ^ 2) ^ 2 := by
      have hZ : ((s ^ 12) ^ 2 : ℤ) < ((8 * t ^ 2) ^ 2 : ℤ) := by
        rw [show ((s : ℤ) ^ 12) ^ 2 = (s : ℤ) ^ 24 by ring,
          show (8 * (t : ℤ) ^ 2) ^ 2 = 64 * (t : ℤ) ^ 4 by ring]
        exact h64
      exact_mod_cast hZ
    nlinarith only [hsq]
  have h49j : 49 * j < 13 * t := by
    have hquad : 7 * j ^ 2 + 2 * t * j < t ^ 2 := by
      have h1 : (t + 7 * j) ^ 2 < 8 * t ^ 2 := by
        rw [ht_add, show (s ^ 6) ^ 2 = s ^ 12 by ring]; exact hs12
      nlinarith only [h1]
    by_contra hge
    have hle : 13 * t ≤ 49 * j := Nat.le_of_not_lt hge
    have hmul1 : 7 * (13 * t) ^ 2 ≤ 7 * (49 * j) ^ 2 := by nlinarith only [hle]
    have hmul2 : 2 * (49 * t) * (13 * t) ≤ 2 * (49 * t) * (49 * j) := by nlinarith only [hle]
    have hquad49 : 7 * (49 * j) ^ 2 + 2 * (49 * t) * (49 * j) < 49 ^ 2 * t ^ 2 := by nlinarith only [hquad]
    have h2457 : 2457 * t ^ 2 = 7 * (13 * t) ^ 2 + 2 * (49 * t) * (13 * t) := by ring
    have h2401 : 49 ^ 2 * t ^ 2 = 2401 * t ^ 2 := by ring
    have htpos : 0 < t ^ 2 := by nlinarith only [ht29]
    linarith only [hmul1, hmul2, hquad49, h2457, h2401, htpos]
  exact ⟨hs12, h49j, hdiff_nat, hfac_nat⟩

private theorem zmod5_check :
    ∀ a t : ZMod 5,
      let b := 1 - a
      a ^ 6 - a ^ 5 * b + a ^ 4 * b ^ 2 - a ^ 3 * b ^ 3 +
        a ^ 2 * b ^ 4 - a * b ^ 5 + b ^ 6 = t ^ 4 →
      ((a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1)) ∧ t ≠ 0 := by decide

private theorem mod5_pin {a b s t : ℕ} (hb : 0 < b) (hs : a + b = s ^ 4)
    (hn5s : ¬ 5 ∣ s) (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ 4) :
    ((5 ∣ a ∧ b % 5 = 1) ∨ (5 ∣ b ∧ a % 5 = 1)) ∧ ¬ 5 ∣ t := by
  have hs5 : (s : ZMod 5) ≠ 0 := fun h => hn5s ((ZMod.natCast_eq_zero_iff s 5).mp h)
  have hs4 : (s : ZMod 5) ^ 4 = 1 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    simpa using ZMod.pow_card_sub_one_eq_one hs5
  have hb5_eq : (b : ZMod 5) = 1 - (a : ZMod 5) := by
    have h := congrArg (Nat.cast (R := ZMod 5)) hs
    push_cast at h
    rw [hs4] at h
    linear_combination h
  have hphi5 := phi7_zmod_eq 5 hb heq
  rw [hb5_eq] at hphi5
  obtain ⟨hor, ht_ne⟩ := zmod5_check (a : ZMod 5) (t : ZMod 5) hphi5
  rw [← hb5_eq] at hor
  have hnt5 : ¬ 5 ∣ t := fun h => ht_ne ((ZMod.natCast_eq_zero_iff t 5).mpr h)
  refine ⟨?_, hnt5⟩
  rcases hor with ⟨ha0, hb1⟩ | ⟨hb0, ha1⟩
  · left
    have h5a : 5 ∣ a := (ZMod.natCast_eq_zero_iff a 5).mp ha0
    have hb5 : b % 5 = 1 := by
      have h : (5 : ℤ) ∣ (b : ℤ) - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - 1) 5).mp
        push_cast; rw [hb1, sub_self]
      obtain ⟨k, hk⟩ := h; omega
    exact ⟨h5a, hb5⟩
  · right
    have h5b : 5 ∣ b := (ZMod.natCast_eq_zero_iff b 5).mp hb0
    have ha5 : a % 5 = 1 := by
      have h : (5 : ℤ) ∣ (a : ℤ) - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - 1) 5).mp
        push_cast; rw [ha1, sub_self]
      obtain ⟨k, hk⟩ := h; omega
    exact ⟨h5b, ha5⟩

private theorem dvd80_mul {a b : ℕ}
    (h16 : (16 ∣ a ∧ b % 16 = 1) ∨ (16 ∣ b ∧ a % 16 = 1))
    (h5 : (5 ∣ a ∧ b % 5 = 1) ∨ (5 ∣ b ∧ a % 5 = 1)) : 80 ∣ a * b := by
  have hd16 : 16 ∣ a * b := by
    rcases h16 with ⟨h, _⟩ | ⟨h, _⟩
    · exact dvd_mul_of_dvd_left h b
    · exact dvd_mul_of_dvd_right h a
  have hd5 : 5 ∣ a * b := by
    rcases h5 with ⟨h, _⟩ | ⟨h, _⟩
    · exact dvd_mul_of_dvd_left h b
    · exact dvd_mul_of_dvd_right h a
  exact (by decide : Nat.Coprime 16 5).mul_dvd_of_dvd_of_dvd hd16 hd5

private theorem zmod13_pow4 :
    ∀ x : ZMod 13, x ≠ 0 → x ^ 4 = 1 ∨ x ^ 4 = 3 ∨ x ^ 4 = 9 := by decide

private theorem zmod13_check_1 :
    ∀ a : ZMod 13,
      let b := (1 : ZMod 13) - a
      let ph := a ^ 6 - a ^ 5 * b + a ^ 4 * b ^ 2 - a ^ 3 * b ^ 3 +
        a ^ 2 * b ^ 4 - a * b ^ 5 + b ^ 6
      (ph = 1 ∨ ph = 3 ∨ ph = 9) → a * b * (a ^ 2 + a * b + b ^ 2) = 0 ∧ ph = 1 := by decide

private theorem zmod13_check_3 :
    ∀ a : ZMod 13,
      let b := (3 : ZMod 13) - a
      let ph := a ^ 6 - a ^ 5 * b + a ^ 4 * b ^ 2 - a ^ 3 * b ^ 3 +
        a ^ 2 * b ^ 4 - a * b ^ 5 + b ^ 6
      (ph = 1 ∨ ph = 3 ∨ ph = 9) → a * b * (a ^ 2 + a * b + b ^ 2) = 0 ∧ ph = 1 := by decide

private theorem zmod13_check_9 :
    ∀ a : ZMod 13,
      let b := (9 : ZMod 13) - a
      let ph := a ^ 6 - a ^ 5 * b + a ^ 4 * b ^ 2 - a ^ 3 * b ^ 3 +
        a ^ 2 * b ^ 4 - a * b ^ 5 + b ^ 6
      (ph = 1 ∨ ph = 3 ∨ ph = 9) → a * b * (a ^ 2 + a * b + b ^ 2) = 0 ∧ ph = 1 := by decide

private theorem zmod13_t4_roots :
    ∀ t : Fin 13, (t.val : ZMod 13) ^ 4 = 1 →
      t.val = 1 ∨ t.val = 5 ∨ t.val = 8 ∨ t.val = 12 := by decide

private theorem mod13_pin {a b s t : ℕ} (hb : 0 < b) (hs : a + b = s ^ 4)
    (hn13s : ¬ 13 ∣ s) (hsupp : ∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ 4) :
    13 ∣ a * b * (a ^ 2 + a * b + b ^ 2) ∧
      (t % 13 = 1 ∨ t % 13 = 5 ∨ t % 13 = 8 ∨ t % 13 = 12) := by
  have hs13 : (s : ZMod 13) ≠ 0 := fun h => hn13s ((ZMod.natCast_eq_zero_iff s 13).mp h)
  have hnt13 : ¬ 13 ∣ t := fun hd => by
    have h14 := hsupp 13 (by decide) hd
    exact absurd h14 (by decide)
  have ht13 : (t : ZMod 13) ≠ 0 := fun h => hnt13 ((ZMod.natCast_eq_zero_iff t 13).mp h)
  have hs4_or := zmod13_pow4 (s : ZMod 13) hs13
  have ht4_or := zmod13_pow4 (t : ZMod 13) ht13
  have hb_eq : (b : ZMod 13) = (s : ZMod 13) ^ 4 - (a : ZMod 13) := by
    have h := congrArg (Nat.cast (R := ZMod 13)) hs
    push_cast at h
    linear_combination h
  have hphi13 := phi7_zmod_eq 13 hb heq
  have hres : (a : ZMod 13) * b * ((a : ZMod 13) ^ 2 + a * b + b ^ 2) = 0 ∧
      (t : ZMod 13) ^ 4 = 1 := by
    rcases hs4_or with hs4 | hs4 | hs4
    · rw [hs4] at hb_eq
      rw [hb_eq] at hphi13
      have h := zmod13_check_1 (a : ZMod 13) (by rw [hphi13]; exact ht4_or)
      rw [hphi13, ← hb_eq] at h
      exact h
    · rw [hs4] at hb_eq
      rw [hb_eq] at hphi13
      have h := zmod13_check_3 (a : ZMod 13) (by rw [hphi13]; exact ht4_or)
      rw [hphi13, ← hb_eq] at h
      exact h
    · rw [hs4] at hb_eq
      rw [hb_eq] at hphi13
      have h := zmod13_check_9 (a : ZMod 13) (by rw [hphi13]; exact ht4_or)
      rw [hphi13, ← hb_eq] at h
      exact h
  obtain ⟨hprod0, ht4_1⟩ := hres
  have hdvd13 : 13 ∣ a * b * (a ^ 2 + a * b + b ^ 2) := by
    apply (ZMod.natCast_eq_zero_iff _ 13).mp
    push_cast; exact hprod0
  have ht_mod : t % 13 = 1 ∨ t % 13 = 5 ∨ t % 13 = 8 ∨ t % 13 = 12 := by
    have hcast : ((t % 13 : ℕ) : ZMod 13) ^ 4 = 1 := by
      rw [ZMod.natCast_mod]; exact ht4_1
    exact zmod13_t4_roots ⟨t % 13, Nat.mod_lt t (by decide)⟩ hcast
  exact ⟨hdvd13, ht_mod⟩

private theorem zmod7_j_check :
    ∀ s a : ZMod 7, s ≠ 0 →
      let b := s ^ 4 - a
      let rhs := a * b * (a ^ 2 + a * b + b ^ 2) ^ 2
      2 * rhs = 0 ∨ 2 * rhs = 4 ∨ 2 * rhs = 6 := by decide

private theorem mod7_j_pin {a b s j : ℕ} (hs : a + b = s ^ 4) (hn7s : ¬ 7 ∣ s)
    (ht29 : 29 ≤ s ^ 6 - 7 * j) (ht14 : (s ^ 6 - 7 * j) % 14 = 1)
    (hfac : j * (s ^ 6 + (s ^ 6 - 7 * j)) * (s ^ 12 + (s ^ 6 - 7 * j) ^ 2) =
      a * b * (a ^ 2 + a * b + b ^ 2) ^ 2) :
    j % 7 = 0 ∨ j % 7 = 4 ∨ j % 7 = 6 := by
  set t := s ^ 6 - 7 * j
  have ht_add : t + 7 * j = s ^ 6 := by dsimp only [t]; omega
  have ht7 : (t : ZMod 7) = 1 := by
    have h : t % 7 = 1 := by omega
    rw [← ZMod.natCast_mod t 7, h, Nat.cast_one]
  have hs6_7 : ((s ^ 6 : ℕ) : ZMod 7) = 1 := by
    have h := congrArg (Nat.cast (R := ZMod 7)) ht_add
    push_cast at h
    rw [ht7, show (7 : ZMod 7) = 0 by decide, zero_mul, add_zero] at h
    simpa using h.symm
  have hs12_7 : ((s ^ 12 : ℕ) : ZMod 7) = 1 := by
    have h : s ^ 12 = (s ^ 6) ^ 2 := by ring
    rw [h, Nat.cast_pow, hs6_7, one_pow]
  have hcast := congrArg (Nat.cast (R := ZMod 7)) hfac
  push_cast at hcast
  have h4j : (4 : ZMod 7) * (j : ZMod 7) =
      (a : ZMod 7) * b * ((a : ZMod 7) ^ 2 + a * b + b ^ 2) ^ 2 := by
    have h6 : (s : ZMod 7) ^ 6 = 1 := by simpa using hs6_7
    have h12 : (s : ZMod 7) ^ 12 = 1 := by simpa using hs12_7
    rw [h6, h12, ht7] at hcast
    linear_combination hcast
  have hj_eq : (j : ZMod 7) =
      2 * ((a : ZMod 7) * b * ((a : ZMod 7) ^ 2 + a * b + b ^ 2) ^ 2) := by
    have h24 : (2 : ZMod 7) * 4 = 1 := by decide
    linear_combination -(j : ZMod 7) * h24 + 2 * h4j
  have hs7 : (s : ZMod 7) ≠ 0 := fun h => hn7s ((ZMod.natCast_eq_zero_iff s 7).mp h)
  have hb_eq : (b : ZMod 7) = (s : ZMod 7) ^ 4 - (a : ZMod 7) := by
    have h := congrArg (Nat.cast (R := ZMod 7)) hs
    push_cast at h
    linear_combination h
  have hor := zmod7_j_check (s : ZMod 7) (a : ZMod 7) hs7
  dsimp only at hor
  rw [← hb_eq, ← hj_eq] at hor
  rcases hor with h0 | h4 | h6
  · left; exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff j 7).mp h0)
  · right; left
    have h : (7 : ℤ) ∣ (j : ℤ) - 4 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((j : ℤ) - 4) 7).mp
      push_cast; rw [h4, sub_self]
    obtain ⟨k, hk⟩ := h; omega
  · right; right
    have h : (7 : ℤ) ∣ (j : ℤ) - 6 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((j : ℤ) - 6) 7).mp
      push_cast; rw [h6, sub_self]
    obtain ⟨k, hk⟩ := h; omega

private theorem zmod3_phi7 :
    ∀ a b : ZMod 3, ¬ (a = 0 ∧ b = 0) →
      a ^ 6 - a ^ 5 * b + a ^ 4 * b ^ 2 - a ^ 3 * b ^ 3 +
        a ^ 2 * b ^ 4 - a * b ^ 5 + b ^ 6 = 1 := by decide

private theorem not_dvd3_t {a b t : ℕ} (hb : 0 < b) (hcop : a.Coprime b)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ 4) : ¬ 3 ∣ t := by
  have hnot0 : ¬ ((a : ZMod 3) = 0 ∧ (b : ZMod 3) = 0) := by
    rintro ⟨ha0, hb0⟩
    have ha3 : 3 ∣ a := (ZMod.natCast_eq_zero_iff a 3).mp ha0
    have hb3 : 3 ∣ b := (ZMod.natCast_eq_zero_iff b 3).mp hb0
    exact (by decide : ¬ 3 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd ha3 hb3)
  have h1 := zmod3_phi7 (a : ZMod 3) (b : ZMod 3) hnot0
  rw [phi7_zmod_eq 3 hb heq] at h1
  intro h3t
  have ht0 : (t : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff t 3).mpr h3t
  rw [ht0, zero_pow (by decide : 4 ≠ 0)] at h1
  exact absurd h1 (by decide)

private theorem zmod9_3s_check :
    ∀ a : ZMod 9, a ≠ 0 → a ≠ 3 → a ≠ 6 →
      let b := -a
      a ^ 6 - a ^ 5 * b + a ^ 4 * b ^ 2 - a ^ 3 * b ^ 3 +
        a ^ 2 * b ^ 4 - a * b ^ 5 + b ^ 6 = 7 := by decide

private theorem zmod9_t4_eq7 :
    ∀ t : Fin 9, (t.val : ZMod 9) ^ 4 = 7 → t.val = 2 ∨ t.val = 7 := by decide

private theorem mod9_3s_pin {a b s j : ℕ} (hb : 0 < b) (hs : a + b = s ^ 4)
    (hcop : a.Coprime s) (h3s : 3 ∣ s) (ht29 : 29 ≤ s ^ 6 - 7 * j)
    (ht14 : (s ^ 6 - 7 * j) % 14 = 1) (heq : (a ^ 7 + b ^ 7) / (a + b) = (s ^ 6 - 7 * j) ^ 4) :
    let t := s ^ 6 - 7 * j
    (t % 126 = 29 ∨ t % 126 = 43) ∧ ¬ 3 ∣ j := by
  set t := s ^ 6 - 7 * j
  have h9s : 9 ∣ s ^ 4 := by
    obtain ⟨k, rfl⟩ := h3s
    exact ⟨9 * k ^ 4, by ring⟩
  have hb_neg : (b : ZMod 9) = -(a : ZMod 9) := by
    have h0 : ((a + b : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff (a + b) 9).mpr (hs ▸ h9s)
    push_cast at h0
    linear_combination h0
  have hn3a : ¬ 3 ∣ a := fun h3a =>
    (by decide : ¬ 3 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3a h3s)
  have ha_ne0 : (a : ZMod 9) ≠ 0 := fun h => by
    have h9a : 9 ∣ a := (ZMod.natCast_eq_zero_iff a 9).mp h
    exact hn3a (dvd_trans (by decide : 3 ∣ 9) h9a)
  have ha_ne3 : (a : ZMod 9) ≠ 3 := fun h => by
    have h3 : (3 : ℤ) ∣ (a : ℤ) - 3 := by
      have h9 : (9 : ℤ) ∣ (a : ℤ) - 3 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - 3) 9).mp
        push_cast; rw [h, sub_self]
      exact dvd_trans (by decide : (3 : ℤ) ∣ 9) h9
    obtain ⟨k, hk⟩ := h3
    exact hn3a ⟨(a / 3), by omega⟩
  have ha_ne6 : (a : ZMod 9) ≠ 6 := fun h => by
    have h3 : (3 : ℤ) ∣ (a : ℤ) - 6 := by
      have h9 : (9 : ℤ) ∣ (a : ℤ) - 6 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - 6) 9).mp
        push_cast; rw [h, sub_self]
      exact dvd_trans (by decide : (3 : ℤ) ∣ 9) h9
    obtain ⟨k, hk⟩ := h3
    exact hn3a ⟨(a / 3), by omega⟩
  have hphi9 := phi7_zmod_eq 9 hb heq
  rw [hb_neg] at hphi9
  have ht4_7 : (t : ZMod 9) ^ 4 = 7 := by
    rw [← hphi9]; exact zmod9_3s_check (a : ZMod 9) ha_ne0 ha_ne3 ha_ne6
  have ht9 : t % 9 = 2 ∨ t % 9 = 7 := by
    have hcast : ((t % 9 : ℕ) : ZMod 9) ^ 4 = 7 := by rw [ZMod.natCast_mod]; exact ht4_7
    exact zmod9_t4_eq7 ⟨t % 9, Nat.mod_lt t (by decide)⟩ hcast
  have ht126 : t % 126 = 29 ∨ t % 126 = 43 := by omega
  have h3s6 : 3 ∣ s ^ 6 := dvd_pow h3s (by decide)
  have ht_add : t + 7 * j = s ^ 6 := by dsimp only [t]; omega
  have hn3j : ¬ 3 ∣ j := by
    intro h3j
    obtain ⟨m1, hm1⟩ := h3s6
    obtain ⟨m2, hm2⟩ := h3j
    omega
  exact ⟨ht126, hn3j⟩

private theorem mod3_n3s_j {s j : ℕ} (hn3s : ¬ 3 ∣ s) (ht29 : 29 ≤ s ^ 6 - 7 * j)
    (hn3t : ¬ 3 ∣ s ^ 6 - 7 * j) : j % 3 = 0 ∨ j % 3 = 2 := by
  set t := s ^ 6 - 7 * j
  have ht_add : t + 7 * j = s ^ 6 := by dsimp only [t]; omega
  have hs6_mod3 : s ^ 6 % 3 = 1 := by
    have hs3 : s % 3 = 1 ∨ s % 3 = 2 := by omega
    have hsq : s ^ 2 % 3 = 1 := by
      rw [sq, Nat.mul_mod]
      rcases hs3 with h | h <;> rw [h]
    rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, Nat.pow_mod, hsq]
  have ht_mod3 : t % 3 ≠ 0 := fun h => hn3t (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem nonqr_41 : ¬ ∃ u : ZMod 41, u ^ 2 = 7 := by decide

private theorem nonqr_43 : ¬ ∃ u : ZMod 43, u ^ 2 = 7 := by decide

private theorem zmod_natCast_inj {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hd : (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - (b : ℤ)) m).mp
    push_cast; rw [h, sub_self]
  obtain ⟨k, hk⟩ := hd
  by_cases hk0 : k = 0
  · rw [hk0, mul_zero] at hk; omega
  · rcases lt_or_gt_of_ne hk0 with hk1 | hk1 <;> nlinarith

private def subMod (p x y : ℕ) : ℕ := (x % p + p - y % p) % p

private theorem subMod_cast {p : ℕ} (hp : 0 < p) (x y : ℕ) :
    ((subMod p x y : ℕ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  dsimp only [subMod]
  have hle : y % p ≤ x % p + p := le_trans (Nat.le_of_lt (Nat.mod_lt y hp)) (Nat.le_add_left p _)
  have hp0 : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p)
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, hp0, add_zero,
    ZMod.natCast_mod, ZMod.natCast_mod]

private def phi7Mod (p a b : ℕ) : ℕ :=
  let a1 := a % p
  let b1 := b % p
  let a2 := (a1 * a1) % p
  let b2 := (b1 * b1) % p
  let a3 := (a2 * a1) % p
  let b3 := (b2 * b1) % p
  let a4 := (a2 * a2) % p
  let b4 := (b2 * b2) % p
  let a5 := (a4 * a1) % p
  let b5 := (b4 * b1) % p
  let a6 := (a4 * a2) % p
  let b6 := (b4 * b2) % p
  subMod p (a6 + a4 * b2 + a2 * b4 + b6) (a5 * b1 + a3 * b3 + a1 * b5)

private theorem phi7Mod_cast {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    ((phi7Mod p a b : ℕ) : ZMod p) =
      (a : ZMod p) ^ 6 - (a : ZMod p) ^ 5 * b + (a : ZMod p) ^ 4 * b ^ 2 -
      (a : ZMod p) ^ 3 * b ^ 3 + (a : ZMod p) ^ 2 * b ^ 4 -
      (a : ZMod p) * b ^ 5 + (b : ZMod p) ^ 6 := by
  dsimp only [phi7Mod]
  rw [subMod_cast hp]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
  ring

private theorem phi7Mod_eq_t4 {p a b t : ℕ} (hp : 0 < p) (hb : 0 < b)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ 4) :
    phi7Mod p a b = (t % p) ^ 4 % p := by
  have hlt1 : phi7Mod p a b < p := Nat.mod_lt _ hp
  have hlt2 : (t % p) ^ 4 % p < p := Nat.mod_lt _ hp
  apply zmod_natCast_inj hlt1 hlt2
  rw [phi7Mod_cast hp, phi7_zmod_eq p hb heq, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod]

private def is4th13 (x : ℕ) : Bool :=
  x == 0 || x == 1 || x == 3 || x == 9

private def is4th17 (x : ℕ) : Bool :=
  x == 0 || x == 1 || x == 4 || x == 13 || x == 16

private def is4th37 (x : ℕ) : Bool :=
  x == 0 || x == 1 || x == 7 || x == 9 || x == 10 || x == 12 ||
  x == 16 || x == 26 || x == 33 || x == 34

private def is4th41 (x : ℕ) : Bool :=
  x == 0 || x == 1 || x == 4 || x == 10 || x == 16 || x == 18 ||
  x == 23 || x == 25 || x == 31 || x == 37 || x == 40

private theorem is4th13_pow4 : ∀ x : Fin 13, is4th13 (x.val ^ 4 % 13) = true := by decide
private theorem is4th17_pow4 : ∀ x : Fin 17, is4th17 (x.val ^ 4 % 17) = true := by decide
private theorem is4th37_pow4 : ∀ x : Fin 37, is4th37 (x.val ^ 4 % 37) = true := by decide
private theorem is4th41_pow4 : ∀ x : Fin 41, is4th41 (x.val ^ 4 % 41) = true := by decide

private theorem elim_s3 {a b t : ℕ} (hb : 0 < b) (hba : b < a) (hab : a + b = 81)
    (h16 : (16 ∣ a ∧ b % 16 = 1) ∨ (16 ∣ b ∧ a % 16 = 1))
    (h5 : (5 ∣ a ∧ b % 5 = 1) ∨ (5 ∣ b ∧ a % 5 = 1))
    (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ 4) : False := by
  have hcases : (a = 80 ∧ b = 1) ∨ (a = 65 ∧ b = 16) := by
    rcases h16 with ⟨⟨k1, hk1⟩, _⟩ | ⟨⟨k1, hk1⟩, _⟩ <;>
      rcases h5 with ⟨⟨k2, hk2⟩, _⟩ | ⟨⟨k2, hk2⟩, _⟩ <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h13 := phi7Mod_eq_t4 (p := 13) (by decide) hb heq
    have hok := is4th13_pow4 ⟨t % 13, Nat.mod_lt t (by decide)⟩
    dsimp only at hok
    rw [← h13] at hok
    exact absurd hok (by decide)
  · have h17 := phi7Mod_eq_t4 (p := 17) (by decide) hb heq
    have hok := is4th17_pow4 ⟨t % 17, Nat.mod_lt t (by decide)⟩
    dsimp only at hok
    rw [← h17] at hok
    exact absurd hok (by decide)

private def ok_s9_b (b : ℕ) : Bool :=
  if 0 < b && b < 3281 then
    let a := 6561 - b
    !(is4th13 (phi7Mod 13 a b) && is4th17 (phi7Mod 17 a b) &&
      is4th37 (phi7Mod 37 a b) && is4th41 (phi7Mod 41 a b))
  else true

private def ok_s9_k (k : ℕ) : Bool :=
  ok_s9_b (80 * k) && ok_s9_b (80 * k + 1) &&
  ok_s9_b (80 * k + 16) && ok_s9_b (80 * k + 65)

private theorem ok_s9_all : ∀ k : Fin 42, ok_s9_k k.val = true := by decide

private theorem elim_s9 {a b t : ℕ} (hb : 0 < b) (hba : b < a) (hab : a + b = 6561)
    (h16 : (16 ∣ a ∧ b % 16 = 1) ∨ (16 ∣ b ∧ a % 16 = 1))
    (h5 : (5 ∣ a ∧ b % 5 = 1) ∨ (5 ∣ b ∧ a % 5 = 1))
    (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ 4) : False := by
  have hb_lt : b < 3281 := by omega
  have ha_eq : a = 6561 - b := by omega
  have hb80 : b % 80 = 0 ∨ b % 80 = 1 ∨ b % 80 = 16 ∨ b % 80 = 65 := by
    rcases h16 with ⟨⟨k1, hk1⟩, _⟩ | ⟨⟨k1, hk1⟩, _⟩ <;>
      rcases h5 with ⟨⟨k2, hk2⟩, _⟩ | ⟨⟨k2, hk2⟩, _⟩ <;> omega
  have hk := ok_s9_all ⟨b / 80, by omega⟩
  dsimp only [ok_s9_k] at hk
  have hb_ok : ok_s9_b b = true := by
    simp only [Bool.and_eq_true] at hk
    rcases hb80 with h0 | h1 | h16' | h65
    · rw [show 80 * (b / 80) = b by omega] at hk; exact hk.1.1.1
    · rw [show 80 * (b / 80) + 1 = b by omega] at hk; exact hk.1.1.2
    · rw [show 80 * (b / 80) + 16 = b by omega] at hk; exact hk.1.2
    · rw [show 80 * (b / 80) + 65 = b by omega] at hk; exact hk.2
  have h13 : is4th13 (phi7Mod 13 a b) = true := by
    rw [phi7Mod_eq_t4 (p := 13) (by decide) hb heq]
    exact is4th13_pow4 ⟨t % 13, Nat.mod_lt t (by decide)⟩
  have h17 : is4th17 (phi7Mod 17 a b) = true := by
    rw [phi7Mod_eq_t4 (p := 17) (by decide) hb heq]
    exact is4th17_pow4 ⟨t % 17, Nat.mod_lt t (by decide)⟩
  have h37 : is4th37 (phi7Mod 37 a b) = true := by
    rw [phi7Mod_eq_t4 (p := 37) (by decide) hb heq]
    exact is4th37_pow4 ⟨t % 37, Nat.mod_lt t (by decide)⟩
  have h41 : is4th41 (phi7Mod 41 a b) = true := by
    rw [phi7Mod_eq_t4 (p := 41) (by decide) hb heq]
    exact is4th41_pow4 ⟨t % 41, Nat.mod_lt t (by decide)⟩
  dsimp only [ok_s9_b] at hb_ok
  rw [if_pos (by simp [hb, hb_lt]), ← ha_eq, h13, h17, h37, h41] at hb_ok
  exact absurd hb_ok (by decide)

private theorem s_ge_27_of_3dvd {s : ℕ} (hsodd : Odd s) (h3s : 3 ∣ s)
    (hn5 : ¬ 5 ∣ s) (hn7 : ¬ 7 ∣ s) (hne3 : s ≠ 3) (hne9 : s ≠ 9) : 27 ≤ s := by
  obtain ⟨k, rfl⟩ := h3s
  obtain ⟨m, hm⟩ := hsodd
  have hn5k : ¬ 5 ∣ k := fun h => hn5 (dvd_mul_of_dvd_right h 3)
  have hn7k : ¬ 7 ∣ k := fun h => hn7 (dvd_mul_of_dvd_right h 3)
  by_contra hlt
  have hk_cases : k = 5 ∨ k = 7 := by omega
  rcases hk_cases with rfl | rfl
  · exact hn5k (dvd_refl 5)
  · exact hn7k (dvd_refl 7)

private theorem s_ge_19_of_n3dvd {s : ℕ} (hsodd : Odd s) (hs3 : 3 ≤ s)
    (hn3 : ¬ 3 ∣ s) (hn5 : ¬ 5 ∣ s) (hn7 : ¬ 7 ∣ s) (hn11 : ¬ 11 ∣ s)
    (hn13 : ¬ 13 ∣ s) (hn17 : ¬ 17 ∣ s) : 19 ≤ s := by
  obtain ⟨m, hm⟩ := hsodd
  by_contra hlt
  have hs_cases : s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 := by omega
  rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hn3 (dvd_refl 3)
  · exact hn5 (dvd_refl 5)
  · exact hn7 (dvd_refl 7)
  · exact hn3 (by decide)
  · exact hn11 (dvd_refl 11)
  · exact hn13 (dvd_refl 13)
  · exact hn3 (by decide)
  · exact hn17 (dvd_refl 17)

private theorem t_ge_136973831 {s t : ℕ} (hs27 : 27 ≤ s) (hs12 : s ^ 12 < 8 * t ^ 2)
    (ht14 : t % 14 = 1) : 136973831 ≤ t := by
  have h1 : 27 ^ 12 ≤ s ^ 12 := Nat.pow_le_pow_left hs27 12
  have h2 : 8 * 136973827 ^ 2 < 27 ^ 12 := by decide
  have ht_ge : 136973828 ≤ t := by
    by_contra hlt
    have hle : t ≤ 136973827 := by omega
    have hsq : 8 * t ^ 2 ≤ 8 * 136973827 ^ 2 := by nlinarith
    omega
  omega

private theorem t_ge_16633233 {s t : ℕ} (hs19 : 19 ≤ s) (hs12 : s ^ 12 < 8 * t ^ 2)
    (ht14 : t % 14 = 1) : 16633233 ≤ t := by
  have h1 : 19 ^ 12 ≤ s ^ 12 := Nat.pow_le_pow_left hs19 12
  have h2 : 8 * 16633230 ^ 2 < 19 ^ 12 := by decide
  have ht_ge : 16633231 ≤ t := by
    by_contra hlt
    have hle : t ≤ 16633230 := by omega
    have hsq : 8 * t ^ 2 ≤ 8 * 16633230 ^ 2 := by nlinarith
    omega
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2.H1 := by
  intro h1 h2 a b s j hb hba hcop hn7ab hs hsodd hs3 hj hcop_as hcop_bs hn7s
    hn5s hn11s hn13s hn17s hn23s t ht29 ht14 hcop_st hn7t hsupp _ h16 hqr hqwit heq
  obtain ⟨hs12, h49j, hdiff_nat, hfac_nat⟩ := alg_identities hb hba hs ht29 heq
  obtain ⟨h5, hn5t⟩ := mod5_pin hb hs hn5s heq
  have h80 : 80 ∣ a * b := dvd80_mul h16 h5
  obtain ⟨hdvd13, ht13⟩ := mod13_pin hb hs hn13s hsupp heq
  have hj7 := mod7_j_pin hs hn7s ht29 ht14 hfac_nat
  have hn41s : ¬ 41 ∣ s := fun hd => nonqr_41 (hqr 41 (by decide) hd)
  have hn43s : ¬ 43 ∣ s := fun hd => nonqr_43 (hqr 43 (by decide) hd)
  have hne3 : s ≠ 3 := fun hs_eq =>
    elim_s3 hb hba (by rw [hs, hs_eq]; rfl) h16 h5 heq
  have hne9 : s ≠ 9 := fun hs_eq =>
    elim_s9 hb hba (by rw [hs, hs_eq]; rfl) h16 h5 heq
  by_cases h3s : 3 ∣ s
  · have hs27 : 27 ≤ s := s_ge_27_of_3dvd hsodd h3s hn5s hn7s hne3 hne9
    have ht_big : 136973831 ≤ s ^ 6 - 7 * j := t_ge_136973831 hs27 hs12 ht14
    obtain ⟨ht126, hn3j⟩ := mod9_3s_pin hb hs hcop_as h3s ht29 ht14 heq
    exact h1 a b s j hb hba hcop hn7ab hs hsodd h3s hs27 hj hcop_as hcop_bs hn7s
      hn5s hn11s hn13s hn17s hn23s hn41s hn43s ht_big ht14 ht126 hn5t ht13
      hcop_st hn7t hn3j hj7 hsupp hs12 h49j h16 h5 h80 hdvd13 hdiff_nat hfac_nat hqr hqwit heq
  · have hs19 : 19 ≤ s := s_ge_19_of_n3dvd hsodd hs3 h3s hn5s hn7s hn11s hn13s hn17s
    have ht_big : 16633233 ≤ s ^ 6 - 7 * j := t_ge_16633233 hs19 hs12 ht14
    have hn3t : ¬ 3 ∣ s ^ 6 - 7 * j := not_dvd3_t hb hcop heq
    have hj3 : j % 3 = 0 ∨ j % 3 = 2 := mod3_n3s_j h3s ht29 hn3t
    exact h2 a b s j hb hba hcop hn7ab hs hsodd h3s hs19 hj hcop_as hcop_bs hn7s
      hn5s hn11s hn13s hn17s hn23s hn41s hn43s ht_big ht14 hn3t hn5t ht13
      hcop_st hn7t hj3 hj7 hsupp hs12 h49j h16 h5 h80 hdvd13 hdiff_nat hfac_nat hqr hqwit heq

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H1_R1
