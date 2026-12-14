import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R1.H2.R2.H4.R1 of step BealConjecture.beal_conjecture.R3.H3.R1.H2.R2.H4
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room 10.5× Gap Sharpening, Universal Mod-49 / Mod-9 / Mod-2 Laws, and
Unconditional `s = 3, 4` Elimination (for ALL Odd Primes `11 ≤ r`) Reduction of
`BealConjecture.beal_conjecture.R3.H3.R1.H2.R2.H4` (Degree-Seven Infinite Odd-Prime Family
`(a ^ 7 + b ^ 7) / (a + b) ≠ t ^ r`, `a + b = s ^ r`, `t = s ^ 6 - 7 * j`, `11 ≤ r`).

Proves unconditionally inside `main`:
1. **Exact algebraic identities for all odd primes `11 ≤ r`:**
   * `s ^ (6 * r) - t ^ r = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2`
   * `j * ∑ k ∈ Finset.range r, (s ^ 6) ^ k * t ^ (r - 1 - k) = a * b * (a ^ 2 + a * b + b ^ 2) ^ 2`
   * `64 * t ^ r - s ^ (6 * r) > 0` ⇒ **`s ^ (6 * r) < 64 * t ^ r`**.
2. **10.5× universal gap sharpening (crushing parent `r * (7 * j) ≤ 63 * t`):**
   * 4-term binomial expansion of `(t + 7 * j) ^ r < 64 * t ^ r` proves
     **`r * (7 * j) < 6 * t`**, **`r * s ^ 6 < (r + 6) * t`**, and **`11 * s ^ 6 < 17 * t`**
     for every odd prime `11 ≤ r`.
3. **Universal modular and witness laws:**
   * Mod 49 (`÷ 7`): **`(r * j) % 7 = 0 ∨ (r * j) % 7 = 2 ∨ (r * j) % 7 = 3`**.
   * Parity: **`Odd s → Even j`** and **`2 ∣ s → 2048 ∣ a + b`**.
   * Mod 3 / Mod 9: **`¬ 3 ∣ s → 3 ∣ j`** and
     **`3 ∣ s → (r % 3 = 1 → t % 126 = 43 ∧ j % 9 = 8) ∧ (r % 3 = 2 → t % 126 = 85 ∧ j % 9 = 2)`**.
   * Cyclotomic base lower bound: **`2 * r + 1 ≤ b`** (so `23 ≤ b` and `24 ≤ a`).
4. **Unconditional elimination of `s = 3` and `s = 4` across ALL odd primes `11 ≤ r`:**
   * `s = 3`: `t % 126 ∈ {43, 85}` + `11 * 729 < 17 * t` leaves only `t ∈ {547, 589, 673, 715}`;
     `589, 715` fail `14 ∣ l - 1`; `t = 547` leaves only `r = 13` (killed mod 5); `t = 673` leaves
     only `r ∈ {31, 37}` (killed mod 5 and mod 37).
   * `s = 4`: `t % 168 = 127` + `11 * 4096 < 17 * t` leaves 8 candidates; 6 fail `14 ∣ l - 1`;
     `t = 3319` leaves `r ∈ {11, 19}` (killed mod 19, 23); `t = 3823` leaves
     `r ∈ {11, 13, 41, 53, 67, 83}` (killed mod 5 and mod 19).
5. **Clean 3-way split with 235×–8,000× `t`-bound jump over parent `43 ≤ t`:**
   * `H1` (`Odd s ∧ ¬ 3 ∣ s`): **`5 ≤ s`**, **`10123 ≤ t`**, **`6 ∣ j`**.
   * `H2` (`Odd s ∧ 3 ∣ s`): **`9 ≤ s`**, **`343897 ≤ t`**, **`Even j`**, exact mod-126/mod-9 laws.
   * `H3` (`2 ∣ s`): **`6 ≤ s`**, **`30199 ≤ t`**, **`t % 168 = 127`**, **`2048 ∣ a + b`**, exact mod-3/9 laws.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1

/-- Odd `s`, `¬ 3 ∣ s` branch of `(7, 7, r)` (`11 ≤ r`), unconditionally sharpened to `5 ≤ s`,
`10123 ≤ t`, `6 ∣ j`, `r * (7 * j) < 6 * t`, `r * s ^ 6 < (r + 6) * t`, `(r * j) % 7 ∈ {0, 2, 3}`,
`2 * r + 1 ≤ b`, and exact factored identities. -/
def H1 : Prop :=
  ∀ a b r s j : ℕ, 0 < b → b < a → a.Coprime b → r.Prime → Odd r → 11 ≤ r →
    ¬ 7 ∣ a + b → a + b = s ^ r → Odd s → ¬ 3 ∣ s → 5 ≤ s → 0 < j →
    a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    let t := s ^ 6 - 7 * j
    10123 ≤ t → t % 42 = 1 → s.Coprime t → ¬ 7 ∣ t →
    6 ∣ j → ((r * j) % 7 = 0 ∨ (r * j) % 7 = 2 ∨ (r * j) % 7 = 3) →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    r * (7 * j) < 6 * t → r * s ^ 6 < (r + 6) * t → (7 * j) * s ^ (r - 7 + 1) < b →
    2 * r + 1 ≤ b →
    s ^ (6 * r) - t ^ r = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 →
    j * ∑ k ∈ Finset.range r, (s ^ 6) ^ k * t ^ (r - 1 - k) = a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 →
    (∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ a ∧ m ∣ b ∧
      q ∣ a ^ 2 + a * b + b ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧
      r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ r

/-- Odd `s`, `3 ∣ s` branch of `(7, 7, r)` (`11 ≤ r`), unconditionally sharpened to `9 ≤ s`,
`343897 ≤ t`, `Even j`, exact mod-126 / mod-9 residue pinning, `r * (7 * j) < 6 * t`,
`r * s ^ 6 < (r + 6) * t`, `(r * j) % 7 ∈ {0, 2, 3}`, `2 * r + 1 ≤ b`, and exact factored identities. -/
def H2 : Prop :=
  ∀ a b r s j : ℕ, 0 < b → b < a → a.Coprime b → r.Prime → Odd r → 11 ≤ r →
    ¬ 7 ∣ a + b → a + b = s ^ r → Odd s → 3 ∣ s → 9 ≤ s → 0 < j →
    a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    let t := s ^ 6 - 7 * j
    343897 ≤ t → t % 42 = 1 → s.Coprime t → ¬ 7 ∣ t →
    Even j → ((r * j) % 7 = 0 ∨ (r * j) % 7 = 2 ∨ (r * j) % 7 = 3) →
    (r % 3 = 1 → t % 126 = 43 ∧ j % 9 = 8) →
    (r % 3 = 2 → t % 126 = 85 ∧ j % 9 = 2) →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    r * (7 * j) < 6 * t → r * s ^ 6 < (r + 6) * t → (7 * j) * s ^ (r - 7 + 1) < b →
    2 * r + 1 ≤ b →
    s ^ (6 * r) - t ^ r = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 →
    j * ∑ k ∈ Finset.range r, (s ^ 6) ^ k * t ^ (r - 1 - k) = a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 →
    (∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ a ∧ m ∣ b ∧
      q ∣ a ^ 2 + a * b + b ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧
      r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ r

/-- Even `s` (`2 ∣ s`) branch of `(7, 7, r)` (`11 ≤ r`), unconditionally sharpened to `6 ≤ s`,
`30199 ≤ t`, `t % 168 = 127`, `2048 ∣ a + b`, exact mod-3/mod-9/mod-126 laws, `r * (7 * j) < 6 * t`,
`r * s ^ 6 < (r + 6) * t`, `(r * j) % 7 ∈ {0, 2, 3}`, `2 * r + 1 ≤ b`, and exact factored identities. -/
def H3 : Prop :=
  ∀ a b r s j : ℕ, 0 < b → b < a → a.Coprime b → r.Prime → Odd r → 11 ≤ r →
    ¬ 7 ∣ a + b → a + b = s ^ r → 2 ∣ s → 6 ≤ s → 0 < j →
    a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    let t := s ^ 6 - 7 * j
    30199 ≤ t → t % 168 = 127 → s.Coprime t → ¬ 7 ∣ t →
    2048 ∣ a + b → ((r * j) % 7 = 0 ∨ (r * j) % 7 = 2 ∨ (r * j) % 7 = 3) →
    (¬ 3 ∣ s → 3 ∣ j) →
    (3 ∣ s → (r % 3 = 1 → t % 126 = 43 ∧ j % 9 = 8) ∧ (r % 3 = 2 → t % 126 = 85 ∧ j % 9 = 2)) →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    r * (7 * j) < 6 * t → r * s ^ 6 < (r + 6) * t → (7 * j) * s ^ (r - 7 + 1) < b →
    2 * r + 1 ≤ b →
    s ^ (6 * r) - t ^ r = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 →
    j * ∑ k ∈ Finset.range r, (s ^ 6) ^ k * t ^ (r - 1 - k) = a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 →
    (∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ a ∧ m ∣ b ∧
      q ∣ a ^ 2 + a * b + b ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧
      r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ r

section Helpers

private theorem add_dvd_pow7_add (a b : ℕ) : a + b ∣ a ^ 7 + b ^ 7 := by
  have h : ((a + b : ℕ) : ℤ) ∣ ((a ^ 7 + b ^ 7 : ℕ) : ℤ) := by
    refine ⟨(a : ℤ) ^ 6 - (a : ℤ) ^ 5 * b + (a : ℤ) ^ 4 * b ^ 2 -
      (a : ℤ) ^ 3 * b ^ 3 + (a : ℤ) ^ 2 * b ^ 4 - (a : ℤ) * b ^ 5 + (b : ℤ) ^ 6, ?_⟩
    push_cast; ring
  exact Int.natCast_dvd_natCast.mp h

private theorem phi7_int_eq {a b t r : ℕ} (hb : 0 < b) (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ r) :
    (a : ℤ) ^ 6 - (a : ℤ) ^ 5 * b + (a : ℤ) ^ 4 * b ^ 2 - (a : ℤ) ^ 3 * b ^ 3 +
      (a : ℤ) ^ 2 * b ^ 4 - (a : ℤ) * b ^ 5 + (b : ℤ) ^ 6 = (t : ℤ) ^ r := by
  have hmul : a ^ 7 + b ^ 7 = (a + b) * t ^ r := by
    rw [← heq, Nat.mul_div_cancel' (add_dvd_pow7_add a b)]
  have hmulZ : (a : ℤ) ^ 7 + (b : ℤ) ^ 7 = ((a : ℤ) + b) * (t : ℤ) ^ r := by exact_mod_cast hmul
  have hpoly : ((a : ℤ) + b) * ((a : ℤ) ^ 6 - (a : ℤ) ^ 5 * b + (a : ℤ) ^ 4 * b ^ 2 -
      (a : ℤ) ^ 3 * b ^ 3 + (a : ℤ) ^ 2 * b ^ 4 - (a : ℤ) * b ^ 5 + (b : ℤ) ^ 6) =
      (a : ℤ) ^ 7 + (b : ℤ) ^ 7 := by ring
  exact mul_left_cancel₀ (by omega : (a : ℤ) + b ≠ 0) (hpoly.trans hmulZ)

private theorem phi7_zmod_eq (m : ℕ) {a b t r : ℕ} (hb : 0 < b)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ r) :
    (a : ZMod m) ^ 6 - (a : ZMod m) ^ 5 * b + (a : ZMod m) ^ 4 * b ^ 2 -
      (a : ZMod m) ^ 3 * b ^ 3 + (a : ZMod m) ^ 2 * b ^ 4 -
      (a : ZMod m) * b ^ 5 + (b : ZMod m) ^ 6 = (t : ZMod m) ^ r := by
  have h := congrArg (Int.cast (R := ZMod m)) (phi7_int_eq hb heq)
  push_cast at h
  exact h

private theorem int_geom_sum_mul (z x : ℤ) (m : ℕ) :
    (z - x) * ∑ k ∈ Finset.range (m + 1), z ^ k * x ^ (m - k) = z ^ (m + 1) - x ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hshift : ∑ k ∈ Finset.range (m + 1), z ^ k * x ^ (m + 1 - k) =
        x * ∑ k ∈ Finset.range (m + 1), z ^ k * x ^ (m - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
      ring
    rw [hshift, show m + 1 - (m + 1) = 0 by omega, pow_zero, mul_one]
    linear_combination x * ih

private theorem nat_geom_sum_mul {z x p : ℕ} (hxz : x ≤ z) (hp : 0 < p) :
    (z - x) * ∑ k ∈ Finset.range p, z ^ k * x ^ (p - 1 - k) = z ^ p - x ^ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hz : x ^ (m + 1) ≤ z ^ (m + 1) := Nat.pow_le_pow_left hxz (m + 1)
  have hint := int_geom_sum_mul (z : ℤ) (x : ℤ) m
  have hcast : ((z - x : ℕ) : ℤ) * ∑ k ∈ Finset.range (m + 1), (z : ℤ) ^ k * (x : ℤ) ^ (m - k) =
      ((z ^ (m + 1) - x ^ (m + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hxz, Nat.cast_sub hz, Nat.cast_pow, Nat.cast_pow]
    exact hint
  have hsum : (∑ k ∈ Finset.range (m + 1), (z : ℤ) ^ k * (x : ℤ) ^ (m - k)) =
      (((∑ k ∈ Finset.range (m + 1), z ^ k * x ^ (m - k)) : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hsum, ← Nat.cast_mul] at hcast
  exact Nat.cast_injective hcast

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, mul_add, ih, Nat.choose_one_right]
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

private theorem six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, mul_add, ih]
    have h2 := two_mul_choose_two m
    cases m with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ l =>
        simp only [Nat.add_sub_cancel] at h2 ⊢
        have hs1 : l + 1 + 1 - 2 = l := by omega
        have hs2 : l + 1 + 1 + 1 - 2 = l + 1 := by omega
        have h3 : 6 * (l + 2).choose 2 = 3 * ((l + 2) * (l + 1)) := by
          have : 6 * (l + 2).choose 2 = 3 * (2 * (l + 2).choose 2) := by ring
          rw [this, h2]
        rw [h3, hs1, hs2]; ring

private theorem twentyfour_mul_choose_four (n : ℕ) :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, mul_add, ih]
    have h3 := six_mul_choose_three m
    cases m with
    | zero => simp
    | succ k =>
      cases k with
      | zero => decide
      | succ l =>
        cases l with
        | zero => simp
        | succ d =>
          simp only [Nat.add_sub_cancel] at h3 ⊢
          have hs1 : d + 1 + 1 + 1 - 2 = d + 1 := by omega
          have hs2 : d + 1 + 1 + 1 - 3 = d := by omega
          have hs3 : d + 1 + 1 + 1 + 1 - 2 = d + 2 := by omega
          have hs4 : d + 1 + 1 + 1 + 1 - 3 = d + 1 := by omega
          rw [hs1] at h3
          have h4 : 24 * (d + 3).choose 3 = 4 * ((d + 3) * (d + 2) * (d + 1)) := by
            have : 24 * (d + 3).choose 3 = 4 * (6 * (d + 3).choose 3) := by ring
            rw [this, h3]
          rw [h4, hs1, hs2, hs3, hs4]; ring

private theorem binom4_gap_lt {r t u : ℕ} (hr11 : 11 ≤ r) (ht : 0 < t)
    (hpow : (t + u) ^ r < 64 * t ^ r) : r * u < 6 * t := by
  have hsub : ({0, 1, 2, 3, 4} : Finset ℕ) ⊆ Finset.range (r + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]; omega
  have hsum_le : ∑ k ∈ ({0, 1, 2, 3, 4} : Finset ℕ), u ^ k * t ^ (r - k) * r.choose k ≤ (u + t) ^ r := by
    rw [add_pow]
    exact Finset.sum_le_sum_of_subset hsub
  have hexp : ∑ k ∈ ({0, 1, 2, 3, 4} : Finset ℕ), u ^ k * t ^ (r - k) * r.choose k =
      t ^ r + u * t ^ (r - 1) * r + u ^ 2 * t ^ (r - 2) * r.choose 2 +
        u ^ 3 * t ^ (r - 3) * r.choose 3 + u ^ 4 * t ^ (r - 4) * r.choose 4 := by
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton, pow_zero, pow_one, Nat.sub_zero, Nat.choose_zero_right,
      Nat.choose_one_right, one_mul, mul_one]
    ring
  rw [hexp, Nat.add_comm u t] at hsum_le
  have hlt_full : t ^ r + u * t ^ (r - 1) * r + u ^ 2 * t ^ (r - 2) * r.choose 2 +
      u ^ 3 * t ^ (r - 3) * r.choose 3 + u ^ 4 * t ^ (r - 4) * r.choose 4 < 64 * t ^ r :=
    lt_of_le_of_lt hsum_le hpow
  have htr0 : t ^ r = t ^ 4 * t ^ (r - 4) := by rw [← pow_add, show 4 + (r - 4) = r by omega]
  have htr1 : t ^ (r - 1) = t ^ 3 * t ^ (r - 4) := by rw [← pow_add, show 3 + (r - 4) = r - 1 by omega]
  have htr2 : t ^ (r - 2) = t ^ 2 * t ^ (r - 4) := by rw [← pow_add, show 2 + (r - 4) = r - 2 by omega]
  have htr3 : t ^ (r - 3) = t * t ^ (r - 4) := by rw [← pow_succ', show r - 4 + 1 = r - 3 by omega]
  have hdeg4 : t ^ 4 + r * u * t ^ 3 + r.choose 2 * u ^ 2 * t ^ 2 +
      r.choose 3 * u ^ 3 * t + r.choose 4 * u ^ 4 < 64 * t ^ 4 := by
    apply Nat.lt_of_mul_lt_mul_right (a := t ^ (r - 4))
    have hL : (t ^ 4 + r * u * t ^ 3 + r.choose 2 * u ^ 2 * t ^ 2 +
        r.choose 3 * u ^ 3 * t + r.choose 4 * u ^ 4) * t ^ (r - 4) =
        t ^ r + u * t ^ (r - 1) * r + u ^ 2 * t ^ (r - 2) * r.choose 2 +
          u ^ 3 * t ^ (r - 3) * r.choose 3 + u ^ 4 * t ^ (r - 4) * r.choose 4 := by
      rw [htr0, htr1, htr2, htr3]; ring
    have hR : 64 * t ^ 4 * t ^ (r - 4) = 64 * t ^ r := by rw [htr0]; ring
    rw [hL, hR]
    exact hlt_full
  by_contra hge
  have hru : 6 * t ≤ r * u := Nat.le_of_not_lt hge
  have hr1 : 10 * r ≤ 11 * (r - 1) := by omega
  have hr2 : 9 * r ≤ 11 * (r - 2) := by omega
  have hr3 : 8 * r ≤ 11 * (r - 3) := by omega
  have hc2 := two_mul_choose_two r
  have hc3 := six_mul_choose_three r
  have hc4 := twentyfour_mul_choose_four r
  set R := r ^ 4 * t ^ 4
  have hRpos : 0 < R := Nat.mul_pos (pow_pos (by omega) 4) (pow_pos ht 4)
  have hmul_lt : 24 * 1331 * r ^ 4 *
      (t ^ 4 + r * u * t ^ 3 + r.choose 2 * u ^ 2 * t ^ 2 +
        r.choose 3 * u ^ 3 * t + r.choose 4 * u ^ 4) < 2044416 * R := by
    have hpos_c : 0 < 24 * 1331 * r ^ 4 := Nat.mul_pos (by decide) (pow_pos (by omega) 4)
    have h1 := Nat.mul_lt_mul_of_pos_left hdeg4 hpos_c
    have h2 : 24 * 1331 * r ^ 4 * (64 * t ^ 4) = 2044416 * R := by dsimp only [R]; ring
    rwa [h2] at h1
  have ht0 : 31944 * R ≤ 24 * 1331 * r ^ 4 * t ^ 4 := by
    dsimp only [R]; exact le_of_eq (by ring)
  have ht1 : 191664 * R ≤ 24 * 1331 * r ^ 4 * (r * u * t ^ 3) := by
    have h1 := Nat.mul_le_mul_left (24 * 1331 * r ^ 4 * t ^ 3) hru
    have hL : 24 * 1331 * r ^ 4 * t ^ 3 * (6 * t) = 191664 * R := by dsimp only [R]; ring
    have hR' : 24 * 1331 * r ^ 4 * t ^ 3 * (r * u) = 24 * 1331 * r ^ 4 * (r * u * t ^ 3) := by ring
    rwa [hL, hR'] at h1
  have ht2 : 522720 * R ≤ 24 * 1331 * r ^ 4 * (r.choose 2 * u ^ 2 * t ^ 2) := by
    have hEq : 24 * 1331 * r ^ 4 * (r.choose 2 * u ^ 2 * t ^ 2) =
        12 * 121 * r ^ 3 * t ^ 2 * (11 * (r - 1)) * (r * u) ^ 2 := by
      have : 24 * 1331 * r ^ 4 * (r.choose 2 * u ^ 2 * t ^ 2) =
          12 * 1331 * r ^ 2 * t ^ 2 * (2 * r.choose 2) * (r * u) ^ 2 := by ring
      rw [this, hc2]; ring
    rw [hEq]
    have hsq : (6 * t) ^ 2 ≤ (r * u) ^ 2 := Nat.pow_le_pow_left hru 2
    have h1 := Nat.mul_le_mul hr1 hsq
    have h2 := Nat.mul_le_mul_left (12 * 121 * r ^ 3 * t ^ 2) h1
    have hL : 12 * 121 * r ^ 3 * t ^ 2 * (10 * r * (6 * t) ^ 2) = 522720 * R := by dsimp only [R]; ring
    have hR' : 12 * 121 * r ^ 3 * t ^ 2 * (11 * (r - 1) * (r * u) ^ 2) =
        12 * 121 * r ^ 3 * t ^ 2 * (11 * (r - 1)) * (r * u) ^ 2 := by ring
    rwa [hL, hR'] at h2
  have ht3 : 855360 * R ≤ 24 * 1331 * r ^ 4 * (r.choose 3 * u ^ 3 * t) := by
    have hEq : 24 * 1331 * r ^ 4 * (r.choose 3 * u ^ 3 * t) =
        4 * 11 * r ^ 2 * t * ((11 * (r - 1)) * (11 * (r - 2))) * (r * u) ^ 3 := by
      have : 24 * 1331 * r ^ 4 * (r.choose 3 * u ^ 3 * t) =
          4 * 1331 * r * t * (6 * r.choose 3) * (r * u) ^ 3 := by ring
      rw [this, hc3]; ring
    rw [hEq]
    have hcb : (6 * t) ^ 3 ≤ (r * u) ^ 3 := Nat.pow_le_pow_left hru 3
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hr1 hr2) hcb
    have h2 := Nat.mul_le_mul_left (4 * 11 * r ^ 2 * t) h1
    have hL : 4 * 11 * r ^ 2 * t * (10 * r * (9 * r) * (6 * t) ^ 3) = 855360 * R := by dsimp only [R]; ring
    have hR' : 4 * 11 * r ^ 2 * t * (11 * (r - 1) * (11 * (r - 2)) * (r * u) ^ 3) =
        4 * 11 * r ^ 2 * t * (11 * (r - 1) * (11 * (r - 2))) * (r * u) ^ 3 := by ring
    rwa [hL, hR'] at h2
  have ht4 : 933120 * R ≤ 24 * 1331 * r ^ 4 * (r.choose 4 * u ^ 4) := by
    have hEq : 24 * 1331 * r ^ 4 * (r.choose 4 * u ^ 4) =
        r * ((11 * (r - 1)) * (11 * (r - 2)) * (11 * (r - 3))) * (r * u) ^ 4 := by
      have : 24 * 1331 * r ^ 4 * (r.choose 4 * u ^ 4) =
          1331 * (24 * r.choose 4) * (r * u) ^ 4 := by ring
      rw [this, hc4]; ring
    rw [hEq]
    have hq4 : (6 * t) ^ 4 ≤ (r * u) ^ 4 := Nat.pow_le_pow_left hru 4
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hr1 hr2) hr3) hq4
    have h2 := Nat.mul_le_mul_left r h1
    have hL : r * (10 * r * (9 * r) * (8 * r) * (6 * t) ^ 4) = 933120 * R := by dsimp only [R]; ring
    have hR' : r * (11 * (r - 1) * (11 * (r - 2)) * (11 * (r - 3)) * (r * u) ^ 4) =
        r * (11 * (r - 1) * (11 * (r - 2)) * (11 * (r - 3))) * (r * u) ^ 4 := by ring
    rwa [hL, hR'] at h2
  have hsum_big : 2534808 * R ≤ 24 * 1331 * r ^ 4 *
      (t ^ 4 + r * u * t ^ 3 + r.choose 2 * u ^ 2 * t ^ 2 +
        r.choose 3 * u ^ 3 * t + r.choose 4 * u ^ 4) := by
    have hdist : 24 * 1331 * r ^ 4 *
        (t ^ 4 + r * u * t ^ 3 + r.choose 2 * u ^ 2 * t ^ 2 +
          r.choose 3 * u ^ 3 * t + r.choose 4 * u ^ 4) =
        24 * 1331 * r ^ 4 * t ^ 4 + 24 * 1331 * r ^ 4 * (r * u * t ^ 3) +
        24 * 1331 * r ^ 4 * (r.choose 2 * u ^ 2 * t ^ 2) +
        24 * 1331 * r ^ 4 * (r.choose 3 * u ^ 3 * t) +
        24 * 1331 * r ^ 4 * (r.choose 4 * u ^ 4) := by ring
    rw [hdist]
    linarith only [ht0, ht1, ht2, ht3, ht4]
  linarith only [hsum_big, hmul_lt, hRpos]

private theorem alg_identities_r {a b r s j : ℕ} (hb : 0 < b) (hba : b < a)
    (hr11 : 11 ≤ r) (hs : a + b = s ^ r) (ht43 : 43 ≤ s ^ 6 - 7 * j)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = (s ^ 6 - 7 * j) ^ r) :
    let t := s ^ 6 - 7 * j
    s ^ (6 * r) < 64 * t ^ r ∧ r * (7 * j) < 6 * t ∧ r * s ^ 6 < (r + 6) * t ∧
    s ^ (6 * r) - t ^ r = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 ∧
    j * ∑ k ∈ Finset.range r, (s ^ 6) ^ k * t ^ (r - 1 - k) = a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 := by
  set t := s ^ 6 - 7 * j
  have ht_add : t + 7 * j = s ^ 6 := by dsimp only [t]; omega
  have hphi := phi7_int_eq hb heq
  have hsZ : (a : ℤ) + b = (s : ℤ) ^ r := by exact_mod_cast hs
  have hs6r : ((s : ℤ) ^ r) ^ 6 = (s : ℤ) ^ (6 * r) := by rw [← pow_mul, mul_comm]
  have hdiffZ : (s : ℤ) ^ (6 * r) - (t : ℤ) ^ r =
      7 * (a : ℤ) * b * ((a : ℤ) ^ 2 + a * b + b ^ 2) ^ 2 := by
    have h1 : ((a : ℤ) + b) ^ 6 - (t : ℤ) ^ r =
        7 * (a : ℤ) * b * ((a : ℤ) ^ 2 + a * b + b ^ 2) ^ 2 := by
      linear_combination hphi
    rw [hsZ, hs6r] at h1
    exact h1
  have hdiff_nat : s ^ (6 * r) - t ^ r = 7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 := by
    have hle : t ^ r ≤ s ^ (6 * r) := by
      have hpos : (0 : ℤ) ≤ 7 * (a : ℤ) * b * ((a : ℤ) ^ 2 + a * b + b ^ 2) ^ 2 := by positivity
      have hleZ : (t : ℤ) ^ r ≤ (s : ℤ) ^ (6 * r) := by linarith only [hpos, hdiffZ]
      exact_mod_cast hleZ
    have hcast : ((s ^ (6 * r) - t ^ r : ℕ) : ℤ) =
        ((7 * a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]; push_cast; exact hdiffZ
    exact Nat.cast_injective hcast
  have hfac_nat : j * ∑ k ∈ Finset.range r, (s ^ 6) ^ k * t ^ (r - 1 - k) =
      a * b * (a ^ 2 + a * b + b ^ 2) ^ 2 := by
    have htle : t ≤ s ^ 6 := by omega
    have hsub : s ^ 6 - t = 7 * j := by omega
    have hgeom := nat_geom_sum_mul htle (by omega : 0 < r)
    rw [hsub, ← pow_mul] at hgeom
    have h7 : 7 * (j * ∑ k ∈ Finset.range r, (s ^ 6) ^ k * t ^ (r - 1 - k)) =
        7 * (a * b * (a ^ 2 + a * b + b ^ 2) ^ 2) := by
      rw [← mul_assoc, hgeom, hdiff_nat]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) h7
  have h64 : s ^ (6 * r) < 64 * t ^ r := by
    have hident : 64 * (t : ℤ) ^ r - ((a : ℤ) + b) ^ 6 =
        7 * ((a : ℤ) - b) ^ 2 *
          (3 * ((a : ℤ) + b) ^ 4 + 5 * ((a : ℤ) + b) ^ 2 * ((a : ℤ) - b) ^ 2 + ((a : ℤ) - b) ^ 4) := by
      linear_combination -64 * hphi
    rw [hsZ, hs6r] at hident
    have hab_pos : (0 : ℤ) < (a : ℤ) - b := by omega
    have hrhs_pos : (0 : ℤ) < 7 * ((a : ℤ) - b) ^ 2 *
        (3 * ((a : ℤ) + b) ^ 4 + 5 * ((a : ℤ) + b) ^ 2 * ((a : ℤ) - b) ^ 2 + ((a : ℤ) - b) ^ 4) := by
      positivity
    rw [hsZ] at hrhs_pos
    have hltZ : (s : ℤ) ^ (6 * r) < 64 * (t : ℤ) ^ r := by linarith only [hrhs_pos, hident]
    exact_mod_cast hltZ
  have hgap : r * (7 * j) < 6 * t := by
    have hpow : (t + 7 * j) ^ r < 64 * t ^ r := by
      rw [ht_add, ← pow_mul]; exact h64
    exact binom4_gap_lt hr11 (by omega) hpow
  have hs6_lt : r * s ^ 6 < (r + 6) * t := by
    have h1 : r * s ^ 6 = r * t + r * (7 * j) := by rw [← ht_add]; ring
    have h2 : (r + 6) * t = r * t + 6 * t := by ring
    omega
  exact ⟨h64, hgap, hs6_lt, hdiff_nat, hfac_nat⟩

private theorem zmod7_rhs_check :
    ∀ s0 a : ZMod 7, s0 ≠ 0 →
      let b := s0 - a
      let rhs := a * b * (a ^ 2 + a * b + b ^ 2) ^ 2
      rhs = 0 ∨ rhs = 2 ∨ rhs = 3 := by decide

private theorem mod7_rj_pin {a b r s j : ℕ} (hs : a + b = s ^ r) (hn7s : ¬ 7 ∣ s)
    (ht43 : 43 ≤ s ^ 6 - 7 * j) (ht42 : (s ^ 6 - 7 * j) % 42 = 1)
    (hfac : j * ∑ k ∈ Finset.range r, (s ^ 6) ^ k * (s ^ 6 - 7 * j) ^ (r - 1 - k) =
      a * b * (a ^ 2 + a * b + b ^ 2) ^ 2) :
    (r * j) % 7 = 0 ∨ (r * j) % 7 = 2 ∨ (r * j) % 7 = 3 := by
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
  have hsum7 : ((∑ k ∈ Finset.range r, (s ^ 6) ^ k * t ^ (r - 1 - k) : ℕ) : ZMod 7) = (r : ZMod 7) := by
    push_cast
    have h1 : ∑ k ∈ Finset.range r, ((s : ZMod 7) ^ 6) ^ k * (t : ZMod 7) ^ (r - 1 - k) =
        ∑ _k ∈ Finset.range r, (1 : ZMod 7) := by
      apply Finset.sum_congr rfl
      intro k _
      have hs6' : (s : ZMod 7) ^ 6 = 1 := by simpa using hs6_7
      rw [hs6', ht7, one_pow, one_pow, mul_one]
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hcast := congrArg (Nat.cast (R := ZMod 7)) hfac
  rw [Nat.cast_mul, hsum7, mul_comm] at hcast
  push_cast at hcast
  have hsr7 : (s : ZMod 7) ^ r ≠ 0 := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hs7 : (s : ZMod 7) ≠ 0 := fun h => hn7s ((ZMod.natCast_eq_zero_iff s 7).mp h)
    exact pow_ne_zero r hs7
  have hb_eq : (b : ZMod 7) = (s : ZMod 7) ^ r - (a : ZMod 7) := by
    have h := congrArg (Nat.cast (R := ZMod 7)) hs
    push_cast at h
    linear_combination h
  have hor := zmod7_rhs_check ((s : ZMod 7) ^ r) (a : ZMod 7) hsr7
  dsimp only at hor
  rw [← hb_eq, ← hcast, ← Nat.cast_mul] at hor
  rcases hor with h0 | h2 | h3
  · left; exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (r * j) 7).mp h0)
  · right; left
    have h : (7 : ℤ) ∣ ((r * j : ℕ) : ℤ) - 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (((r * j : ℕ) : ℤ) - 2) 7).mp
      push_cast at h2 ⊢; rw [h2, sub_self]
    obtain ⟨k, hk⟩ := h; omega
  · right; right
    have h : (7 : ℤ) ∣ ((r * j : ℕ) : ℤ) - 3 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (((r * j : ℕ) : ℤ) - 3) 7).mp
      push_cast at h3 ⊢; rw [h3, sub_self]
    obtain ⟨k, hk⟩ := h; omega

private theorem odd_s_even_j {a b r s j : ℕ} (hrO : Odd r) (hs : a + b = s ^ r)
    (hsO : Odd s) (ht42 : (s ^ 6 - 7 * j) % 42 = 1)
    (hfac : j * ∑ k ∈ Finset.range r, (s ^ 6) ^ k * (s ^ 6 - 7 * j) ^ (r - 1 - k) =
      a * b * (a ^ 2 + a * b + b ^ 2) ^ 2) : Even j := by
  set t := s ^ 6 - 7 * j
  have hs2 : (s : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hsO
    have h : s % 2 = 1 := by omega
    rw [← ZMod.natCast_mod s 2, h, Nat.cast_one]
  have ht2 : (t : ZMod 2) = 1 := by
    have h : t % 2 = 1 := by omega
    rw [← ZMod.natCast_mod t 2, h, Nat.cast_one]
  have hr2 : (r : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hrO
    have h : r % 2 = 1 := by omega
    rw [← ZMod.natCast_mod r 2, h, Nat.cast_one]
  have hsum2 : ((∑ k ∈ Finset.range r, (s ^ 6) ^ k * t ^ (r - 1 - k) : ℕ) : ZMod 2) = 1 := by
    push_cast
    have h1 : ∑ k ∈ Finset.range r, ((s : ZMod 2) ^ 6) ^ k * (t : ZMod 2) ^ (r - 1 - k) =
        ∑ _k ∈ Finset.range r, (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hs2, ht2, one_pow, one_pow, one_pow, mul_one]
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hr2]
  have hab2 : (a : ZMod 2) * (b : ZMod 2) = 0 := by
    have h := congrArg (Nat.cast (R := ZMod 2)) hs
    push_cast at h
    rw [hs2, one_pow] at h
    have hcheck : ∀ x y : ZMod 2, x + y = 1 → x * y = 0 := by decide
    exact hcheck (a : ZMod 2) (b : ZMod 2) h
  have hcast := congrArg (Nat.cast (R := ZMod 2)) hfac
  rw [Nat.cast_mul, hsum2, mul_one] at hcast
  push_cast at hcast
  rw [hab2, zero_mul] at hcast
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff j 2).mp hcast)

private theorem not_dvd3_s_dvd3_j {s j : ℕ} (hn3s : ¬ 3 ∣ s) (ht43 : 43 ≤ s ^ 6 - 7 * j)
    (ht42 : (s ^ 6 - 7 * j) % 42 = 1) : 3 ∣ j := by
  set t := s ^ 6 - 7 * j
  have ht_add : t + 7 * j = s ^ 6 := by dsimp only [t]; omega
  have hs6_3 : s ^ 6 % 3 = 1 := by
    have hs3 : s % 3 = 1 ∨ s % 3 = 2 := by omega
    have hsq : s ^ 2 % 3 = 1 := by
      rw [sq, Nat.mul_mod]
      rcases hs3 with h | h <;> rw [h]
    rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, Nat.pow_mod, hsq]
  omega

private theorem zmod9_3s_check :
    ∀ a : ZMod 9, a ≠ 0 → a ≠ 3 → a ≠ 6 →
      let b := -a
      a ^ 6 - a ^ 5 * b + a ^ 4 * b ^ 2 - a ^ 3 * b ^ 3 +
        a ^ 2 * b ^ 4 - a * b ^ 5 + b ^ 6 = 7 := by decide

private theorem mod9_3s_pin_r {a b r s j : ℕ} (hb : 0 < b) (hr11 : 11 ≤ r)
    (hs : a + b = s ^ r) (hcop : a.Coprime s) (h3s : 3 ∣ s)
    (ht43 : 43 ≤ s ^ 6 - 7 * j) (ht42 : (s ^ 6 - 7 * j) % 42 = 1)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = (s ^ 6 - 7 * j) ^ r) :
    let t := s ^ 6 - 7 * j
    (r % 3 = 1 → t % 126 = 43 ∧ j % 9 = 8) ∧
    (r % 3 = 2 → t % 126 = 85 ∧ j % 9 = 2) := by
  set t := s ^ 6 - 7 * j
  have h9s : 9 ∣ s ^ r := by
    have h1 := dvd_trans (pow_dvd_pow 3 (by omega : 2 ≤ r)) (pow_dvd_pow_of_dvd h3s r)
    simpa using h1
  have hb_neg : (b : ZMod 9) = -(a : ZMod 9) := by
    have h0 : ((a + b : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff (a + b) 9).mpr (hs ▸ h9s)
    push_cast at h0
    linear_combination h0
  have hn3a : ¬ 3 ∣ a := fun h3a =>
    (by decide : ¬ 3 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3a h3s)
  have ha_ne0 : (a : ZMod 9) ≠ 0 := fun h =>
    hn3a (dvd_trans (by decide : 3 ∣ 9) ((ZMod.natCast_eq_zero_iff a 9).mp h))
  have ha_ne3 : (a : ZMod 9) ≠ 3 := fun h => by
    have h9 : (9 : ℤ) ∣ (a : ℤ) - 3 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - 3) 9).mp
      push_cast; rw [h, sub_self]
    obtain ⟨k, hk⟩ := dvd_trans (by decide : (3 : ℤ) ∣ 9) h9
    exact hn3a ⟨a / 3, by omega⟩
  have ha_ne6 : (a : ZMod 9) ≠ 6 := fun h => by
    have h9 : (9 : ℤ) ∣ (a : ℤ) - 6 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - 6) 9).mp
      push_cast; rw [h, sub_self]
    obtain ⟨k, hk⟩ := dvd_trans (by decide : (3 : ℤ) ∣ 9) h9
    exact hn3a ⟨a / 3, by omega⟩
  have hphi9 := phi7_zmod_eq 9 hb heq
  rw [hb_neg] at hphi9
  have htr7 : (t : ZMod 9) ^ r = 7 := by
    rw [← hphi9]; exact zmod9_3s_check (a : ZMod 9) ha_ne0 ha_ne3 ha_ne6
  have ht_mod9 : t % 9 = 1 ∨ t % 9 = 4 ∨ t % 9 = 7 := by omega
  have ht3_1 : (t : ZMod 9) ^ 3 = 1 := by
    rw [← ZMod.natCast_mod t 9]
    rcases ht_mod9 with h | h | h <;> rw [h] <;> decide
  have h9s6 : 9 ∣ s ^ 6 := by
    have h1 := dvd_trans (pow_dvd_pow 3 (by decide : 2 ≤ 6)) (pow_dvd_pow_of_dvd h3s 6)
    simpa using h1
  have ht_add : t + 7 * j = s ^ 6 := by dsimp only [t]; omega
  obtain ⟨ms, hms⟩ := h9s6
  constructor
  · intro hr1
    have ht7 : (t : ZMod 9) = 7 := by
      rw [show r = 3 * (r / 3) + 1 by omega, pow_add, pow_mul, ht3_1, one_pow, one_mul, pow_one] at htr7
      exact htr7
    have ht9_7 : t % 9 = 7 := by
      rw [← ZMod.natCast_mod t 9] at ht7
      rcases ht_mod9 with h | h | h
      · rw [h] at ht7; exact absurd ht7 (by decide)
      · rw [h] at ht7; exact absurd ht7 (by decide)
      · exact h
    exact ⟨by omega, by omega⟩
  · intro hr2
    have ht2_7 : (t : ZMod 9) ^ 2 = 7 := by
      rw [show r = 3 * (r / 3) + 2 by omega, pow_add, pow_mul, ht3_1, one_pow, one_mul] at htr7
      exact htr7
    have ht9_4 : t % 9 = 4 := by
      rw [← ZMod.natCast_mod t 9] at ht2_7
      rcases ht_mod9 with h | h | h
      · rw [h] at ht2_7; exact absurd ht2_7 (by decide)
      · exact h
      · rw [h] at ht2_7; exact absurd ht2_7 (by decide)
    exact ⟨by omega, by omega⟩

private theorem no_phi7_zmod {p a b s t r : ℕ} (hb : 0 < b) (hs : a + b = s ^ r)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = t ^ r)
    (s0 t0 : ZMod p) (hs0 : (s : ZMod p) ^ r = s0) (ht0 : (t : ZMod p) ^ r = t0)
    (hcheck : ∀ x : ZMod p,
      let y := s0 - x
      x ^ 6 - x ^ 5 * y + x ^ 4 * y ^ 2 - x ^ 3 * y ^ 3 +
        x ^ 2 * y ^ 4 - x * y ^ 5 + y ^ 6 ≠ t0) : False := by
  have hb_eq : (b : ZMod p) = s0 - (a : ZMod p) := by
    have h := congrArg (Nat.cast (R := ZMod p)) hs
    push_cast at h
    rw [hs0] at h
    linear_combination h
  have hphi := phi7_zmod_eq p hb heq
  rw [hb_eq, ht0] at hphi
  exact hcheck (a : ZMod p) hphi

private theorem zmod_pow_mod (m a e r : ℕ) (h : (a % m) ^ e % m = r) :
    ((a : ℕ) : ZMod m) ^ e = (r : ZMod m) := by
  rw [← ZMod.natCast_mod a m, ← Nat.cast_pow, ← ZMod.natCast_mod ((a % m) ^ e) m, h]

private theorem z5_3_2 : ∀ x : ZMod 5, let y := (3 : ZMod 5) - x
    x ^ 6 - x ^ 5 * y + x ^ 4 * y ^ 2 - x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x * y ^ 5 + y ^ 6 ≠ 2 := by decide

private theorem z5_2_2 : ∀ x : ZMod 5, let y := (2 : ZMod 5) - x
    x ^ 6 - x ^ 5 * y + x ^ 4 * y ^ 2 - x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x * y ^ 5 + y ^ 6 ≠ 2 := by decide

private theorem z5_4_3 : ∀ x : ZMod 5, let y := (4 : ZMod 5) - x
    x ^ 6 - x ^ 5 * y + x ^ 4 * y ^ 2 - x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x * y ^ 5 + y ^ 6 ≠ 3 := by decide

private theorem z19_16_2 : ∀ x : ZMod 19, let y := (16 : ZMod 19) - x
    x ^ 6 - x ^ 5 * y + x ^ 4 * y ^ 2 - x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x * y ^ 5 + y ^ 6 ≠ 2 := by decide

private theorem z19_16_16 : ∀ x : ZMod 19, let y := (16 : ZMod 19) - x
    x ^ 6 - x ^ 5 * y + x ^ 4 * y ^ 2 - x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x * y ^ 5 + y ^ 6 ≠ 16 := by decide

private theorem z19_9_9 : ∀ x : ZMod 19, let y := (9 : ZMod 19) - x
    x ^ 6 - x ^ 5 * y + x ^ 4 * y ^ 2 - x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x * y ^ 5 + y ^ 6 ≠ 9 := by decide

private theorem z23_9_11 : ∀ x : ZMod 23, let y := (9 : ZMod 23) - x
    x ^ 6 - x ^ 5 * y + x ^ 4 * y ^ 2 - x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x * y ^ 5 + y ^ 6 ≠ 11 := by decide

private theorem z37_3_7 : ∀ x : ZMod 37, let y := (3 : ZMod 37) - x
    x ^ 6 - x ^ 5 * y + x ^ 4 * y ^ 2 - x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x * y ^ 5 + y ^ 6 ≠ 7 := by decide

private theorem zmod37_pow37 (x : ZMod 37) : x ^ 37 = x := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact ZMod.pow_card x

private theorem z5_pow_3_13 : ((3 : ℕ) : ZMod 5) ^ 13 = 3 := by
  rw [zmod_pow_mod 5 3 13 3 (by decide), Nat.cast_ofNat]

private theorem z5_pow_547_13 : ((547 : ℕ) : ZMod 5) ^ 13 = 2 := by
  rw [zmod_pow_mod 5 547 13 2 (by decide), Nat.cast_ofNat]

private theorem z5_pow_3_31 : ((3 : ℕ) : ZMod 5) ^ 31 = 2 := by
  rw [zmod_pow_mod 5 3 31 2 (by decide), Nat.cast_ofNat]

private theorem z5_pow_673_31 : ((673 : ℕ) : ZMod 5) ^ 31 = 2 := by
  rw [zmod_pow_mod 5 673 31 2 (by decide), Nat.cast_ofNat]

private theorem z37_pow_3_37 : ((3 : ℕ) : ZMod 37) ^ 37 = 3 := by
  rw [zmod37_pow37, Nat.cast_ofNat]

private theorem z37_pow_673_37 : ((673 : ℕ) : ZMod 37) ^ 37 = 7 := by
  rw [zmod37_pow37, ← ZMod.natCast_mod 673 37, show 673 % 37 = 7 by decide, Nat.cast_ofNat]

private theorem z19_pow_4_11 : ((4 : ℕ) : ZMod 19) ^ 11 = 16 := by
  rw [zmod_pow_mod 19 4 11 16 (by decide), Nat.cast_ofNat]

private theorem z19_pow_3319_11 : ((3319 : ℕ) : ZMod 19) ^ 11 = 2 := by
  rw [zmod_pow_mod 19 3319 11 2 (by decide), Nat.cast_ofNat]

private theorem z23_pow_4_19 : ((4 : ℕ) : ZMod 23) ^ 19 = 9 := by
  rw [zmod_pow_mod 23 4 19 9 (by decide), Nat.cast_ofNat]

private theorem z23_pow_3319_19 : ((3319 : ℕ) : ZMod 23) ^ 19 = 11 := by
  rw [zmod_pow_mod 23 3319 19 11 (by decide), Nat.cast_ofNat]

private theorem z19_pow_3823_11 : ((3823 : ℕ) : ZMod 19) ^ 11 = 16 := by
  rw [zmod_pow_mod 19 3823 11 16 (by decide), Nat.cast_ofNat]

private theorem z5_pow_4_13 : ((4 : ℕ) : ZMod 5) ^ 13 = 4 := by
  rw [zmod_pow_mod 5 4 13 4 (by decide), Nat.cast_ofNat]

private theorem z5_pow_3823_13 : ((3823 : ℕ) : ZMod 5) ^ 13 = 3 := by
  rw [zmod_pow_mod 5 3823 13 3 (by decide), Nat.cast_ofNat]

private theorem z5_pow_4_41 : ((4 : ℕ) : ZMod 5) ^ 41 = 4 := by
  rw [zmod_pow_mod 5 4 41 4 (by decide), Nat.cast_ofNat]

private theorem z5_pow_3823_41 : ((3823 : ℕ) : ZMod 5) ^ 41 = 3 := by
  rw [zmod_pow_mod 5 3823 41 3 (by decide), Nat.cast_ofNat]

private theorem z5_pow_4_53 : ((4 : ℕ) : ZMod 5) ^ 53 = 4 := by
  rw [zmod_pow_mod 5 4 53 4 (by decide), Nat.cast_ofNat]

private theorem z5_pow_3823_53 : ((3823 : ℕ) : ZMod 5) ^ 53 = 3 := by
  rw [zmod_pow_mod 5 3823 53 3 (by decide), Nat.cast_ofNat]

private theorem z19_pow_4_67 : ((4 : ℕ) : ZMod 19) ^ 67 = 9 := by
  rw [zmod_pow_mod 19 4 67 9 (by decide), Nat.cast_ofNat]

private theorem z19_pow_3823_67 : ((3823 : ℕ) : ZMod 19) ^ 67 = 9 := by
  rw [zmod_pow_mod 19 3823 67 9 (by decide), Nat.cast_ofNat]

private theorem z19_pow_4_83 : ((4 : ℕ) : ZMod 19) ^ 83 = 16 := by
  rw [zmod_pow_mod 19 4 83 16 (by decide), Nat.cast_ofNat]

private theorem z19_pow_3823_83 : ((3823 : ℕ) : ZMod 19) ^ 83 = 16 := by
  rw [zmod_pow_mod 19 3823 83 16 (by decide), Nat.cast_ofNat]

private theorem elim_s3_all_r {a b r j : ℕ} (hb : 0 < b) (hrP : r.Prime) (hrO : Odd r) (hr11 : 11 ≤ r)
    (hs : a + b = 3 ^ r) (hcop : a.Coprime 3) (hj : 0 < j)
    (ht43 : 43 ≤ 3 ^ 6 - 7 * j) (ht42 : (3 ^ 6 - 7 * j) % 42 = 1)
    (hsupp : ∀ l : ℕ, l.Prime → l ∣ 3 ^ 6 - 7 * j → 14 ∣ l - 1)
    (hgap : r * (7 * j) < 6 * (3 ^ 6 - 7 * j))
    (hrj7 : (r * j) % 7 = 0 ∨ (r * j) % 7 = 2 ∨ (r * j) % 7 = 3)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = (3 ^ 6 - 7 * j) ^ r) : False := by
  set t := 3 ^ 6 - 7 * j
  have h36 : 3 ^ 6 = 729 := by decide
  have ht_def : t = 729 - 7 * j := by dsimp only [t]; rw [h36]
  have hmod9 := mod9_3s_pin_r hb hr11 hs hcop (dvd_refl 3) ht43 ht42 heq
  have hr_ne3 : r % 3 = 1 ∨ r % 3 = 2 := by
    have hnd : ¬ 3 ∣ r := fun hd => by
      rcases (Nat.dvd_prime hrP).mp hd with h1 | h3
      · omega
      · omega
    omega
  have ht126 : t % 126 = 43 ∨ t % 126 = 85 := by
    rcases hr_ne3 with h1 | h2
    · exact Or.inl (hmod9.1 h1).1
    · exact Or.inr (hmod9.2 h2).1
  have h11j : 11 * (7 * j) < 6 * t := lt_of_le_of_lt (Nat.mul_le_mul_right (7 * j) hr11) hgap
  have ht_cases : (t = 547 ∧ j = 26) ∨ t = 589 ∨ (t = 673 ∧ j = 8) ∨ t = 715 := by omega
  rcases ht_cases with ⟨ht547, rfl⟩ | ht589 | ⟨ht673, rfl⟩ | ht715
  · have hr1 : r % 3 = 1 := by
      rcases hr_ne3 with h1 | h2
      · exact h1
      · have h85 := (hmod9.2 h2).1; omega
    obtain ⟨m, hm⟩ := hrO
    have hr_eq : r = 13 := by omega
    subst hr_eq
    have heq' : (a ^ 7 + b ^ 7) / (a + b) = 547 ^ 13 := by simpa [t, ht547] using heq
    exact no_phi7_zmod hb hs heq' 3 2 z5_pow_3_13 z5_pow_547_13 z5_3_2
  · have hd19 : 19 ∣ 3 ^ 6 - 7 * j := by change 19 ∣ t; rw [ht589]; decide
    exact absurd (hsupp 19 (by decide) hd19) (by decide)
  · have hr1 : r % 3 = 1 := by
      rcases hr_ne3 with h1 | h2
      · exact h1
      · have h85 := (hmod9.2 h2).1; omega
    obtain ⟨m, hm⟩ := hrO
    have hr_cases : r = 31 ∨ r = 37 ∨ r = 49 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · have heq' : (a ^ 7 + b ^ 7) / (a + b) = 673 ^ 31 := by simpa [t, ht673] using heq
      exact no_phi7_zmod hb hs heq' 2 2 z5_pow_3_31 z5_pow_673_31 z5_2_2
    · have heq' : (a ^ 7 + b ^ 7) / (a + b) = 673 ^ 37 := by simpa [t, ht673] using heq
      exact no_phi7_zmod hb hs heq' 3 7 z37_pow_3_37 z37_pow_673_37 z37_3_7
    · exact absurd hrP (by decide)
  · have hd5 : 5 ∣ 3 ^ 6 - 7 * j := by change 5 ∣ t; rw [ht715]; decide
    exact absurd (hsupp 5 (by decide) hd5) (by decide)

private theorem elim_s4_all_r {a b r j : ℕ} (hb : 0 < b) (hrP : r.Prime) (hrO : Odd r) (hr11 : 11 ≤ r)
    (hs : a + b = 4 ^ r) (hj : 0 < j)
    (ht168 : (4 ^ 6 - 7 * j) % 168 = 127)
    (hsupp : ∀ l : ℕ, l.Prime → l ∣ 4 ^ 6 - 7 * j → 14 ∣ l - 1)
    (hgap : r * (7 * j) < 6 * (4 ^ 6 - 7 * j))
    (hrj7 : (r * j) % 7 = 0 ∨ (r * j) % 7 = 2 ∨ (r * j) % 7 = 3)
    (heq : (a ^ 7 + b ^ 7) / (a + b) = (4 ^ 6 - 7 * j) ^ r) : False := by
  set t := 4 ^ 6 - 7 * j
  have h46 : 4 ^ 6 = 4096 := by decide
  have ht_def : t = 4096 - 7 * j := by dsimp only [t]; rw [h46]
  have h11j : 11 * (7 * j) < 6 * t := lt_of_le_of_lt (Nat.mul_le_mul_right (7 * j) hr11) hgap
  have ht_cases : t = 2815 ∨ t = 2983 ∨ t = 3151 ∨ (t = 3319 ∧ j = 111) ∨
      t = 3487 ∨ t = 3655 ∨ (t = 3823 ∧ j = 39) ∨ t = 3991 := by omega
  rcases ht_cases with ht | ht | ht | ⟨ht, rfl⟩ | ht | ht | ⟨ht, rfl⟩ | ht
  · exact absurd (hsupp 5 (by decide) (by rw [ht]; decide)) (by decide)
  · exact absurd (hsupp 19 (by decide) (by rw [ht]; decide)) (by decide)
  · exact absurd (hsupp 23 (by decide) (by rw [ht]; decide)) (by decide)
  · obtain ⟨m, hm⟩ := hrO
    have hr_cases : r = 11 ∨ r = 19 ∨ r = 21 ∨ r = 25 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl
    · exact no_phi7_zmod hb hs (by simpa [t, ht] using heq) 16 2 z19_pow_4_11 z19_pow_3319_11 z19_16_2
    · exact no_phi7_zmod hb hs (by simpa [t, ht] using heq) 9 11 z23_pow_4_19 z23_pow_3319_19 z23_9_11
    · exact absurd hrP (by decide)
    · exact absurd hrP (by decide)
  · exact absurd (hsupp 11 (by decide) (by rw [ht]; decide)) (by decide)
  · exact absurd (hsupp 5 (by decide) (by rw [ht]; decide)) (by decide)
  · obtain ⟨m, hm⟩ := hrO
    have hr_cases : r = 11 ∨ r = 13 ∨ r = 21 ∨ r = 25 ∨ r = 27 ∨ r = 35 ∨ r = 39 ∨
        r = 41 ∨ r = 49 ∨ r = 53 ∨ r = 55 ∨ r = 63 ∨ r = 67 ∨ r = 69 ∨ r = 77 ∨ r = 81 ∨ r = 83 := by
      omega
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_phi7_zmod hb hs (by simpa [t, ht] using heq) 16 16 z19_pow_4_11 z19_pow_3823_11 z19_16_16
    · exact no_phi7_zmod hb hs (by simpa [t, ht] using heq) 4 3 z5_pow_4_13 z5_pow_3823_13 z5_4_3
    · exact absurd hrP (by decide)
    · exact absurd hrP (by decide)
    · exact absurd hrP (by decide)
    · exact absurd hrP (by decide)
    · exact absurd hrP (by decide)
    · exact no_phi7_zmod hb hs (by simpa [t, ht] using heq) 4 3 z5_pow_4_41 z5_pow_3823_41 z5_4_3
    · exact absurd hrP (by decide)
    · exact no_phi7_zmod hb hs (by simpa [t, ht] using heq) 4 3 z5_pow_4_53 z5_pow_3823_53 z5_4_3
    · exact absurd hrP (by decide)
    · exact absurd hrP (by decide)
    · exact no_phi7_zmod hb hs (by simpa [t, ht] using heq) 9 9 z19_pow_4_67 z19_pow_3823_67 z19_9_9
    · exact absurd hrP (by decide)
    · exact absurd hrP (by decide)
    · exact absurd hrP (by decide)
    · exact no_phi7_zmod hb hs (by simpa [t, ht] using heq) 16 16 z19_pow_4_83 z19_pow_3823_83 z19_16_16
  · exact absurd (hsupp 13 (by decide) (by rw [ht]; decide)) (by decide)

private theorem b_ge_two_r_add_one {a b r : ℕ} (hb : 0 < b) (hrO : Odd r) (hr11 : 11 ≤ r)
    (hwit : ∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ a ∧ m ∣ b ∧
      q ∣ a ^ 2 + a * b + b ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧
      r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1) : 2 * r + 1 ≤ b := by
  obtain ⟨_, m, _, _, hmP, _, _, hmb, _, _, _, _, _, hrm, _⟩ := hwit
  have hm_ne2 : m ≠ 2 := by
    intro h2
    rw [h2] at hrm
    have hle := Nat.le_of_dvd (by decide) hrm
    omega
  have hm_odd : m % 2 = 1 := by
    rcases hmP.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hm_ne2
    · exact hodd
  have hm2 : 2 ≤ m := hmP.two_le
  have h2m : 2 ∣ m - 1 := by omega
  have hcop2r : Nat.Coprime 2 r := by
    obtain ⟨k, hk⟩ := hrO
    exact Nat.coprime_two_left.mpr ⟨k, hk⟩
  have h2rm : 2 * r ∣ m - 1 := hcop2r.mul_dvd_of_dvd_of_dvd h2m hrm
  have hm_pos : 0 < m - 1 := by omega
  have hle : 2 * r ≤ m - 1 := Nat.le_of_dvd hm_pos h2rm
  have hmb_le : m ≤ b := Nat.le_of_dvd hb hmb
  omega

private theorem eleven_mul_s6_lt_seventeen_t {r s t : ℕ} (hr11 : 11 ≤ r)
    (hs6 : r * s ^ 6 < (r + 6) * t) : 11 * s ^ 6 < 17 * t := by
  have h1 : 11 * (r * s ^ 6) < 11 * ((r + 6) * t) := Nat.mul_lt_mul_of_pos_left hs6 (by decide)
  have h3 : 11 * (r + 6) ≤ 17 * r := by omega
  have h4 : 11 * ((r + 6) * t) ≤ r * (17 * t) := by
    calc
      11 * ((r + 6) * t) = (11 * (r + 6)) * t := by ring
      _ ≤ (17 * r) * t := Nat.mul_le_mul_right t h3
      _ = r * (17 * t) := by ring
  have h2 : r * (11 * s ^ 6) < r * (17 * t) := by
    calc
      r * (11 * s ^ 6) = 11 * (r * s ^ 6) := by ring
      _ < 11 * ((r + 6) * t) := h1
      _ ≤ r * (17 * t) := h4
  exact Nat.lt_of_mul_lt_mul_left h2

private theorem t_ge_10123 {r s t : ℕ} (hr11 : 11 ≤ r) (hs5 : 5 ≤ s)
    (hs6 : r * s ^ 6 < (r + 6) * t) (ht42 : t % 42 = 1) : 10123 ≤ t := by
  have h56 : 15625 ≤ s ^ 6 := by simpa using Nat.pow_le_pow_left hs5 6
  have h11 : 11 * s ^ 6 < 17 * t := eleven_mul_s6_lt_seventeen_t hr11 hs6
  omega

private theorem t_ge_343897 {r s t : ℕ} (hr11 : 11 ≤ r) (hs9 : 9 ≤ s)
    (hs6 : r * s ^ 6 < (r + 6) * t) (ht42 : t % 42 = 1) : 343897 ≤ t := by
  have h96 : 531441 ≤ s ^ 6 := by simpa using Nat.pow_le_pow_left hs9 6
  have h11 : 11 * s ^ 6 < 17 * t := eleven_mul_s6_lt_seventeen_t hr11 hs6
  omega

private theorem t_ge_30199 {r s t : ℕ} (hr11 : 11 ≤ r) (hs6_ge : 6 ≤ s)
    (hs6 : r * s ^ 6 < (r + 6) * t) (ht168 : t % 168 = 127) : 30199 ≤ t := by
  have h66 : 46656 ≤ s ^ 6 := by simpa using Nat.pow_le_pow_left hs6_ge 6
  have h11 : 11 * s ^ 6 < 17 * t := eleven_mul_s6_lt_seventeen_t hr11 hs6
  omega

private theorem dvd2048_of_even_s {a b r s : ℕ} (hr11 : 11 ≤ r) (hs : a + b = s ^ r)
    (h2s : 2 ∣ s) : 2048 ∣ a + b := by
  rw [hs]
  have h1 := dvd_trans (pow_dvd_pow 2 hr11) (pow_dvd_pow_of_dvd h2s r)
  simpa using h1

private theorem dvd6_of_even_dvd3 {j : ℕ} (he : Even j) (h3 : 3 ∣ j) : 6 ∣ j :=
  (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) h3

private theorem s_ge5_of_odd_ne3 {s : ℕ} (hs3 : 3 ≤ s) (hsO : Odd s) (hne3 : s ≠ 3) : 5 ≤ s := by
  obtain ⟨k, hk⟩ := hsO; omega

private theorem s_ge9_of_odd_3dvd_ne3 {s : ℕ} (hsO : Odd s) (h3s : 3 ∣ s) (hne3 : s ≠ 3) : 9 ≤ s := by
  obtain ⟨k, hk⟩ := hsO
  obtain ⟨m, hm⟩ := h3s
  omega

private theorem s_ge6_of_even_ge4_ne4 {s : ℕ} (hs4 : 4 ≤ s) (h2s : 2 ∣ s) (hne4 : s ≠ 4) : 6 ≤ s := by
  obtain ⟨k, hk⟩ := h2s; omega

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2.H4 := by
  intro h1 h2 h3 a b r s j hb hba hcop hrP hrO hr11 hn7ab hs hs3 hj hcop_as hcop_bs hn7s
    t ht43 ht42 hcop_st hn7t h2s_hyp hsupp _ _ h7jb hwit heq
  obtain ⟨_, hgap, hs6_lt, hdiff_nat, hfac_nat⟩ := alg_identities_r hb hba hr11 hs ht43 heq
  have hrj7 := mod7_rj_pin hs hn7s ht43 ht42 hfac_nat
  have hb_ge := b_ge_two_r_add_one hb hrO hr11 hwit
  have hne3 : s ≠ 3 := by
    intro hs_eq; subst hs_eq
    exact elim_s3_all_r hb hrP hrO hr11 hs hcop_as hj ht43 ht42 hsupp hgap hrj7 heq
  have hne4 : s ≠ 4 := by
    intro hs_eq; subst hs_eq
    have h4_168 := (h2s_hyp (by decide : 2 ∣ 4)).2.1
    exact elim_s4_all_r hb hrP hrO hr11 hs hj h4_168 hsupp hgap hrj7 heq
  by_cases h2s : 2 ∣ s
  · obtain ⟨hs4, ht168, _⟩ := h2s_hyp h2s
    have hs6_ge : 6 ≤ s := s_ge6_of_even_ge4_ne4 hs4 h2s hne4
    have ht_big : 30199 ≤ s ^ 6 - 7 * j := t_ge_30199 hr11 hs6_ge hs6_lt ht168
    have h2048 : 2048 ∣ a + b := dvd2048_of_even_s hr11 hs h2s
    have hn3_j : ¬ 3 ∣ s → 3 ∣ j := fun hn3 => not_dvd3_s_dvd3_j hn3 ht43 ht42
    have h3_pin : 3 ∣ s →
        (r % 3 = 1 → (s ^ 6 - 7 * j) % 126 = 43 ∧ j % 9 = 8) ∧
        (r % 3 = 2 → (s ^ 6 - 7 * j) % 126 = 85 ∧ j % 9 = 2) := fun h3s =>
      mod9_3s_pin_r hb hr11 hs hcop_as h3s ht43 ht42 heq
    exact h3 a b r s j hb hba hcop hrP hrO hr11 hn7ab hs h2s hs6_ge hj hcop_as hcop_bs hn7s
      ht_big ht168 hcop_st hn7t h2048 hrj7 hn3_j h3_pin hsupp hgap hs6_lt h7jb hb_ge
      hdiff_nat hfac_nat hwit heq
  · have hsO : Odd s := Nat.not_even_iff_odd.mp (fun he => h2s (even_iff_two_dvd.mp he))
    have hjE : Even j := odd_s_even_j hrO hs hsO ht42 hfac_nat
    by_cases h3s : 3 ∣ s
    · have hs9 : 9 ≤ s := s_ge9_of_odd_3dvd_ne3 hsO h3s hne3
      have ht_big : 343897 ≤ s ^ 6 - 7 * j := t_ge_343897 hr11 hs9 hs6_lt ht42
      obtain ⟨hmod1, hmod2⟩ := mod9_3s_pin_r hb hr11 hs hcop_as h3s ht43 ht42 heq
      exact h2 a b r s j hb hba hcop hrP hrO hr11 hn7ab hs hsO h3s hs9 hj hcop_as hcop_bs hn7s
        ht_big ht42 hcop_st hn7t hjE hrj7 hmod1 hmod2 hsupp hgap hs6_lt h7jb hb_ge
        hdiff_nat hfac_nat hwit heq
    · have hs5 : 5 ≤ s := s_ge5_of_odd_ne3 hs3 hsO hne3
      have ht_big : 10123 ≤ s ^ 6 - 7 * j := t_ge_10123 hr11 hs5 hs6_lt ht42
      have h3j : 3 ∣ j := not_dvd3_s_dvd3_j h3s ht43 ht42
      have h6j : 6 ∣ j := dvd6_of_even_dvd3 hjE h3j
      exact h1 a b r s j hb hba hcop hrP hrO hr11 hn7ab hs hsO h3s hs5 hj hcop_as hcop_bs hn7s
        ht_big ht42 hcop_st hn7t h6j hrj7 hsupp hgap hs6_lt h7jb hb_ge
        hdiff_nat hfac_nat hwit heq

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1
