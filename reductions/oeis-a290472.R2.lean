import OMAStatements.S_oeis_a290472
import Mathlib

/-!
# Reduction of OEIS A290472 (Sun: `6n+1 = x^2 + 3y^2 + 7z^2`, `x` positive)

`OMA.S_oeis_a290472.main` is the conjunction of

(A) `0 < a n` for every `n`,
(B) `a n = 1` exactly for `n` in the OEIS exception list `S`, and
(C) `6n+5 = 2x^2 + 3y^2 + 5z^2` with `y > 0`, for every `n`,

where `a n` counts the triples `x, y, z >= 0` with `x >= 1` and `x^2 + 3y^2 + 7z^2 = 6n+1`.

**This file proves the complete finite determination for `n <= 286`** (the largest element of `S`):
for every `n <= 286` it shows `0 < a n` and `a n = 1` exactly on `S`.  Two mechanisms, no
`native_decide`:

* the twenty-one exceptional arguments `n in S` are counted exactly in the kernel on their
  own shrunken box (each summand is nonnegative, so a coordinate whose summand alone exceeds
  `6n+1` cannot occur; `shrink`);
* every other `n <= 286` gets **two explicit distinct representations**, which by
  `Finset.card_le_card` and `Finset.card_pair` gives `1 < a n`, hence `0 < a n` and `a n != 1`.
  This is a kernel check of two candidate witnesses per argument, far cheaper than enumerating
  the whole `(6n+2)^3` box.

The three infinite statements are left as `H1`, `H2`, `H3`: `H1` and `H2` are the first two
conjuncts of the target restricted to `n > 286`, while `H3` is the unrestricted third conjunct;
`main` glues them by `type_of%`.

Scope and credit.  We certify exactly the range that the OEIS range comment does not cover:
`n <= 286`, which contains the whole exception list.  The OEIS entry itself records, in support of
Sun's first conjecture, "a(n) > 1 for 286 < n <= 10^7" (Charles R Greathouse IV, Aug 04 2017), so
we make no claim beyond `n = 286`: that range is already published and is left to `H2`.

Sources: OEIS A290472, https://oeis.org/A290472 (Zhi-Wei Sun); the range note is by
Charles R Greathouse IV (OEIS A290472 comment, Aug 04 2017).
-/

namespace OMA.R_oeis_a290472_R2

open OMA.S_oeis_a290472

/-- The counting predicate of `a`. -/
private abbrev P (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  0 < t.1 ∧ t.1 ^ 2 + 3 * t.2.1 ^ 2 + 7 * t.2.2 ^ 2 = 6 * n + 1

/-- Flat membership in a threefold product box. -/
private lemma mem_box {Bx By Bz : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ (Finset.range Bx ×ˢ Finset.range By ×ˢ Finset.range Bz) ↔
      t.1 < Bx ∧ t.2.1 < By ∧ t.2.2 < Bz := by
  simp [Finset.mem_product]

/-- Shrinking the counting box: a coordinate whose own summand already exceeds `6n+1` cannot
occur, so the count over the full `(6n+2)^3` box equals the count over `Bx × By × Bz`. -/
private lemma shrink {n Bx By Bz : ℕ}
    (hx : 6 * n + 1 < Bx ^ 2) (hy : 6 * n + 1 < 3 * By ^ 2) (hz : 6 * n + 1 < 7 * Bz ^ 2)
    (hx1 : Bx ≤ 6 * n + 2) (hy1 : By ≤ 6 * n + 2) (hz1 : Bz ≤ 6 * n + 2) :
    a n = (Finset.filter (P n) (Finset.range Bx ×ˢ Finset.range By ×ˢ
      Finset.range Bz)).card := by
  unfold a
  rw [show (Finset.range (6 * n + 2) ×ˢ Finset.range (6 * n + 2) ×ˢ
      Finset.range (6 * n + 2)).filter
      (fun t : ℕ × ℕ × ℕ =>
        0 < t.1 ∧ t.1 ^ 2 + 3 * t.2.1 ^ 2 + 7 * t.2.2 ^ 2 = 6 * n + 1)
      = Finset.filter (P n) (Finset.range (6 * n + 2) ×ˢ Finset.range (6 * n + 2) ×ˢ
        Finset.range (6 * n + 2)) from rfl]
  have hset :
      Finset.filter (P n) (Finset.range (6 * n + 2) ×ˢ Finset.range (6 * n + 2) ×ˢ
          Finset.range (6 * n + 2))
        = Finset.filter (P n) (Finset.range Bx ×ˢ Finset.range By ×ˢ
          Finset.range Bz) := by
    ext t
    simp only [Finset.mem_filter, mem_box, P]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h0, he⟩
      refine ⟨⟨?_, ?_, ?_⟩, h0, he⟩
      · by_contra hge
        push Not at hge
        have := Nat.pow_le_pow_left hge 2
        omega
      · by_contra hge
        push Not at hge
        have := Nat.pow_le_pow_left hge 2
        omega
      · by_contra hge
        push Not at hge
        have := Nat.pow_le_pow_left hge 2
        omega
    · rintro ⟨⟨h1, h2, h3⟩, h0, he⟩
      exact ⟨⟨by omega, by omega, by omega⟩, h0, he⟩
  rw [hset]

/-- Two distinct representations force `1 < a n`. -/
private lemma rep2 {n Bx By Bz x1 y1 z1 x2 y2 z2 : ℕ}
    (hx : 6 * n + 1 < Bx ^ 2) (hy : 6 * n + 1 < 3 * By ^ 2) (hz : 6 * n + 1 < 7 * Bz ^ 2)
    (hx1 : Bx ≤ 6 * n + 2) (hy1 : By ≤ 6 * n + 2) (hz1 : Bz ≤ 6 * n + 2)
    (p1 : 0 < x1) (e1 : x1 ^ 2 + 3 * y1 ^ 2 + 7 * z1 ^ 2 = 6 * n + 1)
    (c1 : x1 < Bx ∧ y1 < By ∧ z1 < Bz)
    (p2 : 0 < x2) (e2 : x2 ^ 2 + 3 * y2 ^ 2 + 7 * z2 ^ 2 = 6 * n + 1)
    (c2 : x2 < Bx ∧ y2 < By ∧ z2 < Bz)
    (hne : (x1, y1, z1) ≠ (x2, y2, z2)) : 1 < a n := by
  rw [shrink hx hy hz hx1 hy1 hz1]
  have m1 : (x1, y1, z1) ∈ Finset.filter (P n) (Finset.range Bx ×ˢ Finset.range By ×ˢ
      Finset.range Bz) := by
    simp only [Finset.mem_filter, mem_box, P]
    exact ⟨c1, p1, e1⟩
  have m2 : (x2, y2, z2) ∈ Finset.filter (P n) (Finset.range Bx ×ˢ Finset.range By ×ˢ
      Finset.range Bz) := by
    simp only [Finset.mem_filter, mem_box, P]
    exact ⟨c2, p2, e2⟩
  have hsub : ({(x1, y1, z1), (x2, y2, z2)} : Finset (ℕ × ℕ × ℕ)) ⊆
      Finset.filter (P n) (Finset.range Bx ×ˢ Finset.range By ×ˢ Finset.range Bz) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact m1
    · exact m2
  have hc : ({(x1, y1, z1), (x2, y2, z2)} : Finset (ℕ × ℕ × ℕ)).card = 2 :=
    Finset.card_pair hne
  have := Finset.card_le_card hsub
  omega

private theorem certS_0 : a 0 = 1 := by
  rw [shrink (n := 0) (Bx := 2) (By := 1) (Bz := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_1 : a 1 = 1 := by
  rw [shrink (n := 1) (Bx := 3) (By := 2) (Bz := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_2 : a 2 = 1 := by
  rw [shrink (n := 2) (Bx := 4) (By := 3) (Bz := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_4 : a 4 = 1 := by
  rw [shrink (n := 4) (Bx := 6) (By := 3) (Bz := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_5 : a 5 = 1 := by
  rw [shrink (n := 5) (Bx := 6) (By := 4) (Bz := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_9 : a 9 = 1 := by
  rw [shrink (n := 9) (Bx := 8) (By := 5) (Bz := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_10 : a 10 = 1 := by
  rw [shrink (n := 10) (Bx := 8) (By := 5) (Bz := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_12 : a 12 = 1 := by
  rw [shrink (n := 12) (Bx := 9) (By := 5) (Bz := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_14 : a 14 = 1 := by
  rw [shrink (n := 14) (Bx := 10) (By := 6) (Bz := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_16 : a 16 = 1 := by
  rw [shrink (n := 16) (Bx := 10) (By := 6) (Bz := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_17 : a 17 = 1 := by
  rw [shrink (n := 17) (Bx := 11) (By := 6) (Bz := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_24 : a 24 = 1 := by
  rw [shrink (n := 24) (Bx := 13) (By := 7) (Bz := 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_30 : a 30 = 1 := by
  rw [shrink (n := 30) (Bx := 14) (By := 8) (Bz := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_34 : a 34 = 1 := by
  rw [shrink (n := 34) (Bx := 15) (By := 9) (Bz := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_66 : a 66 = 1 := by
  rw [shrink (n := 66) (Bx := 20) (By := 12) (Bz := 8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_84 : a 84 = 1 := by
  rw [shrink (n := 84) (Bx := 23) (By := 13) (Bz := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_86 : a 86 = 1 := by
  rw [shrink (n := 86) (Bx := 23) (By := 14) (Bz := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_116 : a 116 = 1 := by
  rw [shrink (n := 116) (Bx := 27) (By := 16) (Bz := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_124 : a 124 = 1 := by
  rw [shrink (n := 124) (Bx := 28) (By := 16) (Bz := 11) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_152 : a 152 = 1 := by
  rw [shrink (n := 152) (Bx := 31) (By := 18) (Bz := 12) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem certS_286 : a 286 = 1 := by
  rw [shrink (n := 286) (Bx := 42) (By := 24) (Bz := 16) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel
private theorem rep_3 : 1 < a 3 :=
  rep2 (n := 3) (Bx := 5) (By := 3) (Bz := 2) (x1 := 4) (y1 := 1) (z1 := 0)
    (x2 := 3) (y2 := 1) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_6 : 1 < a 6 :=
  rep2 (n := 6) (Bx := 7) (By := 4) (Bz := 3) (x1 := 5) (y1 := 2) (z1 := 0)
    (x2 := 3) (y2 := 0) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_7 : 1 < a 7 :=
  rep2 (n := 7) (Bx := 7) (By := 4) (Bz := 3) (x1 := 4) (y1 := 3) (z1 := 0)
    (x2 := 6) (y2 := 0) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_8 : 1 < a 8 :=
  rep2 (n := 8) (Bx := 8) (By := 5) (Bz := 3) (x1 := 7) (y1 := 0) (z1 := 0)
    (x2 := 1) (y2 := 4) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_11 : 1 < a 11 :=
  rep2 (n := 11) (Bx := 9) (By := 5) (Bz := 4) (x1 := 8) (y1 := 1) (z1 := 0)
    (x2 := 6) (y2 := 1) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_13 : 1 < a 13 :=
  rep2 (n := 13) (Bx := 9) (By := 6) (Bz := 4) (x1 := 2) (y1 := 5) (z1 := 0)
    (x2 := 4) (y2 := 0) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_15 : 1 < a 15 :=
  rep2 (n := 15) (Bx := 10) (By := 6) (Bz := 4) (x1 := 8) (y1 := 3) (z1 := 0)
    (x2 := 4) (y2 := 5) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_18 : 1 < a 18 :=
  rep2 (n := 18) (Bx := 11) (By := 7) (Bz := 4) (x1 := 1) (y1 := 6) (z1 := 0)
    (x2 := 9) (y2 := 0) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_19 : 1 < a 19 :=
  rep2 (n := 19) (Bx := 11) (By := 7) (Bz := 5) (x1 := 9) (y1 := 3) (z1 := 1)
    (x2 := 7) (y2 := 1) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_20 : 1 < a 20 :=
  rep2 (n := 20) (Bx := 12) (By := 7) (Bz := 5) (x1 := 11) (y1 := 0) (z1 := 0)
    (x2 := 9) (y2 := 2) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_21 : 1 < a 21 :=
  rep2 (n := 21) (Bx := 12) (By := 7) (Bz := 5) (x1 := 10) (y1 := 3) (z1 := 0)
    (x2 := 8) (y2 := 0) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_22 : 1 < a 22 :=
  rep2 (n := 22) (Bx := 12) (By := 7) (Bz := 5) (x1 := 11) (y1 := 2) (z1 := 0)
    (x2 := 5) (y2 := 6) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_23 : 1 < a 23 :=
  rep2 (n := 23) (Bx := 12) (By := 7) (Bz := 5) (x1 := 8) (y1 := 5) (z1 := 0)
    (x2 := 6) (y2 := 5) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_25 : 1 < a 25 :=
  rep2 (n := 25) (Bx := 13) (By := 8) (Bz := 5) (x1 := 2) (y1 := 7) (z1 := 0)
    (x2 := 12) (y2 := 0) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_26 : 1 < a 26 :=
  rep2 (n := 26) (Bx := 13) (By := 8) (Bz := 5) (x1 := 7) (y1 := 6) (z1 := 0)
    (x2 := 9) (y2 := 4) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_27 : 1 < a 27 :=
  rep2 (n := 27) (Bx := 13) (By := 8) (Bz := 5) (x1 := 4) (y1 := 7) (z1 := 0)
    (x2 := 12) (y2 := 2) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_28 : 1 < a 28 :=
  rep2 (n := 28) (Bx := 14) (By := 8) (Bz := 5) (x1 := 13) (y1 := 0) (z1 := 0)
    (x2 := 11) (y2 := 4) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_29 : 1 < a 29 :=
  rep2 (n := 29) (Bx := 14) (By := 8) (Bz := 6) (x1 := 10) (y1 := 5) (z1 := 0)
    (x2 := 12) (y2 := 1) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_31 : 1 < a 31 :=
  rep2 (n := 31) (Bx := 14) (By := 8) (Bz := 6) (x1 := 11) (y1 := 1) (z1 := 3)
    (x2 := 7) (y2 := 5) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_32 : 1 < a 32 :=
  rep2 (n := 32) (Bx := 14) (By := 9) (Bz := 6) (x1 := 1) (y1 := 8) (z1 := 0)
    (x2 := 9) (y2 := 0) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_33 : 1 < a 33 :=
  rep2 (n := 33) (Bx := 15) (By := 9) (Bz := 6) (x1 := 14) (y1 := 1) (z1 := 0)
    (x2 := 12) (y2 := 4) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_35 : 1 < a 35 :=
  rep2 (n := 35) (Bx := 15) (By := 9) (Bz := 6) (x1 := 8) (y1 := 7) (z1 := 0)
    (x2 := 6) (y2 := 7) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_36 : 1 < a 36 :=
  rep2 (n := 36) (Bx := 15) (By := 9) (Bz := 6) (x1 := 13) (y1 := 4) (z1 := 0)
    (x2 := 5) (y2 := 8) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_37 : 1 < a 37 :=
  rep2 (n := 37) (Bx := 15) (By := 9) (Bz := 6) (x1 := 14) (y1 := 3) (z1 := 0)
    (x2 := 6) (y2 := 5) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_38 : 1 < a 38 :=
  rep2 (n := 38) (Bx := 16) (By := 9) (Bz := 6) (x1 := 11) (y1 := 6) (z1 := 0)
    (x2 := 3) (y2 := 8) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_39 : 1 < a 39 :=
  rep2 (n := 39) (Bx := 16) (By := 9) (Bz := 6) (x1 := 15) (y1 := 1) (z1 := 1)
    (x2 := 9) (y2 := 7) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_40 : 1 < a 40 :=
  rep2 (n := 40) (Bx := 16) (By := 9) (Bz := 6) (x1 := 7) (y1 := 8) (z1 := 0)
    (x2 := 9) (y2 := 4) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_41 : 1 < a 41 :=
  rep2 (n := 41) (Bx := 16) (By := 10) (Bz := 6) (x1 := 10) (y1 := 7) (z1 := 0)
    (x2 := 2) (y2 := 9) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_42 : 1 < a 42 :=
  rep2 (n := 42) (Bx := 16) (By := 10) (Bz := 7) (x1 := 15) (y1 := 0) (z1 := 2)
    (x2 := 1) (y2 := 0) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_43 : 1 < a 43 :=
  rep2 (n := 43) (Bx := 17) (By := 10) (Bz := 7) (x1 := 16) (y1 := 1) (z1 := 0)
    (x2 := 4) (y2 := 9) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_44 : 1 < a 44 :=
  rep2 (n := 44) (Bx := 17) (By := 10) (Bz := 7) (x1 := 15) (y1 := 2) (z1 := 2)
    (x2 := 1) (y2 := 2) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_45 : 1 < a 45 :=
  rep2 (n := 45) (Bx := 17) (By := 10) (Bz := 7) (x1 := 14) (y1 := 5) (z1 := 0)
    (x2 := 14) (y2 := 2) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_46 : 1 < a 46 :=
  rep2 (n := 46) (Bx := 17) (By := 10) (Bz := 7) (x1 := 13) (y1 := 6) (z1 := 0)
    (x2 := 5) (y2 := 0) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_47 : 1 < a 47 :=
  rep2 (n := 47) (Bx := 17) (By := 10) (Bz := 7) (x1 := 16) (y1 := 3) (z1 := 0)
    (x2 := 12) (y2 := 3) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_48 : 1 < a 48 :=
  rep2 (n := 48) (Bx := 18) (By := 10) (Bz := 7) (x1 := 17) (y1 := 0) (z1 := 0)
    (x2 := 5) (y2 := 2) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_49 : 1 < a 49 :=
  rep2 (n := 49) (Bx := 18) (By := 10) (Bz := 7) (x1 := 6) (y1 := 7) (z1 := 4)
    (x2 := 4) (y2 := 3) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_50 : 1 < a 50 :=
  rep2 (n := 50) (Bx := 18) (By := 11) (Bz := 7) (x1 := 17) (y1 := 2) (z1 := 0)
    (x2 := 1) (y2 := 10) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_51 : 1 < a 51 :=
  rep2 (n := 51) (Bx := 18) (By := 11) (Bz := 7) (x1 := 8) (y1 := 9) (z1 := 0)
    (x2 := 15) (y2 := 5) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_52 : 1 < a 52 :=
  rep2 (n := 52) (Bx := 18) (By := 11) (Bz := 7) (x1 := 11) (y1 := 8) (z1 := 0)
    (x2 := 3) (y2 := 8) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_53 : 1 < a 53 :=
  rep2 (n := 53) (Bx := 18) (By := 11) (Bz := 7) (x1 := 12) (y1 := 7) (z1 := 2)
    (x2 := 16) (y2 := 0) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_54 : 1 < a 54 :=
  rep2 (n := 54) (Bx := 19) (By := 11) (Bz := 7) (x1 := 5) (y1 := 10) (z1 := 0)
    (x2 := 5) (y2 := 4) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_55 : 1 < a 55 :=
  rep2 (n := 55) (Bx := 19) (By := 11) (Bz := 7) (x1 := 16) (y1 := 5) (z1 := 0)
    (x2 := 18) (y2 := 0) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_56 : 1 < a 56 :=
  rep2 (n := 56) (Bx := 19) (By := 11) (Bz := 7) (x1 := 17) (y1 := 4) (z1 := 0)
    (x2 := 3) (y2 := 10) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_57 : 1 < a 57 :=
  rep2 (n := 57) (Bx := 19) (By := 11) (Bz := 8) (x1 := 14) (y1 := 7) (z1 := 0)
    (x2 := 10) (y2 := 9) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_58 : 1 < a 58 :=
  rep2 (n := 58) (Bx := 19) (By := 11) (Bz := 8) (x1 := 7) (y1 := 10) (z1 := 0)
    (x2 := 15) (y2 := 2) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_59 : 1 < a 59 :=
  rep2 (n := 59) (Bx := 19) (By := 11) (Bz := 8) (x1 := 18) (y1 := 1) (z1 := 2)
    (x2 := 17) (y2 := 1) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_60 : 1 < a 60 :=
  rep2 (n := 60) (Bx := 20) (By := 11) (Bz := 8) (x1 := 19) (y1 := 0) (z1 := 0)
    (x2 := 13) (y2 := 8) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_61 : 1 < a 61 :=
  rep2 (n := 61) (Bx := 20) (By := 12) (Bz := 8) (x1 := 2) (y1 := 11) (z1 := 0)
    (x2 := 16) (y2 := 4) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_62 : 1 < a 62 :=
  rep2 (n := 62) (Bx := 20) (By := 12) (Bz := 8) (x1 := 19) (y1 := 2) (z1 := 0)
    (x2 := 11) (y2 := 0) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_63 : 1 < a 63 :=
  rep2 (n := 63) (Bx := 20) (By := 12) (Bz := 8) (x1 := 4) (y1 := 11) (z1 := 0)
    (x2 := 18) (y2 := 4) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_64 : 1 < a 64 :=
  rep2 (n := 64) (Bx := 20) (By := 12) (Bz := 8) (x1 := 15) (y1 := 4) (z1 := 4)
    (x2 := 9) (y2 := 8) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_65 : 1 < a 65 :=
  rep2 (n := 65) (Bx := 20) (By := 12) (Bz := 8) (x1 := 6) (y1 := 9) (z1 := 4)
    (x2 := 8) (y2 := 5) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_67 : 1 < a 67 :=
  rep2 (n := 67) (Bx := 21) (By := 12) (Bz := 8) (x1 := 20) (y1 := 1) (z1 := 0)
    (x2 := 16) (y2 := 7) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_68 : 1 < a 68 :=
  rep2 (n := 68) (Bx := 21) (By := 12) (Bz := 8) (x1 := 19) (y1 := 4) (z1 := 0)
    (x2 := 9) (y2 := 10) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_69 : 1 < a 69 :=
  rep2 (n := 69) (Bx := 21) (By := 12) (Bz := 8) (x1 := 12) (y1 := 9) (z1 := 2)
    (x2 := 4) (y2 := 7) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_70 : 1 < a 70 :=
  rep2 (n := 70) (Bx := 21) (By := 12) (Bz := 8) (x1 := 11) (y1 := 10) (z1 := 0)
    (x2 := 3) (y2 := 10) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_71 : 1 < a 71 :=
  rep2 (n := 71) (Bx := 21) (By := 12) (Bz := 8) (x1 := 20) (y1 := 3) (z1 := 0)
    (x2 := 8) (y2 := 11) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_72 : 1 < a 72 :=
  rep2 (n := 72) (Bx := 21) (By := 13) (Bz := 8) (x1 := 1) (y1 := 12) (z1 := 0)
    (x2 := 13) (y2 := 2) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_73 : 1 < a 73 :=
  rep2 (n := 73) (Bx := 21) (By := 13) (Bz := 8) (x1 := 14) (y1 := 9) (z1 := 0)
    (x2 := 18) (y2 := 6) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_74 : 1 < a 74 :=
  rep2 (n := 74) (Bx := 22) (By := 13) (Bz := 8) (x1 := 15) (y1 := 8) (z1 := 2)
    (x2 := 15) (y2 := 6) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_75 : 1 < a 75 :=
  rep2 (n := 75) (Bx := 22) (By := 13) (Bz := 9) (x1 := 21) (y1 := 1) (z1 := 1)
    (x2 := 12) (y2 := 10) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_76 : 1 < a 76 :=
  rep2 (n := 76) (Bx := 22) (By := 13) (Bz := 9) (x1 := 5) (y1 := 12) (z1 := 0)
    (x2 := 3) (y2 := 0) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_77 : 1 < a 77 :=
  rep2 (n := 77) (Bx := 22) (By := 13) (Bz := 9) (x1 := 10) (y1 := 11) (z1 := 0)
    (x2 := 20) (y2 := 0) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_78 : 1 < a 78 :=
  rep2 (n := 78) (Bx := 22) (By := 13) (Bz := 9) (x1 := 19) (y1 := 6) (z1 := 0)
    (x2 := 13) (y2 := 10) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_79 : 1 < a 79 :=
  rep2 (n := 79) (Bx := 22) (By := 13) (Bz := 9) (x1 := 20) (y1 := 5) (z1 := 0)
    (x2 := 21) (y2 := 3) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_80 : 1 < a 80 :=
  rep2 (n := 80) (Bx := 22) (By := 13) (Bz := 9) (x1 := 17) (y1 := 8) (z1 := 0)
    (x2 := 7) (y2 := 12) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_81 : 1 < a 81 :=
  rep2 (n := 81) (Bx := 23) (By := 13) (Bz := 9) (x1 := 22) (y1 := 1) (z1 := 0)
    (x2 := 12) (y2 := 0) (z2 := 7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_82 : 1 < a 82 :=
  rep2 (n := 82) (Bx := 23) (By := 13) (Bz := 9) (x1 := 9) (y1 := 10) (z1 := 4)
    (x2 := 7) (y2 := 8) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_83 : 1 < a 83 :=
  rep2 (n := 83) (Bx := 23) (By := 13) (Bz := 9) (x1 := 16) (y1 := 9) (z1 := 0)
    (x2 := 18) (y2 := 7) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_85 : 1 < a 85 :=
  rep2 (n := 85) (Bx := 23) (By := 14) (Bz := 9) (x1 := 22) (y1 := 3) (z1 := 0)
    (x2 := 2) (y2 := 13) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_87 : 1 < a 87 :=
  rep2 (n := 87) (Bx := 23) (By := 14) (Bz := 9) (x1 := 4) (y1 := 13) (z1 := 0)
    (x2 := 21) (y2 := 5) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_88 : 1 < a 88 :=
  rep2 (n := 88) (Bx := 24) (By := 14) (Bz := 9) (x1 := 23) (y1 := 0) (z1 := 0)
    (x2 := 15) (y2 := 8) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_89 : 1 < a 89 :=
  rep2 (n := 89) (Bx := 24) (By := 14) (Bz := 9) (x1 := 12) (y1 := 11) (z1 := 2)
    (x2 := 16) (y2 := 3) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_90 : 1 < a 90 :=
  rep2 (n := 90) (Bx := 24) (By := 14) (Bz := 9) (x1 := 23) (y1 := 2) (z1 := 0)
    (x2 := 9) (y2 := 12) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_91 : 1 < a 91 :=
  rep2 (n := 91) (Bx := 24) (By := 14) (Bz := 9) (x1 := 20) (y1 := 7) (z1 := 0)
    (x2 := 22) (y2 := 0) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_92 : 1 < a 92 :=
  rep2 (n := 92) (Bx := 24) (By := 14) (Bz := 9) (x1 := 19) (y1 := 8) (z1 := 0)
    (x2 := 11) (y2 := 12) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_93 : 1 < a 93 :=
  rep2 (n := 93) (Bx := 24) (By := 14) (Bz := 9) (x1 := 22) (y1 := 5) (z1 := 0)
    (x2 := 14) (y2 := 11) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_94 : 1 < a 94 :=
  rep2 (n := 94) (Bx := 24) (By := 14) (Bz := 9) (x1 := 21) (y1 := 2) (z1 := 4)
    (x2 := 11) (y2 := 8) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_95 : 1 < a 95 :=
  rep2 (n := 95) (Bx := 24) (By := 14) (Bz := 10) (x1 := 8) (y1 := 13) (z1 := 0)
    (x2 := 6) (y2 := 13) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_96 : 1 < a 96 :=
  rep2 (n := 96) (Bx := 25) (By := 14) (Bz := 10) (x1 := 23) (y1 := 4) (z1 := 0)
    (x2 := 21) (y2 := 6) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_97 : 1 < a 97 :=
  rep2 (n := 97) (Bx := 25) (By := 14) (Bz := 10) (x1 := 24) (y1 := 0) (z1 := 1)
    (x2 := 12) (y2 := 12) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_98 : 1 < a 98 :=
  rep2 (n := 98) (Bx := 25) (By := 15) (Bz := 10) (x1 := 17) (y1 := 10) (z1 := 0)
    (x2 := 1) (y2 := 14) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_99 : 1 < a 99 :=
  rep2 (n := 99) (Bx := 25) (By := 15) (Bz := 10) (x1 := 24) (y1 := 2) (z1 := 1)
    (x2 := 21) (y2 := 7) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_100 : 1 < a 100 :=
  rep2 (n := 100) (Bx := 25) (By := 15) (Bz := 10) (x1 := 13) (y1 := 12) (z1 := 0)
    (x2 := 21) (y2 := 4) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_101 : 1 < a 101 :=
  rep2 (n := 101) (Bx := 25) (By := 15) (Bz := 10) (x1 := 10) (y1 := 13) (z1 := 0)
    (x2 := 24) (y2 := 1) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_102 : 1 < a 102 :=
  rep2 (n := 102) (Bx := 25) (By := 15) (Bz := 10) (x1 := 5) (y1 := 14) (z1 := 0)
    (x2 := 19) (y2 := 0) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_103 : 1 < a 103 :=
  rep2 (n := 103) (Bx := 25) (By := 15) (Bz := 10) (x1 := 16) (y1 := 11) (z1 := 0)
    (x2 := 23) (y2 := 3) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_104 : 1 < a 104 :=
  rep2 (n := 104) (Bx := 26) (By := 15) (Bz := 10) (x1 := 25) (y1 := 0) (z1 := 0)
    (x2 := 3) (y2 := 14) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_105 : 1 < a 105 :=
  rep2 (n := 105) (Bx := 26) (By := 15) (Bz := 10) (x1 := 22) (y1 := 7) (z1 := 0)
    (x2 := 24) (y2 := 4) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_106 : 1 < a 106 :=
  rep2 (n := 106) (Bx := 26) (By := 15) (Bz := 10) (x1 := 25) (y1 := 2) (z1 := 0)
    (x2 := 23) (y2 := 6) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_107 : 1 < a 107 :=
  rep2 (n := 107) (Bx := 26) (By := 15) (Bz := 10) (x1 := 20) (y1 := 9) (z1 := 0)
    (x2 := 21) (y2 := 3) (z2 := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_108 : 1 < a 108 :=
  rep2 (n := 108) (Bx := 26) (By := 15) (Bz := 10) (x1 := 17) (y1 := 6) (z1 := 6)
    (x2 := 3) (y2 := 8) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_109 : 1 < a 109 :=
  rep2 (n := 109) (Bx := 26) (By := 15) (Bz := 10) (x1 := 22) (y1 := 6) (z1 := 3)
    (x2 := 20) (y2 := 8) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_110 : 1 < a 110 :=
  rep2 (n := 110) (Bx := 26) (By := 15) (Bz := 10) (x1 := 19) (y1 := 10) (z1 := 0)
    (x2 := 21) (y2 := 8) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_111 : 1 < a 111 :=
  rep2 (n := 111) (Bx := 26) (By := 15) (Bz := 10) (x1 := 23) (y1 := 5) (z1 := 3)
    (x2 := 19) (y2 := 9) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_112 : 1 < a 112 :=
  rep2 (n := 112) (Bx := 26) (By := 15) (Bz := 10) (x1 := 25) (y1 := 4) (z1 := 0)
    (x2 := 11) (y2 := 10) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_113 : 1 < a 113 :=
  rep2 (n := 113) (Bx := 27) (By := 16) (Bz := 10) (x1 := 26) (y1 := 1) (z1 := 0)
    (x2 := 2) (y2 := 15) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_114 : 1 < a 114 :=
  rep2 (n := 114) (Bx := 27) (By := 16) (Bz := 10) (x1 := 15) (y1 := 12) (z1 := 2)
    (x2 := 1) (y2 := 12) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_115 : 1 < a 115 :=
  rep2 (n := 115) (Bx := 27) (By := 16) (Bz := 10) (x1 := 4) (y1 := 15) (z1 := 0)
    (x2 := 24) (y2 := 6) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_117 : 1 < a 117 :=
  rep2 (n := 117) (Bx := 27) (By := 16) (Bz := 11) (x1 := 26) (y1 := 3) (z1 := 0)
    (x2 := 14) (y2 := 13) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_118 : 1 < a 118 :=
  rep2 (n := 118) (Bx := 27) (By := 16) (Bz := 11) (x1 := 11) (y1 := 14) (z1 := 0)
    (x2 := 3) (y2 := 14) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_119 : 1 < a 119 :=
  rep2 (n := 119) (Bx := 27) (By := 16) (Bz := 11) (x1 := 18) (y1 := 11) (z1 := 2)
    (x2 := 25) (y2 := 3) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_120 : 1 < a 120 :=
  rep2 (n := 120) (Bx := 27) (By := 16) (Bz := 11) (x1 := 23) (y1 := 8) (z1 := 0)
    (x2 := 17) (y2 := 12) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_121 : 1 < a 121 :=
  rep2 (n := 121) (Bx := 27) (By := 16) (Bz := 11) (x1 := 22) (y1 := 9) (z1 := 0)
    (x2 := 20) (y2 := 5) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_122 : 1 < a 122 :=
  rep2 (n := 122) (Bx := 28) (By := 16) (Bz := 11) (x1 := 25) (y1 := 6) (z1 := 0)
    (x2 := 17) (y2 := 8) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_123 : 1 < a 123 :=
  rep2 (n := 123) (Bx := 28) (By := 16) (Bz := 11) (x1 := 8) (y1 := 15) (z1 := 0)
    (x2 := 27) (y2 := 1) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_125 : 1 < a 125 :=
  rep2 (n := 125) (Bx := 28) (By := 16) (Bz := 11) (x1 := 26) (y1 := 5) (z1 := 0)
    (x2 := 24) (y2 := 7) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_126 : 1 < a 126 :=
  rep2 (n := 126) (Bx := 28) (By := 16) (Bz := 11) (x1 := 13) (y1 := 14) (z1 := 0)
    (x2 := 27) (y2 := 0) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_127 : 1 < a 127 :=
  rep2 (n := 127) (Bx := 28) (By := 16) (Bz := 11) (x1 := 20) (y1 := 11) (z1 := 0)
    (x2 := 16) (y2 := 13) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_128 : 1 < a 128 :=
  rep2 (n := 128) (Bx := 28) (By := 17) (Bz := 11) (x1 := 1) (y1 := 16) (z1 := 0)
    (x2 := 27) (y2 := 2) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_129 : 1 < a 129 :=
  rep2 (n := 129) (Bx := 28) (By := 17) (Bz := 11) (x1 := 10) (y1 := 15) (z1 := 0)
    (x2 := 24) (y2 := 8) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_130 : 1 < a 130 :=
  rep2 (n := 130) (Bx := 28) (By := 17) (Bz := 11) (x1 := 9) (y1 := 14) (z1 := 4)
    (x2 := 23) (y2 := 0) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_131 : 1 < a 131 :=
  rep2 (n := 131) (Bx := 29) (By := 17) (Bz := 11) (x1 := 28) (y1 := 1) (z1 := 0)
    (x2 := 26) (y2 := 4) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_132 : 1 < a 132 :=
  rep2 (n := 132) (Bx := 29) (By := 17) (Bz := 11) (x1 := 19) (y1 := 12) (z1 := 0)
    (x2 := 5) (y2 := 16) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_133 : 1 < a 133 :=
  rep2 (n := 133) (Bx := 29) (By := 17) (Bz := 11) (x1 := 18) (y1 := 11) (z1 := 4)
    (x2 := 24) (y2 := 4) (z2 := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_134 : 1 < a 134 :=
  rep2 (n := 134) (Bx := 29) (By := 17) (Bz := 11) (x1 := 27) (y1 := 4) (z1 := 2)
    (x2 := 3) (y2 := 16) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_135 : 1 < a 135 :=
  rep2 (n := 135) (Bx := 29) (By := 17) (Bz := 11) (x1 := 28) (y1 := 3) (z1 := 0)
    (x2 := 27) (y2 := 5) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_136 : 1 < a 136 :=
  rep2 (n := 136) (Bx := 29) (By := 17) (Bz := 11) (x1 := 25) (y1 := 8) (z1 := 0)
    (x2 := 7) (y2 := 16) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_137 : 1 < a 137 :=
  rep2 (n := 137) (Bx := 29) (By := 17) (Bz := 11) (x1 := 26) (y1 := 7) (z1 := 0)
    (x2 := 6) (y2 := 15) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_138 : 1 < a 138 :=
  rep2 (n := 138) (Bx := 29) (By := 17) (Bz := 11) (x1 := 23) (y1 := 10) (z1 := 0)
    (x2 := 23) (y2 := 4) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_139 : 1 < a 139 :=
  rep2 (n := 139) (Bx := 29) (By := 17) (Bz := 11) (x1 := 25) (y1 := 7) (z1 := 3)
    (x2 := 23) (y2 := 9) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_140 : 1 < a 140 :=
  rep2 (n := 140) (Bx := 30) (By := 17) (Bz := 11) (x1 := 29) (y1 := 0) (z1 := 0)
    (x2 := 15) (y2 := 14) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_141 : 1 < a 141 :=
  rep2 (n := 141) (Bx := 30) (By := 17) (Bz := 12) (x1 := 22) (y1 := 11) (z1 := 0)
    (x2 := 24) (y2 := 9) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_142 : 1 < a 142 :=
  rep2 (n := 142) (Bx := 30) (By := 17) (Bz := 12) (x1 := 29) (y1 := 2) (z1 := 0)
    (x2 := 27) (y2 := 2) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_143 : 1 < a 143 :=
  rep2 (n := 143) (Bx := 30) (By := 17) (Bz := 12) (x1 := 28) (y1 := 5) (z1 := 0)
    (x2 := 18) (y2 := 13) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_144 : 1 < a 144 :=
  rep2 (n := 144) (Bx := 30) (By := 17) (Bz := 12) (x1 := 27) (y1 := 6) (z1 := 2)
    (x2 := 5) (y2 := 14) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_145 : 1 < a 145 :=
  rep2 (n := 145) (Bx := 30) (By := 18) (Bz := 12) (x1 := 14) (y1 := 15) (z1 := 0)
    (x2 := 2) (y2 := 17) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_146 : 1 < a 146 :=
  rep2 (n := 146) (Bx := 30) (By := 18) (Bz := 12) (x1 := 17) (y1 := 14) (z1 := 0)
    (x2 := 9) (y2 := 16) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_147 : 1 < a 147 :=
  rep2 (n := 147) (Bx := 30) (By := 18) (Bz := 12) (x1 := 4) (y1 := 17) (z1 := 0)
    (x2 := 27) (y2 := 7) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_148 : 1 < a 148 :=
  rep2 (n := 148) (Bx := 30) (By := 18) (Bz := 12) (x1 := 29) (y1 := 4) (z1 := 0)
    (x2 := 11) (y2 := 16) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_149 : 1 < a 149 :=
  rep2 (n := 149) (Bx := 30) (By := 18) (Bz := 12) (x1 := 28) (y1 := 4) (z1 := 3)
    (x2 := 20) (y2 := 12) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_150 : 1 < a 150 :=
  rep2 (n := 150) (Bx := 31) (By := 18) (Bz := 12) (x1 := 21) (y1 := 12) (z1 := 2)
    (x2 := 21) (y2 := 2) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_151 : 1 < a 151 :=
  rep2 (n := 151) (Bx := 31) (By := 18) (Bz := 12) (x1 := 20) (y1 := 13) (z1 := 0)
    (x2 := 30) (y2 := 0) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_153 : 1 < a 153 :=
  rep2 (n := 153) (Bx := 31) (By := 18) (Bz := 12) (x1 := 26) (y1 := 9) (z1 := 0)
    (x2 := 30) (y2 := 2) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_154 : 1 < a 154 :=
  rep2 (n := 154) (Bx := 31) (By := 18) (Bz := 12) (x1 := 25) (y1 := 10) (z1 := 0)
    (x2 := 15) (y2 := 14) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_155 : 1 < a 155 :=
  rep2 (n := 155) (Bx := 31) (By := 18) (Bz := 12) (x1 := 28) (y1 := 7) (z1 := 0)
    (x2 := 16) (y2 := 15) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_156 : 1 < a 156 :=
  rep2 (n := 156) (Bx := 31) (By := 18) (Bz := 12) (x1 := 13) (y1 := 16) (z1 := 0)
    (x2 := 21) (y2 := 4) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_157 : 1 < a 157 :=
  rep2 (n := 157) (Bx := 31) (By := 18) (Bz := 12) (x1 := 18) (y1 := 13) (z1 := 4)
    (x2 := 24) (y2 := 8) (z2 := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_158 : 1 < a 158 :=
  rep2 (n := 158) (Bx := 31) (By := 18) (Bz := 12) (x1 := 29) (y1 := 6) (z1 := 0)
    (x2 := 19) (y2 := 14) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_159 : 1 < a 159 :=
  rep2 (n := 159) (Bx := 31) (By := 18) (Bz := 12) (x1 := 30) (y1 := 4) (z1 := 1)
    (x2 := 21) (y2 := 13) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_160 : 1 < a 160 :=
  rep2 (n := 160) (Bx := 32) (By := 18) (Bz := 12) (x1 := 31) (y1 := 0) (z1 := 0)
    (x2 := 23) (y2 := 12) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_161 : 1 < a 161 :=
  rep2 (n := 161) (Bx := 32) (By := 18) (Bz := 12) (x1 := 10) (y1 := 17) (z1 := 0)
    (x2 := 24) (y2 := 11) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_162 : 1 < a 162 :=
  rep2 (n := 162) (Bx := 32) (By := 19) (Bz := 12) (x1 := 31) (y1 := 2) (z1 := 0)
    (x2 := 1) (y2 := 18) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_163 : 1 < a 163 :=
  rep2 (n := 163) (Bx := 32) (By := 19) (Bz := 12) (x1 := 27) (y1 := 9) (z1 := 1)
    (x2 := 29) (y2 := 5) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_164 : 1 < a 164 :=
  rep2 (n := 164) (Bx := 32) (By := 19) (Bz := 12) (x1 := 21) (y1 := 12) (z1 := 4)
    (x2 := 25) (y2 := 6) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_165 : 1 < a 165 :=
  rep2 (n := 165) (Bx := 32) (By := 19) (Bz := 12) (x1 := 22) (y1 := 13) (z1 := 0)
    (x2 := 8) (y2 := 15) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_166 : 1 < a 166 :=
  rep2 (n := 166) (Bx := 32) (By := 19) (Bz := 12) (x1 := 5) (y1 := 18) (z1 := 0)
    (x2 := 21) (y2 := 6) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_167 : 1 < a 167 :=
  rep2 (n := 167) (Bx := 32) (By := 19) (Bz := 12) (x1 := 30) (y1 := 5) (z1 := 2)
    (x2 := 26) (y2 := 5) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_168 : 1 < a 168 :=
  rep2 (n := 168) (Bx := 32) (By := 19) (Bz := 13) (x1 := 31) (y1 := 4) (z1 := 0)
    (x2 := 3) (y2 := 18) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_169 : 1 < a 169 :=
  rep2 (n := 169) (Bx := 32) (By := 19) (Bz := 13) (x1 := 30) (y1 := 6) (z1 := 1)
    (x2 := 24) (y2 := 12) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_170 : 1 < a 170 :=
  rep2 (n := 170) (Bx := 32) (By := 19) (Bz := 13) (x1 := 7) (y1 := 18) (z1 := 0)
    (x2 := 15) (y2 := 16) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_171 : 1 < a 171 :=
  rep2 (n := 171) (Bx := 33) (By := 19) (Bz := 13) (x1 := 32) (y1 := 1) (z1 := 0)
    (x2 := 28) (y2 := 9) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_172 : 1 < a 172 :=
  rep2 (n := 172) (Bx := 33) (By := 19) (Bz := 13) (x1 := 29) (y1 := 8) (z1 := 0)
    (x2 := 27) (y2 := 8) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_173 : 1 < a 173 :=
  rep2 (n := 173) (Bx := 33) (By := 19) (Bz := 13) (x1 := 26) (y1 := 11) (z1 := 0)
    (x2 := 12) (y2 := 17) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_174 : 1 < a 174 :=
  rep2 (n := 174) (Bx := 33) (By := 19) (Bz := 13) (x1 := 19) (y1 := 12) (z1 := 6)
    (x2 := 5) (y2 := 16) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_175 : 1 < a 175 :=
  rep2 (n := 175) (Bx := 33) (By := 19) (Bz := 13) (x1 := 32) (y1 := 3) (z1 := 0)
    (x2 := 31) (y2 := 3) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_176 : 1 < a 176 :=
  rep2 (n := 176) (Bx := 33) (By := 19) (Bz := 13) (x1 := 25) (y1 := 12) (z1 := 0)
    (x2 := 17) (y2 := 16) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_177 : 1 < a 177 :=
  rep2 (n := 177) (Bx := 33) (By := 19) (Bz := 13) (x1 := 14) (y1 := 17) (z1 := 0)
    (x2 := 28) (y2 := 3) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_178 : 1 < a 178 :=
  rep2 (n := 178) (Bx := 33) (By := 19) (Bz := 13) (x1 := 31) (y1 := 6) (z1 := 0)
    (x2 := 25) (y2 := 8) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_179 : 1 < a 179 :=
  rep2 (n := 179) (Bx := 33) (By := 19) (Bz := 13) (x1 := 20) (y1 := 15) (z1 := 0)
    (x2 := 30) (y2 := 7) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_180 : 1 < a 180 :=
  rep2 (n := 180) (Bx := 33) (By := 19) (Bz := 13) (x1 := 9) (y1 := 18) (z1 := 2)
    (x2 := 23) (y2 := 10) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_181 : 1 < a 181 :=
  rep2 (n := 181) (Bx := 33) (By := 20) (Bz := 13) (x1 := 2) (y1 := 19) (z1 := 0)
    (x2 := 32) (y2 := 0) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_182 : 1 < a 182 :=
  rep2 (n := 182) (Bx := 34) (By := 20) (Bz := 13) (x1 := 11) (y1 := 18) (z1 := 0)
    (x2 := 3) (y2 := 18) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_183 : 1 < a 183 :=
  rep2 (n := 183) (Bx := 34) (By := 20) (Bz := 13) (x1 := 32) (y1 := 5) (z1 := 0)
    (x2 := 4) (y2 := 19) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_184 : 1 < a 184 :=
  rep2 (n := 184) (Bx := 34) (By := 20) (Bz := 13) (x1 := 15) (y1 := 16) (z1 := 4)
    (x2 := 29) (y2 := 2) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_185 : 1 < a 185 :=
  rep2 (n := 185) (Bx := 34) (By := 20) (Bz := 13) (x1 := 24) (y1 := 13) (z1 := 2)
    (x2 := 18) (y2 := 15) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_186 : 1 < a 186 :=
  rep2 (n := 186) (Bx := 34) (By := 20) (Bz := 13) (x1 := 23) (y1 := 14) (z1 := 0)
    (x2 := 33) (y2 := 0) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_187 : 1 < a 187 :=
  rep2 (n := 187) (Bx := 34) (By := 20) (Bz := 13) (x1 := 16) (y1 := 17) (z1 := 0)
    (x2 := 33) (y2 := 3) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_188 : 1 < a 188 :=
  rep2 (n := 188) (Bx := 34) (By := 20) (Bz := 13) (x1 := 19) (y1 := 16) (z1 := 0)
    (x2 := 33) (y2 := 2) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_189 : 1 < a 189 :=
  rep2 (n := 189) (Bx := 34) (By := 20) (Bz := 13) (x1 := 32) (y1 := 4) (z1 := 3)
    (x2 := 22) (y2 := 14) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_190 : 1 < a 190 :=
  rep2 (n := 190) (Bx := 34) (By := 20) (Bz := 13) (x1 := 29) (y1 := 10) (z1 := 0)
    (x2 := 13) (y2 := 18) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_191 : 1 < a 191 :=
  rep2 (n := 191) (Bx := 34) (By := 20) (Bz := 13) (x1 := 28) (y1 := 11) (z1 := 0)
    (x2 := 8) (y2 := 19) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_192 : 1 < a 192 :=
  rep2 (n := 192) (Bx := 34) (By := 20) (Bz := 13) (x1 := 31) (y1 := 8) (z1 := 0)
    (x2 := 21) (y2 := 2) (z2 := 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_193 : 1 < a 193 :=
  rep2 (n := 193) (Bx := 35) (By := 20) (Bz := 13) (x1 := 34) (y1 := 1) (z1 := 0)
    (x2 := 22) (y2 := 15) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_194 : 1 < a 194 :=
  rep2 (n := 194) (Bx := 35) (By := 20) (Bz := 13) (x1 := 33) (y1 := 4) (z1 := 2)
    (x2 := 9) (y2 := 18) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_195 : 1 < a 195 :=
  rep2 (n := 195) (Bx := 35) (By := 20) (Bz := 13) (x1 := 32) (y1 := 7) (z1 := 0)
    (x2 := 33) (y2 := 5) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_196 : 1 < a 196 :=
  rep2 (n := 196) (Bx := 35) (By := 20) (Bz := 13) (x1 := 25) (y1 := 10) (z1 := 6)
    (x2 := 27) (y2 := 0) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_197 : 1 < a 197 :=
  rep2 (n := 197) (Bx := 35) (By := 20) (Bz := 14) (x1 := 34) (y1 := 3) (z1 := 0)
    (x2 := 26) (y2 := 13) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_198 : 1 < a 198 :=
  rep2 (n := 198) (Bx := 35) (By := 20) (Bz := 14) (x1 := 27) (y1 := 12) (z1 := 2)
    (x2 := 13) (y2 := 16) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_199 : 1 < a 199 :=
  rep2 (n := 199) (Bx := 35) (By := 20) (Bz := 14) (x1 := 32) (y1 := 6) (z1 := 3)
    (x2 := 25) (y2 := 13) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_200 : 1 < a 200 :=
  rep2 (n := 200) (Bx := 35) (By := 21) (Bz := 14) (x1 := 1) (y1 := 20) (z1 := 0)
    (x2 := 33) (y2 := 0) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_201 : 1 < a 201 :=
  rep2 (n := 201) (Bx := 35) (By := 21) (Bz := 14) (x1 := 30) (y1 := 10) (z1 := 1)
    (x2 := 12) (y2 := 11) (z2 := 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_202 : 1 < a 202 :=
  rep2 (n := 202) (Bx := 35) (By := 21) (Bz := 14) (x1 := 25) (y1 := 14) (z1 := 0)
    (x2 := 33) (y2 := 2) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_203 : 1 < a 203 :=
  rep2 (n := 203) (Bx := 35) (By := 21) (Bz := 14) (x1 := 18) (y1 := 17) (z1 := 2)
    (x2 := 34) (y2 := 0) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_204 : 1 < a 204 :=
  rep2 (n := 204) (Bx := 36) (By := 21) (Bz := 14) (x1 := 35) (y1 := 0) (z1 := 0)
    (x2 := 5) (y2 := 20) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_205 : 1 < a 205 :=
  rep2 (n := 205) (Bx := 36) (By := 21) (Bz := 14) (x1 := 34) (y1 := 5) (z1 := 0)
    (x2 := 34) (y2 := 2) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_206 : 1 < a 206 :=
  rep2 (n := 206) (Bx := 36) (By := 21) (Bz := 14) (x1 := 35) (y1 := 2) (z1 := 0)
    (x2 := 21) (y2 := 16) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_207 : 1 < a 207 :=
  rep2 (n := 207) (Bx := 36) (By := 21) (Bz := 14) (x1 := 33) (y1 := 7) (z1 := 1)
    (x2 := 27) (y2 := 13) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_208 : 1 < a 208 :=
  rep2 (n := 208) (Bx := 36) (By := 21) (Bz := 14) (x1 := 7) (y1 := 20) (z1 := 0)
    (x2 := 33) (y2 := 4) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_209 : 1 < a 209 :=
  rep2 (n := 209) (Bx := 36) (By := 21) (Bz := 14) (x1 := 12) (y1 := 19) (z1 := 2)
    (x2 := 30) (y2 := 9) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_210 : 1 < a 210 :=
  rep2 (n := 210) (Bx := 36) (By := 21) (Bz := 14) (x1 := 31) (y1 := 10) (z1 := 0)
    (x2 := 17) (y2 := 18) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_211 : 1 < a 211 :=
  rep2 (n := 211) (Bx := 36) (By := 21) (Bz := 14) (x1 := 32) (y1 := 9) (z1 := 0)
    (x2 := 20) (y2 := 17) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_212 : 1 < a 212 :=
  rep2 (n := 212) (Bx := 36) (By := 21) (Bz := 14) (x1 := 35) (y1 := 4) (z1 := 0)
    (x2 := 29) (y2 := 12) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_213 : 1 < a 213 :=
  rep2 (n := 213) (Bx := 36) (By := 21) (Bz := 14) (x1 := 14) (y1 := 19) (z1 := 0)
    (x2 := 24) (y2 := 15) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_214 : 1 < a 214 :=
  rep2 (n := 214) (Bx := 36) (By := 21) (Bz := 14) (x1 := 29) (y1 := 8) (z1 := 6)
    (x2 := 27) (y2 := 6) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_215 : 1 < a 215 :=
  rep2 (n := 215) (Bx := 36) (By := 21) (Bz := 14) (x1 := 28) (y1 := 13) (z1 := 0)
    (x2 := 30) (y2 := 11) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_216 : 1 < a 216 :=
  rep2 (n := 216) (Bx := 37) (By := 21) (Bz := 14) (x1 := 23) (y1 := 16) (z1 := 0)
    (x2 := 9) (y2 := 16) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_217 : 1 < a 217 :=
  rep2 (n := 217) (Bx := 37) (By := 21) (Bz := 14) (x1 := 34) (y1 := 7) (z1 := 0)
    (x2 := 36) (y2 := 0) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_218 : 1 < a 218 :=
  rep2 (n := 218) (Bx := 37) (By := 21) (Bz := 14) (x1 := 33) (y1 := 8) (z1 := 2)
    (x2 := 9) (y2 := 20) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_219 : 1 < a 219 :=
  rep2 (n := 219) (Bx := 37) (By := 21) (Bz := 14) (x1 := 36) (y1 := 2) (z1 := 1)
    (x2 := 21) (y2 := 17) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_220 : 1 < a 220 :=
  rep2 (n := 220) (Bx := 37) (By := 21) (Bz := 14) (x1 := 11) (y1 := 20) (z1 := 0)
    (x2 := 21) (y2 := 16) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_221 : 1 < a 221 :=
  rep2 (n := 221) (Bx := 37) (By := 22) (Bz := 14) (x1 := 2) (y1 := 21) (z1 := 0)
    (x2 := 36) (y2 := 1) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_222 : 1 < a 222 :=
  rep2 (n := 222) (Bx := 37) (By := 22) (Bz := 14) (x1 := 35) (y1 := 6) (z1 := 0)
    (x2 := 19) (y2 := 18) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_223 : 1 < a 223 :=
  rep2 (n := 223) (Bx := 37) (By := 22) (Bz := 14) (x1 := 16) (y1 := 19) (z1 := 0)
    (x2 := 4) (y2 := 21) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_224 : 1 < a 224 :=
  rep2 (n := 224) (Bx := 37) (By := 22) (Bz := 14) (x1 := 27) (y1 := 14) (z1 := 2)
    (x2 := 11) (y2 := 18) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_225 : 1 < a 225 :=
  rep2 (n := 225) (Bx := 37) (By := 22) (Bz := 14) (x1 := 26) (y1 := 15) (z1 := 0)
    (x2 := 22) (y2 := 17) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_226 : 1 < a 226 :=
  rep2 (n := 226) (Bx := 37) (By := 22) (Bz := 14) (x1 := 15) (y1 := 12) (z1 := 10)
    (x2 := 7) (y2 := 10) (z2 := 12) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_227 : 1 < a 227 :=
  rep2 (n := 227) (Bx := 37) (By := 22) (Bz := 14) (x1 := 35) (y1 := 5) (z1 := 3)
    (x2 := 25) (y2 := 15) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_228 : 1 < a 228 :=
  rep2 (n := 228) (Bx := 38) (By := 22) (Bz := 14) (x1 := 37) (y1 := 0) (z1 := 0)
    (x2 := 13) (y2 := 20) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_229 : 1 < a 229 :=
  rep2 (n := 229) (Bx := 38) (By := 22) (Bz := 15) (x1 := 30) (y1 := 11) (z1 := 4)
    (x2 := 30) (y2 := 10) (z2 := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_230 : 1 < a 230 :=
  rep2 (n := 230) (Bx := 38) (By := 22) (Bz := 15) (x1 := 37) (y1 := 2) (z1 := 0)
    (x2 := 19) (y2 := 16) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_231 : 1 < a 231 :=
  rep2 (n := 231) (Bx := 38) (By := 22) (Bz := 15) (x1 := 32) (y1 := 11) (z1 := 0)
    (x2 := 8) (y2 := 21) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_232 : 1 < a 232 :=
  rep2 (n := 232) (Bx := 38) (By := 22) (Bz := 15) (x1 := 31) (y1 := 12) (z1 := 0)
    (x2 := 25) (y2 := 16) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_233 : 1 < a 233 :=
  rep2 (n := 233) (Bx := 38) (By := 22) (Bz := 15) (x1 := 34) (y1 := 9) (z1 := 0)
    (x2 := 36) (y2 := 5) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_234 : 1 < a 234 :=
  rep2 (n := 234) (Bx := 38) (By := 22) (Bz := 15) (x1 := 31) (y1 := 8) (z1 := 6)
    (x2 := 17) (y2 := 6) (z2 := 12) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_235 : 1 < a 235 :=
  rep2 (n := 235) (Bx := 38) (By := 22) (Bz := 15) (x1 := 36) (y1 := 6) (z1 := 1)
    (x2 := 27) (y2 := 15) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_236 : 1 < a 236 :=
  rep2 (n := 236) (Bx := 38) (By := 22) (Bz := 15) (x1 := 37) (y1 := 4) (z1 := 0)
    (x2 := 35) (y2 := 8) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_237 : 1 < a 237 :=
  rep2 (n := 237) (Bx := 38) (By := 22) (Bz := 15) (x1 := 10) (y1 := 21) (z1 := 0)
    (x2 := 32) (y2 := 7) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_238 : 1 < a 238 :=
  rep2 (n := 238) (Bx := 38) (By := 22) (Bz := 15) (x1 := 29) (y1 := 14) (z1 := 0)
    (x2 := 27) (y2 := 14) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_239 : 1 < a 239 :=
  rep2 (n := 239) (Bx := 38) (By := 22) (Bz := 15) (x1 := 30) (y1 := 13) (z1 := 2)
    (x2 := 18) (y2 := 19) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_240 : 1 < a 240 :=
  rep2 (n := 240) (Bx := 38) (By := 22) (Bz := 15) (x1 := 21) (y1 := 18) (z1 := 2)
    (x2 := 15) (y2 := 16) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_241 : 1 < a 241 :=
  rep2 (n := 241) (Bx := 39) (By := 22) (Bz := 15) (x1 := 38) (y1 := 1) (z1 := 0)
    (x2 := 18) (y2 := 15) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_242 : 1 < a 242 :=
  rep2 (n := 242) (Bx := 39) (By := 23) (Bz := 15) (x1 := 1) (y1 := 22) (z1 := 0)
    (x2 := 15) (y2 := 20) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_243 : 1 < a 243 :=
  rep2 (n := 243) (Bx := 39) (By := 23) (Bz := 15) (x1 := 28) (y1 := 15) (z1 := 0)
    (x2 := 33) (y2 := 11) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_244 : 1 < a 244 :=
  rep2 (n := 244) (Bx := 39) (By := 23) (Bz := 15) (x1 := 25) (y1 := 14) (z1 := 6)
    (x2 := 5) (y2 := 12) (z2 := 12) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_245 : 1 < a 245 :=
  rep2 (n := 245) (Bx := 39) (By := 23) (Bz := 15) (x1 := 38) (y1 := 3) (z1 := 0)
    (x2 := 36) (y2 := 7) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_246 : 1 < a 246 :=
  rep2 (n := 246) (Bx := 39) (By := 23) (Bz := 15) (x1 := 37) (y1 := 6) (z1 := 0)
    (x2 := 5) (y2 := 22) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_247 : 1 < a 247 :=
  rep2 (n := 247) (Bx := 39) (By := 23) (Bz := 15) (x1 := 20) (y1 := 19) (z1 := 0)
    (x2 := 36) (y2 := 5) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_248 : 1 < a 248 :=
  rep2 (n := 248) (Bx := 39) (By := 23) (Bz := 15) (x1 := 17) (y1 := 20) (z1 := 0)
    (x2 := 3) (y2 := 22) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_249 : 1 < a 249 :=
  rep2 (n := 249) (Bx := 39) (By := 23) (Bz := 15) (x1 := 36) (y1 := 8) (z1 := 1)
    (x2 := 30) (y2 := 14) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_250 : 1 < a 250 :=
  rep2 (n := 250) (Bx := 39) (By := 23) (Bz := 15) (x1 := 23) (y1 := 18) (z1 := 0)
    (x2 := 7) (y2 := 22) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_251 : 1 < a 251 :=
  rep2 (n := 251) (Bx := 39) (By := 23) (Bz := 15) (x1 := 38) (y1 := 0) (z1 := 3)
    (x2 := 37) (y2 := 5) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_252 : 1 < a 252 :=
  rep2 (n := 252) (Bx := 39) (By := 23) (Bz := 15) (x1 := 31) (y1 := 10) (z1 := 6)
    (x2 := 17) (y2 := 18) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_253 : 1 < a 253 :=
  rep2 (n := 253) (Bx := 39) (By := 23) (Bz := 15) (x1 := 38) (y1 := 5) (z1 := 0)
    (x2 := 34) (y2 := 11) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_254 : 1 < a 254 :=
  rep2 (n := 254) (Bx := 40) (By := 23) (Bz := 15) (x1 := 35) (y1 := 10) (z1 := 0)
    (x2 := 27) (y2 := 16) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_255 : 1 < a 255 :=
  rep2 (n := 255) (Bx := 40) (By := 23) (Bz := 15) (x1 := 32) (y1 := 13) (z1 := 0)
    (x2 := 39) (y2 := 1) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_256 : 1 < a 256 :=
  rep2 (n := 256) (Bx := 40) (By := 23) (Bz := 15) (x1 := 15) (y1 := 20) (z1 := 4)
    (x2 := 33) (y2 := 0) (z2 := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_257 : 1 < a 257 :=
  rep2 (n := 257) (Bx := 40) (By := 23) (Bz := 15) (x1 := 26) (y1 := 17) (z1 := 0)
    (x2 := 28) (y2 := 13) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_258 : 1 < a 258 :=
  rep2 (n := 258) (Bx := 40) (By := 23) (Bz := 15) (x1 := 31) (y1 := 14) (z1 := 0)
    (x2 := 39) (y2 := 0) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_259 : 1 < a 259 :=
  rep2 (n := 259) (Bx := 40) (By := 23) (Bz := 15) (x1 := 39) (y1 := 3) (z1 := 1)
    (x2 := 24) (y2 := 18) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_260 : 1 < a 260 :=
  rep2 (n := 260) (Bx := 40) (By := 23) (Bz := 15) (x1 := 37) (y1 := 8) (z1 := 0)
    (x2 := 19) (y2 := 20) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_261 : 1 < a 261 :=
  rep2 (n := 261) (Bx := 40) (By := 23) (Bz := 15) (x1 := 22) (y1 := 19) (z1 := 0)
    (x2 := 36) (y2 := 9) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_262 : 1 < a 262 :=
  rep2 (n := 262) (Bx := 40) (By := 23) (Bz := 15) (x1 := 11) (y1 := 22) (z1 := 0)
    (x2 := 3) (y2 := 22) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_263 : 1 < a 263 :=
  rep2 (n := 263) (Bx := 40) (By := 23) (Bz := 16) (x1 := 16) (y1 := 21) (z1 := 0)
    (x2 := 37) (y2 := 7) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_264 : 1 < a 264 :=
  rep2 (n := 264) (Bx := 40) (By := 23) (Bz := 16) (x1 := 35) (y1 := 6) (z1 := 6)
    (x2 := 19) (y2 := 18) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_265 : 1 < a 265 :=
  rep2 (n := 265) (Bx := 40) (By := 24) (Bz := 16) (x1 := 38) (y1 := 7) (z1 := 0)
    (x2 := 2) (y2 := 23) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_266 : 1 < a 266 :=
  rep2 (n := 266) (Bx := 40) (By := 24) (Bz := 16) (x1 := 25) (y1 := 18) (z1 := 0)
    (x2 := 39) (y2 := 4) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_267 : 1 < a 267 :=
  rep2 (n := 267) (Bx := 41) (By := 24) (Bz := 16) (x1 := 40) (y1 := 1) (z1 := 0)
    (x2 := 4) (y2 := 23) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_268 : 1 < a 268 :=
  rep2 (n := 268) (Bx := 41) (By := 24) (Bz := 16) (x1 := 29) (y1 := 16) (z1 := 0)
    (x2 := 27) (y2 := 16) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_269 : 1 < a 269 :=
  rep2 (n := 269) (Bx := 41) (By := 24) (Bz := 16) (x1 := 38) (y1 := 6) (z1 := 3)
    (x2 := 28) (y2 := 16) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_270 : 1 < a 270 :=
  rep2 (n := 270) (Bx := 41) (By := 24) (Bz := 16) (x1 := 13) (y1 := 22) (z1 := 0)
    (x2 := 37) (y2 := 0) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_271 : 1 < a 271 :=
  rep2 (n := 271) (Bx := 41) (By := 24) (Bz := 16) (x1 := 40) (y1 := 3) (z1 := 0)
    (x2 := 33) (y2 := 11) (z2 := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_272 : 1 < a 272 :=
  rep2 (n := 272) (Bx := 41) (By := 24) (Bz := 16) (x1 := 39) (y1 := 0) (z1 := 4)
    (x2 := 33) (y2 := 12) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_273 : 1 < a 273 :=
  rep2 (n := 273) (Bx := 41) (By := 24) (Bz := 16) (x1 := 32) (y1 := 11) (z1 := 6)
    (x2 := 8) (y2 := 21) (z2 := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_274 : 1 < a 274 :=
  rep2 (n := 274) (Bx := 41) (By := 24) (Bz := 16) (x1 := 39) (y1 := 2) (z1 := 4)
    (x2 := 9) (y2 := 22) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_275 : 1 < a 275 :=
  rep2 (n := 275) (Bx := 41) (By := 24) (Bz := 16) (x1 := 28) (y1 := 17) (z1 := 0)
    (x2 := 8) (y2 := 23) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_276 : 1 < a 276 :=
  rep2 (n := 276) (Bx := 41) (By := 24) (Bz := 16) (x1 := 35) (y1 := 12) (z1 := 0)
    (x2 := 39) (y2 := 6) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_277 : 1 < a 277 :=
  rep2 (n := 277) (Bx := 41) (By := 24) (Bz := 16) (x1 := 34) (y1 := 13) (z1 := 0)
    (x2 := 40) (y2 := 0) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_278 : 1 < a 278 :=
  rep2 (n := 278) (Bx := 41) (By := 24) (Bz := 16) (x1 := 37) (y1 := 10) (z1 := 0)
    (x2 := 21) (y2 := 20) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_279 : 1 < a 279 :=
  rep2 (n := 279) (Bx := 41) (By := 24) (Bz := 16) (x1 := 40) (y1 := 5) (z1 := 0)
    (x2 := 39) (y2 := 7) (z2 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_280 : 1 < a 280 :=
  rep2 (n := 280) (Bx := 42) (By := 24) (Bz := 16) (x1 := 41) (y1 := 0) (z1 := 0)
    (x2 := 39) (y2 := 4) (z2 := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_281 : 1 < a 281 :=
  rep2 (n := 281) (Bx := 42) (By := 24) (Bz := 16) (x1 := 38) (y1 := 9) (z1 := 0)
    (x2 := 10) (y2 := 23) (z2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_282 : 1 < a 282 :=
  rep2 (n := 282) (Bx := 42) (By := 24) (Bz := 16) (x1 := 41) (y1 := 2) (z1 := 0)
    (x2 := 15) (y2 := 16) (z2 := 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_283 : 1 < a 283 :=
  rep2 (n := 283) (Bx := 42) (By := 24) (Bz := 16) (x1 := 32) (y1 := 15) (z1 := 0)
    (x2 := 38) (y2 := 8) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_284 : 1 < a 284 :=
  rep2 (n := 284) (Bx := 42) (By := 24) (Bz := 16) (x1 := 33) (y1 := 14) (z1 := 2)
    (x2 := 15) (y2 := 22) (z2 := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
private theorem rep_285 : 1 < a 285 :=
  rep2 (n := 285) (Bx := 42) (By := 24) (Bz := 16) (x1 := 40) (y1 := 4) (z1 := 3)
    (x2 := 26) (y2 := 18) (z2 := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide)
set_option maxHeartbeats 4000000 in
/-- The complete finite determination for `n <= 286`. -/
theorem cert_all : ∀ n : ℕ, n ≤ 286 → 0 < a n ∧ (a n = 1 ↔ n ∈ ({0, 1, 2, 4, 5, 9, 10, 12, 14, 16, 17, 24, 30, 34, 66, 84, 86, 116, 124, 152, 286} : Finset ℕ)) := by
  intro n hn
  interval_cases n
  · exact ⟨by rw [certS_0]; norm_num, by rw [certS_0]; decide⟩
  · exact ⟨by rw [certS_1]; norm_num, by rw [certS_1]; decide⟩
  · exact ⟨by rw [certS_2]; norm_num, by rw [certS_2]; decide⟩
  · exact ⟨by have := rep_3; omega,
      ⟨fun h => by have := rep_3; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_4]; norm_num, by rw [certS_4]; decide⟩
  · exact ⟨by rw [certS_5]; norm_num, by rw [certS_5]; decide⟩
  · exact ⟨by have := rep_6; omega,
      ⟨fun h => by have := rep_6; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_7; omega,
      ⟨fun h => by have := rep_7; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_8; omega,
      ⟨fun h => by have := rep_8; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_9]; norm_num, by rw [certS_9]; decide⟩
  · exact ⟨by rw [certS_10]; norm_num, by rw [certS_10]; decide⟩
  · exact ⟨by have := rep_11; omega,
      ⟨fun h => by have := rep_11; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_12]; norm_num, by rw [certS_12]; decide⟩
  · exact ⟨by have := rep_13; omega,
      ⟨fun h => by have := rep_13; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_14]; norm_num, by rw [certS_14]; decide⟩
  · exact ⟨by have := rep_15; omega,
      ⟨fun h => by have := rep_15; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_16]; norm_num, by rw [certS_16]; decide⟩
  · exact ⟨by rw [certS_17]; norm_num, by rw [certS_17]; decide⟩
  · exact ⟨by have := rep_18; omega,
      ⟨fun h => by have := rep_18; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_19; omega,
      ⟨fun h => by have := rep_19; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_20; omega,
      ⟨fun h => by have := rep_20; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_21; omega,
      ⟨fun h => by have := rep_21; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_22; omega,
      ⟨fun h => by have := rep_22; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_23; omega,
      ⟨fun h => by have := rep_23; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_24]; norm_num, by rw [certS_24]; decide⟩
  · exact ⟨by have := rep_25; omega,
      ⟨fun h => by have := rep_25; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_26; omega,
      ⟨fun h => by have := rep_26; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_27; omega,
      ⟨fun h => by have := rep_27; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_28; omega,
      ⟨fun h => by have := rep_28; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_29; omega,
      ⟨fun h => by have := rep_29; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_30]; norm_num, by rw [certS_30]; decide⟩
  · exact ⟨by have := rep_31; omega,
      ⟨fun h => by have := rep_31; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_32; omega,
      ⟨fun h => by have := rep_32; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_33; omega,
      ⟨fun h => by have := rep_33; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_34]; norm_num, by rw [certS_34]; decide⟩
  · exact ⟨by have := rep_35; omega,
      ⟨fun h => by have := rep_35; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_36; omega,
      ⟨fun h => by have := rep_36; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_37; omega,
      ⟨fun h => by have := rep_37; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_38; omega,
      ⟨fun h => by have := rep_38; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_39; omega,
      ⟨fun h => by have := rep_39; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_40; omega,
      ⟨fun h => by have := rep_40; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_41; omega,
      ⟨fun h => by have := rep_41; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_42; omega,
      ⟨fun h => by have := rep_42; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_43; omega,
      ⟨fun h => by have := rep_43; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_44; omega,
      ⟨fun h => by have := rep_44; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_45; omega,
      ⟨fun h => by have := rep_45; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_46; omega,
      ⟨fun h => by have := rep_46; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_47; omega,
      ⟨fun h => by have := rep_47; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_48; omega,
      ⟨fun h => by have := rep_48; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_49; omega,
      ⟨fun h => by have := rep_49; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_50; omega,
      ⟨fun h => by have := rep_50; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_51; omega,
      ⟨fun h => by have := rep_51; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_52; omega,
      ⟨fun h => by have := rep_52; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_53; omega,
      ⟨fun h => by have := rep_53; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_54; omega,
      ⟨fun h => by have := rep_54; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_55; omega,
      ⟨fun h => by have := rep_55; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_56; omega,
      ⟨fun h => by have := rep_56; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_57; omega,
      ⟨fun h => by have := rep_57; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_58; omega,
      ⟨fun h => by have := rep_58; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_59; omega,
      ⟨fun h => by have := rep_59; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_60; omega,
      ⟨fun h => by have := rep_60; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_61; omega,
      ⟨fun h => by have := rep_61; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_62; omega,
      ⟨fun h => by have := rep_62; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_63; omega,
      ⟨fun h => by have := rep_63; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_64; omega,
      ⟨fun h => by have := rep_64; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_65; omega,
      ⟨fun h => by have := rep_65; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_66]; norm_num, by rw [certS_66]; decide⟩
  · exact ⟨by have := rep_67; omega,
      ⟨fun h => by have := rep_67; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_68; omega,
      ⟨fun h => by have := rep_68; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_69; omega,
      ⟨fun h => by have := rep_69; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_70; omega,
      ⟨fun h => by have := rep_70; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_71; omega,
      ⟨fun h => by have := rep_71; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_72; omega,
      ⟨fun h => by have := rep_72; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_73; omega,
      ⟨fun h => by have := rep_73; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_74; omega,
      ⟨fun h => by have := rep_74; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_75; omega,
      ⟨fun h => by have := rep_75; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_76; omega,
      ⟨fun h => by have := rep_76; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_77; omega,
      ⟨fun h => by have := rep_77; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_78; omega,
      ⟨fun h => by have := rep_78; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_79; omega,
      ⟨fun h => by have := rep_79; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_80; omega,
      ⟨fun h => by have := rep_80; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_81; omega,
      ⟨fun h => by have := rep_81; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_82; omega,
      ⟨fun h => by have := rep_82; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_83; omega,
      ⟨fun h => by have := rep_83; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_84]; norm_num, by rw [certS_84]; decide⟩
  · exact ⟨by have := rep_85; omega,
      ⟨fun h => by have := rep_85; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_86]; norm_num, by rw [certS_86]; decide⟩
  · exact ⟨by have := rep_87; omega,
      ⟨fun h => by have := rep_87; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_88; omega,
      ⟨fun h => by have := rep_88; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_89; omega,
      ⟨fun h => by have := rep_89; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_90; omega,
      ⟨fun h => by have := rep_90; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_91; omega,
      ⟨fun h => by have := rep_91; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_92; omega,
      ⟨fun h => by have := rep_92; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_93; omega,
      ⟨fun h => by have := rep_93; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_94; omega,
      ⟨fun h => by have := rep_94; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_95; omega,
      ⟨fun h => by have := rep_95; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_96; omega,
      ⟨fun h => by have := rep_96; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_97; omega,
      ⟨fun h => by have := rep_97; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_98; omega,
      ⟨fun h => by have := rep_98; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_99; omega,
      ⟨fun h => by have := rep_99; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_100; omega,
      ⟨fun h => by have := rep_100; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_101; omega,
      ⟨fun h => by have := rep_101; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_102; omega,
      ⟨fun h => by have := rep_102; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_103; omega,
      ⟨fun h => by have := rep_103; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_104; omega,
      ⟨fun h => by have := rep_104; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_105; omega,
      ⟨fun h => by have := rep_105; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_106; omega,
      ⟨fun h => by have := rep_106; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_107; omega,
      ⟨fun h => by have := rep_107; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_108; omega,
      ⟨fun h => by have := rep_108; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_109; omega,
      ⟨fun h => by have := rep_109; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_110; omega,
      ⟨fun h => by have := rep_110; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_111; omega,
      ⟨fun h => by have := rep_111; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_112; omega,
      ⟨fun h => by have := rep_112; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_113; omega,
      ⟨fun h => by have := rep_113; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_114; omega,
      ⟨fun h => by have := rep_114; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_115; omega,
      ⟨fun h => by have := rep_115; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_116]; norm_num, by rw [certS_116]; decide⟩
  · exact ⟨by have := rep_117; omega,
      ⟨fun h => by have := rep_117; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_118; omega,
      ⟨fun h => by have := rep_118; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_119; omega,
      ⟨fun h => by have := rep_119; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_120; omega,
      ⟨fun h => by have := rep_120; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_121; omega,
      ⟨fun h => by have := rep_121; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_122; omega,
      ⟨fun h => by have := rep_122; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_123; omega,
      ⟨fun h => by have := rep_123; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_124]; norm_num, by rw [certS_124]; decide⟩
  · exact ⟨by have := rep_125; omega,
      ⟨fun h => by have := rep_125; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_126; omega,
      ⟨fun h => by have := rep_126; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_127; omega,
      ⟨fun h => by have := rep_127; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_128; omega,
      ⟨fun h => by have := rep_128; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_129; omega,
      ⟨fun h => by have := rep_129; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_130; omega,
      ⟨fun h => by have := rep_130; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_131; omega,
      ⟨fun h => by have := rep_131; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_132; omega,
      ⟨fun h => by have := rep_132; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_133; omega,
      ⟨fun h => by have := rep_133; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_134; omega,
      ⟨fun h => by have := rep_134; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_135; omega,
      ⟨fun h => by have := rep_135; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_136; omega,
      ⟨fun h => by have := rep_136; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_137; omega,
      ⟨fun h => by have := rep_137; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_138; omega,
      ⟨fun h => by have := rep_138; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_139; omega,
      ⟨fun h => by have := rep_139; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_140; omega,
      ⟨fun h => by have := rep_140; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_141; omega,
      ⟨fun h => by have := rep_141; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_142; omega,
      ⟨fun h => by have := rep_142; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_143; omega,
      ⟨fun h => by have := rep_143; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_144; omega,
      ⟨fun h => by have := rep_144; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_145; omega,
      ⟨fun h => by have := rep_145; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_146; omega,
      ⟨fun h => by have := rep_146; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_147; omega,
      ⟨fun h => by have := rep_147; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_148; omega,
      ⟨fun h => by have := rep_148; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_149; omega,
      ⟨fun h => by have := rep_149; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_150; omega,
      ⟨fun h => by have := rep_150; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_151; omega,
      ⟨fun h => by have := rep_151; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_152]; norm_num, by rw [certS_152]; decide⟩
  · exact ⟨by have := rep_153; omega,
      ⟨fun h => by have := rep_153; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_154; omega,
      ⟨fun h => by have := rep_154; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_155; omega,
      ⟨fun h => by have := rep_155; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_156; omega,
      ⟨fun h => by have := rep_156; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_157; omega,
      ⟨fun h => by have := rep_157; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_158; omega,
      ⟨fun h => by have := rep_158; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_159; omega,
      ⟨fun h => by have := rep_159; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_160; omega,
      ⟨fun h => by have := rep_160; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_161; omega,
      ⟨fun h => by have := rep_161; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_162; omega,
      ⟨fun h => by have := rep_162; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_163; omega,
      ⟨fun h => by have := rep_163; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_164; omega,
      ⟨fun h => by have := rep_164; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_165; omega,
      ⟨fun h => by have := rep_165; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_166; omega,
      ⟨fun h => by have := rep_166; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_167; omega,
      ⟨fun h => by have := rep_167; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_168; omega,
      ⟨fun h => by have := rep_168; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_169; omega,
      ⟨fun h => by have := rep_169; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_170; omega,
      ⟨fun h => by have := rep_170; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_171; omega,
      ⟨fun h => by have := rep_171; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_172; omega,
      ⟨fun h => by have := rep_172; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_173; omega,
      ⟨fun h => by have := rep_173; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_174; omega,
      ⟨fun h => by have := rep_174; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_175; omega,
      ⟨fun h => by have := rep_175; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_176; omega,
      ⟨fun h => by have := rep_176; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_177; omega,
      ⟨fun h => by have := rep_177; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_178; omega,
      ⟨fun h => by have := rep_178; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_179; omega,
      ⟨fun h => by have := rep_179; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_180; omega,
      ⟨fun h => by have := rep_180; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_181; omega,
      ⟨fun h => by have := rep_181; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_182; omega,
      ⟨fun h => by have := rep_182; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_183; omega,
      ⟨fun h => by have := rep_183; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_184; omega,
      ⟨fun h => by have := rep_184; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_185; omega,
      ⟨fun h => by have := rep_185; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_186; omega,
      ⟨fun h => by have := rep_186; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_187; omega,
      ⟨fun h => by have := rep_187; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_188; omega,
      ⟨fun h => by have := rep_188; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_189; omega,
      ⟨fun h => by have := rep_189; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_190; omega,
      ⟨fun h => by have := rep_190; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_191; omega,
      ⟨fun h => by have := rep_191; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_192; omega,
      ⟨fun h => by have := rep_192; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_193; omega,
      ⟨fun h => by have := rep_193; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_194; omega,
      ⟨fun h => by have := rep_194; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_195; omega,
      ⟨fun h => by have := rep_195; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_196; omega,
      ⟨fun h => by have := rep_196; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_197; omega,
      ⟨fun h => by have := rep_197; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_198; omega,
      ⟨fun h => by have := rep_198; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_199; omega,
      ⟨fun h => by have := rep_199; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_200; omega,
      ⟨fun h => by have := rep_200; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_201; omega,
      ⟨fun h => by have := rep_201; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_202; omega,
      ⟨fun h => by have := rep_202; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_203; omega,
      ⟨fun h => by have := rep_203; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_204; omega,
      ⟨fun h => by have := rep_204; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_205; omega,
      ⟨fun h => by have := rep_205; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_206; omega,
      ⟨fun h => by have := rep_206; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_207; omega,
      ⟨fun h => by have := rep_207; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_208; omega,
      ⟨fun h => by have := rep_208; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_209; omega,
      ⟨fun h => by have := rep_209; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_210; omega,
      ⟨fun h => by have := rep_210; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_211; omega,
      ⟨fun h => by have := rep_211; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_212; omega,
      ⟨fun h => by have := rep_212; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_213; omega,
      ⟨fun h => by have := rep_213; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_214; omega,
      ⟨fun h => by have := rep_214; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_215; omega,
      ⟨fun h => by have := rep_215; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_216; omega,
      ⟨fun h => by have := rep_216; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_217; omega,
      ⟨fun h => by have := rep_217; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_218; omega,
      ⟨fun h => by have := rep_218; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_219; omega,
      ⟨fun h => by have := rep_219; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_220; omega,
      ⟨fun h => by have := rep_220; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_221; omega,
      ⟨fun h => by have := rep_221; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_222; omega,
      ⟨fun h => by have := rep_222; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_223; omega,
      ⟨fun h => by have := rep_223; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_224; omega,
      ⟨fun h => by have := rep_224; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_225; omega,
      ⟨fun h => by have := rep_225; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_226; omega,
      ⟨fun h => by have := rep_226; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_227; omega,
      ⟨fun h => by have := rep_227; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_228; omega,
      ⟨fun h => by have := rep_228; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_229; omega,
      ⟨fun h => by have := rep_229; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_230; omega,
      ⟨fun h => by have := rep_230; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_231; omega,
      ⟨fun h => by have := rep_231; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_232; omega,
      ⟨fun h => by have := rep_232; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_233; omega,
      ⟨fun h => by have := rep_233; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_234; omega,
      ⟨fun h => by have := rep_234; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_235; omega,
      ⟨fun h => by have := rep_235; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_236; omega,
      ⟨fun h => by have := rep_236; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_237; omega,
      ⟨fun h => by have := rep_237; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_238; omega,
      ⟨fun h => by have := rep_238; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_239; omega,
      ⟨fun h => by have := rep_239; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_240; omega,
      ⟨fun h => by have := rep_240; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_241; omega,
      ⟨fun h => by have := rep_241; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_242; omega,
      ⟨fun h => by have := rep_242; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_243; omega,
      ⟨fun h => by have := rep_243; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_244; omega,
      ⟨fun h => by have := rep_244; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_245; omega,
      ⟨fun h => by have := rep_245; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_246; omega,
      ⟨fun h => by have := rep_246; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_247; omega,
      ⟨fun h => by have := rep_247; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_248; omega,
      ⟨fun h => by have := rep_248; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_249; omega,
      ⟨fun h => by have := rep_249; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_250; omega,
      ⟨fun h => by have := rep_250; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_251; omega,
      ⟨fun h => by have := rep_251; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_252; omega,
      ⟨fun h => by have := rep_252; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_253; omega,
      ⟨fun h => by have := rep_253; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_254; omega,
      ⟨fun h => by have := rep_254; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_255; omega,
      ⟨fun h => by have := rep_255; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_256; omega,
      ⟨fun h => by have := rep_256; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_257; omega,
      ⟨fun h => by have := rep_257; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_258; omega,
      ⟨fun h => by have := rep_258; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_259; omega,
      ⟨fun h => by have := rep_259; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_260; omega,
      ⟨fun h => by have := rep_260; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_261; omega,
      ⟨fun h => by have := rep_261; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_262; omega,
      ⟨fun h => by have := rep_262; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_263; omega,
      ⟨fun h => by have := rep_263; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_264; omega,
      ⟨fun h => by have := rep_264; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_265; omega,
      ⟨fun h => by have := rep_265; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_266; omega,
      ⟨fun h => by have := rep_266; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_267; omega,
      ⟨fun h => by have := rep_267; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_268; omega,
      ⟨fun h => by have := rep_268; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_269; omega,
      ⟨fun h => by have := rep_269; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_270; omega,
      ⟨fun h => by have := rep_270; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_271; omega,
      ⟨fun h => by have := rep_271; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_272; omega,
      ⟨fun h => by have := rep_272; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_273; omega,
      ⟨fun h => by have := rep_273; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_274; omega,
      ⟨fun h => by have := rep_274; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_275; omega,
      ⟨fun h => by have := rep_275; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_276; omega,
      ⟨fun h => by have := rep_276; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_277; omega,
      ⟨fun h => by have := rep_277; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_278; omega,
      ⟨fun h => by have := rep_278; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_279; omega,
      ⟨fun h => by have := rep_279; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_280; omega,
      ⟨fun h => by have := rep_280; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_281; omega,
      ⟨fun h => by have := rep_281; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_282; omega,
      ⟨fun h => by have := rep_282; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_283; omega,
      ⟨fun h => by have := rep_283; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_284; omega,
      ⟨fun h => by have := rep_284; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by have := rep_285; omega,
      ⟨fun h => by have := rep_285; omega, fun h => absurd h (by decide)⟩⟩
  · exact ⟨by rw [certS_286]; norm_num, by rw [certS_286]; decide⟩

/-- Existence for `n > 286`. -/
def H1 : Prop := ∀ n : ℕ, 286 < n → 0 < a n

/-- The uniqueness classification for `n > 286`. -/
def H2 : Prop := ∀ n : ℕ, 286 < n → (a n = 1 ↔ n ∈ ({0, 1, 2, 4, 5, 9, 10, 12, 14, 16, 17, 24, 30, 34, 66, 84, 86, 116, 124, 152, 286} : Finset ℕ))

/-- Sun's second claim: `6n+5 = 2x^2 + 3y^2 + 5z^2` with `y > 0`. -/
def H3 : Prop := ∀ n : ℕ, ∃ x y z : ℕ, 0 < y ∧ 2 * x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 = 6 * n + 5

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a290472.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_, h3⟩
  · intro n
    by_cases hn : n ≤ 286
    · exact (cert_all n hn).1
    · exact h1 n (by omega)
  · intro n
    by_cases hn : n ≤ 286
    · exact (cert_all n hn).2
    · exact h2 n (by omega)

end OMA.R_oeis_a290472_R2
