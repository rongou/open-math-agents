-- Credit: @MBimrose
import OMAReductions.R_oeis_a308617_R2

/-!
# Reduction `oeis-a308617.R2.H1.R1`

Splits step `oeis-a308617.R2.H1` (of the merged reduction `reductions/oeis-a308617.R2.lean`)
into three strictly weaker statements.

Setup (merged in R2): `p` is a prime, `D = p^e` is a prime power with `D > 23`, and `x`, `y` are
distinct multiples of `D` dividing `lcm(1..D)`; `z` is a multiple of `p^f`, `f >= e`, dividing
`lcm(1..p^f)`.  In particular `x`, `y`, `z` are distinct multiples of `D`.  `R2.H1` claims that a
prime always lies strictly between the smallest and the largest of them, i.e. three such numbers
can never share one prime gap.

The split is by the multiplicative spread of the triple and then by whether the third witness has
the least power or a higher one:

* `H1` -- `2 * min <= max`.  Bertrand's postulate supplies a prime `t` with
  `min < t <= 2 * min <= max`; `t` is strictly below `max` because `t = 2 * min` would be an even
  prime above `2` at a point where `max >= 24`.  **Proved below**: this half is closed.
* `H2` -- `max < 2 * min` and `e = f`: the three witnesses all have `p`-adic valuation exactly `e`.
* `H3` -- `max < 2 * min` and `e < f`: the third witness has the strictly higher valuation.

`H2` and `H3` are the surviving core (a prime gap statement; `short_gap` in R2 already rules out
gaps of width at most `49`).
-/

namespace OMA.R_oeis_a308617_R2_H1_R1

open Nat Finset OMA.S_oeis_a308617

/-- Bertrand, in the form needed here: if `2*m <= M` and `2 < M <= ...` then a prime lies strictly
between `m` and `M`. -/
theorem prime_between_of_spread {m M : ℕ} (hm : 2 ≤ m) (hM : 2 < M) (h : 2 * m ≤ M) :
    ∃ t : ℕ, t.Prime ∧ m < t ∧ t < M := by
  obtain ⟨t, ht, hmt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨t, ht, hmt, ?_⟩
  rcases lt_or_eq_of_le (hle.trans h) with hlt | heq
  · exact hlt
  · exfalso
    have hMeven : M = 2 * m := by omega
    rcases ht.eq_two_or_odd with h2 | ho
    · omega
    · omega

/-- The spread at least two case: Bertrand finishes it. -/
def H1 : Prop :=
  ∀ p e f : ℕ, p.Prime → 23 < p ^ e → e ≤ f →
    ∀ x y z : ℕ, p ^ e ∣ x → x ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ e ∣ y → y ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ f ∣ z → z ∣ (Icc 1 (p ^ f)).lcm id →
      x ≠ y → x ≠ z → y ≠ z →
      2 * min x (min y z) ≤ max x (max y z) →
      ∃ t : ℕ, t.Prime ∧ min x (min y z) < t ∧ t < max x (max y z)

/-- Spread below two, all three witnesses of least valuation `e`. -/
def H2 : Prop :=
  ∀ p e f : ℕ, p.Prime → 23 < p ^ e → e = f →
    ∀ x y z : ℕ, p ^ e ∣ x → x ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ e ∣ y → y ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ f ∣ z → z ∣ (Icc 1 (p ^ f)).lcm id →
      x ≠ y → x ≠ z → y ≠ z →
      max x (max y z) < 2 * min x (min y z) →
      ∃ t : ℕ, t.Prime ∧ min x (min y z) < t ∧ t < max x (max y z)

/-- Spread below two, the third witness has the strictly higher valuation. -/
def H3 : Prop :=
  ∀ p e f : ℕ, p.Prime → 23 < p ^ e → e < f →
    ∀ x y z : ℕ, p ^ e ∣ x → x ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ e ∣ y → y ∣ (Icc 1 (p ^ e)).lcm id →
      p ^ f ∣ z → z ∣ (Icc 1 (p ^ f)).lcm id →
      x ≠ y → x ≠ z → y ≠ z →
      max x (max y z) < 2 * min x (min y z) →
      ∃ t : ℕ, t.Prime ∧ min x (min y z) < t ∧ t < max x (max y z)

/-- `H1` holds: the spread at least two case is Bertrand. -/
theorem h1_holds : H1 := by
  intro p e f pp hD hef x y z hx1 hx2 hy1 hy2 hz1 hz2 hxy hxz hyz hspread
  have hL0 : (Icc 1 (p ^ e)).lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro i hi
    have := (mem_Icc.mp hi).1
    simp only [id_eq]
    omega
  have hx0 : x ≠ 0 := by
    intro hx
    subst hx
    exact hL0 (zero_dvd_iff.mp hx2)
  have hy0 : y ≠ 0 := by
    intro hy
    subst hy
    exact hL0 (zero_dvd_iff.mp hy2)
  have hLf0 : (Icc 1 (p ^ f)).lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro i hi
    have := (mem_Icc.mp hi).1
    simp only [id_eq]
    omega
  have hz0 : z ≠ 0 := by
    intro hz
    subst hz
    exact hLf0 (zero_dvd_iff.mp hz2)
  have hx25 : 24 ≤ x := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hx1
    omega
  have hy25 : 24 ≤ y := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) hy1
    omega
  have hpf : p ^ e ≤ p ^ f := Nat.pow_le_pow_right pp.pos hef
  have hz25 : 24 ≤ z := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz0) hz1
    omega
  have hyz24 : 24 ≤ min y z := le_min hy25 hz25
  have hm : 2 ≤ min x (min y z) := le_trans (by omega) (le_min hx25 hyz24)
  have hM : 2 < max x (max y z) :=
    lt_of_lt_of_le (by omega) (le_trans hx25 (le_max_left x (max y z)))
  exact prime_between_of_spread hm hM hspread

theorem main : H1 → H2 → H3 → OMA.R_oeis_a308617_R2.H1 := by
  intro h1 h2 h3 p e f pp hD hef x y z hx1 hx2 hy1 hy2 hz1 hz2 hxy hxz hyz
  by_cases hspread : 2 * min x (min y z) ≤ max x (max y z)
  · exact h1 p e f pp hD hef x y z hx1 hx2 hy1 hy2 hz1 hz2 hxy hxz hyz hspread
  · have hclose : max x (max y z) < 2 * min x (min y z) := by omega
    rcases lt_or_eq_of_le hef with hlt | heq
    · exact h3 p e f pp hD hlt x y z hx1 hx2 hy1 hy2 hz1 hz2 hxy hxz hyz hclose
    · exact h2 p e f pp hD heq x y z hx1 hx2 hy1 hy2 hz1 hz2 hxy hxz hyz hclose

end OMA.R_oeis_a308617_R2_H1_R1
