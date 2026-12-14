-- Credit: @MBimrose
import OMAReductions.R_oeis_a308394_R1

/-!
# oeis-a308394.R1.H2.R2 — the odd-prime `2184` case, with two of its three prime pairs deleted

Target: `OMA.R_oeis_a308394_R1.H2` of the merged `reductions/oeis-a308394.R1.lean`, i.e.

`∀ p q r s h, p.Prime → q.Prime → 2 < p → p < q → 1 < h → Even h → 0 < r → 0 < s →
   p^r = q*h+1 → q^s = p*h+1 → p*q*h = 2184`.

**The pair set is a three-element set.**  The conclusion `p*q*h = 2184 = 2^3*3*7*13` together with
`h ≥ 2` and `p,q` odd primes `2 < p < q` forces `p*q | 2184` and hence
`(p,q) ∈ {(3,7), (3,13), (7,13)}` — those are the only products of two distinct odd primes dividing
`2184`.  So `H2` says exactly: *the only solvable pair is `(3,13)`, with `r = 6`, `s = 2`, `h = 56`*
(`13^3 − 3^7 = 10 = 13 − 3`, `3*13*56 = 2184`).  This file deletes two of the three pairs.

* **`(p,q) = (3,7)` is contradictory** — `three_seven_no`.  Eliminating `h` gives
  `7^(s+1) − 3^(r+1) = 4`.  Modulo `117 = 9*13`: `3^(r+1) mod 117 ∈ {9, 27, 81}` for every `r ≥ 1`
  (`three_pow_mod_117`), while `7^(s+1) mod 117` depends only on `(s+1) mod 12` (`ord_117 7 = 12`,
  `seven_pow_mod_117`), and `7^k` is never `9+4`, `27+4` or `81+4` (`no_case_117`, a 36-case scan).
* **`(p,q) = (7,13)` is contradictory** — `seven_thirteen_no`.  Now `13^(s+1) − 7^(r+1) = 6`;
  `r ≥ 1` gives `49 ∣ 7^(r+1)`, so `13^(s+1) ≡ 6 (mod 49)`, and since `ord_49 13 = 14` and
  `13^11 ≡ 6`, this forces `s+1 ≡ 11 (mod 14)`.  Then `13^(s+1) ≡ 13^11 ≡ 4 (mod 29)` (because
  `ord_29 13 = 14`), hence `7^(r+1) ≡ 27 (mod 29)`; but `ord_29 7 = 7` and no power of `7` is `27`
  modulo `29`.  Both steps are the finite scans `thirteen_pow_mod_49/29`, `seven_pow_mod_29`.
* **`(p,q) = (3,13)` is the residual `H1`.**  Eliminating `h` gives `13^(s+1) − 3^(r+1) = 10`.  This
  file proves (`three_thirteen_congr`) the exponent pinning `r ≡ 0 (mod 6)` and `s ≡ 2 (mod 6)`:
  `3^(r+1) ≡ 3 (mod 13)` with `ord_13 3 = 3` gives `3 ∣ r`; `3^(r+1) ≡ 3 (mod 4)` gives `r` even;
  `13^(s+1) ≡ 1 (mod 9)` with `ord_9 13 = 3` gives `s ≡ 2 (mod 3)`; `13^(s+1) ≡ 5 (mod 8)` with
  `ord_8 13 = 2` gives `s` even.  What is **not** here is the uniqueness of `(r,s) = (6,2)`; see the
  obstruction below.

`main` assembles `H1 → H2 → H3 → H2`.  No `sorry`, no new axiom, no `native_decide`.

## The obstruction for `(3,13)`, written out

`13^(s+1) = 3^(r+1) + 10` with `r ≡ 0 (mod 6)`, `s ≡ 2 (mod 6)`.  A **pure congruence can never
finish this**: the pair does have the solution `(r,s) = (6,2)`, so every modulus `M` admits the
residues of `(6,2)`, and hence infinitely many `(r,s)`.  (Checked: `modkill.c` finds a killing modulus `M = 117` for `(3,7)` and `M = 49*29` for `(7,13)`, and *none* up
to `20000` for `(3,13)`.)  A growth argument is needed instead, and the obvious one fails:
`v_3(13^n − 10)` is **unbounded** (`v_3(13^1461 − 10) = 8`, `v_3(13^5835 − 10) = 9`), so
`r+1 = v_3(13^(s+1) − 10)` cannot be capped by a fixed valuation bound.  What *does* hold is the
cubic shape `(13^(2b+1))^3 − 3·(9^a)^3 = 10` (with `r = 6a`, `s = 6b+2`), i.e. a Thue equation
`X^3 − 3Y^3 = 10` restricted to `X` an odd power of `13` and `Y` a power of `9`; settling it
unconditionally is Pillai/Thue territory (linear forms in logarithms), which is out of scope here.

## Numerical support (not part of the proof)

An exact big-integer search over all odd prime pairs
`3 ≤ p < q ≤ 20000` and all `1 ≤ r,s ≤ 1500` finds exactly one solution of the eliminated equation,
`(p,q,r,s,h) = (3,13,6,2,56)`; the closest non-solution keeps relative gap `> 5·10^-6`.  So the
residual really is the unique known solution, and nothing else.  (Also: literature — Mignotte–Pethő
1999 and Mackenzie 2018 — already excludes `s+1 = 2` and `s+1 = 3`; those theorems are not used
here, this file is self-contained.)
-/

namespace OMA.R_oeis_a308394_R1_H2_R2

/-- The `(p,q) = (3,13)` pair, the only pair that carries a solution: `13^(s+1) - 3^(r+1) = 10`.
The two exponent congruences `r % 6 = 0`, `s % 6 = 2` are *derived* (`three_thirteen_congr`), so
carrying them as hypotheses loses nothing; they are kept because they pin the pair harder. -/
def H1 : Prop :=
  ∀ r s h : ℕ, 1 < h → Even h → 0 < r → 0 < s → 3^r = 13*h+1 → 13^s = 3*h+1 →
    r % 6 = 0 → s % 6 = 2 → 3*13*h = 2184

/-- The `p = 3` case of the target with the pairs `(3,7)` (proved contradictory) and `(3,13)`
(`H1`) deleted. -/
def H2 : Prop :=
  ∀ p q r s h : ℕ, p.Prime → q.Prime → 2 < p → p < q → 1 < h → Even h →
    0 < r → 0 < s → p^r = q*h+1 → q^s = p*h+1 → p = 3 → q ≠ 7 → q ≠ 13 → p*q*h = 2184

/-- The `p ≠ 3` case of the target with the pair `(7,13)` (proved contradictory) deleted;
`p*q = 91` is exactly `(p,q) = (7,13)` for primes `3 ≤ p < q`. -/
def H3 : Prop :=
  ∀ p q r s h : ℕ, p.Prime → q.Prime → 2 < p → p < q → 1 < h → Even h →
    0 < r → 0 < s → p^r = q*h+1 → q^s = p*h+1 → p ≠ 3 → p*q ≠ 91 → p*q*h = 2184

end OMA.R_oeis_a308394_R1_H2_R2

namespace OMA.A308394H2

/-- Eliminating `h`: the two predecessor equations are equivalent to
`q^(s+1) = p^(r+1) + (q - p)`. -/
lemma combined {p q r s h : ℕ} (hpq : p < q) (e : p^r = q*h+1) (e' : q^s = p*h+1) :
    q^(s+1) = p^(r+1) + (q - p) := by
  have key : q^(s+1) + p = p^(r+1) + q := by
    rw [pow_succ, pow_succ, e, e']
    ring
  omega

/-- A power sequence is periodic modulo `n` once `a^M ≡ 1`. -/
lemma pow_mod_period {a n M : ℕ} (hn : 0 < n) (h1 : a^M % n = 1) (k : ℕ) :
    a^k % n = a^(k % M) % n := by
  have hn1 : 1 < n := by have := Nat.mod_lt (a^M) hn; omega
  have step : a^k = (a^M)^(k / M) * a^(k % M) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [step, Nat.mul_mod, Nat.pow_mod, h1, one_pow, Nat.mod_eq_of_lt hn1, one_mul]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ hn)

lemma seven_pow_mod_117 (n : ℕ) : 7^n % 117 = 7^(n % 12) % 117 :=
  pow_mod_period (by norm_num) (by norm_num) n

lemma thirteen_pow_mod_49 (n : ℕ) : 13^n % 49 = 13^(n % 14) % 49 :=
  pow_mod_period (by norm_num) (by norm_num) n

lemma thirteen_pow_mod_29 (n : ℕ) : 13^n % 29 = 13^(n % 14) % 29 :=
  pow_mod_period (by norm_num) (by norm_num) n

lemma seven_pow_mod_29 (n : ℕ) : 7^n % 29 = 7^(n % 7) % 29 :=
  pow_mod_period (by norm_num) (by norm_num) n

lemma seven_pow_mod_29_ne_27 (n : ℕ) : 7^n % 29 ≠ 27 := by
  rw [seven_pow_mod_29]
  have hlt : n % 7 < 7 := Nat.mod_lt _ (by norm_num)
  have key : ∀ d : ℕ, d < 7 → 7^d % 29 ≠ 27 := by
    intro d hd
    interval_cases d <;> norm_num
  exact key _ hlt

/-- `3^k mod 117` for `k ≥ 2` is `9`, `27` or `81`. -/
lemma three_pow_mod_117 : ∀ k : ℕ, 3^(k+2) % 117 = 9 ∨ 3^(k+2) % 117 = 27 ∨ 3^(k+2) % 117 = 81
  | 0 => by norm_num
  | n+1 => by
    have ih := three_pow_mod_117 n
    have hstep : 3^(n+1+2) = 3^(n+2) * 3 := by
      rw [show n+1+2 = (n+2)+1 by omega, pow_succ]
    rw [hstep, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> norm_num

/-- Modulo `117 = 9 * 13` the pair `(p,q) = (3,7)` is impossible: the left side `3^(r+1)` is
`9`, `27` or `81`, and `7^k` never equals one of those plus `4`. -/
lemma no_case_117 (a k : ℕ) (ha : a = 9 ∨ a = 27 ∨ a = 81) (hk : k < 12) :
    7^k % 117 ≠ (a + 4) % 117 := by
  rcases ha with rfl | rfl | rfl <;> interval_cases k <;> norm_num

/-- **The pair `(3,7)` is contradictory.**  `7^(s+1) - 3^(r+1) = 4` has no solution with `r,s ≥ 1`. -/
theorem three_seven_no {r s h : ℕ} (hr : 0 < r) (hs : 0 < s)
    (e : 3^r = 7*h+1) (e' : 7^s = 3*h+1) : False := by
  have key : 7^(s+1) = 3^(r+1) + 4 := by
    have h := combined (p := 3) (q := 7) (by norm_num) e e'
    have h73 : (7:ℕ) - 3 = 4 := by norm_num
    rw [h73] at h
    exact h
  obtain ⟨k, hk⟩ : ∃ k, r + 1 = k + 2 := ⟨r - 1, by omega⟩
  have ha : 3^(r+1) % 117 = 9 ∨ 3^(r+1) % 117 = 27 ∨ 3^(r+1) % 117 = 81 := by
    rw [hk]; exact three_pow_mod_117 k
  have hb : 7^(s+1) % 117 = 7^((s+1) % 12) % 117 := seven_pow_mod_117 _
  have hlt : (s+1) % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have heq : 7^((s+1) % 12) % 117 = (3^(r+1) % 117 + 4) % 117 := by
    rw [← hb, key, Nat.add_mod]
  exact no_case_117 (3^(r+1) % 117) ((s+1) % 12) ha hlt heq

/-- **The pair `(7,13)` is contradictory.**  `13^(s+1) - 7^(r+1) = 6` has no solution with `r,s ≥ 1`:
`49 ∣ 7^(r+1)` forces `13^(s+1) ≡ 6 (mod 49)`, hence `s+1 ≡ 11 (mod 14)`, hence `13^(s+1) ≡ 4 (mod 29)`,
hence `7^(r+1) ≡ 27 (mod 29)` — but `7` has order `7` modulo `29` and no power of it is `27`. -/
theorem seven_thirteen_no {r s h : ℕ} (hr : 0 < r) (hs : 0 < s)
    (e : 7^r = 13*h+1) (e' : 13^s = 7*h+1) : False := by
  have key : 13^(s+1) = 7^(r+1) + 6 := by
    have h := combined (p := 7) (q := 13) (by norm_num) e e'
    have h136 : (13:ℕ) - 7 = 6 := by norm_num
    rw [h136] at h
    exact h
  obtain ⟨k, hk⟩ : ∃ k, r + 1 = k + 2 := ⟨r - 1, by omega⟩
  have h49 : 7^(r+1) % 49 = 0 := by
    rw [hk, pow_add]
    norm_num
  have h13mod : 13^(s+1) % 49 = 6 := by
    have h := congrArg (· % 49) key
    rw [Nat.add_mod, h49, Nat.zero_add] at h
    simpa using h
  have hs14 : (s+1) % 14 = 11 := by
    have h2 : 13^((s+1) % 14) % 49 = 6 := by
      rw [← thirteen_pow_mod_49]; exact h13mod
    have hlt : (s+1) % 14 < 14 := Nat.mod_lt _ (by norm_num)
    have key14 : ∀ d : ℕ, d < 14 → 13^d % 49 = 6 → d = 11 := by
      intro d hd h
      interval_cases d <;> norm_num at h
      rfl
    exact key14 _ hlt h2
  have h29 : 13^(s+1) % 29 = 4 := by
    rw [thirteen_pow_mod_29, hs14]
    norm_num
  have h7 : 7^(r+1) % 29 = 27 := by
    have h := congrArg (· % 29) key
    rw [Nat.add_mod, h29] at h
    set t := 7^(r+1) % 29 with ht
    have htlt : t < 29 := by rw [ht]; exact Nat.mod_lt _ (by norm_num)
    have hh : (t + 6) % 29 = 4 := by simpa using h.symm
    interval_cases t <;> norm_num at hh
    rfl
  exact seven_pow_mod_29_ne_27 (r+1) h7

/-- From `p*q = 91`, `p < q` prime and `p ≠ 3`, the pair is `(7,13)`. -/
lemma eq_seven_thirteen {p q : ℕ} (hp : p.Prime) (hlt : p < q) (hne : p ≠ 3) (h : p*q = 91) :
    p = 7 ∧ q = 13 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hdvd : p ∣ 91 := ⟨q, by rw [← h]⟩
  have hdvd' : p ∣ 7 * 13 := by norm_num at hdvd ⊢; exact hdvd
  rcases hp.dvd_mul.mp hdvd' with h7 | h13
  · have hle : p ≤ 7 := Nat.le_of_dvd (by norm_num) h7
    interval_cases p <;> norm_num at h7
    exact ⟨rfl, by omega⟩
  · have hle : p ≤ 13 := Nat.le_of_dvd (by norm_num) h13
    interval_cases p <;> norm_num at h13
    omega


lemma three_pow_mod_13 (k : ℕ) : 3^k % 13 = 3^(k % 3) % 13 :=
  pow_mod_period (by norm_num) (by norm_num) k

lemma three_pow_mod_4 (k : ℕ) : 3^k % 4 = 3^(k % 2) % 4 :=
  pow_mod_period (by norm_num) (by norm_num) k

lemma thirteen_pow_mod_9 (k : ℕ) : 13^k % 9 = 13^(k % 3) % 9 :=
  pow_mod_period (by norm_num) (by norm_num) k

lemma thirteen_pow_mod_8 (k : ℕ) : 13^k % 8 = 13^(k % 2) % 8 :=
  pow_mod_period (by norm_num) (by norm_num) k

lemma thirteen_pow_mod_4 (k : ℕ) : 13^k % 4 = 1 := by
  rw [Nat.pow_mod]
  norm_num

/-- For the `(p,q) = (3,13)` pair the exponents are pinned: `r ≡ 0 (mod 6)` and `s ≡ 2 (mod 6)`.
`r % 3 = 0` and `s % 3 = 2` come from `mod 13` and `mod 9` (`ord_13 3 = 3` and `ord_9 13 = 3`),
and both exponents are even, by `mod 4` and `mod 8`. -/
lemma three_thirteen_congr {r s h : ℕ} (hr : 0 < r)
    (e : 3^r = 13*h+1) (e' : 13^s = 3*h+1) : r % 6 = 0 ∧ s % 6 = 2 := by
  have key : 13^(s+1) = 3^(r+1) + 10 := by
    have h := combined (p := 3) (q := 13) (by norm_num) e e'
    have h313 : (13:ℕ) - 3 = 10 := by norm_num
    rw [h313] at h
    exact h
  have h13z : 13^(s+1) % 13 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, s+1 = k+1 := ⟨s, rfl⟩
    rw [hk, pow_succ, Nat.mul_mod]
    norm_num
  have h9z : 3^(r+1) % 9 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, r+1 = k+2 := ⟨r-1, by omega⟩
    rw [hk, pow_add]
    norm_num
  -- `r % 3 = 0`: `3^(r+1) ≡ 3 (mod 13)` and `3` has order `3` modulo `13`
  have hr3 : r % 3 = 0 := by
    have h13 : 3^(r+1) % 13 = 3 := by
      have hc := congrArg (· % 13) key
      rw [Nat.add_mod, h13z] at hc
      have hh : (3^(r+1) % 13 + 10) % 13 = 0 := by simpa using hc.symm
      have hu : ∀ d, d < 13 → (d + 10) % 13 = 0 → d = 3 := by
        intro d hd h
        interval_cases d <;> omega
      exact hu _ (Nat.mod_lt _ (by norm_num)) hh
    rw [three_pow_mod_13] at h13
    have hu : ∀ d, d < 3 → 3^d % 13 = 3 → d = 1 := by
      intro d hd h
      interval_cases d <;> omega
    have h1 := hu _ (Nat.mod_lt _ (by norm_num)) h13
    omega
  -- `r` even: `3^(r+1) ≡ 3 (mod 4)`
  have hr2 : r % 2 = 0 := by
    have h4 : 3^(r+1) % 4 = 3 := by
      have hc := congrArg (· % 4) key
      rw [Nat.add_mod, thirteen_pow_mod_4] at hc
      have hh : (3^(r+1) % 4 + 2) % 4 = 1 := by simpa using hc.symm
      have hu : ∀ d, d < 4 → (d + 2) % 4 = 1 → d = 3 := by
        intro d hd h
        interval_cases d <;> omega
      exact hu _ (Nat.mod_lt _ (by norm_num)) hh
    rw [three_pow_mod_4] at h4
    have hu : ∀ d, d < 2 → 3^d % 4 = 3 → d = 1 := by
      intro d hd h
      interval_cases d <;> omega
    have h1 := hu _ (Nat.mod_lt _ (by norm_num)) h4
    omega
  -- `s % 3 = 2`: `13^(s+1) ≡ 1 (mod 9)` and `13` has order `3` modulo `9`
  have hs3 : s % 3 = 2 := by
    have h9 : 13^(s+1) % 9 = 1 := by
      have hc := congrArg (· % 9) key
      rw [Nat.add_mod, h9z] at hc
      simpa using hc
    rw [thirteen_pow_mod_9] at h9
    have hu : ∀ d, d < 3 → 13^d % 9 = 1 → d = 0 := by
      intro d hd h
      interval_cases d <;> omega
    have h0 := hu _ (Nat.mod_lt _ (by norm_num)) h9
    omega
  -- `s` even: `13^(s+1) ≡ 5 (mod 8)` and `13` has order `2` modulo `8`
  have hs2 : s % 2 = 0 := by
    have hrp : 3^(r+1) % 8 = 3 := by
      rw [pow_mod_period (a := 3) (n := 8) (M := 2) (by norm_num) (by norm_num),
        show (r+1) % 2 = 1 by omega]
      norm_num
    have h8 : 13^(s+1) % 8 = 5 := by
      have hc := congrArg (· % 8) key
      rw [Nat.add_mod, hrp] at hc
      simpa using hc
    rw [thirteen_pow_mod_8] at h8
    have hu : ∀ d, d < 2 → 13^d % 8 = 5 → d = 1 := by
      intro d hd h
      interval_cases d <;> omega
    have h1 := hu _ (Nat.mod_lt _ (by norm_num)) h8
    omega
  exact ⟨by omega, by omega⟩

end OMA.A308394H2

namespace OMA.R_oeis_a308394_R1_H2_R2

open OMA.A308394H2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a308394_R1.H2 := by
  intro h1 h2 h3 p q r s h hp hq hp2 hlt hh1 hhe hr hs e e'
  by_cases hp3 : p = 3
  · subst hp3
    by_cases hq7 : q = 7
    · subst hq7
      exact (three_seven_no hr hs e e').elim
    · by_cases hq13 : q = 13
      · subst hq13
        obtain ⟨hr6, hs6⟩ := three_thirteen_congr hr e e'
        exact h1 r s h hh1 hhe hr hs e e' hr6 hs6
      · exact h2 3 q r s h hp hq (by norm_num) hlt hh1 hhe hr hs e e' rfl hq7 hq13
  · by_cases h91 : p * q = 91
    · obtain ⟨hp7, hq13⟩ := eq_seven_thirteen hp hlt hp3 h91
      subst hp7; subst hq13
      exact (seven_thirteen_no hr hs e e').elim
    · exact h3 p q r s h hp hq hp2 hlt hh1 hhe hr hs e e' hp3 h91

end OMA.R_oeis_a308394_R1_H2_R2

