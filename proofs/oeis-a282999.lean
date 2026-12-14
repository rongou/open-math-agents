/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Orion (upstream commit 512cea8715dcede11a11b88f1e807b199633bc2e).
Proof from @LocalSymmetry (PR #194973, commit cf3810254bb7c060b5b14da2f7d80b2227173283).
Source: https://github.com/lefttosolve2/open-math-agents/blob/cf3810254bb7c060b5b14da2f7d80b2227173283/proofs/oeis-a282999.lean
Changes: added source attribution and normalized line endings, and replaced two `simp_all` steps with `simpa using ht` to avoid a spurious exponentiation-threshold warning.
-/

import OMAStatements.S_oeis_a282999
import Mathlib

-- Problem: A282999: a(n) = index of first term of A282841 belonging to n runs (see A282841 for precise definition).
-- Upstream: formal-conjectures statements/oeis-a282999.lean:0 (declaration OMA.S_oeis_a282999.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A282999D1

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

def geomMask (q k : ℕ) : ℕ :=
  ((1 <<< (q * k)) - 1) / ((1 <<< q) - 1)

def geomSum (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => geomSum q k + (1 <<< (q * k))

lemma geomSum_mul (q k : ℕ) (_hq : 0 < q) :
    ((1 <<< q) - 1) * geomSum q k = (1 <<< (q * k)) - 1 := by
  induction k with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum, Nat.shiftLeft_eq, one_mul] at ih ⊢
    have hq1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
    have hqk1 : 1 ≤ 2 ^ (q * k) := Nat.one_le_pow _ 2 (by norm_num)
    have hpow : 2 ^ (q * (k + 1)) = 2 ^ q * 2 ^ (q * k) := by
      rw [Nat.mul_succ, add_comm, pow_add]
    rw [mul_add, ih, hpow]
    zify [hq1, hqk1, Nat.one_le_pow (q * k) 2 (by norm_num),
      show 1 ≤ 2 ^ q * 2 ^ (q * k) from Nat.mul_pos (by omega) (by omega)]
    ring

lemma geomMask_eq_geomSum (q k : ℕ) (hq : 0 < q) : geomMask q k = geomSum q k := by
  unfold geomMask
  have hpos : 0 < (1 <<< q) - 1 := by
    simp only [Nat.shiftLeft_eq, one_mul]
    have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    omega
  rw [← geomSum_mul q k hq, Nat.mul_div_cancel_left _ hpos]

lemma geomSum_lt (q k : ℕ) (hq : 0 < q) : geomSum q k < 2 ^ (q * k) := by
  have h := geomSum_mul q k hq
  simp only [Nat.shiftLeft_eq, one_mul] at h
  have h1 : 1 ≤ 2 ^ q - 1 := by
    have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    omega
  have hle : geomSum q k ≤ (2 ^ q - 1) * geomSum q k := Nat.le_mul_of_pos_left _ h1
  have hpos : 1 ≤ 2 ^ (q * k) := Nat.one_le_pow _ 2 (by norm_num)
  omega

lemma testBit_add_two_pow_of_lt {a m i : ℕ} (ha : a < 2 ^ m) :
    (a + 2 ^ m).testBit i = (a.testBit i || decide (i = m)) := by
  by_cases hi : i = m
  · subst hi
    have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt ha]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  · by_cases hlt : i < m
    · have hdvd : 2 ^ (i + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hlt
      obtain ⟨c, hc⟩ := hdvd
      have hdiv : (a + 2 ^ m) / 2 ^ i = a / 2 ^ i + 2 * c := by
        have h2 : 2 ^ m = 2 ^ i * (2 * c) := by rw [hc, pow_succ]; ring
        rw [h2, mul_comm (2 ^ i) (2 * c), Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hi]
    · have hgt : m < i := by omega
      have hsum : a + 2 ^ m < 2 ^ i := by
        have : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
        rw [pow_succ] at this; omega
      have ha' : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (le_of_lt hgt))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hsum, Nat.div_eq_of_lt ha', hi]

lemma geomSum_testBit (q k t : ℕ) (hq : 0 < q) :
    (geomSum q k).testBit t = true ↔ q ∣ t ∧ t < q * k := by
  induction k with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum, Nat.shiftLeft_eq, one_mul]
    rw [testBit_add_two_pow_of_lt (geomSum_lt q k hq), Bool.or_eq_true, ih, decide_eq_true_eq]
    constructor
    · rintro (⟨hd, hlt⟩ | rfl)
      · exact ⟨hd, by rw [Nat.mul_succ]; omega⟩
      · exact ⟨dvd_mul_right q k, by rw [Nat.mul_succ]; omega⟩
    · rintro ⟨⟨r, rfl⟩, hlt⟩
      have hr : r < k + 1 := Nat.lt_of_mul_lt_mul_left hlt
      by_cases hrk : r = k
      · right; subst hrk; rfl
      · left; exact ⟨dvd_mul_right q r, Nat.mul_lt_mul_of_pos_left (by omega) hq⟩

def compMaskOf (N q : ℕ) : ℕ :=
  if N ≤ q * q then 0
  else
    let k := (N - 1 - q * q) / q + 1
    (geomMask q k) <<< (q * q)

lemma compMaskOf_testBit {N q n : ℕ} (hq : 0 < q) (hn : n < N) :
    (compMaskOf N q).testBit n = true ↔ q * q ≤ n ∧ q ∣ n := by
  unfold compMaskOf
  split_ifs with hN
  · simp; omega
  · rw [Nat.testBit_shiftLeft]
    by_cases hge : q * q ≤ n
    · simp only [decide_eq_true hge, Bool.true_and]
      rw [geomMask_eq_geomSum q _ hq, geomSum_testBit q _ _ hq]
      constructor
      · rintro ⟨⟨r, hr⟩, _⟩
        refine ⟨hge, ⟨q + r, ?_⟩⟩
        have : n = q * q + q * r := by omega
        rw [this]; ring
      · rintro ⟨_, ⟨r, hr⟩⟩
        have hrq : q ≤ r := by
          by_contra hlt
          have : q * r < q * q := Nat.mul_lt_mul_of_pos_left (not_le.mp hlt) hq
          omega
        refine ⟨⟨r - q, ?_⟩, ?_⟩
        · rw [Nat.mul_sub_left_distrib]; omega
        · have hdiv := Nat.lt_mul_div_succ (N - 1 - q * q) hq
          omega
    · simp [hge]

def compositeMask (N : ℕ) : ℕ :=
  (smallPrimes.foldl (fun acc q => acc ||| compMaskOf N q) 3) &&& ((1 <<< N) - 1)

def primeMask (N : ℕ) : ℕ :=
  ((1 <<< N) - 1) ^^^ compositeMask N

lemma foldl_lor_testBit (l : List ℕ) (init : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (l.foldl (fun acc q => acc ||| f q) init).testBit n = true ↔
      init.testBit n = true ∨ ∃ q ∈ l, (f q).testBit n = true := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨q, hq, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨q, Or.inr hq, hb⟩
    · rintro (h | ⟨q, rfl | hq, hb⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨q, hq, hb⟩

lemma smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by decide

lemma prime_lt_114_mem : ∀ q < 114, q.Prime → q ∈ smallPrimes := by decide

lemma testBit_pow_two_sub_one (N n : ℕ) :
    (((1 <<< N) - 1 : ℕ).testBit n) = decide (n < N) := by
  have h1 : (1 <<< N) - 1 = 2 ^ N - 1 := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_two_pow_sub_one]

lemma compositeMask_testBit {n : ℕ} (hn : n < 12924) :
    (compositeMask 12924).testBit n = true ↔ ¬ n.Prime := by
  unfold compositeMask
  rw [Nat.testBit_land, testBit_pow_two_sub_one, decide_eq_true hn, Bool.and_true,
    foldl_lor_testBit]
  have h3 : (3 : ℕ).testBit n = true ↔ n < 2 := by
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 3 < 2 ^ (k + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      simp [Nat.div_eq_of_lt this]
  rw [h3]
  constructor
  · rintro (hlt | ⟨q, hqm, hbit⟩)
    · intro hp; have := hp.two_le; omega
    · have hqp := smallPrimes_prime q hqm
      obtain ⟨hqq, hdvd⟩ := (compMaskOf_testBit hqp.pos hn).mp hbit
      intro hnp
      have hq_eq : q = n := (Nat.prime_dvd_prime_iff_eq hqp hnp).mp hdvd
      have hq2 := hqp.two_le
      nlinarith
  · intro hnp
    by_cases hlt : n < 2
    · exact Or.inl hlt
    · right
      have hge2 : 2 ≤ n := by omega
      let q := n.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ n := Nat.minFac_dvd n
      have hqq : q * q ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hq114 : q < 114 := by nlinarith
      exact ⟨q, prime_lt_114_mem q hq114 hqp, (compMaskOf_testBit hqp.pos hn).mpr ⟨hqq, hqdvd⟩⟩

lemma primeMask_testBit (n : ℕ) :
    (primeMask 12924).testBit n = true ↔ n < 12924 ∧ n.Prime := by
  unfold primeMask
  rw [Nat.testBit_xor, testBit_pow_two_sub_one]
  by_cases hn : n < 12924
  · simp only [hn, true_and]
    have hc := compositeMask_testBit hn
    cases h : (compositeMask 12924).testBit n <;> simp_all
  · have hfalse : (compositeMask 12924).testBit n = false := by
      unfold compositeMask
      rw [Nat.testBit_land, testBit_pow_two_sub_one, decide_eq_false hn, Bool.and_false]
    simp [hn, hfalse]

/-! ### SWAR Popcount Soundness -/

def swarMask (K j : ℕ) : ℕ :=
  let w := 1 <<< j
  (((1 <<< (1 <<< K)) - 1) / ((1 <<< (2 * w)) - 1)) * ((1 <<< w) - 1)

def swarPopAux (K : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | j + 1, m =>
    let m' := swarPopAux K j m
    let mask := swarMask K j
    (m' &&& mask) + ((m' >>> (1 <<< j)) &&& mask)

def popcount14 (m : ℕ) : ℕ := swarPopAux 14 14 m

def countPrimesFast (n : ℕ) : ℕ :=
  popcount14 (primeMask 12924 &&& ((1 <<< n) - 1))

lemma mul_two_pow_sub_one_testBit {q k w b : ℕ} (hw : 0 < w) (hq : q = 2 * w) :
    (geomSum q k * (2 ^ w - 1)).testBit b = true ↔ b < q * k ∧ (b / w) % 2 = 0 := by
  subst hq
  induction k with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum, Nat.shiftLeft_eq, one_mul, add_mul]
    have hlt : geomSum (2 * w) k * (2 ^ w - 1) < 2 ^ (2 * w * k) := by
      have h1 : geomSum (2 * w) k < 2 ^ (2 * w * k) := geomSum_lt (2 * w) k (by omega)
      -- wait: geomSum (2w) k * (2^w - 1) < 2^(2wk) only if we bound geomSum (2w) k!
      -- Use geomSum_mul: (2^(2w) - 1) * geomSum = 2^(2wk) - 1, and 2^w - 1 ≤ 2^(2w) - 1!
      have hm := geomSum_mul (2 * w) k (by omega)
      simp only [Nat.shiftLeft_eq, one_mul] at hm
      have hle1 : 2 ^ w - 1 ≤ 2 ^ (2 * w) - 1 :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1
      have hle2 : geomSum (2 * w) k * (2 ^ w - 1) ≤ (2 ^ (2 * w) - 1) * geomSum (2 * w) k := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hle1
      have hpos : 1 ≤ 2 ^ (2 * w * k) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    -- Adding `2^(2wk) * (2^w - 1)` is bitwise OR with `(2^w - 1) <<< (2wk)` because lower part < 2^(2wk)!
    have hadd : geomSum (2 * w) k * (2 ^ w - 1) + 2 ^ (2 * w * k) * (2 ^ w - 1) =
        (geomSum (2 * w) k * (2 ^ w - 1)) ||| ((2 ^ w - 1) <<< (2 * w * k)) := by
      rw [Nat.shiftLeft_eq, mul_comm (2 ^ w - 1) (2 ^ (2 * w * k))]
      -- `a + b * 2^m = a ||| (b * 2^m)` when `a < 2^m`
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_lor]
      have h1 : (geomSum (2 * w) k * (2 ^ w - 1) + 2 ^ (2 * w * k) * (2 ^ w - 1)).testBit i =
          if i < 2 * w * k then (geomSum (2 * w) k * (2 ^ w - 1)).testBit i
          else (2 ^ w - 1).testBit (i - 2 * w * k) := by
        by_cases hi : i < 2 * w * k
        · simp only [if_pos hi]
          have hdvd : 2 ^ (i + 1) ∣ 2 ^ (2 * w * k) := Nat.pow_dvd_pow 2 hi
          obtain ⟨c, hc⟩ := hdvd
          have hdiv : (geomSum (2 * w) k * (2 ^ w - 1) + 2 ^ (2 * w * k) * (2 ^ w - 1)) / 2 ^ i =
              (geomSum (2 * w) k * (2 ^ w - 1)) / 2 ^ i + 2 * (c * (2 ^ w - 1)) := by
            have h2 : 2 ^ (2 * w * k) * (2 ^ w - 1) = 2 ^ i * (2 * (c * (2 ^ w - 1))) := by
              rw [hc, pow_succ]; ring
            rw [h2, mul_comm (2 ^ i), Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        · simp only [if_neg hi]
          have hge : 2 * w * k ≤ i := not_lt.mp hi
          have hpow : 2 ^ i = 2 ^ (2 * w * k) * 2 ^ (i - 2 * w * k) := by
            rw [← pow_add, Nat.add_sub_cancel' hge]
          have hdiv : (geomSum (2 * w) k * (2 ^ w - 1) + 2 ^ (2 * w * k) * (2 ^ w - 1)) / 2 ^ i =
              (2 ^ w - 1) / 2 ^ (i - 2 * w * k) := by
            rw [hpow, ← Nat.div_div_eq_div_mul,
              mul_comm (2 ^ (2 * w * k)), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
              Nat.div_eq_of_lt hlt, zero_add]
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rw [h1]
      have h2 : (2 ^ (2 * w * k) * (2 ^ w - 1)).testBit i =
          if i < 2 * w * k then false else (2 ^ w - 1).testBit (i - 2 * w * k) := by
        rw [mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        by_cases hi : i < 2 * w * k
        · simp [hi, show ¬ 2 * w * k ≤ i by omega]
        · simp [hi, not_lt.mp hi]
      rw [h2]
      by_cases hi : i < 2 * w * k
      · simp [hi]
      · have hzero : (geomSum (2 * w) k * (2 ^ w - 1)).testBit i = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))
        simp [hi, hzero]
    rw [hadd, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨hge, hsub⟩)
      · exact ⟨by rw [Nat.mul_succ]; omega, h2⟩
      · refine ⟨by rw [Nat.mul_succ]; omega, ?_⟩
        have hdiv : b / w = 2 * k := by
          have h2wk : 2 * w * k = w * (2 * k) := by ring
          have hb_eq : b = w * (2 * k) + (b - 2 * w * k) := by omega
          rw [hb_eq, Nat.mul_add_div hw, Nat.div_eq_of_lt hsub, add_zero]
        rw [hdiv]; omega
    · rintro ⟨hlt_succ, heven⟩
      by_cases hlt_k : b < 2 * w * k
      · exact Or.inl ⟨hlt_k, heven⟩
      · right
        have hge : 2 * w * k ≤ b := not_lt.mp hlt_k
        refine ⟨hge, ?_⟩
        by_contra hbig
        have hge2 : 2 * w * k + w ≤ b := by omega
        have hlt2 : b < 2 * w * k + 2 * w := by rw [Nat.mul_succ] at hlt_succ; omega
        have hdiv : b / w = 2 * k + 1 := by
          have h2wk : 2 * w * k + w = w * (2 * k + 1) := by ring
          have hb_eq : b = w * (2 * k + 1) + (b - (2 * w * k + w)) := by omega
          rw [hb_eq, Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega), add_zero]
        rw [hdiv] at heven
        omega

lemma swarMask_testBit {K j b : ℕ} (hj : j < K) :
    (swarMask K j).testBit b = true ↔ b < 2 ^ K ∧ (b / 2 ^ j) % 2 = 0 := by
  unfold swarMask
  simp only [Nat.shiftLeft_eq, one_mul]
  have hpow : 2 ^ K = 2 * 2 ^ j * 2 ^ (K - (j + 1)) := by
    have : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
    rw [this, ← pow_add, Nat.add_sub_cancel' hj]
  have hdiv : (2 ^ (2 ^ K) - 1) / (2 ^ (2 * 2 ^ j) - 1) = geomSum (2 * 2 ^ j) (2 ^ (K - (j + 1))) := by
    have hgm := geomMask_eq_geomSum (2 * 2 ^ j) (2 ^ (K - (j + 1))) (by positivity)
    unfold geomMask at hgm
    simp only [Nat.shiftLeft_eq, one_mul] at hgm
    rw [← hpow] at hgm
    exact hgm
  rw [hdiv, mul_two_pow_sub_one_testBit (Nat.two_pow_pos j) rfl, ← hpow]

def blockVal (w t x : ℕ) : ℕ := (x / 2 ^ (t * w)) % 2 ^ w

lemma testBit_blockVal (w t x i : ℕ) :
    (blockVal w t x).testBit i = if i < w then x.testBit (t * w + i) else false := by
  unfold blockVal
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < w
  · simp [hi, Nat.testBit_div_two_pow, add_comm]
  · simp [hi]

lemma blockVal_lt (w t x : ℕ) : blockVal w t x < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

lemma blockVal_zero_of_lt {w t x : ℕ} (hx : x < 2 ^ (t * w)) : blockVal w t x = 0 := by
  unfold blockVal
  rw [Nat.div_eq_of_lt hx, Nat.zero_mod]

lemma blockVal_add_no_carry {W a b : ℕ}
    (hno : ∀ t, blockVal W t a + blockVal W t b < 2 ^ W) :
    ∀ t, blockVal W t (a + b) = blockVal W t a + blockVal W t b := by
  -- Prove by induction on `n = a + b`? Even simpler: prove by induction on `t` that
  -- `(a + b) / 2^(t * W) = a / 2^(t * W) + b / 2^(t * W)`!
  have hdiv : ∀ t, (a + b) / 2 ^ (t * W) = a / 2 ^ (t * W) + b / 2 ^ (t * W) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hpow : 2 ^ ((t + 1) * W) = 2 ^ (t * W) * 2 ^ W := by
        rw [Nat.succ_mul, pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
      set A := a / 2 ^ (t * W)
      set B := b / 2 ^ (t * W)
      have hA := (Nat.div_add_mod A (2 ^ W)).symm
      have hB := (Nat.div_add_mod B (2 ^ W)).symm
      have hmod : A % 2 ^ W + B % 2 ^ W < 2 ^ W := hno t
      have hsum : A + B = 2 ^ W * (A / 2 ^ W + B / 2 ^ W) + (A % 2 ^ W + B % 2 ^ W) := by
        have : A = 2 ^ W * (A / 2 ^ W) + A % 2 ^ W := hA
        have : B = 2 ^ W * (B / 2 ^ W) + B % 2 ^ W := hB
        linarith
      rw [hsum, Nat.mul_add_div (Nat.two_pow_pos W), Nat.div_eq_of_lt hmod, add_zero]
  intro t
  unfold blockVal
  rw [hdiv t]
  set A := a / 2 ^ (t * W)
  set B := b / 2 ^ (t * W)
  have hmod : A % 2 ^ W + B % 2 ^ W < 2 ^ W := hno t
  rw [Nat.add_mod, Nat.mod_eq_of_lt hmod]

lemma blockVal_land_swarMask {K j : ℕ} (hj : j < K) (m : ℕ) (hm : m < 2 ^ (2 ^ K)) (t : ℕ) :
    blockVal (2 * 2 ^ j) t (m &&& swarMask K j) = blockVal (2 ^ j) (2 * t) m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_blockVal, testBit_blockVal]
  by_cases hi1 : i < 2 ^ j
  · have hi2 : i < 2 * 2 ^ j := by omega
    simp only [if_pos hi1, if_pos hi2, Nat.testBit_land]
    have hidx : t * (2 * 2 ^ j) + i = (2 * t) * 2 ^ j + i := by ring
    rw [hidx]
    by_cases hltK : (2 * t) * 2 ^ j + i < 2 ^ K
    · have hdiv : ((2 * t) * 2 ^ j + i) / 2 ^ j = 2 * t := by
        rw [mul_comm (2 * t) (2 ^ j), Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hi1, add_zero]
      have hsw : (swarMask K j).testBit ((2 * t) * 2 ^ j + i) = true :=
        (swarMask_testBit hj).mpr ⟨hltK, by rw [hdiv]; omega⟩
      simp [hsw]
    · have hm0 : m.testBit ((2 * t) * 2 ^ j + i) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hltK)))
      simp [hm0]
  · simp only [if_neg hi1]
    by_cases hi2 : i < 2 * 2 ^ j
    · simp only [if_pos hi2, Nat.testBit_land]
      have hsw : (swarMask K j).testBit (t * (2 * 2 ^ j) + i) = false := by
        by_contra htrue
        have htrue' : (swarMask K j).testBit (t * (2 * 2 ^ j) + i) = true := by
          cases h : (swarMask K j).testBit (t * (2 * 2 ^ j) + i) <;> simp_all
        have ⟨_, heven⟩ := (swarMask_testBit hj).mp htrue'
        have hdiv : (t * (2 * 2 ^ j) + i) / 2 ^ j = 2 * t + 1 := by
          have : t * (2 * 2 ^ j) + i = 2 ^ j * (2 * t + 1) + (i - 2 ^ j) := by ring_nf; omega
          rw [this, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt (by omega), add_zero]
        rw [hdiv] at heven; omega
      simp [hsw]
    · simp [hi2]

lemma swarPopAux_spec {K : ℕ} (j : ℕ) (hj : j ≤ K) (m : ℕ) (hm : m < 2 ^ (2 ^ K)) :
    swarPopAux K j m < 2 ^ (2 ^ K) ∧
    ∀ t, blockVal (2 ^ j) t (swarPopAux K j m) =
      ∑ i ∈ Finset.range (2 ^ j), if m.testBit (t * 2 ^ j + i) then 1 else 0 := by
  induction j with
  | zero =>
    refine ⟨hm, fun t => ?_⟩
    simp only [swarPopAux, pow_zero, mul_one, Finset.range_one, Finset.sum_singleton, add_zero,
      blockVal, pow_one, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ t) with h | h <;> simp [h]
  | succ j ih =>
    obtain ⟨hm'_lt, ihm'⟩ := ih (Nat.le_of_succ_le hj)
    set m' := swarPopAux K j m
    set a := m' &&& swarMask K j
    set b := (m' >>> (1 <<< j)) &&& swarMask K j
    have hjK : j < K := hj
    have hm'_shift_lt : m' >>> (1 <<< j) < 2 ^ (2 ^ K) := by
      rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hm'_lt
    have ha_blk : ∀ t, blockVal (2 * 2 ^ j) t a = blockVal (2 ^ j) (2 * t) m' :=
      blockVal_land_swarMask hjK m' hm'_lt
    have hb_blk : ∀ t, blockVal (2 * 2 ^ j) t b = blockVal (2 ^ j) (2 * t + 1) m' := by
      intro t
      rw [blockVal_land_swarMask hjK (m' >>> (1 <<< j)) hm'_shift_lt t]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [testBit_blockVal, testBit_blockVal]
      by_cases hi : i < 2 ^ j
      · simp only [if_pos hi, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul]
        congr 1; ring
      · simp [hi]
    have hle_sum : ∀ s, blockVal (2 ^ j) s m' ≤ 2 ^ j := by
      intro s; rw [ihm' s]
      calc ∑ i ∈ Finset.range (2 ^ j), (if m.testBit (s * 2 ^ j + i) then 1 else 0)
          ≤ ∑ _i ∈ Finset.range (2 ^ j), 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = 2 ^ j := by simp
    have hno_carry : ∀ t, blockVal (2 * 2 ^ j) t a + blockVal (2 * 2 ^ j) t b < 2 ^ (2 * 2 ^ j) := by
      intro t
      rw [ha_blk t, hb_blk t]
      have h1 := hle_sum (2 * t)
      have h2 := hle_sum (2 * t + 1)
      have hlt : 2 * 2 ^ j < 2 ^ (2 * 2 ^ j) := Nat.lt_two_pow_self
      omega
    have hblk_sum := blockVal_add_no_carry hno_carry
    have hpow_eq : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    have hmain : ∀ t, blockVal (2 ^ (j + 1)) t (a + b) =
        ∑ i ∈ Finset.range (2 ^ (j + 1)), if m.testBit (t * 2 ^ (j + 1) + i) then 1 else 0 := by
      intro t
      rw [hpow_eq, hblk_sum t, ha_blk t, hb_blk t, ihm' (2 * t), ihm' (2 * t + 1)]
      have hsplit : 2 * 2 ^ j = 2 ^ j + 2 ^ j := by ring
      rw [hsplit, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; congr 2; ring_nf
      · apply Finset.sum_congr rfl; intro i _; congr 2; ring_nf
    have hlt_K : a + b < 2 ^ (2 ^ K) := by
      have hpowK : 2 ^ K = 2 ^ (K - (j + 1)) * 2 ^ (j + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      by_contra hge
      push Not at hge
      have hex : ∃ i, 2 ^ K ≤ i ∧ (a + b).testBit i = true := by
        have hpos : 0 < (a + b) / 2 ^ (2 ^ K) := Nat.div_pos hge (Nat.two_pow_pos _)
        have hne : (a + b) / 2 ^ (2 ^ K) ≠ 0 := hpos.ne'
        obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero hne
        refine ⟨2 ^ K + r, by omega, ?_⟩
        rw [add_comm (2 ^ K) r]
        rwa [Nat.testBit_div_two_pow] at hr
      obtain ⟨i, hi_ge, hi_bit⟩ := hex
      let t := i / 2 ^ (j + 1)
      let r := i % 2 ^ (j + 1)
      have hr_lt : r < 2 ^ (j + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hi_eq : i = t * 2 ^ (j + 1) + r := by
        have h1 := (Nat.div_add_mod i (2 ^ (j + 1))).symm
        dsimp [t, r]
        rw [mul_comm (i / 2 ^ (j + 1)) (2 ^ (j + 1))]
        exact h1
      have htb : (blockVal (2 ^ (j + 1)) t (a + b)).testBit r = true := by
        rw [testBit_blockVal, if_pos hr_lt, ← hi_eq]; exact hi_bit
      have hblk0 : blockVal (2 ^ (j + 1)) t (a + b) = 0 := by
        rw [hmain t]
        apply Finset.sum_eq_zero
        intro s _
        have ht_ge : 2 ^ K ≤ t * 2 ^ (j + 1) := by
          rw [hpowK]
          have : 2 ^ (K - (j + 1)) ≤ t :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rw [← hpowK]; exact hi_ge)
          exact Nat.mul_le_mul_right _ this
        have hm0 : m.testBit (t * 2 ^ (j + 1) + s) = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [hm0]
      rw [hblk0] at htb
      simp at htb
    exact ⟨hlt_K, hmain⟩

lemma popcount14_eq {m : ℕ} (hm : m < 2 ^ (2 ^ 14)) :
    popcount14 m = ∑ i ∈ Finset.range (2 ^ 14), if m.testBit i then 1 else 0 := by
  have h := swarPopAux_spec (K := 14) 14 (le_refl 14) m hm
  have h0 := h.2 0
  have hlt : popcount14 m < 2 ^ (2 ^ 14) := h.1
  unfold popcount14 at h0 ⊢
  unfold blockVal at h0
  simp only [zero_mul, pow_zero, Nat.div_one, zero_add] at h0
  rw [Nat.mod_eq_of_lt h.1] at h0
  exact h0

lemma countPrimesFast_eq {n : ℕ} (hn : n ≤ 12924) :
    countPrimesFast n = Nat.count Nat.Prime n := by
  unfold countPrimesFast
  set m := primeMask 12924 &&& ((1 <<< n) - 1)
  have h214 : (2 : ℕ) ^ 14 = 16384 := by norm_num
  have hm_lt : m < 2 ^ (2 ^ 14) := by
    have h1 : m ≤ (1 <<< n) - 1 := Nat.and_le_right
    have h2 : (1 <<< n) - 1 < 2 ^ (2 ^ 14) := by
      simp only [Nat.shiftLeft_eq, one_mul]
      have hle : 2 ^ n ≤ 2 ^ (2 ^ 14) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      omega
    omega
  rw [popcount14_eq hm_lt]
  have hbit : ∀ i, m.testBit i = true ↔ i < n ∧ i.Prime := by
    intro i
    simp only [m, Nat.testBit_land, Bool.and_eq_true, primeMask_testBit,
      testBit_pow_two_sub_one, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, hp⟩, hlt⟩; exact ⟨hlt, hp⟩
    · rintro ⟨hlt, hp⟩; exact ⟨⟨by omega, hp⟩, hlt⟩
  have hsplit : Finset.range (2 ^ 14) = Finset.range n ∪ Finset.Ico n (2 ^ 14) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range n) (Finset.Ico n (2 ^ 14)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ i ∈ Finset.Ico n (2 ^ 14), (if m.testBit i then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi_ge : n ≤ i := (Finset.mem_Ico.mp hi).1
    have hf : m.testBit i = false := by
      by_contra ht
      have ht' : m.testBit i = true := by simpa using ht
      have := (hbit i).mp ht'; omega
    simp [hf]
  rw [htail, add_zero, Nat.count_eq_card_filter_range, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_lt : i < n := Finset.mem_range.mp hi
  by_cases hp : i.Prime
  · have ht : m.testBit i = true := (hbit i).mpr ⟨hi_lt, hp⟩
    simp [ht, hp]
  · have hf : m.testBit i = false := by
      by_contra ht
      have ht' : m.testBit i = true := by simpa using ht
      exact hp ((hbit i).mp ht').2
    simp [hf, hp]

theorem fast_counts_all :
    countPrimesFast 167 = 38 ∧
    countPrimesFast 389 = 76 ∧
    countPrimesFast 691 = 124 ∧
    countPrimesFast 1229 = 200 ∧
    countPrimesFast 2293 = 340 ∧
    countPrimesFast 3559 = 498 ∧
    countPrimesFast 5743 = 755 ∧
    countPrimesFast 7433 = 941 ∧
    countPrimesFast 8581 = 1068 ∧
    countPrimesFast 9733 = 1199 ∧
    countPrimesFast 11161 = 1351 ∧
    countPrimesFast 12743 = 1520 ∧
    countPrimesFast 12907 = 1535 ∧
    countPrimesFast 12924 = 1540 := by decide

end A282999D1

namespace A282999Proof

open OMA.S_oeis_a282999

noncomputable abbrev P (n : ℕ) : ℕ := Nat.nth Nat.Prime n

lemma P_prime (n : ℕ) : (P n).Prime := Nat.prime_nth_prime n

lemma P_pos (n : ℕ) : 0 < P n := (P_prime n).pos

lemma P_strictMono : StrictMono P :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma P_injective : Function.Injective P := P_strictMono.injective

lemma P_ge (n : ℕ) : n + 2 ≤ P n := by
  induction n with
  | zero => simp [P, Nat.nth_prime_zero_eq_two]
  | succ k ih =>
    have hlt : P k < P (k + 1) := P_strictMono (Nat.lt_succ_self k)
    omega

/-! ### Module A: Polynomial upper bound `P n ≤ 2 * (n + 2) ^ 2` -/

lemma sq_le_two_pow : ∀ k : ℕ, 4 ≤ k → k ^ 2 ≤ 2 ^ k
  | 4, _ => by norm_num
  | k + 1, hk => by
    by_cases h4 : 4 ≤ k
    · have ih := sq_le_two_pow k h4
      have hk2 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := this
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring
    · have : k = 3 := by omega
      subst this; norm_num

lemma centralBinom_le_pow_count (m : ℕ) (hm : 1 ≤ m) :
    m.centralBinom ≤ (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
  have hcb_pos : 0 < m.centralBinom := Nat.centralBinom_pos m
  have hcb_ne : m.centralBinom ≠ 0 := hcb_pos.ne'
  have h2m_pos : 0 < 2 * m := by omega
  have hfac := Nat.prod_primeFactors_pow_factorization hcb_ne
  have hsub : m.centralBinom.primeFactors ⊆ (Finset.range (2 * m + 1)).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp.1⟩
    have hle : p ^ (m.centralBinom.factorization p) ≤ 2 * m := by
      simpa [Nat.centralBinom] using Nat.pow_factorization_choose_le (p := p) (n := 2 * m) (k := m) h2m_pos
    have h1 : 1 ≤ m.centralBinom.factorization p := by
      exact Nat.Prime.factorization_pos_of_dvd hp.1 hcb_ne hp.2.1
    have hp_le : p ≤ p ^ (m.centralBinom.factorization p) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (m.centralBinom.factorization p) := Nat.pow_le_pow_right hp.1.pos h1
    omega
  have hcard : m.centralBinom.primeFactors.card ≤ Nat.count Nat.Prime (2 * m + 1) := by
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_le_card hsub
  calc m.centralBinom
      = ∏ p ∈ m.centralBinom.primeFactors, p ^ m.centralBinom.factorization p := hfac
    _ ≤ ∏ _p ∈ m.centralBinom.primeFactors, (2 * m) := by
        apply Finset.prod_le_prod'
        intro p _
        simpa [Nat.centralBinom] using Nat.pow_factorization_choose_le (p := p) (n := 2 * m) (k := m) h2m_pos
    _ = (2 * m) ^ m.centralBinom.primeFactors.card := by simp
    _ ≤ (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := Nat.pow_le_pow_right h2m_pos hcard

lemma pow_two_lt_mul_count (k : ℕ) (hk : 2 ≤ k) :
    2 ^ (k + 1) < (k + 1) * (Nat.count Nat.Prime (2 ^ (k + 1) + 1) + 1) := by
  set m := 2 ^ k
  have hm4 : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2m : 2 * m = 2 ^ (k + 1) := by ring
  have h1 : 4 ^ m < m * m.centralBinom := Nat.four_pow_lt_mul_centralBinom m hm4
  have h2 : m.centralBinom ≤ (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) :=
    centralBinom_le_pow_count m (by omega)
  have h3 : m * m.centralBinom ≤ (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1) + 1) := by
    calc m * m.centralBinom ≤ (2 * m) * m.centralBinom := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 * m) * (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := Nat.mul_le_mul_left _ h2
      _ = (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1) + 1) := by ring
  have h4 : 4 ^ m < (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1) + 1) := lt_of_lt_of_le h1 h3
  rw [h2m] at h4
  have h4' : 2 ^ (2 ^ (k + 1)) < 2 ^ ((k + 1) * (Nat.count Nat.Prime (2 ^ (k + 1) + 1) + 1)) := by
    have hlhs : 4 ^ m = 2 ^ (2 ^ (k + 1)) := by
      calc 4 ^ m = (2 ^ 2) ^ (2 ^ k) := rfl
        _ = 2 ^ (2 * 2 ^ k) := (pow_mul 2 2 (2 ^ k)).symm
        _ = 2 ^ (2 ^ (k + 1)) := by rw [pow_succ']
    have hrhs : (2 ^ (k + 1)) ^ (Nat.count Nat.Prime (2 ^ (k + 1) + 1) + 1) =
        2 ^ ((k + 1) * (Nat.count Nat.Prime (2 ^ (k + 1) + 1) + 1)) :=
      (pow_mul 2 (k + 1) _).symm
    rw [← hlhs, ← hrhs]
    exact h4
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h4'

lemma exists_pow_two_between (x : ℕ) (hx : 16 ≤ x) :
    ∃ k : ℕ, 3 ≤ k ∧ x ≤ 2 ^ (k + 1) ∧ 2 ^ (k + 1) < 2 * x := by
  have hex : ∃ k : ℕ, x ≤ 2 ^ (k + 1) := ⟨x, by
    have : x < 2 ^ x := Nat.lt_two_pow_self
    have : 2 ^ x ≤ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ x)
    omega⟩
  classical
  let k := Nat.find hex
  have hk_ge : x ≤ 2 ^ (k + 1) := Nat.find_spec hex
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k ≤ 2 := by omega
    have : 2 ^ (k + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hk_lt : 2 ^ (k + 1) < 2 * x := by
    have hprev : ¬ (x ≤ 2 ^ ((k - 1) + 1)) := Nat.find_min hex (by omega)
    have hkeq : (k - 1) + 1 = k := by omega
    rw [hkeq] at hprev
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  exact ⟨k, hk3, hk_ge, hk_lt⟩

lemma P_le_two_mul_sq (n : ℕ) : P n ≤ 2 * (n + 2) ^ 2 := by
  by_cases hn : n ≤ 2
  · have h3 : P n ≤ P 2 := P_strictMono.monotone hn
    have hp2 : P 2 < 8 := by
      rw [← Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime]
      decide
    nlinarith
  · have h16 : 16 ≤ (n + 1) ^ 2 := by nlinarith
    obtain ⟨k, hk3, hle, hlt⟩ := exists_pow_two_between ((n + 1) ^ 2) h16
    have hsq : (k + 1) ^ 2 ≤ 2 ^ (k + 1) := sq_le_two_pow (k + 1) (by omega)
    have hmul : (k + 1) * (n + 1) ≤ 2 ^ (k + 1) := by
      have hprod : ((k + 1) * (n + 1)) ^ 2 ≤ (2 ^ (k + 1)) ^ 2 := by
        calc ((k + 1) * (n + 1)) ^ 2 = (k + 1) ^ 2 * (n + 1) ^ 2 := by ring
          _ ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := Nat.mul_le_mul hsq hle
          _ = (2 ^ (k + 1)) ^ 2 := by ring
      nlinarith
    have hcnt := pow_two_lt_mul_count k (by omega)
    have hnc : n < Nat.count Nat.Prime (2 ^ (k + 1) + 1) := by
      have : (k + 1) * (n + 1) < (k + 1) * (Nat.count Nat.Prime (2 ^ (k + 1) + 1) + 1) :=
        lt_of_le_of_lt hmul hcnt
      have hlt' : n + 1 < Nat.count Nat.Prime (2 ^ (k + 1) + 1) + 1 :=
        Nat.lt_of_mul_lt_mul_left this
      omega
    have hp_lt : P n < 2 ^ (k + 1) + 1 :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hnc
    nlinarith

/-! ### Module B: Greedy sequence `g`, `Valid g`, `LexLeast g`, unique new prime -/

section Greedy

def HasStarted (j : ℕ) (f : ∀ i < j, ℕ) (n : ℕ) : Prop :=
  ∃ (s : ℕ) (hs : s < j), P n ∣ f s hs

noncomputable def startBefore (j : ℕ) (f : ∀ i < j, ℕ) (n : ℕ)
    (h : HasStarted j f n) : ℕ :=
  by
    classical
    exact Nat.find (show ∃ s, ∃ hs : s < j, P n ∣ f s hs from h)

def ActiveAt (j : ℕ) (f : ∀ i < j, ℕ) (n : ℕ) (hn : n < j) : Prop :=
  ∃ h : HasStarted j f n, j < startBefore j f n h + f n hn

def ExpiringAt (j : ℕ) (f : ∀ i < j, ℕ) (n : ℕ) (hn : n < j) : Prop :=
  ∃ h : HasStarted j f n, j = startBefore j f n h + f n hn

def GoodNext (j : ℕ) (f : ∀ i < j, ℕ) (x : ℕ) : Prop :=
  0 < x ∧
  (∀ (i : ℕ) (hi : i < j), f i hi ≠ x) ∧
  (∀ (n : ℕ) (hn : n < j), ActiveAt j f n hn → P n ∣ x) ∧
  (∀ (n : ℕ) (hn : n < j), ExpiringAt j f n hn → ¬ P n ∣ x)

lemma exists_goodNext (j : ℕ) (f : ∀ i < j, ℕ) : ∃ x, GoodNext j f x := by
  classical
  let A : Finset ℕ := (Finset.range j).filter fun n =>
    ∃ hn : n < j, ActiveAt j f n hn
  let E : Finset ℕ := (Finset.range j).filter fun n =>
    ∃ hn : n < j, ExpiringAt j f n hn
  let M : ℕ := ∏ n ∈ A, P n
  have hM_pos : 0 < M := Finset.prod_pos fun n _ => P_pos n
  let B1 : ℕ := ((Finset.range j).attach.image fun ⟨i, hi⟩ =>
    f i (Finset.mem_range.mp hi)).sup id
  let B2 : ℕ := (E.image P).sup id
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max B1 B2 + 1)
  refine ⟨M * q, Nat.mul_pos hM_pos hq_prime.pos, ?_, ?_, ?_⟩
  · intro i hi hEq
    have hle : f i hi ≤ B1 := by
      apply Finset.le_sup (f := id)
      exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_range.mpr hi⟩, Finset.mem_attach _ _, rfl⟩
    have hq_le : q ≤ M * q := Nat.le_mul_of_pos_left q hM_pos
    omega
  · intro n hn hact
    have hnA : n ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hn, hact⟩
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem P hnA) q
  · intro n hn hexp hdvd
    have hpn := P_prime n
    rcases hpn.dvd_mul.mp hdvd with hM_dvd | hq_dvd
    · rw [Prime.dvd_finsetProd_iff hpn.prime] at hM_dvd
      obtain ⟨m, hmA, hpm⟩ := hM_dvd
      have hmn : n = m := P_injective ((Nat.prime_dvd_prime_iff_eq hpn (P_prime m)).mp hpm)
      subst hmn
      have hm_act : ActiveAt j f n hn := by
        obtain ⟨_, _, h⟩ := Finset.mem_filter.mp hmA
        exact h
      rcases hm_act with ⟨h1, hlt⟩
      rcases hexp with ⟨h2, heq⟩
      have : startBefore j f n h1 = startBefore j f n h2 := rfl
      omega
    · have hEq : P n = q := (Nat.prime_dvd_prime_iff_eq hpn hq_prime).mp hq_dvd
      have hnE : n ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hn, hexp⟩
      have hle : P n ≤ B2 := by
        apply Finset.le_sup (f := id)
        exact Finset.mem_image.mpr ⟨n, hnE, rfl⟩
      omega

open scoped Classical in
noncomputable def g : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun j ih => Nat.find (exists_goodNext j ih)

open scoped Classical in
lemma g_eq_find (j : ℕ) :
    g j = Nat.find (exists_goodNext j fun i _ => g i) :=
  WellFounded.fix_eq _ _ j

lemma g_good (j : ℕ) : GoodNext j (fun i _ => g i) (g j) := by
  classical
  rw [g_eq_find j]
  exact Nat.find_spec (exists_goodNext j fun i _ => g i)

lemma g_min (j x : ℕ) (hx : GoodNext j (fun i _ => g i) x) : g j ≤ x := by
  classical
  rw [g_eq_find j]
  exact Nat.find_min' (exists_goodNext j fun i _ => g i) hx

lemma g_pos (j : ℕ) : 0 < g j := (g_good j).1

lemma g_ne_of_lt {i j : ℕ} (hij : i < j) : g i ≠ g j := (g_good j).2.1 i hij

lemma g_injective : Function.Injective g := by
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd hij (g_ne_of_lt h)
  · rfl
  · exact absurd hij.symm (g_ne_of_lt h)

lemma g_zero : g 0 = 1 := by
  have h1 : GoodNext 0 (fun i _ => g i) 1 := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> intro _ hi <;> omega
  have hle := g_min 0 1 h1
  have hpos := g_pos 0
  omega

/-- Simplified active/expiring/started predicates directly on `g`. -/
def StartedBefore (j n : ℕ) : Prop := ∃ s < j, P n ∣ g s

noncomputable def firstHit (j n : ℕ) (h : StartedBefore j n) : ℕ := by
  classical
  exact Nat.find h

lemma firstHit_lt (j n : ℕ) (h : StartedBefore j n) : firstHit j n h < j := by
  classical
  exact (Nat.find_spec h).1

lemma firstHit_dvd (j n : ℕ) (h : StartedBefore j n) : P n ∣ g (firstHit j n h) := by
  classical
  exact (Nat.find_spec h).2

lemma firstHit_min (j n : ℕ) (h : StartedBefore j n) {i : ℕ} (hi : i < firstHit j n h) :
    ¬ P n ∣ g i := by
  classical
  intro hdvd
  have : i < j := lt_trans hi (firstHit_lt j n h)
  exact Nat.find_min h hi ⟨this, hdvd⟩

lemma firstHit_eq_startBefore (j n : ℕ) (h : HasStarted j (fun i _ => g i) n)
    (h' : StartedBefore j n) :
    startBefore j (fun i _ => g i) n h = firstHit j n h' := by
  classical
  have h1 := Nat.find_spec (show ∃ s, ∃ hs : s < j, P n ∣ g s from h)
  have h2 := Nat.find_spec h'
  apply le_antisymm
  · exact Nat.find_min' (show ∃ s, ∃ hs : s < j, P n ∣ g s from h) ⟨h2.1, h2.2⟩
  · exact Nat.find_min' h' ⟨h1.1, h1.2⟩

lemma firstHit_eq_of_le {j₁ j₂ n : ℕ} (h1 : StartedBefore j₁ n) (h2 : StartedBefore j₂ n) :
    firstHit j₁ n h1 = firstHit j₂ n h2 := by
  apply le_antisymm
  · by_contra hlt
    exact firstHit_min j₁ n h1 (not_le.mp hlt) (firstHit_dvd j₂ n h2)
  · by_contra hlt
    exact firstHit_min j₂ n h2 (not_le.mp hlt) (firstHit_dvd j₁ n h1)

def ActiveG (j n : ℕ) : Prop :=
  n < j ∧ ∃ h : StartedBefore j n, j < firstHit j n h + g n

def ExpiringG (j n : ℕ) : Prop :=
  n < j ∧ ∃ h : StartedBefore j n, j = firstHit j n h + g n

lemma activeG_iff (j n : ℕ) (hn : n < j) :
    ActiveG j n ↔ ActiveAt j (fun i _ => g i) n hn := by
  constructor
  · rintro ⟨_, h, hlt⟩
    have h' : HasStarted j (fun i _ => g i) n := by
      rcases h with ⟨s, hs, hd⟩; exact ⟨s, hs, hd⟩
    refine ⟨h', ?_⟩
    rw [firstHit_eq_startBefore j n h' h]
    exact hlt
  · rintro ⟨h', hlt⟩
    have h : StartedBefore j n := by
      rcases h' with ⟨s, hs, hd⟩; exact ⟨s, hs, hd⟩
    refine ⟨hn, h, ?_⟩
    rw [← firstHit_eq_startBefore j n h' h]
    exact hlt

lemma expiringG_iff (j n : ℕ) (hn : n < j) :
    ExpiringG j n ↔ ExpiringAt j (fun i _ => g i) n hn := by
  constructor
  · rintro ⟨_, h, heq⟩
    have h' : HasStarted j (fun i _ => g i) n := by
      rcases h with ⟨s, hs, hd⟩; exact ⟨s, hs, hd⟩
    refine ⟨h', ?_⟩
    rw [firstHit_eq_startBefore j n h' h]
    exact heq
  · rintro ⟨h', heq⟩
    have h : StartedBefore j n := by
      rcases h' with ⟨s, hs, hd⟩; exact ⟨s, hs, hd⟩
    refine ⟨hn, h, ?_⟩
    rw [← firstHit_eq_startBefore j n h' h]
    exact heq

noncomputable def activeSet (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range j).filter (ActiveG j)

noncomputable def expiringSet (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range j).filter (ExpiringG j)

noncomputable def activeProd (j : ℕ) : ℕ := ∏ n ∈ activeSet j, P n

lemma activeProd_pos (j : ℕ) : 0 < activeProd j :=
  Finset.prod_pos fun n _ => P_pos n

lemma prod_P_dvd_of_forall {s : Finset ℕ} {x : ℕ} (h : ∀ n ∈ s, P n ∣ x) :
    (∏ n ∈ s, P n) ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : P a ∣ x := h a (Finset.mem_insert_self a t)
    have ht_dvd : (∏ n ∈ t, P n) ∣ x := ih fun n hn => h n (Finset.mem_insert_of_mem hn)
    have hcop : Nat.Coprime (P a) (∏ n ∈ t, P n) := by
      refine Nat.Coprime.prod_right fun n hn => ?_
      exact (Nat.coprime_primes (P_prime a) (P_prime n)).mpr fun hEq =>
        ha (by rwa [P_injective hEq])
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

lemma activeProd_dvd_g (j : ℕ) : activeProd j ∣ g j := by
  classical
  exact prod_P_dvd_of_forall fun n hn => by
    have hmem := Finset.mem_filter.mp hn
    have hlt := Finset.mem_range.mp hmem.1
    exact (g_good j).2.2.1 n hlt ((activeG_iff j n hlt).mp hmem.2)

lemma dvd_activeProd_iff (j n : ℕ) : P n ∣ activeProd j ↔ n ∈ activeSet j := by
  constructor
  · intro hd
    change P n ∣ ∏ k ∈ activeSet j, P k at hd
    rw [Prime.dvd_finsetProd_iff (P_prime n).prime] at hd
    obtain ⟨k, hk, hpk⟩ := hd
    have hnk : n = k := P_injective ((Nat.prime_dvd_prime_iff_eq (P_prime n) (P_prime k)).mp hpk)
    rwa [hnk]
  · intro hn
    exact Finset.dvd_prod_of_mem P hn

lemma active_disjoint_expiring (j : ℕ) : Disjoint (activeSet j) (expiringSet j) := by
  classical
  rw [Finset.disjoint_left]
  intro n hna hne
  have ha := (Finset.mem_filter.mp hna).2
  have he := (Finset.mem_filter.mp hne).2
  rcases ha with ⟨_, h1, hlt⟩
  rcases he with ⟨_, h2, heq⟩
  have := firstHit_eq_of_le h1 h2
  omega

/-- Inductive prefix-closed prime-appearance invariant:
    at every step `j`, the set of primes appearing before `j` is an initial segment `{0, ..., u-1}`
    with `u ≤ j` (and `u < j` for `j ≥ 1`). -/
lemma started_initial_segment (j : ℕ) :
    ∃ u : ℕ, (u ≤ j) ∧ (0 < j → u < j) ∧
      (∀ n < u, StartedBefore j n) ∧
      (∀ n, u ≤ n → ¬ StartedBefore j n) := by
  induction j with
  | zero =>
    refine ⟨0, le_refl 0, by omega, ?_, ?_⟩
    · intro n hn; omega
    · intro n _ ⟨s, hs, _⟩; omega
  | succ j ih =>
    obtain ⟨u, huj, huj_lt, hlt_u, hge_u⟩ := ih
    have hcand : GoodNext j (fun i _ => g i) (activeProd j * P u) := by
      refine ⟨Nat.mul_pos (activeProd_pos j) (P_pos u), ?_, ?_, ?_⟩
      · intro i hi hEq
        dsimp only at hEq
        have hdvd : P u ∣ g i := by rw [hEq]; exact dvd_mul_left _ _
        exact hge_u u (le_refl u) ⟨i, hi, hdvd⟩
      · intro n hn hact
        have hnA : n ∈ activeSet j := by
          classical
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (activeG_iff j n hn).mpr hact⟩
        exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem P hnA) (P u)
      · intro n hn hexp hdvd
        have hpn := P_prime n
        have hn_lt_u : n < u := by
          by_contra hge
          rcases ((expiringG_iff j n hn).mpr hexp).2 with ⟨hstart, _⟩
          exact hge_u n (not_lt.mp hge) hstart
        rcases hpn.dvd_mul.mp hdvd with hM | hPu
        · have hnA : n ∈ activeSet j := (dvd_activeProd_iff j n).mp hM
          have hnE : n ∈ expiringSet j := by
            classical
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (expiringG_iff j n hn).mpr hexp⟩
          exact Finset.disjoint_left.mp (active_disjoint_expiring j) hnA hnE
        · have : n = u := P_injective ((Nat.prime_dvd_prime_iff_eq hpn (P_prime u)).mp hPu)
          omega
    have hg_le : g j ≤ activeProd j * P u := g_min j _ hcand
    obtain ⟨m, hm⟩ := activeProd_dvd_g j
    have hm_le : m ≤ P u := by
      have hpos := activeProd_pos j
      rw [hm] at hg_le
      exact Nat.le_of_mul_le_mul_left hg_le hpos
    by_cases hPu_dvd : P u ∣ g j
    · have hju_lt : u < j := by
        by_cases hj0 : j = 0
        · subst hj0; rw [g_zero] at hPu_dvd
          exact absurd (Nat.le_of_dvd (by norm_num) hPu_dvd) (by have := P_ge u; omega)
        · exact huj_lt (by omega)
      refine ⟨u + 1, by omega, by omega, ?_, ?_⟩
      · intro n hn
        by_cases hnu : n < u
        · rcases hlt_u n hnu with ⟨s, hs, hd⟩; exact ⟨s, by omega, hd⟩
        · have : n = u := by omega
          subst this; exact ⟨j, Nat.lt_succ_self j, hPu_dvd⟩
      · intro n hn ⟨s, hs, hd⟩
        by_cases hsj : s < j
        · exact hge_u n (by omega) ⟨s, hsj, hd⟩
        · have hs_eq : s = j := by omega
          rw [hs_eq, hm] at hd
          have hpn := P_prime n
          rcases hpn.dvd_mul.mp hd with hM | hmd
          · have hnA : n ∈ activeSet j := (dvd_activeProd_iff j n).mp hM
            classical
            rcases (Finset.mem_filter.mp hnA).2.2 with ⟨hsk, _⟩
            exact hge_u n (by omega) hsk
          · have hm_pos : 0 < m := by
              have := g_pos j; rw [hm] at this; exact Nat.pos_of_mul_pos_left this
            have hle : P n ≤ m := Nat.le_of_dvd hm_pos hmd
            have hlt : P u < P n := P_strictMono (by omega)
            omega
    · refine ⟨u, by omega, by omega, ?_, ?_⟩
      · intro n hn
        rcases hlt_u n hn with ⟨s, hs, hd⟩; exact ⟨s, by omega, hd⟩
      · intro n hn ⟨s, hs, hd⟩
        by_cases hsj : s < j
        · exact hge_u n hn ⟨s, hsj, hd⟩
        · have hs_eq : s = j := by omega
          rw [hs_eq] at hd
          by_cases hnu : n = u
          · subst hnu; exact hPu_dvd hd
          · rw [hm] at hd
            have hpn := P_prime n
            rcases hpn.dvd_mul.mp hd with hM | hmd
            · have hnA : n ∈ activeSet j := (dvd_activeProd_iff j n).mp hM
              classical
              rcases (Finset.mem_filter.mp hnA).2.2 with ⟨hsk, _⟩
              exact hge_u n hn hsk
            · have hm_pos : 0 < m := by
                have := g_pos j; rw [hm] at this; exact Nat.pos_of_mul_pos_left this
              have hle : P n ≤ m := Nat.le_of_dvd hm_pos hmd
              have hlt : P u < P n := P_strictMono (by omega)
              omega

/-- Number of primes that have started strictly before `j`. -/
noncomputable def numStarted (j : ℕ) : ℕ :=
  Classical.choose (started_initial_segment j)

lemma numStarted_le (j : ℕ) : numStarted j ≤ j :=
  (Classical.choose_spec (started_initial_segment j)).1

lemma numStarted_lt (j : ℕ) (hj : 0 < j) : numStarted j < j :=
  (Classical.choose_spec (started_initial_segment j)).2.1 hj

lemma startedBefore_iff_lt_numStarted (j n : ℕ) :
    StartedBefore j n ↔ n < numStarted j := by
  have h := Classical.choose_spec (started_initial_segment j)
  constructor
  · intro hs
    by_contra hge
    exact h.2.2.2 n (not_lt.mp hge) hs
  · exact h.2.2.1 n

lemma g_le_activeProd_mul_nextP (j : ℕ) :
    g j ≤ activeProd j * P (numStarted j) := by
  have hcand : GoodNext j (fun i _ => g i) (activeProd j * P (numStarted j)) := by
    refine ⟨Nat.mul_pos (activeProd_pos j) (P_pos _), ?_, ?_, ?_⟩
    · intro i hi hEq
      dsimp only at hEq
      have hdvd : P (numStarted j) ∣ g i := by rw [hEq]; exact dvd_mul_left _ _
      exact absurd ((startedBefore_iff_lt_numStarted j _).mp ⟨i, hi, hdvd⟩) (lt_irrefl _)
    · intro n hn hact
      have hnA : n ∈ activeSet j := by
        classical
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (activeG_iff j n hn).mpr hact⟩
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem P hnA) _
    · intro n hn hexp hdvd
      have hpn := P_prime n
      have hn_lt : n < numStarted j := by
        rcases ((expiringG_iff j n hn).mpr hexp).2 with ⟨hstart, _⟩
        exact (startedBefore_iff_lt_numStarted j n).mp hstart
      rcases hpn.dvd_mul.mp hdvd with hM | hPu
      · have hnA : n ∈ activeSet j := (dvd_activeProd_iff j n).mp hM
        have hnE : n ∈ expiringSet j := by
          classical
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (expiringG_iff j n hn).mpr hexp⟩
        exact Finset.disjoint_left.mp (active_disjoint_expiring j) hnA hnE
      · have : n = numStarted j := P_injective ((Nat.prime_dvd_prime_iff_eq hpn (P_prime _)).mp hPu)
        omega
  exact g_min j _ hcand

lemma exists_prime_hit (n : ℕ) : ∃ s, P n ∣ g s := by
  by_contra hno
  push Not at hno
  have hle_u : ∀ j, numStarted j ≤ n := by
    intro j
    by_contra hgt
    rcases (startedBefore_iff_lt_numStarted j n).mpr (not_le.mp hgt) with ⟨s, _, hd⟩
    exact hno s hd
  let B : ℕ := (∏ i ∈ Finset.range n, P i) * P n
  have hbound : ∀ j, g j < B + 1 := by
    intro j
    have hA_sub : activeSet j ⊆ Finset.range n := by
      intro k hk
      classical
      have hkA := (Finset.mem_filter.mp hk).2
      rcases hkA.2 with ⟨hsk, _⟩
      have hkn : k < numStarted j := (startedBefore_iff_lt_numStarted j k).mp hsk
      exact Finset.mem_range.mpr (lt_of_lt_of_le hkn (hle_u j))
    have hM_le : activeProd j ≤ ∏ i ∈ Finset.range n, P i := by
      unfold activeProd
      exact Finset.prod_le_prod_of_subset_of_one_le' hA_sub fun i _ _ => P_pos i
    have hPu_le : P (numStarted j) ≤ P n := P_strictMono.monotone (hle_u j)
    have hg_le := g_le_activeProd_mul_nextP j
    have : g j ≤ B := le_trans hg_le (Nat.mul_le_mul hM_le hPu_le)
    omega
  have hcard : (Finset.range (B + 2)).card ≤ (Finset.range (B + 1)).card := by
    calc (Finset.range (B + 2)).card
        = ((Finset.range (B + 2)).image g).card :=
          (Finset.card_image_of_injective _ g_injective).symm
      _ ≤ (Finset.range (B + 1)).card := Finset.card_le_card fun x hx => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (hbound j)
  simp at hcard

/-- The start index `S n` of the first run of multiples of `P n` in `g`. -/
noncomputable def S (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_prime_hit n)

lemma S_dvd (n : ℕ) : P n ∣ g (S n) := by
  classical
  exact Nat.find_spec (exists_prime_hit n)

lemma S_min (n : ℕ) {j : ℕ} (hj : j < S n) : ¬ P n ∣ g j := by
  classical
  exact Nat.find_min (exists_prime_hit n) hj

lemma S_eq_firstHit {j n : ℕ} (h : StartedBefore j n) : S n = firstHit j n h := by
  apply le_antisymm
  · exact Nat.find_min' (exists_prime_hit n) (firstHit_dvd j n h)
  · by_contra hlt
    exact firstHit_min j n h (not_le.mp hlt) (S_dvd n)

lemma startedBefore_iff_S_lt (j n : ℕ) : StartedBefore j n ↔ S n < j := by
  constructor
  · intro h
    rw [S_eq_firstHit h]
    exact firstHit_lt j n h
  · intro hlt
    exact ⟨S n, hlt, S_dvd n⟩

lemma S_lt_iff_lt_numStarted (j n : ℕ) : S n < j ↔ n < numStarted j := by
  rw [← startedBefore_iff_S_lt, startedBefore_iff_lt_numStarted]

lemma S_strictMono : StrictMono S := by
  intro a b hab
  by_contra hle
  have hba : S b ≤ S a := not_lt.mp hle
  have hb_lt : S b < S a + 1 := by omega
  have hb_u : b < numStarted (S a + 1) := (S_lt_iff_lt_numStarted (S a + 1) b).mp hb_lt
  have ha_ge : numStarted (S a) ≤ a := by
    by_contra hlt
    have := (S_lt_iff_lt_numStarted (S a) a).mpr (not_le.mp hlt)
    omega
  have hstep : numStarted (S a + 1) ≤ numStarted (S a) + 1 := by
    by_contra hgt
    have h1 : numStarted (S a) < numStarted (S a + 1) := by omega
    have h2 : numStarted (S a) + 1 < numStarted (S a + 1) := by omega
    have hs1 := (S_lt_iff_lt_numStarted (S a + 1) (numStarted (S a))).mpr h1
    have hs2 := (S_lt_iff_lt_numStarted (S a + 1) (numStarted (S a) + 1)).mpr h2
    have hge1 : S a ≤ S (numStarted (S a)) := by
      by_contra hlt
      exact absurd ((S_lt_iff_lt_numStarted (S a) _).mp (not_le.mp hlt)) (lt_irrefl _)
    have hge2 : S a ≤ S (numStarted (S a) + 1) := by
      by_contra hlt
      have := (S_lt_iff_lt_numStarted (S a) _).mp (not_le.mp hlt)
      omega
    have heq2 : S (numStarted (S a) + 1) = S a := by omega
    have hd2 : P (numStarted (S a) + 1) ∣ g (S a) := by
      have := S_dvd (numStarted (S a) + 1); rwa [heq2] at this
    obtain ⟨m, hm⟩ := activeProd_dvd_g (S a)
    have hleM := g_le_activeProd_mul_nextP (S a)
    rw [hm] at hleM hd2
    have hm_le : m ≤ P (numStarted (S a)) := Nat.le_of_mul_le_mul_left hleM (activeProd_pos _)
    have hp2 := P_prime (numStarted (S a) + 1)
    rcases hp2.dvd_mul.mp hd2 with hMd | hmd
    · have hkA : numStarted (S a) + 1 ∈ activeSet (S a) := (dvd_activeProd_iff (S a) _).mp hMd
      classical
      rcases (Finset.mem_filter.mp hkA).2.2 with ⟨hsk, _⟩
      have := (startedBefore_iff_lt_numStarted (S a) _).mp hsk
      omega
    · have hm_pos : 0 < m := by
        have := g_pos (S a); rw [hm] at this; exact Nat.pos_of_mul_pos_left this
      have : P (numStarted (S a) + 1) ≤ m := Nat.le_of_dvd hm_pos hmd
      have : P (numStarted (S a)) < P (numStarted (S a) + 1) := P_strictMono (Nat.lt_succ_self _)
      omega
  omega

lemma lt_S (n : ℕ) : n < S n := by
  have hlt : n < numStarted (S n + 1) := (S_lt_iff_lt_numStarted (S n + 1) n).mp (Nat.lt_succ_self _)
  have h1 : numStarted (S n + 1) < S n + 1 := numStarted_lt (S n + 1) (Nat.succ_pos _)
  omega

lemma S_zero : S 0 = 1 := by
  have h0 : 0 < S 0 := lt_S 0
  have h1 : g 1 = 2 := by
    have hg1_pos : 0 < g 1 := g_pos 1
    have hg1_ne1 : g 1 ≠ 1 := by
      have hne := g_ne_of_lt (show 0 < 1 by norm_num)
      rw [g_zero] at hne; exact hne.symm
    have h2 : GoodNext 1 (fun i _ => g i) 2 := by
      refine ⟨by norm_num, ?_, ?_, ?_⟩
      · intro i hi; dsimp only; have : i = 0 := by omega
        subst this; rw [g_zero]; norm_num
      · intro n hn ⟨⟨s, hs, hd⟩, _⟩
        dsimp only at hd
        have : s = 0 := by omega
        subst this; rw [g_zero] at hd
        have := Nat.le_of_dvd (by norm_num) hd
        have := P_ge n; omega
      · intro n hn ⟨⟨s, hs, hd⟩, _⟩
        dsimp only at hd
        have : s = 0 := by omega
        subst this; rw [g_zero] at hd
        have := Nat.le_of_dvd (by norm_num) hd
        have := P_ge n; omega
    have hle := g_min 1 2 h2
    omega
  have hdvd : P 0 ∣ g 1 := by rw [h1]; simp [P, Nat.nth_prime_zero_eq_two]
  have hle : S 0 ≤ 1 := Nat.find_min' (exists_prime_hit 0) hdvd
  omega

lemma firstRun_g (n : ℕ) : FirstRun g n (S n) := by
  refine ⟨fun j hj => S_min n hj, ?_, ?_⟩
  · intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simpa using S_dvd n
    · have hlt : n < S n + j := by have := lt_S n; omega
      have hstart : StartedBefore (S n + j) n := (startedBefore_iff_S_lt _ _).mpr (by omega)
      have hact : ActiveG (S n + j) n := by
        refine ⟨hlt, hstart, ?_⟩
        rw [← S_eq_firstHit hstart]
        omega
      exact (g_good (S n + j)).2.2.1 n hlt ((activeG_iff _ n hlt).mp hact)
  · have hlt : n < S n + g n := by have := lt_S n; have := g_pos n; omega
    have hstart : StartedBefore (S n + g n) n := (startedBefore_iff_S_lt _ _).mpr (by have := g_pos n; omega)
    have hexp : ExpiringG (S n + g n) n := by
      refine ⟨hlt, hstart, ?_⟩
      rw [← S_eq_firstHit hstart]
    exact (g_good (S n + g n)).2.2.2 n hlt ((expiringG_iff _ n hlt).mp hexp)

lemma valid_g : Valid g :=
  ⟨g_injective, g_pos, fun n => ⟨S n, firstRun_g n⟩⟩

lemma firstRun_unique {a : ℕ → ℕ} {n s₁ s₂ : ℕ}
    (h1 : FirstRun a n s₁) (h2 : FirstRun a n s₂) (ha : 0 < a n) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with h | rfl | h
  · exact absurd (by simpa using h1.2.1 0 ha) (h2.1 s₁ h)
  · rfl
  · exact absurd (by simpa using h2.2.1 0 ha) (h1.1 s₂ h)

lemma g_lexLeast (b : ℕ → ℕ) (hb : Valid b) : g = b ∨ LexLess g b := by
  by_cases heq : g = b
  · exact Or.inl heq
  · right
    have hdiff : ∃ i, g i ≠ b i := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    classical
    let j := Nat.find hdiff
    have hj_ne : g j ≠ b j := Nat.find_spec hdiff
    have hj_eq : ∀ i < j, g i = b i := by
      intro i hi; by_contra hne; exact Nat.find_min hdiff hi hne
    have hgood : GoodNext j (fun i _ => g i) (b j) := by
      refine ⟨hb.2.1 j, ?_, ?_, ?_⟩
      · intro i hi hEq
        dsimp only at hEq
        rw [hj_eq i hi] at hEq
        have := hb.1 hEq; omega
      · intro n hn hact
        rcases (activeG_iff j n hn).mpr hact with ⟨_, hstart, hlt⟩
        obtain ⟨sb, hsb⟩ := hb.2.2 n
        have hsn_lt : S n < j := (startedBefore_iff_S_lt j n).mp hstart
        have hsb_eq : sb = S n := by
          have h1 : P n ∣ b (S n) := by rw [← hj_eq (S n) hsn_lt]; exact S_dvd n
          have h2 : ∀ i < S n, ¬ P n ∣ b i := fun i hi => by
            rw [← hj_eq i (lt_trans hi hsn_lt)]; exact S_min n hi
          rcases lt_trichotomy sb (S n) with hlt' | heq' | hgt'
          · exact absurd (by simpa using hsb.2.1 0 (hb.2.1 n)) (h2 sb hlt')
          · exact heq'
          · exact absurd h1 (hsb.1 (S n) hgt')
        rw [← S_eq_firstHit hstart] at hlt
        have hbn : b n = g n := (hj_eq n hn).symm
        have hidx : j - sb < b n := by omega
        have hsum : sb + (j - sb) = j := by omega
        simpa [hsum] using hsb.2.1 (j - sb) hidx
      · intro n hn hexp
        rcases (expiringG_iff j n hn).mpr hexp with ⟨_, hstart, heq'⟩
        obtain ⟨sb, hsb⟩ := hb.2.2 n
        have hsn_lt : S n < j := (startedBefore_iff_S_lt j n).mp hstart
        have hsb_eq : sb = S n := by
          have h1 : P n ∣ b (S n) := by rw [← hj_eq (S n) hsn_lt]; exact S_dvd n
          have h2 : ∀ i < S n, ¬ P n ∣ b i := fun i hi => by
            rw [← hj_eq i (lt_trans hi hsn_lt)]; exact S_min n hi
          rcases lt_trichotomy sb (S n) with hlt' | heq'' | hgt'
          · exact absurd (by simpa using hsb.2.1 0 (hb.2.1 n)) (h2 sb hlt')
          · exact heq''
          · exact absurd h1 (hsb.1 (S n) hgt')
        rw [← S_eq_firstHit hstart] at heq'
        have hbn : b n = g n := (hj_eq n hn).symm
        have hsum : sb + b n = j := by omega
        simpa [hsum] using hsb.2.2
    have hle : g j ≤ b j := g_min j (b j) hgood
    exact ⟨j, lt_of_le_of_ne hle hj_ne, hj_eq⟩

/-! ### Active runs and `InFirstRun` -/

lemma inFirstRun_g_iff (j n : ℕ) :
    InFirstRun g j n ↔ S n ≤ j ∧ j < S n + g n := by
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    have := firstRun_unique hs (firstRun_g n) (g_pos n)
    subst this; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨S n, firstRun_g n, h1, h2⟩

noncomputable def runsAt (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range j).filter fun n => S n ≤ j ∧ j < S n + g n

lemma mem_runsAt_iff (j n : ℕ) : n ∈ runsAt j ↔ InFirstRun g j n := by
  classical
  rw [runsAt, Finset.mem_filter, Finset.mem_range, inFirstRun_g_iff]
  constructor
  · exact fun h => h.2
  · intro h
    have := lt_S n
    exact ⟨by omega, h⟩

lemma mem_activeSet_iff (j n : ℕ) : n ∈ activeSet j ↔ S n < j ∧ j < S n + g n := by
  classical
  rw [activeSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, _, hstart, hlt⟩
    rw [← S_eq_firstHit hstart] at hlt
    exact ⟨(startedBefore_iff_S_lt j n).mp hstart, hlt⟩
  · rintro ⟨h1, h2⟩
    have hlt_n : n < j := lt_trans (lt_S n) h1
    have hstart : StartedBefore j n := (startedBefore_iff_S_lt j n).mpr h1
    refine ⟨hlt_n, hlt_n, hstart, ?_⟩
    rw [← S_eq_firstHit hstart]
    exact h2

lemma mem_expiringSet_iff (j n : ℕ) : n ∈ expiringSet j ↔ S n + g n = j := by
  classical
  rw [expiringSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, _, hstart, heq⟩
    rw [← S_eq_firstHit hstart] at heq
    exact heq.symm
  · intro heq
    have hgp := g_pos n
    have hsn : S n < j := by omega
    have hlt_n : n < j := lt_trans (lt_S n) hsn
    have hstart : StartedBefore j n := (startedBefore_iff_S_lt j n).mpr hsn
    refine ⟨hlt_n, hlt_n, hstart, ?_⟩
    rw [← S_eq_firstHit hstart]
    exact heq.symm

lemma runsAt_eq_activeSet_of_not_start (j : ℕ) (hno : ∀ n, S n ≠ j) :
    runsAt j = activeSet j := by
  ext n
  rw [mem_runsAt_iff, inFirstRun_g_iff, mem_activeSet_iff]
  have := hno n
  omega

lemma runsAt_S (u : ℕ) : runsAt (S u) = insert u (activeSet (S u)) := by
  ext n
  rw [mem_runsAt_iff, inFirstRun_g_iff, Finset.mem_insert, mem_activeSet_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hnu : n = u
    · exact Or.inl hnu
    · right
      have hne : S n ≠ S u := fun h => hnu (S_strictMono.injective h)
      exact ⟨lt_of_le_of_ne h1 hne, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨le_refl _, by have := g_pos n; omega⟩
    · exact ⟨le_of_lt h1, h2⟩

lemma runsAt_card_S (u : ℕ) : (runsAt (S u)).card = (activeSet (S u)).card + 1 := by
  rw [runsAt_S]
  have hnot : u ∉ activeSet (S u) := by
    rw [mem_activeSet_iff]; omega
  rw [Finset.card_insert_of_notMem hnot]

lemma runsAt_zero : runsAt 0 = ∅ := by
  ext n; simp [mem_runsAt_iff, inFirstRun_g_iff]
  intro h; have := lt_S n; omega

lemma activeSet_succ_union_expiring (j : ℕ) :
    activeSet (j + 1) ∪ expiringSet (j + 1) = runsAt j := by
  ext n
  rw [Finset.mem_union, mem_activeSet_iff, mem_expiringSet_iff, mem_runsAt_iff, inFirstRun_g_iff]
  have := g_pos n
  omega

lemma runsAt_card_step (j : ℕ) :
    (activeSet (j + 1)).card + (expiringSet (j + 1)).card = (runsAt j).card := by
  rw [← Finset.card_union_of_disjoint (active_disjoint_expiring (j + 1)),
    activeSet_succ_union_expiring]

lemma runsAt_card_le_succ (j : ℕ) : (runsAt (j + 1)).card ≤ (runsAt j).card + 1 := by
  by_cases hex : ∃ u, S u = j + 1
  · obtain ⟨u, hu⟩ := hex
    rw [← hu, runsAt_card_S, hu]
    have := runsAt_card_step j
    omega
  · push Not at hex
    rw [runsAt_eq_activeSet_of_not_start (j + 1) hex]
    have := runsAt_card_step j
    omega

lemma discrete_ivt (f : ℕ → ℕ) (h0 : f 0 = 0) (hstep : ∀ j, f (j + 1) ≤ f j + 1)
    {J k : ℕ} (hk : k ≤ f J) : ∃ j ≤ J, f j = k := by
  induction J with
  | zero => exact ⟨0, le_refl 0, by omega⟩
  | succ J ih =>
    by_cases hle : k ≤ f J
    · obtain ⟨j, hj, hfj⟩ := ih hle
      exact ⟨j, by omega, hfj⟩
    · have := hstep J
      exact ⟨J + 1, le_refl _, by omega⟩

/-! ### Module C: Unconditional gap & start bounds + coprime lower bounds -/

lemma numStarted_between {v j : ℕ} (h1 : S v < j) (h2 : j ≤ S (v + 1)) :
    numStarted j = v + 1 := by
  apply le_antisymm
  · by_contra hgt
    have := (S_lt_iff_lt_numStarted j (v + 1)).mpr (not_le.mp hgt)
    omega
  · have := (S_lt_iff_lt_numStarted j v).mp h1
    omega

lemma g_lt_activeProd_mul_P {v j : ℕ} (h1 : S v < j) (h2 : j < S (v + 1)) :
    g j < activeProd j * P (v + 1) := by
  have hu := numStarted_between h1 (le_of_lt h2)
  have hle := g_le_activeProd_mul_nextP j
  rw [hu] at hle
  apply lt_of_le_of_ne hle
  intro hEq
  have hdvd : P (v + 1) ∣ g j := by rw [hEq]; exact dvd_mul_left _ _
  exact S_min (v + 1) h2 hdvd

lemma activeSet_antitone_between {v j₁ j₂ : ℕ} (h1 : S v < j₁) (h12 : j₁ ≤ j₂)
    (h2 : j₂ ≤ S (v + 1)) : activeSet j₂ ⊆ activeSet j₁ := by
  intro n hn
  rw [mem_activeSet_iff] at hn ⊢
  have hnv : n ≤ v := by
    by_contra hgt
    have : S (v + 1) ≤ S n := S_strictMono.monotone (by omega)
    omega
  have hsn : S n ≤ S v := S_strictMono.monotone hnv
  exact ⟨by omega, by omega⟩

noncomputable def expInInterval (a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range b).filter fun w => a < S w + g w ∧ S w + g w < b

lemma gap_bound_upto (v b : ℕ) (hb : b ≤ S (v + 1)) :
    b - S v ≤ ((expInInterval (S v) b).card + 1) * P (v + 1) := by
  classical
  by_cases hempty : b ≤ S v + 1
  · have := P_pos (v + 1)
    have : b - S v ≤ 1 := by omega
    nlinarith
  · have hlo : S v + 1 < b := by omega
    have hhi : S v < b - 1 := by omega
    let lo := S v + 1
    let hi := b - 1
    let I := Finset.Ioo (S v) b
    let φ : ℕ → ℕ × ℕ := fun j => ((activeSet j).card, g j / activeProd j)
    have hinj : Set.InjOn φ I := by
      intro j₁ hj₁ j₂ hj₂ hEq
      have hj₁' := Finset.mem_Ioo.mp hj₁
      have hj₂' := Finset.mem_Ioo.mp hj₂
      have hcard : (activeSet j₁).card = (activeSet j₂).card := congrArg Prod.fst hEq
      have hdiv : g j₁ / activeProd j₁ = g j₂ / activeProd j₂ := congrArg Prod.snd hEq
      have hAeq : activeSet j₁ = activeSet j₂ := by
        rcases le_total j₁ j₂ with hle | hle
        · exact (Finset.eq_of_subset_of_card_le
            (activeSet_antitone_between (v := v) hj₁'.1 hle (by omega)) hcard.le).symm
        · exact Finset.eq_of_subset_of_card_le
            (activeSet_antitone_between (v := v) hj₂'.1 hle (by omega)) hcard.ge
      have hMeq : activeProd j₁ = activeProd j₂ := by unfold activeProd; rw [hAeq]
      have hg₁ : activeProd j₁ * (g j₁ / activeProd j₁) = g j₁ :=
        Nat.mul_div_cancel' (activeProd_dvd_g j₁)
      have hg₂ : activeProd j₂ * (g j₂ / activeProd j₂) = g j₂ :=
        Nat.mul_div_cancel' (activeProd_dvd_g j₂)
      have hgeq : g j₁ = g j₂ := by rw [← hg₁, ← hg₂, hdiv, hMeq]
      exact g_injective hgeq
    let T := Finset.Icc (activeSet hi).card (activeSet lo).card ×ˢ Finset.Ico 1 (P (v + 1))
    have hmaps : Set.MapsTo φ I T := by
      intro j hj
      have hj' := Finset.mem_Ioo.mp hj
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact Finset.card_le_card (activeSet_antitone_between (v := v) hj'.1 (by omega) (by omega))
      · exact Finset.card_le_card (activeSet_antitone_between (v := v) (by omega) (by omega) (by omega))
      · exact Nat.div_pos (Nat.le_of_dvd (g_pos j) (activeProd_dvd_g j)) (activeProd_pos j)
      · have hlt := g_lt_activeProd_mul_P hj'.1 (lt_of_lt_of_le hj'.2 hb)
        exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt)
    have hcard_le : I.card ≤ T.card := Finset.card_le_card_of_injOn φ hmaps hinj
    have hI_card : I.card = b - S v - 1 := by
      simp [I, Nat.card_Ioo]
    have hsub_sdiff : activeSet lo \ activeSet hi ⊆ expInInterval (S v) b := by
      intro w hw
      rw [Finset.mem_sdiff, mem_activeSet_iff, mem_activeSet_iff] at hw
      rw [expInInterval, Finset.mem_filter, Finset.mem_range]
      have hlt_w : w < b := by have := lt_S w; omega
      refine ⟨hlt_w, ?_, ?_⟩
      · omega
      · by_contra hge
        exact hw.2 ⟨by omega, by omega⟩
    have hsub_hi : activeSet hi ⊆ activeSet lo :=
      activeSet_antitone_between (v := v) (by omega) (by omega) (by omega)
    have hdiff_le : (activeSet lo).card - (activeSet hi).card ≤
        (expInInterval (S v) b).card := by
      have hsd := Finset.card_sdiff_add_card_eq_card hsub_hi
      have hle := Finset.card_le_card hsub_sdiff
      omega
    have hT_card : T.card = ((activeSet lo).card - (activeSet hi).card + 1) * (P (v + 1) - 1) := by
      simp [T, Finset.card_product, Nat.card_Icc, Nat.card_Ico]
      have hle_c : (activeSet hi).card ≤ (activeSet lo).card := Finset.card_le_card hsub_hi
      omega
    have h1 : b - S v - 1 ≤
        ((expInInterval (S v) b).card + 1) * (P (v + 1) - 1) := by
      rw [hI_card, hT_card] at hcard_le
      exact le_trans hcard_le (Nat.mul_le_mul_right _ (by omega))
    have hp := P_pos (v + 1)
    set e := (expInInterval (S v) b).card
    have h2 : (e + 1) * (P (v + 1) - 1) + 1 ≤ (e + 1) * P (v + 1) := by
      have : (e + 1) * P (v + 1) = (e + 1) * (P (v + 1) - 1) + (e + 1) := by
        cases hP : P (v + 1) with
        | zero => omega
        | succ k => simp [Nat.mul_succ]
      omega
    omega

lemma S_gap_bound (v : ℕ) :
    S (v + 1) - S v ≤ ((expInInterval (S v) (S (v + 1))).card + 1) * P (v + 1) :=
  gap_bound_upto v (S (v + 1)) le_rfl

lemma sum_expInInterval_le (u : ℕ) :
    ∑ v ∈ Finset.range u, (expInInterval (S v) (S (v + 1))).card ≤ u := by
  classical
  let E := Finset.biUnion (Finset.range u) fun v => expInInterval (S v) (S (v + 1))
  have hdisj : Set.PairwiseDisjoint (Finset.range u : Set ℕ)
      fun v => expInInterval (S v) (S (v + 1)) := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [expInInterval, Finset.mem_filter] at hw1 hw2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : S (v₁ + 1) ≤ S v₂ := S_strictMono.monotone (by omega)
      omega
    · have : S (v₂ + 1) ≤ S v₁ := S_strictMono.monotone (by omega)
      omega
  have hsum : ∑ v ∈ Finset.range u, (expInInterval (S v) (S (v + 1))).card = E.card :=
    (Finset.card_biUnion hdisj).symm
  rw [hsum]
  have hsub : E ⊆ Finset.range u := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨v, hv, hwv⟩ := hw
    rw [Finset.mem_range] at hv ⊢
    rw [expInInterval, Finset.mem_filter] at hwv
    have hsw : S w < S u := by
      have h1 : S (v + 1) ≤ S u := S_strictMono.monotone (by omega)
      have h2 := g_pos w
      omega
    exact S_strictMono.lt_iff_lt.mp hsw
  calc E.card ≤ (Finset.range u).card := Finset.card_le_card hsub
    _ = u := Finset.card_range u

lemma S_le_global (u : ℕ) : S u ≤ 1 + 2 * u * P u := by
  have htele : S u = S 0 + ∑ v ∈ Finset.range u, (S (v + 1) - S v) := by
    induction u with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      have hlt : S k < S (k + 1) := S_strictMono (Nat.lt_succ_self k)
      omega
  rw [htele, S_zero]
  have hsum_le : ∑ v ∈ Finset.range u, (S (v + 1) - S v) ≤
      ∑ v ∈ Finset.range u, ((expInInterval (S v) (S (v + 1))).card + 1) * P u := by
    apply Finset.sum_le_sum
    intro v hv
    have hvu : v + 1 ≤ u := by rw [Finset.mem_range] at hv; omega
    exact le_trans (S_gap_bound v) (Nat.mul_le_mul_left _ (P_strictMono.monotone hvu))
  rw [← Finset.sum_mul] at hsum_le
  have hcnt : ∑ v ∈ Finset.range u, ((expInInterval (S v) (S (v + 1))).card + 1) ≤ 2 * u := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have := sum_expInInterval_le u
    omega
  have := le_trans hsum_le (Nat.mul_le_mul_right (P u) hcnt)
  omega

lemma S_le_four_cube (u : ℕ) : S u ≤ 4 * (u + 2) ^ 3 := by
  have h1 := S_le_global u
  have h2 := P_le_two_mul_sq u
  have h3 : 2 * u * P u ≤ 2 * u * (2 * (u + 2) ^ 2) := Nat.mul_le_mul_left _ h2
  nlinarith

/-! ### Coprime counting lower bounds for `|F| ≤ 3` and gap lower bound -/

lemma card_Icc_dvd (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter fun m => d ∣ m).card = N / d := by
  let f : ℕ → ℕ := fun k => k * d
  have hbij : (Finset.Icc 1 (N / d)).image f = (Finset.Icc 1 N).filter fun m => d ∣ m := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, f]
    constructor
    · rintro ⟨k, ⟨hk1, hkle⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_left d k⟩
      · exact Nat.mul_pos (by omega) hd
      · exact le_trans (Nat.mul_le_mul_right d hkle) (Nat.div_mul_le_self N d)
    · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, mul_comm k d⟩
      · by_contra h0; have : k = 0 := by omega
        subst this; simp at hm1
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hmN)
  rw [← hbij, Finset.card_image_of_injective _ (mul_left_injective₀ hd.ne'), Nat.card_Icc]
  simp

def coprimeSet (N : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m => ∀ q ∈ F, ¬ q ∣ m

lemma coprimeSet_card_0 (N : ℕ) : (coprimeSet N ∅).card = N := by
  simp [coprimeSet, Nat.card_Icc]

lemma coprimeSet_card_1 (N q : ℕ) (hq : q.Prime) :
    2 * (coprimeSet N {q}).card ≥ N := by
  have hpart : (coprimeSet N {q}).card + ((Finset.Icc 1 N).filter fun m => q ∣ m).card = N := by
    have h1 : coprimeSet N {q} = (Finset.Icc 1 N).filter fun m => ¬ q ∣ m := by
      ext m; simp [coprimeSet]
    rw [h1, add_comm, Finset.card_filter_add_card_filter_not]
    simp [Nat.card_Icc]
  rw [card_Icc_dvd N q hq.pos] at hpart
  have hq2 : 2 ≤ q := hq.two_le
  have hdiv : N / q ≤ N / 2 := Nat.div_le_div_left hq2 (by norm_num)
  omega

lemma coprimeSet_card_2 (N q₁ q₂ : ℕ) (h1 : q₁.Prime) (h2 : q₂.Prime) (hne : q₁ ≠ q₂) :
    3 * ((coprimeSet N {q₁, q₂}).card + 1) ≥ N := by
  let U := Finset.Icc 1 N
  let A := U.filter fun m => q₁ ∣ m
  let B := U.filter fun m => q₂ ∣ m
  have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes h1 h2).mpr hne
  have hAB : A ∩ B = U.filter fun m => q₁ * q₂ ∣ m := by
    ext m; simp only [A, B, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm, hd1⟩, ⟨_, hd2⟩⟩; exact ⟨hm, hcop.mul_dvd_of_dvd_of_dvd hd1 hd2⟩
    · rintro ⟨hm, hd⟩; exact ⟨⟨hm, dvd_of_mul_right_dvd hd⟩, ⟨hm, dvd_of_mul_left_dvd hd⟩⟩
  have hcomp : coprimeSet N {q₁, q₂} = U \ (A ∪ B) := by
    ext m
    simp only [U, coprimeSet, A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hall⟩
      refine ⟨hm, ?_⟩
      rintro (⟨_, hd⟩ | ⟨_, hd⟩)
      · exact hall q₁ (Or.inl rfl) hd
      · exact hall q₂ (Or.inr rfl) hd
    · rintro ⟨hm, hno⟩
      refine ⟨hm, ?_⟩
      rintro q (rfl | rfl) hd
      · exact hno (Or.inl ⟨hm, hd⟩)
      · exact hno (Or.inr ⟨hm, hd⟩)
  have hsub : A ∪ B ⊆ U := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hU : U.card = N := by simp [U, Nat.card_Icc]
  have hA : A.card = N / q₁ := card_Icc_dvd N q₁ h1.pos
  have hB : B.card = N / q₂ := card_Icc_dvd N q₂ h2.pos
  have hI : (A ∩ B).card = N / (q₁ * q₂) := by rw [hAB]; exact card_Icc_dvd N _ (Nat.mul_pos h1.pos h2.pos)
  have hUn : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have hsd : (coprimeSet N {q₁, q₂}).card + (A ∪ B).card = N := by
    rw [hcomp, Finset.card_sdiff_add_card_eq_card hsub, hU]
  set c := (coprimeSet N {q₁, q₂}).card
  have ha : (q₁ : ℤ) * (N / q₁ : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N q₁
  have hb : (q₂ : ℤ) * (N / q₂ : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N q₂
  have hd : (N : ℤ) ≤ (q₁ : ℤ) * q₂ * ((N / (q₁ * q₂) : ℕ) + 1) := by
    have hlt := Nat.lt_mul_div_succ N (Nat.mul_pos h1.pos h2.pos)
    have : N ≤ q₁ * q₂ * (N / (q₁ * q₂) + 1) := by linarith
    exact_mod_cast this
  have hZeq : (c : ℤ) = (N : ℤ) - (N / q₁ : ℕ) - (N / q₂ : ℕ) + (N / (q₁ * q₂) : ℕ) := by omega
  have hq1z : (0 : ℤ) ≤ q₁ := by positivity
  have hq2z : (0 : ℤ) ≤ q₂ := by positivity
  have h1' : (q₂ : ℤ) * ((q₁ : ℤ) * (N / q₁ : ℕ)) ≤ (q₂ : ℤ) * N := mul_le_mul_of_nonneg_left ha hq2z
  have h2' : (q₁ : ℤ) * ((q₂ : ℤ) * (N / q₂ : ℕ)) ≤ (q₁ : ℤ) * N := mul_le_mul_of_nonneg_left hb hq1z
  have hZ : (q₁ : ℤ) * q₂ * (c + 1) ≥ (q₁ - 1) * (q₂ - 1) * N := by
    have hlin : (q₁ : ℤ) * q₂ * (c + 1) =
        (q₁ : ℤ) * q₂ * N -
        (q₂ * ((q₁ : ℤ) * (N / q₁ : ℕ))) -
        (q₁ * ((q₂ : ℤ) * (N / q₂ : ℕ))) +
        ((q₁ : ℤ) * q₂ * ((N / (q₁ * q₂) : ℕ) + 1)) := by rw [hZeq]; ring
    rw [hlin]
    linarith
  have hminZ : (3 : ℤ) * (q₁ - 1) * (q₂ - 1) ≥ (q₁ : ℤ) * q₂ := by
    have hq1 : 2 ≤ q₁ := h1.two_le
    have hq2 : 2 ≤ q₂ := h2.two_le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (3 : ℤ) ≤ q₂ := by omega
      have : (2 : ℤ) ≤ q₁ := by omega
      nlinarith
    · have : (3 : ℤ) ≤ q₁ := by omega
      have : (2 : ℤ) ≤ q₂ := by omega
      nlinarith
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hZ2 : (q₁ : ℤ) * q₂ * (3 * (c + 1)) ≥ (q₁ : ℤ) * q₂ * N := by
    have h3 : (3 : ℤ) * ((q₁ - 1) * (q₂ - 1) * N) ≥ (q₁ : ℤ) * q₂ * N := by
      calc (3 : ℤ) * ((q₁ - 1) * (q₂ - 1) * N)
          = (3 * (q₁ - 1) * (q₂ - 1)) * N := by ring
        _ ≥ ((q₁ : ℤ) * q₂) * N := mul_le_mul_of_nonneg_right hminZ hN0
        _ = (q₁ : ℤ) * q₂ * N := by ring
    linarith
  have hqpos : (0 : ℤ) < (q₁ : ℤ) * q₂ := by
    have : (0 : ℤ) < q₁ := by exact_mod_cast h1.pos
    have : (0 : ℤ) < q₂ := by exact_mod_cast h2.pos
    positivity
  have : (3 * (c + 1) : ℤ) ≥ N := le_of_mul_le_mul_left hZ2 hqpos
  omega

lemma three_primes_minZ_sorted {a b c : ℕ} (ha : a.Prime) (_hb : b.Prime) (hc : c.Prime)
    (hab : a < b) (hbc : b < c) :
    (15 : ℤ) * (a - 1) * (b - 1) * (c - 1) ≥ 4 * a * b * c := by
  have ha2 : 2 ≤ a := ha.two_le
  have hb3 : 3 ≤ b := by omega
  have hc5 : 5 ≤ c := by
    by_contra hlt
    have : c = 4 := by omega
    subst this; exact absurd hc (by decide)
  have ha2z : (2 : ℤ) ≤ a := by exact_mod_cast ha2
  have hb3z : (3 : ℤ) ≤ b := by exact_mod_cast hb3
  have hc5z : (5 : ℤ) ≤ c := by exact_mod_cast hc5
  have h1' : (a : ℤ) ≤ 2 * (a - 1) := by linarith
  have h2' : (2 : ℤ) * b ≤ 3 * (b - 1) := by linarith
  have h3' : (4 : ℤ) * c ≤ 5 * (c - 1) := by linarith
  have h12' : (a : ℤ) * (2 * b) ≤ (2 * (a - 1)) * (3 * (b - 1)) :=
    mul_le_mul h1' h2' (by linarith) (by linarith)
  have h123' : ((a : ℤ) * (2 * b)) * (4 * c) ≤ ((2 * (a - 1)) * (3 * (b - 1))) * (5 * (c - 1)) :=
    mul_le_mul h12' h3' (by linarith) (by nlinarith)
  linarith

lemma three_primes_minZ {q₁ q₂ q₃ : ℕ} (h1 : q₁.Prime) (h2 : q₂.Prime) (h3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    (15 : ℤ) * (q₁ - 1) * (q₂ - 1) * (q₃ - 1) ≥ 4 * q₁ * q₂ * q₃ := by
  rcases lt_or_gt_of_ne h12 with h12' | h21'
  · rcases lt_or_gt_of_ne h23 with h23' | h32'
    · exact three_primes_minZ_sorted h1 h2 h3 h12' h23'
    · rcases lt_or_gt_of_ne h13 with h13' | h31'
      · have h := three_primes_minZ_sorted h1 h3 h2 h13' h32'; linarith
      · have h := three_primes_minZ_sorted h3 h1 h2 h31' h12'; linarith
  · rcases lt_or_gt_of_ne h13 with h13' | h31'
    · have h := three_primes_minZ_sorted h2 h1 h3 h21' h13'; linarith
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · have h := three_primes_minZ_sorted h2 h3 h1 h23' h31'; linarith
      · have h := three_primes_minZ_sorted h3 h2 h1 h32' h21'; linarith

lemma coprimeSet_card_3 (N q₁ q₂ q₃ : ℕ)
    (h1 : q₁.Prime) (h2 : q₂.Prime) (h3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    15 * ((coprimeSet N {q₁, q₂, q₃}).card + 3) ≥ 4 * N := by
  let U := Finset.Icc 1 N
  let A := U.filter fun m => q₁ ∣ m
  let B := U.filter fun m => q₂ ∣ m
  let C := U.filter fun m => q₃ ∣ m
  have hc12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes h1 h2).mpr h12
  have hc13 : Nat.Coprime q₁ q₃ := (Nat.coprime_primes h1 h3).mpr h13
  have hc23 : Nat.Coprime q₂ q₃ := (Nat.coprime_primes h2 h3).mpr h23
  have hc12_3 : Nat.Coprime (q₁ * q₂) q₃ := hc13.mul_left hc23
  have hAB : A ∩ B = U.filter fun m => q₁ * q₂ ∣ m := by
    ext m; simp only [A, B, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨⟨hm, d1⟩, ⟨_, d2⟩⟩ => ⟨hm, hc12.mul_dvd_of_dvd_of_dvd d1 d2⟩,
      fun ⟨hm, d⟩ => ⟨⟨hm, dvd_of_mul_right_dvd d⟩, ⟨hm, dvd_of_mul_left_dvd d⟩⟩⟩
  have hAC : A ∩ C = U.filter fun m => q₁ * q₃ ∣ m := by
    ext m; simp only [A, C, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨⟨hm, d1⟩, ⟨_, d2⟩⟩ => ⟨hm, hc13.mul_dvd_of_dvd_of_dvd d1 d2⟩,
      fun ⟨hm, d⟩ => ⟨⟨hm, dvd_of_mul_right_dvd d⟩, ⟨hm, dvd_of_mul_left_dvd d⟩⟩⟩
  have hBC : B ∩ C = U.filter fun m => q₂ * q₃ ∣ m := by
    ext m; simp only [B, C, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨⟨hm, d1⟩, ⟨_, d2⟩⟩ => ⟨hm, hc23.mul_dvd_of_dvd_of_dvd d1 d2⟩,
      fun ⟨hm, d⟩ => ⟨⟨hm, dvd_of_mul_right_dvd d⟩, ⟨hm, dvd_of_mul_left_dvd d⟩⟩⟩
  have hABC : (A ∩ B) ∩ C = U.filter fun m => q₁ * q₂ * q₃ ∣ m := by
    rw [hAB]; ext m; simp only [C, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨⟨hm, d1⟩, ⟨_, d2⟩⟩ => ⟨hm, hc12_3.mul_dvd_of_dvd_of_dvd d1 d2⟩,
      fun ⟨hm, d⟩ => ⟨⟨hm, dvd_of_mul_right_dvd d⟩, ⟨hm, dvd_of_mul_left_dvd d⟩⟩⟩
  have hcomp : coprimeSet N {q₁, q₂, q₃} = U \ ((A ∪ B) ∪ C) := by
    ext m
    simp only [U, coprimeSet, A, B, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hall⟩
      refine ⟨hm, ?_⟩
      rintro ((⟨_, hd⟩ | ⟨_, hd⟩) | ⟨_, hd⟩)
      · exact hall q₁ (Or.inl rfl) hd
      · exact hall q₂ (Or.inr (Or.inl rfl)) hd
      · exact hall q₃ (Or.inr (Or.inr rfl)) hd
    · rintro ⟨hm, hno⟩
      refine ⟨hm, ?_⟩
      rintro q (rfl | rfl | rfl) hd
      · exact hno (Or.inl (Or.inl ⟨hm, hd⟩))
      · exact hno (Or.inl (Or.inr ⟨hm, hd⟩))
      · exact hno (Or.inr ⟨hm, hd⟩)
  have hsub : (A ∪ B) ∪ C ⊆ U :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hU : U.card = N := by simp [U, Nat.card_Icc]
  have hsd : (coprimeSet N {q₁, q₂, q₃}).card + ((A ∪ B) ∪ C).card = N := by
    rw [hcomp, Finset.card_sdiff_add_card_eq_card hsub, hU]
  have hu1 : ((A ∪ B) ∪ C).card + ((A ∪ B) ∩ C).card = (A ∪ B).card + C.card :=
    Finset.card_union_add_card_inter (A ∪ B) C
  have hu2 : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  have hdist : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
  have hu3 : ((A ∩ C) ∪ (B ∩ C)).card + ((A ∩ C) ∩ (B ∩ C)).card = (A ∩ C).card + (B ∩ C).card :=
    Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have hinter : (A ∩ C) ∩ (B ∩ C) = (A ∩ B) ∩ C := by ext x; simp [and_left_comm]
  rw [hdist] at hu1
  rw [hinter] at hu3
  set c := (coprimeSet N {q₁, q₂, q₃}).card
  have hA : A.card = N / q₁ := card_Icc_dvd N q₁ h1.pos
  have hB : B.card = N / q₂ := card_Icc_dvd N q₂ h2.pos
  have hC : C.card = N / q₃ := card_Icc_dvd N q₃ h3.pos
  have hABc : (A ∩ B).card = N / (q₁ * q₂) := by rw [hAB]; exact card_Icc_dvd N _ (Nat.mul_pos h1.pos h2.pos)
  have hACc : (A ∩ C).card = N / (q₁ * q₃) := by rw [hAC]; exact card_Icc_dvd N _ (Nat.mul_pos h1.pos h3.pos)
  have hBCc : (B ∩ C).card = N / (q₂ * q₃) := by rw [hBC]; exact card_Icc_dvd N _ (Nat.mul_pos h2.pos h3.pos)
  have hABCc : ((A ∩ B) ∩ C).card = N / (q₁ * q₂ * q₃) := by
    rw [hABC]; exact card_Icc_dvd N _ (Nat.mul_pos (Nat.mul_pos h1.pos h2.pos) h3.pos)
  have hZeq : (c : ℤ) = (N : ℤ) - (N / q₁ : ℕ) - (N / q₂ : ℕ) - (N / q₃ : ℕ) +
      (N / (q₁ * q₂) : ℕ) + (N / (q₁ * q₃) : ℕ) + (N / (q₂ * q₃) : ℕ) -
      (N / (q₁ * q₂ * q₃) : ℕ) := by omega
  have ha1 : (q₁ : ℤ) * (N / q₁ : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N q₁
  have ha2 : (q₂ : ℤ) * (N / q₂ : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N q₂
  have ha3 : (q₃ : ℤ) * (N / q₃ : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N q₃
  have hb12 : (N : ℤ) ≤ (q₁ : ℤ) * q₂ * ((N / (q₁ * q₂) : ℕ) + 1) := by
    have hlt := Nat.lt_mul_div_succ N (Nat.mul_pos h1.pos h2.pos)
    have : N ≤ q₁ * q₂ * (N / (q₁ * q₂) + 1) := by linarith
    exact_mod_cast this
  have hb13 : (N : ℤ) ≤ (q₁ : ℤ) * q₃ * ((N / (q₁ * q₃) : ℕ) + 1) := by
    have hlt := Nat.lt_mul_div_succ N (Nat.mul_pos h1.pos h3.pos)
    have : N ≤ q₁ * q₃ * (N / (q₁ * q₃) + 1) := by linarith
    exact_mod_cast this
  have hb23 : (N : ℤ) ≤ (q₂ : ℤ) * q₃ * ((N / (q₂ * q₃) : ℕ) + 1) := by
    have hlt := Nat.lt_mul_div_succ N (Nat.mul_pos h2.pos h3.pos)
    have : N ≤ q₂ * q₃ * (N / (q₂ * q₃) + 1) := by linarith
    exact_mod_cast this
  have hc123 : (q₁ : ℤ) * q₂ * q₃ * (N / (q₁ * q₂ * q₃) : ℕ) ≤ N := by
    exact_mod_cast Nat.mul_div_le N (q₁ * q₂ * q₃)
  have hq1z : (0 : ℤ) ≤ q₁ := by positivity
  have hq2z : (0 : ℤ) ≤ q₂ := by positivity
  have hq3z : (0 : ℤ) ≤ q₃ := by positivity
  have h12z : (0 : ℤ) ≤ (q₁ : ℤ) * q₂ := by positivity
  have h13z : (0 : ℤ) ≤ (q₁ : ℤ) * q₃ := by positivity
  have h23z : (0 : ℤ) ≤ (q₂ : ℤ) * q₃ := by positivity
  have ma1 : (q₂ : ℤ) * q₃ * ((q₁ : ℤ) * (N / q₁ : ℕ)) ≤ (q₂ : ℤ) * q₃ * N := mul_le_mul_of_nonneg_left ha1 h23z
  have ma2 : (q₁ : ℤ) * q₃ * ((q₂ : ℤ) * (N / q₂ : ℕ)) ≤ (q₁ : ℤ) * q₃ * N := mul_le_mul_of_nonneg_left ha2 h13z
  have ma3 : (q₁ : ℤ) * q₂ * ((q₃ : ℤ) * (N / q₃ : ℕ)) ≤ (q₁ : ℤ) * q₂ * N := mul_le_mul_of_nonneg_left ha3 h12z
  have mb12 : (q₃ : ℤ) * N ≤ (q₃ : ℤ) * ((q₁ : ℤ) * q₂ * ((N / (q₁ * q₂) : ℕ) + 1)) := mul_le_mul_of_nonneg_left hb12 hq3z
  have mb13 : (q₂ : ℤ) * N ≤ (q₂ : ℤ) * ((q₁ : ℤ) * q₃ * ((N / (q₁ * q₃) : ℕ) + 1)) := mul_le_mul_of_nonneg_left hb13 hq2z
  have mb23 : (q₁ : ℤ) * N ≤ (q₁ : ℤ) * ((q₂ : ℤ) * q₃ * ((N / (q₂ * q₃) : ℕ) + 1)) := mul_le_mul_of_nonneg_left hb23 hq1z
  have hZ : (q₁ : ℤ) * q₂ * q₃ * (c + 3) ≥ (q₁ - 1) * (q₂ - 1) * (q₃ - 1) * N := by
    have hlin : (q₁ : ℤ) * q₂ * q₃ * (c + 3) =
        (q₁ : ℤ) * q₂ * q₃ * N -
        (q₂ * q₃ * ((q₁ : ℤ) * (N / q₁ : ℕ))) -
        (q₁ * q₃ * ((q₂ : ℤ) * (N / q₂ : ℕ))) -
        (q₁ * q₂ * ((q₃ : ℤ) * (N / q₃ : ℕ))) +
        (q₃ * ((q₁ : ℤ) * q₂ * ((N / (q₁ * q₂) : ℕ) + 1))) +
        (q₂ * ((q₁ : ℤ) * q₃ * ((N / (q₁ * q₃) : ℕ) + 1))) +
        (q₁ * ((q₂ : ℤ) * q₃ * ((N / (q₂ * q₃) : ℕ) + 1))) -
        ((q₁ : ℤ) * q₂ * q₃ * (N / (q₁ * q₂ * q₃) : ℕ)) := by rw [hZeq]; ring
    rw [hlin]
    linarith
  have hminZ : (15 : ℤ) * (q₁ - 1) * (q₂ - 1) * (q₃ - 1) ≥ 4 * q₁ * q₂ * q₃ :=
    three_primes_minZ h1 h2 h3 h12 h13 h23
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hZ2 : (q₁ : ℤ) * q₂ * q₃ * (15 * (c + 3)) ≥ (q₁ : ℤ) * q₂ * q₃ * (4 * N) := by
    have hmul : (15 : ℤ) * ((q₁ - 1) * (q₂ - 1) * (q₃ - 1) * N) ≥ (4 * q₁ * q₂ * q₃) * N := by
      calc (15 : ℤ) * ((q₁ - 1) * (q₂ - 1) * (q₃ - 1) * N)
          = (15 * (q₁ - 1) * (q₂ - 1) * (q₃ - 1)) * N := by ring
        _ ≥ (4 * q₁ * q₂ * q₃) * N := mul_le_mul_of_nonneg_right hminZ hN0
    linarith
  have hqpos : (0 : ℤ) < (q₁ : ℤ) * q₂ * q₃ := by
    have : (0 : ℤ) < q₁ := by exact_mod_cast h1.pos
    have : (0 : ℤ) < q₂ := by exact_mod_cast h2.pos
    have : (0 : ℤ) < q₃ := by exact_mod_cast h3.pos
    positivity
  have : (15 * (c + 3) : ℤ) ≥ 4 * N := le_of_mul_le_mul_left hZ2 hqpos
  omega

lemma coprimeSet_card_le3 (N : ℕ) (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime) :
    (F.card = 0 → (coprimeSet N F).card ≥ N) ∧
    (F.card ≤ 1 → 2 * (coprimeSet N F).card ≥ N) ∧
    (F.card ≤ 2 → 3 * ((coprimeSet N F).card + 1) ≥ N) ∧
    (F.card ≤ 3 → 15 * ((coprimeSet N F).card + 3) ≥ 4 * N) := by
  have h0 : F.card = 0 → (coprimeSet N F).card ≥ N := by
    intro h; rw [Finset.card_eq_zero.mp h, coprimeSet_card_0]
  have h1 : F.card = 1 → 2 * (coprimeSet N F).card ≥ N := by
    intro h
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h
    exact coprimeSet_card_1 N q (hF q (Finset.mem_singleton_self q))
  have h2 : F.card = 2 → 3 * ((coprimeSet N F).card + 1) ≥ N := by
    intro h
    obtain ⟨q₁, q₂, hne, rfl⟩ := Finset.card_eq_two.mp h
    exact coprimeSet_card_2 N q₁ q₂ (hF q₁ (by simp)) (hF q₂ (by simp)) hne
  have h3 : F.card = 3 → 15 * ((coprimeSet N F).card + 3) ≥ 4 * N := by
    intro h
    obtain ⟨q₁, q₂, q₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h
    exact coprimeSet_card_3 N q₁ q₂ q₃ (hF q₁ (by simp)) (hF q₂ (by simp)) (hF q₃ (by simp)) h12 h13 h23
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro hc; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h
    · have := h0 h; omega
    · exact h1 h
  · intro hc
    by_cases h2' : F.card = 2
    · exact h2 h2'
    · have hc1 : F.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h | h
      · have := h0 h; omega
      · have := h1 h; omega
  · intro hc
    by_cases h3' : F.card = 3
    · exact h3 h3'
    · by_cases h2' : F.card = 2
      · have := h2 h2'; omega
      · have hc1 : F.card ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h | h
        · have := h0 h; omega
        · have := h1 h; omega

/-- Gap lower bound when `v ∈ activeSet (S u)`: every `m ∈ coprimeSet (P u - 1) (expiringSet (S u).image P)`
    has `activeProd (S u) * m` already appearing in `[S v, S u)`. -/
lemma S_sub_ge_coprime (u v : ℕ) (hv : v ∈ activeSet (S u)) :
    (coprimeSet (P u - 1) ((expiringSet (S u)).image P)).card ≤ S u - S v := by
  classical
  let F := (expiringSet (S u)).image P
  let C := coprimeSet (P u - 1) F
  let M := activeProd (S u)
  have hM_pos : 0 < M := activeProd_pos (S u)
  have hPv_dvd_M : P v ∣ M := Finset.dvd_prod_of_mem P hv
  -- First show `M * P u ≤ g (S u)` (in fact `=`)
  have hPu_dvd_g : P u ∣ g (S u) := S_dvd u
  have hPu_not_M : ¬ P u ∣ M := by
    intro hdvd
    change P u ∣ ∏ n ∈ activeSet (S u), P n at hdvd
    rw [Prime.dvd_finsetProd_iff (P_prime u).prime] at hdvd
    obtain ⟨k, hkA, hpk⟩ := hdvd
    have huk : u = k := P_injective ((Nat.prime_dvd_prime_iff_eq (P_prime u) (P_prime k)).mp hpk)
    subst huk
    rw [mem_activeSet_iff] at hkA
    omega
  have hcop : Nat.Coprime M (P u) :=
    ((P_prime u).coprime_iff_not_dvd.mpr hPu_not_M).symm
  have hMPu_dvd : M * P u ∣ g (S u) :=
    hcop.mul_dvd_of_dvd_of_dvd (activeProd_dvd_g (S u)) hPu_dvd_g
  have hMPu_le : M * P u ≤ g (S u) := Nat.le_of_dvd (g_pos (S u)) hMPu_dvd
  -- For every `m ∈ C`, `M * m < g (S u)` and satisfies all divisibility/non-divisibility rules at `S u`,
  -- so it MUST already appear at some index `j < S u`, and since `P v ∣ M * m`, `j ≥ S v`!
  have hhit : ∀ m ∈ C, ∃ j ∈ Finset.Ico (S v) (S u), g j = M * m := by
    intro m hm
    have hm' : m ∈ Finset.Icc 1 (P u - 1) ∧ ∀ q ∈ F, ¬ q ∣ m := by
      simpa [C, coprimeSet] using hm
    have hm_pos : 0 < m := by
      have := (Finset.mem_Icc.mp hm'.1).1; omega
    have hm_lt : m < P u := by
      have := (Finset.mem_Icc.mp hm'.1).2; have := P_pos u; omega
    have hlt : M * m < g (S u) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hm_lt hM_pos) hMPu_le
    -- If M * m never appeared before S u, then GoodNext (S u) _ (M * m) would contradict minimality!
    have hex : ∃ j < S u, g j = M * m := by
      by_contra hno
      push Not at hno
      have hgood : GoodNext (S u) (fun i _ => g i) (M * m) := by
        refine ⟨Nat.mul_pos hM_pos hm_pos, fun i hi => hno i hi, ?_, ?_⟩
        · intro n hn hact
          have hnA : n ∈ activeSet (S u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (activeG_iff (S u) n hn).mpr hact⟩
          exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem P hnA) m
        · intro n hn hexp hdvd
          have hpn := P_prime n
          have hnE : n ∈ expiringSet (S u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (expiringG_iff (S u) n hn).mpr hexp⟩
          rcases hpn.dvd_mul.mp hdvd with hMd | hmd
          · change P n ∣ ∏ k ∈ activeSet (S u), P k at hMd
            rw [Prime.dvd_finsetProd_iff hpn.prime] at hMd
            obtain ⟨k, hkA, hpk⟩ := hMd
            have hnk : n = k := P_injective ((Nat.prime_dvd_prime_iff_eq hpn (P_prime k)).mp hpk)
            subst hnk
            exact Finset.disjoint_left.mp (active_disjoint_expiring (S u)) hkA hnE
          · exact hm'.2 (P n) (Finset.mem_image_of_mem P hnE) hmd
      have := g_min (S u) (M * m) hgood
      omega
    obtain ⟨j, hj_lt, hgj⟩ := hex
    have hj_ge : S v ≤ j := by
      by_contra hlt'
      have hdvd : P v ∣ g j := by rw [hgj]; exact dvd_mul_of_dvd_left hPv_dvd_M m
      exact S_min v (not_le.mp hlt') hdvd
    exact ⟨j, Finset.mem_Ico.mpr ⟨hj_ge, hj_lt⟩, hgj⟩
  -- Inject C into Finset.Ico (S v) (S u) via `m ↦ Classical.choose (hhit m hm)`
  have hcard : C.card ≤ (Finset.Ico (S v) (S u)).card := by
    let ψ : ℕ → ℕ := fun m => if hm : m ∈ C then Classical.choose (hhit m hm) else 0
    have hinj : Set.InjOn ψ C := by
      intro m₁ hm₁ m₂ hm₂ hEq
      have hm₁' : m₁ ∈ C := Finset.mem_coe.mp hm₁
      have hm₂' : m₂ ∈ C := Finset.mem_coe.mp hm₂
      simp only [ψ, dif_pos hm₁', dif_pos hm₂'] at hEq
      have h1 := (Classical.choose_spec (hhit m₁ hm₁')).2
      have h2 := (Classical.choose_spec (hhit m₂ hm₂')).2
      rw [hEq] at h1
      exact Nat.eq_of_mul_eq_mul_left hM_pos (h1.symm.trans h2)
    have hmaps : Set.MapsTo ψ C (Finset.Ico (S v) (S u)) := by
      intro m hm
      have hm' : m ∈ C := Finset.mem_coe.mp hm
      simp only [ψ, dif_pos hm', Finset.mem_coe]
      exact (Classical.choose_spec (hhit m hm')).1
    exact Finset.card_le_card_of_injOn ψ hmaps hinj
  simpa [Nat.card_Ico] using hcard

end Greedy

/-! ### Part D2: First 39 primes, 98-block prefix certificate, and `1370..1539` -/

section PrefixCert

open A282999D1

def P39 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

def a38 : List ℕ :=
  [1, 2, 3, 6, 4, 5, 10, 15, 7, 14, 21, 28, 35, 42, 8, 9, 11, 22, 33, 44,
   12, 13, 26, 39, 52, 65, 16, 17, 34, 51, 68, 85, 102, 119, 136, 153, 170, 18]

lemma P39_props :
    P39.length = 39 ∧
    (∀ i ∈ Finset.range 39, (primeMask 12924).testBit (P39.getD i 0) = true) ∧
    (∀ i ∈ Finset.range 38, P39.getD i 0 < P39.getD (i + 1) 0) ∧
    P39.getD 38 0 = 167 ∧
    countPrimesFast 168 = 39 := by decide

lemma P39_prime {i : ℕ} (hi : i < 39) : (P39.getD i 0).Prime :=
  ((primeMask_testBit (P39.getD i 0)).mp (P39_props.2.1 i (Finset.mem_range.mpr hi))).2

lemma P39_strictMono {i j : ℕ} (hij : i < j) (hj : j < 39) :
    P39.getD i 0 < P39.getD j 0 := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep := P39_props.2.2.1 k (Finset.mem_range.mpr (by omega))
    by_cases hik : i = k
    · subst hik; exact hstep
    · exact lt_trans (ih (by omega) (by omega)) hstep

lemma P39_le_167 {i : ℕ} (hi : i < 39) : P39.getD i 0 ≤ 167 := by
  by_cases h38 : i = 38
  · subst h38; rw [P39_props.2.2.2.1]
  · have := P39_strictMono (show i < 38 by omega) (by omega)
    rw [P39_props.2.2.2.1] at this; omega

lemma P_eq_P39 {k : ℕ} (hk : k < 39) : P k = P39.getD k 0 := by
  let S1 : Finset ℕ := (Finset.range 39).image fun i => P39.getD i 0
  let S2 : Finset ℕ := (Finset.range 168).filter Nat.Prime
  have hinj : Set.InjOn (fun i => P39.getD i 0) (Finset.range 39) := by
    intro i hi j hj hEq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hEq (ne_of_lt (P39_strictMono h hj'))
    · rfl
    · exact absurd hEq.symm (ne_of_lt (P39_strictMono h hi'))
  have hsub : S1 ⊆ S2 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := P39_le_167 hi'; omega),
      P39_prime hi'⟩
  have hcard1 : S1.card = 39 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcard2 : S2.card = 39 := by
    rw [← Nat.count_eq_card_filter_range, ← countPrimesFast_eq (by omega)]
    exact P39_props.2.2.2.2
  have hSeq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (by omega)
  -- Now Nat.count Nat.Prime (P39.getD k 0) = k
  have hcnt : Nat.count Nat.Prime (P39.getD k 0) = k := by
    rw [Nat.count_eq_card_filter_range]
    have hflt : (Finset.range (P39.getD k 0)).filter Nat.Prime =
        (Finset.range k).image fun i => P39.getD i 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxp⟩
        have hxS2 : x ∈ S2 := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := P39_le_167 hk; omega), hxp⟩
        rw [← hSeq] at hxS2
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS2
        have hi' := Finset.mem_range.mp hi
        refine ⟨i, ?_, rfl⟩
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
        · exact lt_irrefl _ hxlt
        · exact absurd (lt_trans hxlt (P39_strictMono hlt hi')) (lt_irrefl _)
      · rintro ⟨i, hik, rfl⟩
        exact ⟨P39_strictMono hik hk, P39_prime (by omega)⟩
    rw [hflt, Finset.card_image_of_injOn]
    · exact Finset.card_range k
    · intro i hi j hj hEq
      exact hinj (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)) hEq
  have hpk : (P39.getD k 0).Prime := P39_prime hk
  have hnth := Nat.nth_count hpk
  rw [hcnt] at hnth
  exact hnth

lemma P_ge_of_count_le {k B : ℕ} (hB : B ≤ 12924) (hcnt : countPrimesFast B ≤ k) :
    B ≤ P k := by
  rw [countPrimesFast_eq hB] at hcnt
  by_contra hlt
  have h1 : k < Nat.count Nat.Prime B :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr (not_le.mp hlt)
  omega

lemma P_le_of_lt_count {k B : ℕ} (hB : B ≤ 12924) (hcnt : k < countPrimesFast B) :
    P k < B := by
  rw [countPrimesFast_eq hB] at hcnt
  exact (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hcnt

lemma P_checkpoints :
    167 ≤ P 38 ∧ 389 ≤ P 76 ∧ 691 ≤ P 124 ∧ 1229 ≤ P 200 ∧
    2293 ≤ P 340 ∧ 3559 ≤ P 498 ∧ 5743 ≤ P 755 ∧ 7433 ≤ P 941 ∧
    8581 ≤ P 1068 ∧ 9733 ≤ P 1199 ∧ 11161 ≤ P 1351 ∧ 12743 ≤ P 1520 ∧
    12907 ≤ P 1535 ∧ P 1539 ≤ 12923 := by
  have h := fast_counts_all
  refine ⟨
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    P_ge_of_count_le (by omega) (by omega),
    ?_⟩
  have hlt : P 1539 < 12924 := P_le_of_lt_count (by omega) (by omega)
  omega

def bound12 (v x : ℕ) : Prop :=
  (v < 75 → 10 * x + 50 ≤ 21 * (167 - 1)) ∧
  (75 ≤ v → v < 123 → 10 * x + 50 ≤ 21 * (389 - 1)) ∧
  (123 ≤ v → v < 199 → 10 * x + 50 ≤ 21 * (691 - 1)) ∧
  (199 ≤ v → v < 339 → 10 * x + 50 ≤ 21 * (1229 - 1)) ∧
  (339 ≤ v → v < 497 → 10 * x + 50 ≤ 21 * (2293 - 1)) ∧
  (497 ≤ v → v < 754 → 10 * x + 50 ≤ 21 * (3559 - 1)) ∧
  (754 ≤ v → v < 940 → 10 * x + 50 ≤ 21 * (5743 - 1)) ∧
  (940 ≤ v → v < 1067 → 10 * x + 50 ≤ 21 * (7433 - 1)) ∧
  (1067 ≤ v → v < 1198 → 10 * x + 50 ≤ 21 * (8581 - 1)) ∧
  (1198 ≤ v → v < 1350 → 10 * x + 50 ≤ 21 * (9733 - 1)) ∧
  (1350 ≤ v → v < 1519 → 10 * x + 50 ≤ 21 * (11161 - 1)) ∧
  (1519 ≤ v → v < 1532 → 10 * x + 50 ≤ 21 * (12743 - 1))

lemma bound12_implies_P {v x : ℕ} (hv1 : 37 ≤ v) (hv2 : v < 1532) (hb : bound12 v x) :
    10 * x + 50 ≤ 21 * (P (v + 1) - 1) := by
  have hc := P_checkpoints
  have hm := P_strictMono.monotone
  by_cases h1 : v < 75
  · have := hm (show 38 ≤ v + 1 by omega); have := hb.1 h1; omega
  · by_cases h2 : v < 123
    · have := hm (show 76 ≤ v + 1 by omega); have := hb.2.1 (by omega) h2; omega
    · by_cases h3 : v < 199
      · have := hm (show 124 ≤ v + 1 by omega); have := hb.2.2.1 (by omega) h3; omega
      · by_cases h4 : v < 339
        · have := hm (show 200 ≤ v + 1 by omega); have := hb.2.2.2.1 (by omega) h4; omega
        · by_cases h5 : v < 497
          · have := hm (show 340 ≤ v + 1 by omega); have := hb.2.2.2.2.1 (by omega) h5; omega
          · by_cases h6 : v < 754
            · have := hm (show 498 ≤ v + 1 by omega); have := hb.2.2.2.2.2.1 (by omega) h6; omega
            · by_cases h7 : v < 940
              · have := hm (show 755 ≤ v + 1 by omega); have := hb.2.2.2.2.2.2.1 (by omega) h7; omega
              · by_cases h8 : v < 1067
                · have := hm (show 941 ≤ v + 1 by omega); have := hb.2.2.2.2.2.2.2.1 (by omega) h8; omega
                · by_cases h9 : v < 1198
                  · have := hm (show 1068 ≤ v + 1 by omega); have := hb.2.2.2.2.2.2.2.2.1 (by omega) h9; omega
                  · by_cases h10 : v < 1350
                    · have := hm (show 1199 ≤ v + 1 by omega); have := hb.2.2.2.2.2.2.2.2.2.1 (by omega) h10; omega
                    · by_cases h11 : v < 1519
                      · have := hm (show 1351 ≤ v + 1 by omega); have := hb.2.2.2.2.2.2.2.2.2.2.1 (by omega) h11; omega
                      · have := hm (show 1520 ≤ v + 1 by omega); have := hb.2.2.2.2.2.2.2.2.2.2.2 (by omega) hv2; omega

def checkInterval (j L p lo hi pLo : ℕ) : Bool :=
  let a := max j lo
  let b := min (j + L) hi
  if a < b then decide (10 * ((b - j) * p) + 50 ≤ 21 * (pLo - 1)) else true

def checkRunBound12 (j L p : ℕ) : Bool :=
  checkInterval j L p 37 75 167 &&
  checkInterval j L p 75 123 389 &&
  checkInterval j L p 123 199 691 &&
  checkInterval j L p 199 339 1229 &&
  checkInterval j L p 339 497 2293 &&
  checkInterval j L p 497 754 3559 &&
  checkInterval j L p 754 940 5743 &&
  checkInterval j L p 940 1067 7433 &&
  checkInterval j L p 1067 1198 8581 &&
  checkInterval j L p 1198 1350 9733 &&
  checkInterval j L p 1350 1519 11161 &&
  checkInterval j L p 1519 1532 12743

lemma checkInterval_sound {j L p lo hi pLo t : ℕ}
    (hc : checkInterval j L p lo hi pLo = true)
    (ht : t < L) (h1 : lo ≤ j + t) (h2 : j + t < hi) :
    10 * ((t + 1) * p) + 50 ≤ 21 * (pLo - 1) := by
  unfold checkInterval at hc
  have hab : max j lo < min (j + L) hi := by omega
  simp only [if_pos hab, decide_eq_true_eq] at hc
  have hle : t + 1 ≤ min (j + L) hi - j := by omega
  have hmul : (t + 1) * p ≤ (min (j + L) hi - j) * p := Nat.mul_le_mul_right p hle
  omega

lemma checkRunBound12_sound {j L p t : ℕ}
    (hc : checkRunBound12 j L p = true) (ht : t < L) (h37 : 37 ≤ j + t) :
    bound12 (j + t) ((t + 1) * p) := by
  unfold checkRunBound12 at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩
  refine ⟨
    fun h => checkInterval_sound c1 ht h37 h,
    fun h1 h2 => checkInterval_sound c2 ht h1 h2,
    fun h1 h2 => checkInterval_sound c3 ht h1 h2,
    fun h1 h2 => checkInterval_sound c4 ht h1 h2,
    fun h1 h2 => checkInterval_sound c5 ht h1 h2,
    fun h1 h2 => checkInterval_sound c6 ht h1 h2,
    fun h1 h2 => checkInterval_sound c7 ht h1 h2,
    fun h1 h2 => checkInterval_sound c8 ht h1 h2,
    fun h1 h2 => checkInterval_sound c9 ht h1 h2,
    fun h1 h2 => checkInterval_sound c10 ht h1 h2,
    fun h1 h2 => checkInterval_sound c11 ht h1 h2,
    fun h1 h2 => checkInterval_sound c12 ht h1 h2⟩

def lowMask (v : ℕ) : ℕ := ((1 <<< (v - 1)) - 1) <<< 1

lemma lowMask_testBit (v y : ℕ) :
    (lowMask v).testBit y = true ↔ 1 ≤ y ∧ y < v := by
  unfold lowMask
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    testBit_pow_two_sub_one, decide_eq_true_eq]
  omega

def expMask158 : Option ℕ → ℕ
  | none => 0
  | some q => if q = 0 then 0 else geomMask q (157 / q + 1)

lemma expMask158_testBit_none (y : ℕ) : (expMask158 none).testBit y = false := by
  simp [expMask158]

lemma expMask158_testBit_some {q y : ℕ} (hq : 0 < q) (hy : y ≤ 157) :
    (expMask158 (some q)).testBit y = true ↔ q ∣ y := by
  simp only [expMask158, if_neg hq.ne', geomMask_eq_geomSum q _ hq, geomSum_testBit q _ _ hq]
  have hlt := Nat.lt_mul_div_succ 157 hq
  omega

def runMask158 (p L : ℕ) : ℕ :=
  let cnt := min L (157 / p)
  if cnt = 0 then 0 else (geomMask p cnt) <<< p

lemma runMask158_testBit {p L y : ℕ} (hp : 0 < p) (hy1 : 1 ≤ y) (hy2 : y ≤ 157) :
    (runMask158 p L).testBit y = true ↔ ∃ t < L, y = (t + 1) * p := by
  unfold runMask158
  dsimp only
  split_ifs with h0
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨t, htL, rfl⟩
    have hdiv : t + 1 ≤ 157 / p := (Nat.le_div_iff_mul_le hp).mpr hy2
    omega
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      geomMask_eq_geomSum p _ hp, geomSum_testBit p _ _ hp]
    constructor
    · rintro ⟨hpy, ⟨t, ht⟩, hlt⟩
      rw [ht] at hlt
      have ht_lt : t < min L (157 / p) := Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨t, lt_of_lt_of_le ht_lt (min_le_left _ _), ?_⟩
      have : y = p + p * t := by omega
      rw [this]; ring
    · rintro ⟨t, htL, rfl⟩
      have hdiv : t + 1 ≤ 157 / p := (Nat.le_div_iff_mul_le hp).mpr hy2
      have hpy : p ≤ (t + 1) * p := Nat.le_mul_of_pos_left p (by omega)
      refine ⟨hpy, ⟨t, ?_⟩, ?_⟩
      · rw [Nat.succ_mul]; have hcomm : t * p = p * t := mul_comm t p; omega
      · have hsub : (t + 1) * p - p = p * t := by
          rw [Nat.succ_mul, mul_comm t p]; omega
        rw [hsub]
        have ht_lt : t < min L (157 / p) := lt_min htL (by omega)
        exact Nat.mul_lt_mul_of_pos_left ht_lt hp

/-- Clean single-prime run lemma: if `R_u` starts at `s` with `activeSet s = ∅`,
    `L = g u ≥ 1`, and `K ≤ L` with `K < P (u + 1)`, then `g (s + t) = (t + 1) * P u`
    for all `t < K`. -/
lemma single_run_prefix {s u K : ℕ}
    (hact0 : activeSet s = ∅) (hnum0 : numStarted s = u) (hSu : S u = s)
    (hK_pos : 0 < K) (hK_le : K ≤ g u) (hK_lt : K < P (u + 1)) :
    (∀ t < K, g (s + t) = (t + 1) * P u) ∧
    (∀ t, 0 < t → t < K → activeSet (s + t) = {u} ∧ expiringSet (s + t) = ∅ ∧ numStarted (s + t) = u + 1) ∧
    (∀ t < K, (runsAt (s + t)).card = 1) ∧
    numStarted (s + K) = u + 1 ∧
    (K = g u → activeSet (s + K) = ∅ ∧ expiringSet (s + K) = {u}) ∧
    (K < g u → activeSet (s + K) = {u} ∧ expiringSet (s + K) = ∅) := by
  -- First prove for every n < u, S n + g n ≤ s (since activeSet s = ∅ and numStarted s = u)
  have hprev_exp : ∀ n < u, S n + g n ≤ s := by
    intro n hnu
    have hsn : S n < s := (S_lt_iff_lt_numStarted s n).mpr (by omega)
    by_contra hgt
    have : n ∈ activeSet s := (mem_activeSet_iff s n).mpr ⟨hsn, by omega⟩
    rw [hact0] at this; exact Finset.notMem_empty n this
  -- Prove by strong induction on t ≤ K:
  -- (a) for all r < t, g (s + r) = (r + 1) * P u
  -- (b) numStarted (s + t) = if t = 0 then u else u + 1
  have hmain : ∀ t ≤ K,
      (∀ r < t, g (s + r) = (r + 1) * P u) ∧
      (0 < t → numStarted (s + t) = u + 1) := by
    intro t
    induction t with
    | zero =>
      intro _; exact ⟨fun _ hr => by omega, fun h => by omega⟩
    | succ t ih =>
      intro htK
      obtain ⟨ih_g, ih_num⟩ := ih (by omega)
      -- First show g (s + t) = (t + 1) * P u
      have hgt : g (s + t) = (t + 1) * P u := by
        by_cases ht0 : t = 0
        · subst ht0
          simp only [add_zero, zero_add, one_mul]
          -- At s = S u: activeSet s = ∅, numStarted s = u, P u ∣ g s, and g s ≤ activeProd s * P u = P u!
          have hle := g_le_activeProd_mul_nextP s
          have hM1 : activeProd s = 1 := by unfold activeProd; rw [hact0]; simp
          rw [hM1, one_mul, hnum0] at hle
          have hdvd : P u ∣ g s := by rw [← hSu]; exact S_dvd u
          have hge : P u ≤ g s := Nat.le_of_dvd (g_pos s) hdvd
          omega
        · have ht_pos : 0 < t := by omega
          have hnum_t : numStarted (s + t) = u + 1 := ih_num ht_pos
          have hact_t : activeSet (s + t) = {u} := by
            ext n
            rw [mem_activeSet_iff, Finset.mem_singleton]
            constructor
            · rintro ⟨hsn, hlt⟩
              have hnu1 : n < u + 1 := by
                rw [← hnum_t]; exact (S_lt_iff_lt_numStarted (s + t) n).mp hsn
              by_cases hnu : n < u
              · have := hprev_exp n hnu; omega
              · omega
            · rintro rfl; rw [hSu]; omega
          have hexp_t : expiringSet (s + t) = ∅ := by
            ext n
            rw [mem_expiringSet_iff]
            simp only [Finset.notMem_empty, iff_false]
            intro heq
            have hsn : S n < s + t := by have := g_pos n; omega
            have hnu1 : n < u + 1 := by
              rw [← hnum_t]; exact (S_lt_iff_lt_numStarted (s + t) n).mp hsn
            by_cases hnu : n < u
            · have := hprev_exp n hnu; omega
            · have : n = u := by omega
              subst this; rw [hSu] at heq; omega
          have hM_t : activeProd (s + t) = P u := by unfold activeProd; rw [hact_t]; simp
          -- Candidate (t + 1) * P u is GoodNext (s + t)
          have hcand : GoodNext (s + t) (fun i _ => g i) ((t + 1) * P u) := by
            refine ⟨Nat.mul_pos (by omega) (P_pos u), ?_, ?_, ?_⟩
            · intro i hi hEq
              dsimp only at hEq
              by_cases his : i < s
              · have hdvd : P u ∣ g i := by rw [hEq]; exact dvd_mul_left _ _
                exact S_min u (by omega) hdvd
              · have hr : i - s < t := by omega
                have hi_eq : i = s + (i - s) := by omega
                rw [hi_eq, ih_g (i - s) hr] at hEq
                have := Nat.eq_of_mul_eq_mul_right (P_pos u) hEq
                omega
            · intro n hn hact
              have hnA : n ∈ activeSet (s + t) := by
                classical
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (activeG_iff _ n hn).mpr hact⟩
              rw [hact_t, Finset.mem_singleton] at hnA
              subst hnA; exact dvd_mul_left _ _
            · intro n hn hexp
              have hnE : n ∈ expiringSet (s + t) := by
                classical
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (expiringG_iff _ n hn).mpr hexp⟩
              rw [hexp_t] at hnE; exact absurd hnE (Finset.notMem_empty _)
          have hle : g (s + t) ≤ (t + 1) * P u := g_min (s + t) _ hcand
          have hdvd : P u ∣ g (s + t) := by rw [← hM_t]; exact activeProd_dvd_g (s + t)
          obtain ⟨m, hm⟩ := hdvd
          have hm_pos : 0 < m := by
            have := g_pos (s + t); rw [hm] at this; exact Nat.pos_of_mul_pos_left this
          have hm_le : m ≤ t + 1 := by
            rw [hm, mul_comm] at hle
            exact Nat.le_of_mul_le_mul_right hle (P_pos u)
          have hm_ge : t + 1 ≤ m := by
            by_contra hlt_m
            have hr : m - 1 < t := by omega
            have hgr := ih_g (m - 1) hr
            have hEq : g (s + (m - 1)) = g (s + t) := by
              rw [hgr, hm, mul_comm]; congr 1; omega
            have := g_injective hEq; omega
          have hm_eq : m = t + 1 := by omega
          rw [hm, hm_eq, mul_comm]
      refine ⟨?_, ?_⟩
      · intro r hr
        by_cases hrt : r < t
        · exact ih_g r hrt
        · have : r = t := by omega
          subst this; exact hgt
      · intro _
        -- Show numStarted (s + (t + 1)) = u + 1
        apply le_antisymm
        · by_contra hgt_u
          have hs1 : S (u + 1) < s + (t + 1) :=
            (S_lt_iff_lt_numStarted (s + (t + 1)) (u + 1)).mpr (not_le.mp hgt_u)
          have hs_ge : s ≤ S (u + 1) := by
            by_contra hlt_s
            have := (S_lt_iff_lt_numStarted s (u + 1)).mp (not_le.mp hlt_s)
            omega
          let r := S (u + 1) - s
          have hr_le : r ≤ t := by omega
          have hsr : s + r = S (u + 1) := by omega
          have hgr : g (S (u + 1)) = (r + 1) * P u := by
            rw [← hsr]
            by_cases hrt : r < t
            · exact ih_g r hrt
            · have : r = t := by omega
              subst this; exact hgt
          have hdvd : P (u + 1) ∣ (r + 1) * P u := by rw [← hgr]; exact S_dvd (u + 1)
          rcases (P_prime (u + 1)).dvd_mul.mp hdvd with hd1 | hd2
          · have : P (u + 1) ≤ r + 1 := Nat.le_of_dvd (by omega) hd1
            omega
          · have : u + 1 = u := P_injective ((Nat.prime_dvd_prime_iff_eq (P_prime (u + 1)) (P_prime u)).mp hd2)
            omega
        · have : S u < s + (t + 1) := by omega
          have := (S_lt_iff_lt_numStarted (s + (t + 1)) u).mp this
          omega
  obtain ⟨hg_all, hnum_all⟩ := hmain K le_rfl
  have hact_of : ∀ t, 0 < t → t < g u → t ≤ K → activeSet (s + t) = {u} ∧ expiringSet (s + t) = ∅ := by
    intro t ht_pos ht_gu htK
    have hnt : numStarted (s + t) = u + 1 := (hmain t htK).2 ht_pos
    constructor
    · ext n; rw [mem_activeSet_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hsn, hlt⟩
        have hnu1 : n < u + 1 := by rw [← hnt]; exact (S_lt_iff_lt_numStarted (s + t) n).mp hsn
        by_cases hnu : n < u
        · have := hprev_exp n hnu; omega
        · omega
      · rintro rfl; rw [hSu]; omega
    · ext n; rw [mem_expiringSet_iff]; simp only [Finset.notMem_empty, iff_false]
      intro heq
      have hsn : S n < s + t := by have := g_pos n; omega
      have hnu1 : n < u + 1 := by rw [← hnt]; exact (S_lt_iff_lt_numStarted (s + t) n).mp hsn
      by_cases hnu : n < u
      · have := hprev_exp n hnu; omega
      · have : n = u := by omega
        subst this; rw [hSu] at heq; omega
  refine ⟨hg_all, fun t ht1 ht2 => ⟨(hact_of t ht1 (by omega) (by omega)).1,
    (hact_of t ht1 (by omega) (by omega)).2, (hmain t (by omega)).2 ht1⟩, ?_, hnum_all hK_pos, ?_, ?_⟩
  · intro t htK
    by_cases ht0 : t = 0
    · subst ht0; simp only [add_zero]
      rw [← hSu, runsAt_card_S, hSu, hact0]; simp
    · have hno : ∀ n, S n ≠ s + t := by
        intro n heq
        have hnt := (hmain t (by omega)).2 (by omega)
        have hnt1 := (hmain (t + 1) (by omega)).2 (by omega)
        have h1 : n < u + 1 := by rw [← hnt1]; exact (S_lt_iff_lt_numStarted _ n).mp (by omega)
        have h2 : ¬ n < u + 1 := by rw [← hnt]; intro h; have := (S_lt_iff_lt_numStarted _ n).mpr h; omega
        exact h2 h1
      rw [runsAt_eq_activeSet_of_not_start _ hno, (hact_of t (by omega) (by omega) (by omega)).1]
      simp
  · intro hKeq
    have hnK : numStarted (s + K) = u + 1 := hnum_all hK_pos
    constructor
    · ext n; rw [mem_activeSet_iff]; simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hsn, hlt⟩
      have hnu1 : n < u + 1 := by rw [← hnK]; exact (S_lt_iff_lt_numStarted (s + K) n).mp hsn
      by_cases hnu : n < u
      · have := hprev_exp n hnu; omega
      · have : n = u := by omega
        subst this; rw [hSu] at hlt; omega
    · ext n; rw [mem_expiringSet_iff, Finset.mem_singleton]
      constructor
      · intro heq
        have hsn : S n < s + K := by have := g_pos n; omega
        have hnu1 : n < u + 1 := by rw [← hnK]; exact (S_lt_iff_lt_numStarted (s + K) n).mp hsn
        by_cases hnu : n < u
        · have := hprev_exp n hnu; omega
        · omega
      · rintro rfl; rw [hSu, hKeq]
  · intro hKlt
    exact hact_of K hK_pos hKlt le_rfl

/-- 98-block certificate description for `0..1369`. -/
inductive Block
  | gap (v : ℕ)
  | run (L : ℕ)

def blocks98 : List Block :=
  [ .gap 1, .run 1, .run 2, .gap 4, .run 3, .run 6, .gap 8, .gap 9, .run 4, .gap 12,
    .run 5, .gap 16, .run 10, .gap 18, .run 15, .gap 20, .run 7, .gap 24, .gap 25, .gap 27,
    .run 14, .gap 30, .run 21, .gap 32, .gap 36, .run 28, .gap 40, .run 35, .run 42, .gap 45,
    .run 8, .gap 48, .gap 49, .gap 50, .run 9, .gap 54, .gap 55, .gap 56, .run 11, .gap 60,
    .run 22, .gap 63, .gap 64, .gap 66, .run 33, .gap 70, .run 44, .gap 72, .run 12, .gap 75,
    .gap 77, .gap 78, .run 13, .gap 80, .gap 81, .run 26, .gap 84, .gap 88, .run 39, .gap 90,
    .gap 91, .gap 96, .run 52, .gap 98, .gap 99, .gap 100, .run 65, .run 16, .gap 104, .gap 105,
    .run 17, .gap 108, .run 34, .gap 110, .gap 112, .run 51, .gap 117, .gap 120, .gap 121, .gap 125,
    .gap 126, .run 68, .gap 128, .gap 130, .run 85, .gap 132, .gap 135, .run 102, .run 119, .gap 140,
    .gap 143, .gap 144, .gap 147, .run 136, .gap 150, .run 153, .gap 154, .gap 156 ]

structure SimState where
  j : ℕ
  u : ℕ
  mask : ℕ
  expOpt : Option ℕ
  deriving DecidableEq

def checkGapPref (j v : ℕ) : Bool :=
  if j < 38 then v == a38.getD j 0 else true

def checkPrefixMatch (j L p : ℕ) : Bool :=
  if 38 ≤ j then true
  else (List.range L).all fun t => if j + t < 38 then (t + 1) * p == a38.getD (j + t) 0 else true

def stepBlock (st : SimState) : Block → Option SimState
  | .gap v =>
    if _ : st.u ≤ 36 ∧ 1 ≤ v ∧ v ≤ 156 then
      let pu := P39.getD st.u 0
      let expP := st.expOpt.map (fun e => P39.getD e 0)
      let em := expMask158 expP
      let lm := lowMask v
      let expOk := match expP with | none => true | some q => v % q != 0
      if v < pu && !(st.mask.testBit v) && expOk && (((st.mask ||| em) &&& lm) == lm) &&
          checkGapPref st.j v then
        some ⟨st.j + 1, st.u, st.mask ||| (1 <<< v), none⟩
      else none
    else none
  | .run L =>
    if _ : st.u < 36 ∧ st.u < st.j ∧ 1 ≤ L then
      let pu := P39.getD st.u 0
      let pu1 := P39.getD (st.u + 1) 0
      let expP := st.expOpt.map (fun e => P39.getD e 0)
      let em := expMask158 expP
      let lm := lowMask pu
      let lenOk := L == a38.getD st.u 0
      if L < pu1 && pu ≤ 157 && lenOk && !(st.mask.testBit pu) &&
          (((st.mask ||| em) &&& lm) == lm) &&
          checkPrefixMatch st.j L pu && checkRunBound12 st.j L pu then
        some ⟨st.j + L, st.u + 1, st.mask ||| runMask158 pu L, some st.u⟩
      else none
    else none

def runBlocks (st : SimState) : List Block → Option SimState
  | [] => some st
  | b :: bs => match stepBlock st b with
    | none => none
    | some st' => runBlocks st' bs

theorem check_blocks98 :
    runBlocks ⟨0, 0, 0, none⟩ blocks98 = some ⟨1370, 36, (1 <<< 157) - 2, none⟩ := by decide

def StepInv (st : SimState) : Prop :=
  numStarted st.j = st.u ∧
  activeSet st.j = ∅ ∧
  expiringSet st.j = (match st.expOpt with | none => ∅ | some e => {e}) ∧
  (∀ e, st.expOpt = some e → e < st.u) ∧
  (∀ y, 1 ≤ y → y ≤ 157 → (st.mask.testBit y = true ↔ ∃ i < st.j, g i = y)) ∧
  (∀ i < min st.j 38, g i = a38.getD i 0) ∧
  (∀ i < st.j, (runsAt i).card ≤ 2) ∧
  (∀ v, 37 ≤ v → v < st.j → v < 1532 → bound12 v (g v))

lemma stepInv_init : StepInv ⟨0, 0, 0, none⟩ := by
  dsimp only [StepInv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := numStarted_le 0; omega
  · ext n; simp [mem_activeSet_iff]
  · ext n; simp [mem_expiringSet_iff]; intro h; have := g_pos n; omega
  · intro e h; cases h
  · intro y _ _; simp
  · intro i hi; omega
  · intro i hi; omega
  · intro v _ hv _; omega

lemma g_eq_of_M1_check {j u mask v : ℕ} {expOpt : Option ℕ}
    (hact : activeSet j = ∅)
    (hexp : expiringSet j = match expOpt with | none => ∅ | some e => {e})
    (hexp_lt : ∀ e, expOpt = some e → e < u)
    (hu36 : u ≤ 36)
    (hmask : ∀ y, 1 ≤ y → y ≤ 157 → (mask.testBit y = true ↔ ∃ i < j, g i = y))
    (hv1 : 1 ≤ v) (hv157 : v ≤ 157)
    (hunused : mask.testBit v = false)
    (hexpOk : ∀ e, expOpt = some e → ¬ P e ∣ v)
    (hlow : ((mask ||| expMask158 (expOpt.map fun e => P39.getD e 0)) &&& lowMask v) = lowMask v) :
    g j = v := by
  have hgood : GoodNext j (fun i _ => g i) v := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i hi hEq
      dsimp only at hEq
      have ht : mask.testBit v = true := (hmask v hv1 hv157).mpr ⟨i, hi, hEq⟩
      rw [hunused] at ht; cases ht
    · intro n hn hactn
      have hnA : n ∈ activeSet j := by
        classical
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (activeG_iff j n hn).mpr hactn⟩
      rw [hact] at hnA; exact absurd hnA (Finset.notMem_empty _)
    · intro n hn hexpn
      have hnE : n ∈ expiringSet j := by
        classical
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (expiringG_iff j n hn).mpr hexpn⟩
      rw [hexp] at hnE
      cases hopt : expOpt with
      | none => rw [hopt] at hnE; exact absurd hnE (Finset.notMem_empty _)
      | some e =>
        rw [hopt, Finset.mem_singleton] at hnE
        subst hnE; exact hexpOk n hopt
  have hle : g j ≤ v := g_min j v hgood
  by_contra hne
  have hlt : g j < v := lt_of_le_of_ne hle hne
  have hgj1 : 1 ≤ g j := g_pos j
  have hgj157 : g j ≤ 157 := by omega
  have hbit_low : (lowMask v).testBit (g j) = true := (lowMask_testBit v (g j)).mpr ⟨hgj1, hlt⟩
  have hbit_or : (mask ||| expMask158 (expOpt.map fun e => P39.getD e 0)).testBit (g j) = true := by
    have h1 : (((mask ||| expMask158 (expOpt.map fun e => P39.getD e 0)) &&& lowMask v).testBit (g j)) = true := by
      rw [hlow]; exact hbit_low
    rw [Nat.testBit_land, Bool.and_eq_true] at h1
    exact h1.1
  rw [Nat.testBit_lor, Bool.or_eq_true] at hbit_or
  rcases hbit_or with hused | hdiv
  · obtain ⟨i, hi, hgi⟩ := (hmask (g j) hgj1 hgj157).mp hused
    exact g_ne_of_lt hi hgi
  · cases hopt : expOpt with
    | none =>
      rw [hopt] at hdiv; simp [expMask158] at hdiv
    | some e =>
      rw [hopt] at hdiv
      have he39 : e < 39 := by have := hexp_lt e hopt; omega
      have hPe : P e = P39.getD e 0 := P_eq_P39 he39
      have hqpos : 0 < P39.getD e 0 := by rw [← hPe]; exact P_pos e
      simp only [Option.map_some] at hdiv
      have hdvd : P e ∣ g j := by
        rw [hPe]; exact (expMask158_testBit_some hqpos hgj157).mp hdiv
      have heE : e ∈ expiringSet j := by rw [hexp, hopt]; simp
      have he_lt : e < j := by
        classical exact Finset.mem_range.mp (Finset.mem_filter.mp heE).1
      have hexpAt : ExpiringAt j (fun i _ => g i) e he_lt := by
        classical exact (expiringG_iff j e he_lt).mp (Finset.mem_filter.mp heE).2
      exact (g_good j).2.2.2 e he_lt hexpAt hdvd

lemma stepBlock_sound {st st' : SimState} {b : Block}
    (hinv : StepInv st) (hstep : stepBlock st b = some st') : StepInv st' := by
  obtain ⟨hnum, hact, hexp, hexp_lt, hmask, hpref, hcard, hbound⟩ := hinv
  have hprev_exp : ∀ n < st.u, S n + g n ≤ st.j := by
    intro n hnu
    have hsn : S n < st.j := (S_lt_iff_lt_numStarted st.j n).mpr (by omega)
    by_contra hgt
    have : n ∈ activeSet st.j := (mem_activeSet_iff st.j n).mpr ⟨hsn, by omega⟩
    rw [hact] at this; exact Finset.notMem_empty n this
  cases b with
  | gap v =>
    dsimp only [stepBlock] at hstep
    split_ifs at hstep with h1 h2
    · cases hstep
      dsimp only [StepInv]
      obtain ⟨hu36, hv1, hv156⟩ := h1
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h2
      obtain ⟨⟨⟨⟨hv_lt, hunused⟩, hexpOk⟩, hlow⟩, hprefOk⟩ := h2
      have hPu : P st.u = P39.getD st.u 0 := P_eq_P39 (by omega)
      have hgj : g st.j = v := by
        apply g_eq_of_M1_check hact hexp hexp_lt (by omega) hmask hv1 (by omega) hunused ?_ hlow
        intro e he hdvd
        have he39 : e < 39 := by have := hexp_lt e he; omega
        have hPe : P e = P39.getD e 0 := P_eq_P39 he39
        rw [he] at hexpOk
        simp only [Option.map_some, bne_iff_ne, ne_eq] at hexpOk
        rw [hPe] at hdvd
        exact hexpOk (Nat.mod_eq_zero_of_dvd hdvd)
      -- Since v < P st.u, no new prime starts at st.j
      have hno_new : ∀ n, S n ≠ st.j := by
        intro n hEq
        have hge : st.u ≤ n := by
          by_contra hlt
          have := (S_lt_iff_lt_numStarted st.j n).mpr (by omega); omega
        have hPn : P st.u ≤ P n := P_strictMono.monotone hge
        have hdvd : P n ∣ v := by rw [← hgj, ← hEq]; exact S_dvd n
        have hle : P n ≤ v := Nat.le_of_dvd (by omega) hdvd
        omega
      have hnum' : numStarted (st.j + 1) = st.u := by
        apply le_antisymm
        · by_contra hgt
          have hs : S st.u < st.j + 1 := (S_lt_iff_lt_numStarted _ _).mpr (not_le.mp hgt)
          have hge : st.j ≤ S st.u := by
            by_contra hlt
            have := (S_lt_iff_lt_numStarted st.j st.u).mp (not_le.mp hlt); omega
          exact hno_new st.u (by omega)
        · by_contra hlt
          have := (S_lt_iff_lt_numStarted st.j (numStarted (st.j + 1))).mpr (by omega)
          have := (S_lt_iff_lt_numStarted (st.j + 1) (numStarted (st.j + 1))).mp (by omega)
          omega
      have hact' : activeSet (st.j + 1) = ∅ := by
        ext n; rw [mem_activeSet_iff]; simp only [Finset.notMem_empty, iff_false]
        rintro ⟨hsn, hlt⟩
        have hnu : n < st.u := by rw [← hnum']; exact (S_lt_iff_lt_numStarted _ n).mp hsn
        have := hprev_exp n hnu; omega
      have hexp' : expiringSet (st.j + 1) = ∅ := by
        ext n; rw [mem_expiringSet_iff]; simp only [Finset.notMem_empty, iff_false]
        intro heq
        have hsn : S n < st.j + 1 := by have := g_pos n; omega
        have hnu : n < st.u := by rw [← hnum']; exact (S_lt_iff_lt_numStarted _ n).mp hsn
        have := hprev_exp n hnu; omega
      refine ⟨hnum', hact', hexp', (fun _ h => by cases h), ?_, ?_, ?_, ?_⟩
      · intro y hy1 hy157
        rw [Nat.testBit_lor, Bool.or_eq_true, hmask y hy1 hy157]
        have hsh : (1 <<< v).testBit y = true ↔ y = v := by
          simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
          exact eq_comm
        rw [hsh]
        constructor
        · rintro (⟨i, hi, hgi⟩ | rfl)
          · exact ⟨i, by omega, hgi⟩
          · exact ⟨st.j, Nat.lt_succ_self _, hgj⟩
        · rintro ⟨i, hi, hgi⟩
          by_cases hij : i < st.j
          · exact Or.inl ⟨i, hij, hgi⟩
          · have : i = st.j := by omega
            subst this; right; rw [← hgi, hgj]
      · intro i hi
        by_cases hij : i < st.j
        · exact hpref i (by omega)
        · have : i = st.j := by omega
          subst this
          have hj38 : st.j < 38 := by omega
          unfold checkGapPref at hprefOk
          simp only [if_pos hj38, beq_iff_eq] at hprefOk
          rw [hgj, hprefOk]
      · intro i hi
        by_cases hij : i < st.j
        · exact hcard i hij
        · have : i = st.j := by omega
          subst this
          rw [runsAt_eq_activeSet_of_not_start st.j hno_new, hact]; simp
      · intro w hw1 hw2 hw3
        by_cases hwj : w < st.j
        · exact hbound w hw1 hwj hw3
        · have : w = st.j := by omega
          subst this; rw [hgj]
          unfold bound12
          refine ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega,
            fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega,
            fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega,
            fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
  | run L =>
    dsimp only [stepBlock] at hstep
    split_ifs at hstep with h1 h2
    · cases hstep
      dsimp only [StepInv]
      obtain ⟨hu36, huj, hL1⟩ := h1
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h2
      obtain ⟨⟨⟨⟨⟨⟨hL_lt, hpu157⟩, hlenOk⟩, hunused⟩, hlow⟩, hpm⟩, hrb⟩ := h2
      have hPu : P st.u = P39.getD st.u 0 := P_eq_P39 (by omega)
      have hPu1 : P (st.u + 1) = P39.getD (st.u + 1) 0 := P_eq_P39 (by omega)
      have hgu_eq : g st.u = L := by
        rw [hpref st.u (by omega), hlenOk]
      have hgj : g st.j = P st.u := by
        rw [hPu]
        apply g_eq_of_M1_check hact hexp hexp_lt (by omega) hmask
          (by rw [← hPu]; exact P_pos st.u) hpu157 hunused ?_ hlow
        intro e he hdvd
        have he_lt : e < st.u := hexp_lt e he
        rw [← hPu] at hdvd
        have : e = st.u := P_injective ((Nat.prime_dvd_prime_iff_eq (P_prime e) (P_prime st.u)).mp hdvd)
        omega
      have hSu : S st.u = st.j := by
        have hge : st.j ≤ S st.u := by
          by_contra hlt
          have := (S_lt_iff_lt_numStarted st.j st.u).mp (not_le.mp hlt); omega
        have hle : S st.u ≤ st.j := Nat.find_min' (exists_prime_hit st.u) (by rw [hgj])
        omega
      have hrun := single_run_prefix (K := L) hact hnum hSu (by omega) (by omega) (by rw [hPu1]; exact hL_lt)
      obtain ⟨hg_run, _, hcard_run, hnum_end, hact_exp_end, _⟩ := hrun
      obtain ⟨hact', hexp'⟩ := hact_exp_end hgu_eq.symm
      refine ⟨hnum_end, hact', hexp', fun e he => by cases he; omega, ?_, ?_, ?_, ?_⟩
      · intro y hy1 hy157
        rw [Nat.testBit_lor, Bool.or_eq_true, hmask y hy1 hy157,
          runMask158_testBit (by rw [← hPu]; exact P_pos st.u) hy1 hy157]
        constructor
        · rintro (⟨i, hi, hgi⟩ | ⟨t, htL, rfl⟩)
          · exact ⟨i, by omega, hgi⟩
          · exact ⟨st.j + t, by omega, by rw [hg_run t htL, hPu]⟩
        · rintro ⟨i, hi, hgi⟩
          by_cases hij : i < st.j
          · exact Or.inl ⟨i, hij, hgi⟩
          · right
            refine ⟨i - st.j, by omega, ?_⟩
            have hi_eq : i = st.j + (i - st.j) := by omega
            rw [hi_eq, hg_run (i - st.j) (by omega), hPu] at hgi
            exact hgi.symm
      · intro i hi
        by_cases hij : i < st.j
        · exact hpref i (by omega)
        · have hj38 : ¬ 38 ≤ st.j := by omega
          unfold checkPrefixMatch at hpm
          simp only [if_neg hj38, List.all_eq_true, List.mem_range] at hpm
          have htL : i - st.j < L := by omega
          have h1' := hpm (i - st.j) htL
          have hi_eq : st.j + (i - st.j) = i := by omega
          rw [hi_eq, if_pos (by omega), beq_iff_eq] at h1'
          have hgi := hg_run (i - st.j) htL
          rw [hi_eq, hPu] at hgi
          rw [hgi, h1']
      · intro i hi
        by_cases hij : i < st.j
        · exact hcard i hij
        · have hi_eq : i = st.j + (i - st.j) := by omega
          rw [hi_eq]
          have := hcard_run (i - st.j) (by omega)
          omega
      · intro w hw1 hw2 hw3
        by_cases hwj : w < st.j
        · exact hbound w hw1 hwj hw3
        · have hw_eq : w = st.j + (w - st.j) := by omega
          have htL : w - st.j < L := by omega
          rw [hw_eq, hg_run (w - st.j) htL, hPu]
          exact checkRunBound12_sound hrb htL (by omega)

lemma runBlocks_sound {st st' : SimState} {bs : List Block}
    (hinv : StepInv st) (hrun : runBlocks st bs = some st') : StepInv st' := by
  induction bs generalizing st with
  | nil =>
    simp [runBlocks] at hrun; subst hrun; exact hinv
  | cons b bs ih =>
    unfold runBlocks at hrun
    cases hst : stepBlock st b with
    | none => rw [hst] at hrun; cases hrun
    | some st1 =>
      rw [hst] at hrun
      exact ih (stepBlock_sound hinv hst) hrun

lemma state_at_1370 : StepInv ⟨1370, 36, (1 <<< 157) - 2, none⟩ :=
  runBlocks_sound stepInv_init check_blocks98

/-- Exact analysis of `1370 .. 1539`: completes the prefix certificate! -/
lemma prefix_1540_summary :
    (∀ i < 1540, (runsAt i).card ≤ 2) ∧
    (∀ n < 37, S n + g n ≤ 1540) ∧
    (∀ v, 37 ≤ v → v < 1532 → 10 * g v + 50 ≤ 21 * (P (v + 1) - 1)) ∧
    g 1535 = 102364 ∧ g 1536 = 127955 ∧ g 1537 = 153546 ∧ g 1538 = 179137 ∧ g 1539 = 204728 := by
  obtain ⟨hnum, hact, hexp, _, hmask, hpref, hcard, hbound⟩ := state_at_1370
  dsimp only at hnum hact hexp hmask hpref hcard hbound
  have hP36 : P 36 = 157 := by rw [P_eq_P39 (by omega)]; decide
  have hP37 : P 37 = 163 := by rw [P_eq_P39 (by omega)]; decide
  have hP38 : P 38 = 167 := by rw [P_eq_P39 (by omega)]; decide
  have hg36 : g 36 = 170 := by rw [hpref 36 (by omega)]; decide
  have hg37 : g 37 = 18 := by rw [hpref 37 (by omega)]; decide
  have hprev_exp36 : ∀ n < 36, S n + g n ≤ 1370 := by
    intro n hn
    have hsn : S n < 1370 := (S_lt_iff_lt_numStarted 1370 n).mpr (by omega)
    by_contra hgt
    have : n ∈ activeSet 1370 := (mem_activeSet_iff 1370 n).mpr ⟨hsn, by omega⟩
    rw [hact] at this; exact Finset.notMem_empty n this
  -- Step 1: g 1370 = 157 and S 36 = 1370
  have hmask_eq : (1 <<< 157) - 2 = lowMask 157 := by decide
  have hbit157 : (((1 <<< 157) - 2 : ℕ)).testBit 157 = false := by decide
  have hg1370 : g 1370 = 157 := by
    have hlow : ((((1 <<< 157) - 2 : ℕ) ||| expMask158 none) &&& lowMask 157) = lowMask 157 := by decide
    have hgood : GoodNext 1370 (fun i _ => g i) 157 := by
      refine ⟨by norm_num, ?_, ?_, ?_⟩
      · intro i hi hEq
        dsimp only at hEq
        have ht := (hmask 157 (by norm_num) (by norm_num)).mpr ⟨i, hi, hEq⟩
        rw [hbit157] at ht; cases ht
      · intro n hn hactn
        have hnA : n ∈ activeSet 1370 := by
          classical
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (activeG_iff 1370 n hn).mpr hactn⟩
        rw [hact] at hnA; exact absurd hnA (Finset.notMem_empty _)
      · intro n hn hexpn
        have hnE : n ∈ expiringSet 1370 := by
          classical
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (expiringG_iff 1370 n hn).mpr hexpn⟩
        rw [hexp] at hnE; exact absurd hnE (Finset.notMem_empty _)
    have hle := g_min 1370 157 hgood
    by_contra hne
    have hlt : g 1370 < 157 := lt_of_le_of_ne hle hne
    have hpos := g_pos 1370
    have hbit : (((1 <<< 157) - 2 : ℕ)).testBit (g 1370) = true := by
      rw [hmask_eq, lowMask_testBit]; omega
    obtain ⟨i, hi, hgi⟩ := (hmask (g 1370) hpos (by omega)).mp hbit
    exact g_ne_of_lt hi hgi
  have hS36 : S 36 = 1370 := by
    have hge : 1370 ≤ S 36 := by
      by_contra hlt
      have := (S_lt_iff_lt_numStarted 1370 36).mp (not_le.mp hlt); omega
    have hle : S 36 ≤ 1370 := Nat.find_min' (exists_prime_hit 36) (by rw [hP36, hg1370])
    omega
  -- Step 2: Run 36 for first 162 steps (1370 .. 1531) via single_run_partial
  have hrun36 := single_run_prefix (s := 1370) (u := 36) (K := 162)
    hact hnum hS36 (by norm_num) (by omega) (by rw [hP37]; omega)
  obtain ⟨hg_1370, _, hcard_1370, hnum_1532_raw, _, hact_exp_1532⟩ := hrun36
  have hnum_1532 : numStarted 1532 = 37 := by simpa using hnum_1532_raw
  obtain ⟨hact_1532, hexp_1532⟩ := hact_exp_1532 (by omega)
  -- Step 3: At j = 1532, g 1532 = 163 * 157 = 25591 and S 37 = 1532
  have hg1532 : g 1532 = 25591 := by
    have hM : activeProd 1532 = 157 := by unfold activeProd; rw [hact_1532]; simp [hP36]
    have hle : g 1532 ≤ 25591 := by
      have := g_le_activeProd_mul_nextP 1532
      rw [hM, hnum_1532, hP37] at this; exact this
    have hdvd : 157 ∣ g 1532 := by rw [← hM]; exact activeProd_dvd_g 1532
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 0 < m := by
      have := g_pos 1532; rw [hm] at this; exact Nat.pos_of_mul_pos_left this
    have hm_le : m ≤ 163 := by omega
    have hm_ge : 163 ≤ m := by
      by_contra hlt
      have hr : m - 1 < 162 := by omega
      have hgr := hg_1370 (m - 1) hr
      rw [hP36] at hgr
      have hEq : g (1370 + (m - 1)) = g 1532 := by
        rw [hgr, hm]; ring_nf; omega
      have := g_injective hEq; omega
    omega
  have hS37 : S 37 = 1532 := by
    have hge : 1532 ≤ S 37 := by
      by_contra hlt
      have := (S_lt_iff_lt_numStarted 1532 37).mp (not_le.mp hlt); omega
    have hle : S 37 ≤ 1532 := Nat.find_min' (exists_prime_hit 37) (by rw [hP37, hg1532]; decide)
    omega
  -- Step 4: Double run for r = 0..7 (j = 1532..1539): g (1532 + r) = (r + 1) * 25591
  have hdouble : ∀ r ≤ 8,
      (∀ t < r, g (1532 + t) = (t + 1) * 25591) ∧
      (0 < r → numStarted (1532 + r) = 38) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨fun _ ht => by omega, fun h => by omega⟩
    | succ r ih =>
      intro hr8
      obtain ⟨ih_g, ih_num⟩ := ih (by omega)
      have hgr : g (1532 + r) = (r + 1) * 25591 := by
        by_cases hr0 : r = 0
        · subst hr0; simpa using hg1532
        · have hnr : numStarted (1532 + r) = 38 := ih_num (by omega)
          have hact_r : activeSet (1532 + r) = {36, 37} := by
            ext n; rw [mem_activeSet_iff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hsn, hlt⟩
              have hn38 : n < 38 := by rw [← hnr]; exact (S_lt_iff_lt_numStarted _ n).mp hsn
              by_cases hn36 : n < 36
              · have := hprev_exp36 n hn36; omega
              · omega
            · rintro (rfl | rfl)
              · rw [hS36, hg36]; omega
              · rw [hS37, hg37]; omega
          have hexp_r : expiringSet (1532 + r) = ∅ := by
            ext n; rw [mem_expiringSet_iff]; simp only [Finset.notMem_empty, iff_false]
            intro heq
            have hsn : S n < 1532 + r := by have := g_pos n; omega
            have hn38 : n < 38 := by rw [← hnr]; exact (S_lt_iff_lt_numStarted _ n).mp hsn
            by_cases hn36 : n < 36
            · have := hprev_exp36 n hn36; omega
            · by_cases h36 : n = 36
              · subst h36; rw [hS36, hg36] at heq; omega
              · have : n = 37 := by omega
                subst this; rw [hS37, hg37] at heq; omega
          have hM_r : activeProd (1532 + r) = 25591 := by
            unfold activeProd
            rw [hact_r, Finset.prod_pair (by omega : (36 : ℕ) ≠ 37), hP36, hP37]
            norm_num
          have hcand : GoodNext (1532 + r) (fun i _ => g i) ((r + 1) * 25591) := by
            refine ⟨by omega, ?_, ?_, ?_⟩
            · intro i hi hEq
              dsimp only at hEq
              by_cases hi32 : i < 1532
              · have hdvd : P 37 ∣ g i := by
                  rw [hEq, hP37]; exact ⟨(r + 1) * 157, by ring⟩
                exact S_min 37 (by omega) hdvd
              · have ht : i - 1532 < r := by omega
                have hi_eq : i = 1532 + (i - 1532) := by omega
                rw [hi_eq, ih_g (i - 1532) ht] at hEq
                omega
            · intro n hn hactn
              have hnA : n ∈ activeSet (1532 + r) := by
                classical
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (activeG_iff _ n hn).mpr hactn⟩
              rw [hact_r, Finset.mem_insert, Finset.mem_singleton] at hnA
              rcases hnA with rfl | rfl
              · rw [hP36]; exact ⟨(r + 1) * 163, by ring⟩
              · rw [hP37]; exact ⟨(r + 1) * 157, by ring⟩
            · intro n hn hexpn
              have hnE : n ∈ expiringSet (1532 + r) := by
                classical
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (expiringG_iff _ n hn).mpr hexpn⟩
              rw [hexp_r] at hnE; exact absurd hnE (Finset.notMem_empty _)
          have hle := g_min (1532 + r) _ hcand
          have hdvd : 25591 ∣ g (1532 + r) := by rw [← hM_r]; exact activeProd_dvd_g (1532 + r)
          obtain ⟨m, hm⟩ := hdvd
          have hm_pos : 0 < m := by
            have := g_pos (1532 + r); rw [hm] at this; exact Nat.pos_of_mul_pos_left this
          have hm_ge : r + 1 ≤ m := by
            by_contra hlt
            have ht : m - 1 < r := by omega
            have hgt := ih_g (m - 1) ht
            have hEq : g (1532 + (m - 1)) = g (1532 + r) := by
              rw [hgt, hm]; ring_nf; omega
            have := g_injective hEq; omega
          omega
      refine ⟨?_, ?_⟩
      · intro t ht
        by_cases htr : t < r
        · exact ih_g t htr
        · have : t = r := by omega
          subst this; exact hgr
      · intro _
        apply le_antisymm
        · by_contra hgt
          have hs38 : S 38 < 1532 + (r + 1) :=
            (S_lt_iff_lt_numStarted _ 38).mpr (not_le.mp hgt)
          have hs_ge : 1532 ≤ S 38 := by
            by_contra hlt
            have := (S_lt_iff_lt_numStarted 1532 38).mp (not_le.mp hlt); omega
          let t := S 38 - 1532
          have ht_eq : 1532 + t = S 38 := by omega
          have hgt_v : g (S 38) = (t + 1) * 25591 := by
            rw [← ht_eq]
            by_cases htr : t < r
            · exact ih_g t htr
            · have : t = r := by omega
              subst this; exact hgr
          have hdvd : 167 ∣ (t + 1) * (157 * 163) := by
            rw [← hP38]
            have : (t + 1) * (157 * 163) = g (S 38) := by rw [hgt_v]
            rw [this]; exact S_dvd 38
          have hp167 : (167 : ℕ).Prime := by rw [← hP38]; exact P_prime 38
          rcases hp167.dvd_mul.mp hdvd with hd1 | hd2
          · have : 167 ≤ t + 1 := Nat.le_of_dvd (by omega) hd1
            omega
          · exact absurd hd2 (by decide)
        · have : S 37 < 1532 + (r + 1) := by omega
          have := (S_lt_iff_lt_numStarted _ 37).mp this
          omega
  obtain ⟨hg_dbl, hnum_dbl⟩ := hdouble 8 le_rfl
  -- Now assemble all 8 conjuncts of prefix_1540_summary!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h1 : i < 1370
    · exact hcard i h1
    · by_cases h2 : i < 1532
      · have hi_eq : i = 1370 + (i - 1370) := by omega
        rw [hi_eq]; have := hcard_1370 (i - 1370) (by omega); omega
      · -- 1532 ≤ i < 1540: every n ∈ runsAt i has S n ≤ i < 1540, so n < numStarted 1540 = 38, and n < 36 already expired!
        have hsub : runsAt i ⊆ {36, 37} := by
          intro n hn
          rw [mem_runsAt_iff, inFirstRun_g_iff] at hn
          rw [Finset.mem_insert, Finset.mem_singleton]
          have hn38 : n < 38 := by
            have := hnum_dbl (by norm_num : 0 < 8)
            rw [show 1532 + 8 = 1540 by norm_num] at this
            rw [← this]; exact (S_lt_iff_lt_numStarted 1540 n).mp (by omega)
          by_cases hn36 : n < 36
          · have := hprev_exp36 n hn36; omega
          · omega
        calc (runsAt i).card ≤ ({36, 37} : Finset ℕ).card := Finset.card_le_card hsub
          _ ≤ 2 := by decide
  · intro n hn
    by_cases hn36 : n < 36
    · have := hprev_exp36 n hn36; omega
    · have : n = 36 := by omega
      subst this; rw [hS36, hg36]
  · intro v hv1 hv2
    by_cases hv1370 : v < 1370
    · exact bound12_implies_P hv1 hv2 (hbound v hv1 hv1370 hv2)
    · have ht : v - 1370 < 162 := by omega
      have hv_eq : v = 1370 + (v - 1370) := by omega
      have hgv : g v = (v - 1370 + 1) * 157 := by
        have h1 := hg_1370 (v - 1370) ht
        rw [← hv_eq, hP36] at h1
        exact h1
      have hc := P_checkpoints
      have hm := P_strictMono.monotone
      rw [hgv]
      by_cases hv1519 : v < 1519
      · have := hm (show 1351 ≤ v + 1 by omega); omega
      · have := hm (show 1520 ≤ v + 1 by omega); omega
  · simpa using hg_dbl 3 (by norm_num)
  · simpa using hg_dbl 4 (by norm_num)
  · simpa using hg_dbl 5 (by norm_num)
  · simpa using hg_dbl 6 (by norm_num)
  · simpa using hg_dbl 7 (by norm_num)

end PrefixCert

/-! ### Module E: Telescoping `d ≤ 4`, 5-run seed, pigeonhole, amplification, `OMA.solution` -/

section Amplification

/-- Extract 4 sorted elements from any Finset of cardinality 4. -/
lemma finset_card_four_sorted (s : Finset ℕ) (hs : s.card = 4) :
    ∃ v₁ v₂ v₃ v₄ : ℕ, v₁ < v₂ ∧ v₂ < v₃ ∧ v₃ < v₄ ∧
      v₁ ∈ s ∧ v₂ ∈ s ∧ v₃ ∈ s ∧ v₄ ∈ s := by
  let l := s.sort (· ≤ ·)
  have hlen : l.length = 4 := by rw [Finset.length_sort, hs]
  have hnd : l.Nodup := Finset.sort_nodup _ _
  have hst : l.Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  match hl : l with
  | [v₁, v₂, v₃, v₄] =>
    have hmem : ∀ x, x ∈ l ↔ x ∈ s := fun x => Finset.mem_sort _
    rw [hl] at hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.nodup_cons, not_or] at hnd hst
    refine ⟨v₁, v₂, v₃, v₄,
      lt_of_le_of_ne hst.1.1 hnd.1.1,
      lt_of_le_of_ne hst.2.1.1 hnd.2.1.1,
      lt_of_le_of_ne hst.2.2.1 hnd.2.2.1,
      (hmem v₁).mp (by simp), (hmem v₂).mp (by simp),
      (hmem v₃).mp (by simp), (hmem v₄).mp (by simp)⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen

lemma runsAt_le_four_before_1536 : ∀ j < S 1536, (runsAt j).card ≤ 4 := by
  by_contra hbad
  push Not at hbad
  classical
  let t := Nat.find hbad
  have ht_spec := Nat.find_spec hbad
  have ht_lt : t < S 1536 := ht_spec.1
  have ht_gt : 4 < (runsAt t).card := ht_spec.2
  have ht_min : ∀ j < t, (runsAt j).card ≤ 4 := by
    intro j hj
    by_contra hgt
    exact Nat.find_min hbad hj ⟨lt_trans hj ht_lt, not_le.mp hgt⟩
  have hpref := prefix_1540_summary
  have ht_ge1540 : 1540 ≤ t := by
    by_contra hlt
    have := hpref.1 t (not_le.mp hlt); omega
  have ht_pos : 0 < t := by omega
  have ht_prev : (runsAt (t - 1)).card ≤ 4 := ht_min (t - 1) (by omega)
  have ht_card : (runsAt t).card = 5 := by
    have hstep := runsAt_card_le_succ (t - 1)
    rw [show t - 1 + 1 = t by omega] at hstep
    omega
  -- t must be S u for some u < 1536
  have hex_u : ∃ u, S u = t := by
    by_contra hno
    push Not at hno
    have h1 := runsAt_eq_activeSet_of_not_start t hno
    have h2 := runsAt_card_step (t - 1)
    rw [show t - 1 + 1 = t by omega] at h2
    rw [h1] at ht_card
    omega
  obtain ⟨u, hu⟩ := hex_u
  have hu_lt : u < 1536 := S_strictMono.lt_iff_lt.mp (by omega)
  have hact_card : (activeSet (S u)).card = 4 := by
    have h1 := runsAt_card_S u
    rw [← hu] at ht_card
    omega
  obtain ⟨v₁, v₂, v₃, v₄, h12, h23, h34, hv1A, hv2A, hv3A, hv4A⟩ :=
    finset_card_four_sorted (activeSet (S u)) hact_card
  have hv1_m := (mem_activeSet_iff (S u) v₁).mp hv1A
  have hv2_m := (mem_activeSet_iff (S u) v₂).mp hv2A
  have hv3_m := (mem_activeSet_iff (S u) v₃).mp hv3A
  have hv4_m := (mem_activeSet_iff (S u) v₄).mp hv4A
  have hv4u : v₄ < u := S_strictMono.lt_iff_lt.mp hv4_m.1
  have hv1_ge37 : 37 ≤ v₁ := by
    by_contra hlt
    have := hpref.2.1 v₁ (not_le.mp hlt)
    omega
  have hv1_lt1532 : v₁ < 1532 := by omega
  -- Membership of earlier runs in activeSet at S v₄, S v₃, S v₂
  have hs12 : S v₁ < S v₂ := S_strictMono h12
  have hs23 : S v₂ < S v₃ := S_strictMono h23
  have hs34 : S v₃ < S v₄ := S_strictMono h34
  have hs4u : S v₄ < S u := S_strictMono hv4u
  have hv1_at_v2 : v₁ ∈ activeSet (S v₂) := (mem_activeSet_iff _ _).mpr ⟨hs12, by omega⟩
  have hv1_at_v3 : v₁ ∈ activeSet (S v₃) := (mem_activeSet_iff _ _).mpr ⟨by omega, by omega⟩
  have hv2_at_v3 : v₂ ∈ activeSet (S v₃) := (mem_activeSet_iff _ _).mpr ⟨hs23, by omega⟩
  have hv1_at_v4 : v₁ ∈ activeSet (S v₄) := (mem_activeSet_iff _ _).mpr ⟨by omega, by omega⟩
  have hv2_at_v4 : v₂ ∈ activeSet (S v₄) := (mem_activeSet_iff _ _).mpr ⟨by omega, by omega⟩
  have hv3_at_v4 : v₃ ∈ activeSet (S v₄) := (mem_activeSet_iff _ _).mpr ⟨hs34, by omega⟩
  -- Bound expiringSet cardinalities at S u, S v₄, S v₃, S v₂ using runsAt_card_step
  have hexp_u : (expiringSet (S u)).card = 0 := by
    have hstep := runsAt_card_step (S u - 1)
    have hpos : 0 < S u := by have := lt_S u; omega
    rw [show S u - 1 + 1 = S u by omega] at hstep
    have hprev' : (runsAt (S u - 1)).card ≤ 4 := ht_min (S u - 1) (by omega)
    omega
  have hexp_v4 : (expiringSet (S v₄)).card ≤ 1 := by
    have hsub : ({v₁, v₂, v₃} : Finset ℕ) ⊆ activeSet (S v₄) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : 3 ≤ (activeSet (S v₄)).card := by
      have h3 : ({v₁, v₂, v₃} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp <;> omega
      linarith [Finset.card_le_card hsub]
    have hstep := runsAt_card_step (S v₄ - 1)
    have hpos : 0 < S v₄ := by have := lt_S v₄; omega
    rw [show S v₄ - 1 + 1 = S v₄ by omega] at hstep
    have hprev' : (runsAt (S v₄ - 1)).card ≤ 4 := ht_min (S v₄ - 1) (by omega)
    omega
  have hexp_v3 : (expiringSet (S v₃)).card ≤ 2 := by
    have hsub : ({v₁, v₂} : Finset ℕ) ⊆ activeSet (S v₃) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : 2 ≤ (activeSet (S v₃)).card := by
      have h2 : ({v₁, v₂} : Finset ℕ).card = 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp; omega
      linarith [Finset.card_le_card hsub]
    have hstep := runsAt_card_step (S v₃ - 1)
    have hpos : 0 < S v₃ := by have := lt_S v₃; omega
    rw [show S v₃ - 1 + 1 = S v₃ by omega] at hstep
    have hprev' : (runsAt (S v₃ - 1)).card ≤ 4 := ht_min (S v₃ - 1) (by omega)
    omega
  have hexp_v2 : (expiringSet (S v₂)).card ≤ 3 := by
    have hcard1 : 1 ≤ (activeSet (S v₂)).card := Finset.card_pos.mpr ⟨v₁, hv1_at_v2⟩
    have hstep := runsAt_card_step (S v₂ - 1)
    have hpos : 0 < S v₂ := by have := lt_S v₂; omega
    rw [show S v₂ - 1 + 1 = S v₂ by omega] at hstep
    have hprev' : (runsAt (S v₂ - 1)).card ≤ 4 := ht_min (S v₂ - 1) (by omega)
    omega
  -- Apply S_sub_ge_coprime and coprimeSet_card_le3 at all 4 steps!
  have himg_card : ∀ j, ((expiringSet j).image P).card = (expiringSet j).card :=
    fun j => Finset.card_image_of_injective _ P_injective
  have himg_prime : ∀ j, ∀ q ∈ (expiringSet j).image P, q.Prime := by
    intro j q hq; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq; exact P_prime k
  have hc0 : P u - 1 ≤ S u - S v₄ := by
    have h1 := (coprimeSet_card_le3 (P u - 1) _ (himg_prime (S u))).1 (by rw [himg_card]; exact hexp_u)
    have h2 := S_sub_ge_coprime u v₄ hv4A
    omega
  have hc1 : P v₄ - 1 ≤ 2 * (S v₄ - S v₃) := by
    have h1 := (coprimeSet_card_le3 (P v₄ - 1) _ (himg_prime (S v₄))).2.1 (by rw [himg_card]; exact hexp_v4)
    have h2 := S_sub_ge_coprime v₄ v₃ hv3_at_v4
    omega
  have hc2 : P v₃ - 1 ≤ 3 * (S v₃ - S v₂ + 1) := by
    have h1 := (coprimeSet_card_le3 (P v₃ - 1) _ (himg_prime (S v₃))).2.2.1 (by rw [himg_card]; exact hexp_v3)
    have h2 := S_sub_ge_coprime v₃ v₂ hv2_at_v3
    omega
  have hc3 : 4 * (P v₂ - 1) ≤ 15 * (S v₂ - S v₁ + 3) := by
    have h1 := (coprimeSet_card_le3 (P v₂ - 1) _ (himg_prime (S v₂))).2.2.2 (by rw [himg_card]; exact hexp_v2)
    have h2 := S_sub_ge_coprime v₂ v₁ hv1_at_v2
    omega
  have hP1 : P (v₁ + 1) ≤ P v₂ := P_strictMono.monotone (by omega)
  have hP2 : P (v₁ + 1) ≤ P v₃ := P_strictMono.monotone (by omega)
  have hP3 : P (v₁ + 1) ≤ P v₄ := P_strictMono.monotone (by omega)
  have hP4 : P (v₁ + 1) ≤ P u := P_strictMono.monotone (by omega)
  have hbound_v1 : 10 * g v₁ + 50 ≤ 21 * (P (v₁ + 1) - 1) :=
    hpref.2.2.1 v₁ hv1_ge37 hv1_lt1532
  omega

/-- Five runs `1535..1539` stay simultaneously active for at least `11903` consecutive steps from `S 1539`. -/
lemma five_runs_at_S1539 :
    S 1539 ≤ 39777000 ∧
    ∀ r < 11903, ∀ w ∈ Finset.Icc 1535 1539, w ∈ runsAt (S 1539 + r) := by
  have hpref := prefix_1540_summary
  have hP_chk := P_checkpoints
  have hP1539 : P 1539 ≤ 12923 := hP_chk.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hS1539_ub : S 1539 ≤ 39777000 := by
    have h1 := S_le_global 1539
    have h2 : 2 * 1539 * P 1539 ≤ 2 * 1539 * 12923 := Nat.mul_le_mul_left _ hP1539
    omega
  -- At S 1535, at most 3 other runs are active
  have hact1535 : (activeSet (S 1535)).card ≤ 3 := by
    have h1 := runsAt_le_four_before_1536 (S 1535) (S_strictMono (by norm_num : 1535 < 1536))
    rw [runsAt_card_S] at h1; omega
  -- Helper: any run expiring in (S 1535, b) with b ≤ S 1535 + 102364 and b ≤ S 1539 must be in activeSet (S 1535)!
  have hexp_sub : ∀ a b, S 1535 ≤ a → b ≤ S 1539 → b ≤ S 1535 + 102364 →
      expInInterval a b ⊆ activeSet (S 1535) := by
    intro a b ha hb1 hb2 w hw
    classical
    rw [expInInterval, Finset.mem_filter] at hw
    rw [mem_activeSet_iff]
    have hsw_lt : S w < S 1539 := by have := g_pos w; omega
    have hw_lt : w < 1539 := S_strictMono.lt_iff_lt.mp hsw_lt
    have hw_lt1535 : w < 1535 := by
      by_contra hge
      have hsw_ge : S 1535 ≤ S w := S_strictMono.monotone (not_lt.mp hge)
      have hgw_ge : 102364 ≤ g w := by
        have : w = 1535 ∨ w = 1536 ∨ w = 1537 ∨ w = 1538 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · rw [hpref.2.2.2.1]
        · rw [hpref.2.2.2.2.1]; norm_num
        · rw [hpref.2.2.2.2.2.1]; norm_num
        · rw [hpref.2.2.2.2.2.2.1]; norm_num
      omega
    exact ⟨S_strictMono hw_lt1535, by omega⟩
  -- Helper: for any b with S 1535 ≤ b, b ≤ S 1539, b ≤ S 1535 + 102364, we have b - S 1535 ≤ 90461!
  have hdist_le : ∀ b, S 1535 ≤ b → b ≤ S 1539 → b ≤ S 1535 + 102364 → b - S 1535 ≤ 90461 := by
    intro b hb_lo hb_hi hb_lim
    -- Break [S 1535, b] across S 1535, S 1536, S 1537, S 1538, S 1539 using min(b, S (v+1))
    let b0 := min b (S 1536)
    let b1 := min b (S 1537)
    let b2 := min b (S 1538)
    let b3 := b
    have hs56 : S 1535 < S 1536 := S_strictMono (by norm_num)
    have hs67 : S 1536 < S 1537 := S_strictMono (by norm_num)
    have hs78 : S 1537 < S 1538 := S_strictMono (by norm_num)
    have hs89 : S 1538 < S 1539 := S_strictMono (by norm_num)
    have hp56 : P 1536 ≤ 12923 := le_trans (P_strictMono.monotone (by norm_num)) hP1539
    have hp67 : P 1537 ≤ 12923 := le_trans (P_strictMono.monotone (by norm_num)) hP1539
    have hp78 : P 1538 ≤ 12923 := le_trans (P_strictMono.monotone (by norm_num)) hP1539
    let E0 := expInInterval (S 1535) b0
    let E1 := expInInterval (S 1536) b1
    let E2 := expInInterval (S 1537) b2
    let E3 := expInInterval (S 1538) b3
    have hg0 : b0 - S 1535 ≤ (E0.card + 1) * 12923 :=
      le_trans (gap_bound_upto 1535 b0 (min_le_right _ _)) (Nat.mul_le_mul_left _ hp56)
    have hg1 : b1 - S 1536 ≤ (E1.card + 1) * 12923 :=
      le_trans (gap_bound_upto 1536 b1 (min_le_right _ _)) (Nat.mul_le_mul_left _ hp67)
    have hg2 : b2 - S 1537 ≤ (E2.card + 1) * 12923 :=
      le_trans (gap_bound_upto 1537 b2 (min_le_right _ _)) (Nat.mul_le_mul_left _ hp78)
    have hg3 : b3 - S 1538 ≤ (E3.card + 1) * 12923 :=
      le_trans (gap_bound_upto 1538 b3 hb_hi) (Nat.mul_le_mul_left _ hP1539)
    have hd01 : Disjoint E0 E1 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      dsimp only [E0, E1, b0, b1] at h1 h2
      classical rw [expInInterval, Finset.mem_filter] at h1 h2; omega
    have hd02 : Disjoint E0 E2 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      dsimp only [E0, E2, b0, b2] at h1 h2
      classical rw [expInInterval, Finset.mem_filter] at h1 h2; omega
    have hd03 : Disjoint E0 E3 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      dsimp only [E0, E3, b0, b3] at h1 h2
      classical rw [expInInterval, Finset.mem_filter] at h1 h2; omega
    have hd12 : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      dsimp only [E1, E2, b1, b2] at h1 h2
      classical rw [expInInterval, Finset.mem_filter] at h1 h2; omega
    have hd13 : Disjoint E1 E3 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      dsimp only [E1, E3, b1, b3] at h1 h2
      classical rw [expInInterval, Finset.mem_filter] at h1 h2; omega
    have hd23 : Disjoint E2 E3 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      dsimp only [E2, E3, b2, b3] at h1 h2
      classical rw [expInInterval, Finset.mem_filter] at h1 h2; omega
    have hsub_all : ((E0 ∪ E1) ∪ E2) ∪ E3 ⊆ activeSet (S 1535) := by
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
      · exact hexp_sub _ _ le_rfl (le_trans (min_le_left _ _) hb_hi) (le_trans (min_le_left _ _) hb_lim)
      · exact hexp_sub _ _ (le_of_lt hs56) (le_trans (min_le_left _ _) hb_hi) (le_trans (min_le_left _ _) hb_lim)
      · exact hexp_sub _ _ (by omega) (le_trans (min_le_left _ _) hb_hi) (le_trans (min_le_left _ _) hb_lim)
      · exact hexp_sub _ _ (by omega) hb_hi hb_lim
    have hsum_e : E0.card + E1.card + E2.card + E3.card ≤ 3 := by
      have hc1 : (E0 ∪ E1).card = E0.card + E1.card := Finset.card_union_of_disjoint hd01
      have hc2 : ((E0 ∪ E1) ∪ E2).card = (E0 ∪ E1).card + E2.card :=
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)
      have hc3 : (((E0 ∪ E1) ∪ E2) ∪ E3).card = ((E0 ∪ E1) ∪ E2).card + E3.card :=
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩)
      have hle := Finset.card_le_card hsub_all
      omega
    have htele : b - S 1535 ≤ (b0 - S 1535) + (b1 - S 1536) + (b2 - S 1537) + (b3 - S 1538) := by
      dsimp [b0, b1, b2, b3]; omega
    have hsum_rhs : (E0.card + 1) * 12923 + (E1.card + 1) * 12923 +
        (E2.card + 1) * 12923 + (E3.card + 1) * 12923 ≤ 90461 := by omega
    omega
  -- Therefore S 1539 ≤ S 1535 + 102364 (else take b = S 1535 + 102364!)
  have hS1539_le : S 1539 ≤ S 1535 + 102364 := by
    by_contra hgt
    have h1 := hdist_le (S 1535 + 102364) (Nat.le_add_right _ _) (le_of_lt (not_le.mp hgt)) le_rfl
    omega
  have hgap : S 1539 - S 1535 ≤ 90461 :=
    hdist_le (S 1539) (S_strictMono.monotone (by norm_num)) le_rfl hS1539_le
  refine ⟨hS1539_ub, fun r hr w hw => ?_⟩
  rw [Finset.mem_Icc] at hw
  rw [mem_runsAt_iff, inFirstRun_g_iff]
  have hsw_le : S w ≤ S 1539 := S_strictMono.monotone hw.2
  have hsw_ge : S 1535 ≤ S w := S_strictMono.monotone hw.1
  have hgw : 102364 ≤ g w := by
    have : w = 1535 ∨ w = 1536 ∨ w = 1537 ∨ w = 1538 ∨ w = 1539 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · rw [hpref.2.2.2.1]
    · rw [hpref.2.2.2.2.1]; norm_num
    · rw [hpref.2.2.2.2.2.1]; norm_num
    · rw [hpref.2.2.2.2.2.2.1]; norm_num
    · rw [hpref.2.2.2.2.2.2.2]; norm_num
  omega

/-- Pigeonhole on `991` disjoint 12-blocks inside `[S 1539, S 1539 + 11903)` yields the amplification seed! -/
lemma seed_block_12 :
    ∃ v : ℕ, 100 ≤ v ∧ 12 ≤ v ∧
      ∀ i < 12, 4 * (v + 12 + 2) ^ 3 + (12 + 1) ≤ g (v + i) := by
  obtain ⟨hS_ub, hfive⟩ := five_runs_at_S1539
  let P5 : ℕ := ∏ w ∈ Finset.Icc 1535 1539, P w
  have hP5_ge : 12907 ^ 5 ≤ P5 := by
    have hP1535 : 12907 ≤ P 1535 := P_checkpoints.2.2.2.2.2.2.2.2.2.2.2.2.1
    calc 12907 ^ 5 = ∏ _w ∈ Finset.Icc 1535 1539, (12907 : ℕ) := by simp [Nat.card_Icc]
      _ ≤ ∏ w ∈ Finset.Icc 1535 1539, P w := by
          apply Finset.prod_le_prod'
          intro w hw
          have := (Finset.mem_Icc.mp hw).1
          exact le_trans hP1535 (P_strictMono.monotone this)
  have hP5_pos : 0 < P5 := by
    have : 0 < 12907 ^ 5 := by norm_num
    omega
  have hdvd_P5 : ∀ r < 11903, P5 ∣ g (S 1539 + r) := by
    intro r hr
    apply prod_P_dvd_of_forall
    intro w hw
    have hmem := hfive r hr w hw
    rw [mem_runsAt_iff, inFirstRun_g_iff] at hmem
    have hfr := firstRun_g w
    have hidx : S 1539 + r - S w < g w := by omega
    have hsum : S w + (S 1539 + r - S w) = S 1539 + r := by omega
    simpa [hsum] using hfr.2.1 (S 1539 + r - S w) hidx
  -- By pigeonhole, some block b < 991 has g (S 1539 + 12 * b + i) ≥ 991 * P5 for all i < 12!
  have hex_blk : ∃ b < 991, ∀ i < 12, 991 * P5 ≤ g (S 1539 + 12 * b + i) := by
    by_contra hno
    push Not at hno
    let pick : ℕ → ℕ := fun b =>
      if hb : b < 991 then Classical.choose (hno b hb) else 0
    have hpick_lt : ∀ b < 991, pick b < 12 := by
      intro b hb; simp only [pick, dif_pos hb]; exact (Classical.choose_spec (hno b hb)).1
    have hpick_val : ∀ b < 991, g (S 1539 + 12 * b + pick b) < 991 * P5 := by
      intro b hb; simp only [pick, dif_pos hb]; exact (Classical.choose_spec (hno b hb)).2
    let idx : ℕ → ℕ := fun b => S 1539 + 12 * b + pick b
    let φ : ℕ → ℕ := fun b => g (idx b) / P5
    have hinj : Set.InjOn φ (Finset.range 991) := by
      intro b₁ hb₁ b₂ hb₂ hEq
      have hb₁_lt : b₁ < 991 := Finset.mem_range.mp (Finset.mem_coe.mp hb₁)
      have hb₂_lt : b₂ < 991 := Finset.mem_range.mp (Finset.mem_coe.mp hb₂)
      have hi₁ : pick b₁ < 12 := hpick_lt b₁ hb₁_lt
      have hi₂ : pick b₂ < 12 := hpick_lt b₂ hb₂_lt
      have hd₁ : P5 ∣ g (idx b₁) := by
        show P5 ∣ g (S 1539 + 12 * b₁ + pick b₁)
        rw [add_assoc]; exact hdvd_P5 (12 * b₁ + pick b₁) (by omega)
      have hd₂ : P5 ∣ g (idx b₂) := by
        show P5 ∣ g (S 1539 + 12 * b₂ + pick b₂)
        rw [add_assoc]; exact hdvd_P5 (12 * b₂ + pick b₂) (by omega)
      have hgeq : g (idx b₁) = g (idx b₂) := by
        have h1 := Nat.mul_div_cancel' hd₁
        have h2 := Nat.mul_div_cancel' hd₂
        have : P5 * φ b₁ = P5 * φ b₂ := congrArg (P5 * ·) hEq
        dsimp [φ] at this
        rw [h1, h2] at this; exact this
      have hidx_eq : idx b₁ = idx b₂ := g_injective hgeq
      dsimp only [idx] at hidx_eq
      omega
    have hmaps : Set.MapsTo φ (Finset.range 991) (Finset.Icc 1 990) := by
      intro b hb
      have hb_lt : b < 991 := Finset.mem_range.mp (Finset.mem_coe.mp hb)
      have hi : pick b < 12 := hpick_lt b hb_lt
      have hd : P5 ∣ g (idx b) := by
        show P5 ∣ g (S 1539 + 12 * b + pick b)
        rw [add_assoc]; exact hdvd_P5 (12 * b + pick b) (by omega)
      have hlt : g (idx b) < 991 * P5 := hpick_val b hb_lt
      rw [Finset.mem_coe, Finset.mem_Icc]
      dsimp only [φ]
      refine ⟨Nat.div_pos (Nat.le_of_dvd (g_pos _) hd) hP5_pos, ?_⟩
      have : g (idx b) / P5 < 991 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
      omega
    have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
    simp [Nat.card_Icc] at hcard
  obtain ⟨b, hb_lt, hb_ge⟩ := hex_blk
  refine ⟨S 1539 + 12 * b, ?_, ?_, ?_⟩
  · have := lt_S 1539; omega
  · have := lt_S 1539; omega
  · intro i hi
    have hv_ub : S 1539 + 12 * b + 12 + 2 ≤ 39788894 := by omega
    have h1 : 4 * (S 1539 + 12 * b + 12 + 2) ^ 3 + 13 ≤ 4 * 39788894 ^ 3 + 13 := by
      have := Nat.pow_le_pow_left hv_ub 3; omega
    have h2 : 4 * 39788894 ^ 3 + 13 ≤ 991 * 12907 ^ 5 := by norm_num
    have h3 : 991 * 12907 ^ 5 ≤ 991 * P5 := Nat.mul_le_mul_left 991 hP5_ge
    have h4 := hb_ge i hi
    omega

/-- Self-sustaining amplification induction: from `(v, W)` to `(v', W + 1)`. -/
lemma amplify_blocks :
    ∀ n : ℕ, ∃ v : ℕ, 100 ≤ v ∧ 12 + n ≤ v ∧
      ∀ i < 12 + n, 4 * (v + (12 + n) + 2) ^ 3 + (12 + n + 1) ≤ g (v + i) := by
  intro n
  induction n with
  | zero => simpa using seed_block_12
  | succ n ih =>
    obtain ⟨v, hv100, hWv, hbound⟩ := ih
    set W := 12 + n
    let v' := S (v + W - 1)
    have hv'_ge : v + W ≤ v' := by
      have := lt_S (v + W - 1); omega
    have hv'_ub : v' ≤ 4 * (v + W + 1) ^ 3 := by
      have h1 := S_le_four_cube (v + W - 1)
      have h2 : v + W - 1 + 2 = v + W + 1 := by omega
      rw [h2] at h1
      exact h1
    -- For every r < W + 1, all W runs in Ico v (v + W) are active at v' + r!
    have hact_all : ∀ r < W + 1, ∀ m ∈ Finset.Ico v (v + W), m ∈ runsAt (v' + r) := by
      intro r hr m hm
      rw [Finset.mem_Ico] at hm
      rw [mem_runsAt_iff, inFirstRun_g_iff]
      have hsm_le : S m ≤ v' := S_strictMono.monotone (by omega)
      have hgm := hbound (m - v) (by omega)
      rw [show v + (m - v) = m by omega] at hgm
      have hv'_le2 : v' ≤ 4 * (v + W + 2) ^ 3 :=
        le_trans hv'_ub (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 3))
      omega
    have hprod_dvd : ∀ r < W + 1, (∏ m ∈ Finset.Ico v (v + W), P m) ∣ g (v' + r) := by
      intro r hr
      apply prod_P_dvd_of_forall
      intro m hm
      have hmem := hact_all r hr m hm
      rw [mem_runsAt_iff, inFirstRun_g_iff] at hmem
      have hfr := firstRun_g m
      have hsum : S m + (v' + r - S m) = v' + r := by omega
      simpa [hsum] using hfr.2.1 (v' + r - S m) (by omega)
    have hprod_ge : (v + 2) ^ W ≤ ∏ m ∈ Finset.Ico v (v + W), P m := by
      calc (v + 2) ^ W = ∏ _m ∈ Finset.Ico v (v + W), (v + 2) := by
            simp [Nat.card_Ico]
        _ ≤ ∏ m ∈ Finset.Ico v (v + W), P m := by
            apply Finset.prod_le_prod'
            intro m hm
            have hm1 := (Finset.mem_Ico.mp hm).1
            have := P_ge m
            omega
    -- Numeric domination: 4 * (v' + (W + 1) + 2)^3 + (W + 2) ≤ (v + 2)^W
    have hdom : 4 * (v' + (W + 1) + 2) ^ 3 + (W + 2) ≤ (v + 2) ^ W := by
      set x := v + 2
      have hx102 : 102 ≤ x := by omega
      have hvW_le : v + W + 1 ≤ 2 * x := by omega
      have hv'_le32 : v' ≤ 32 * x ^ 3 := by
        calc v' ≤ 4 * (v + W + 1) ^ 3 := hv'_ub
          _ ≤ 4 * (2 * x) ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hvW_le 3)
          _ = 32 * x ^ 3 := by ring
      have hW_le_x : W + 3 ≤ x ^ 3 := by
        have h1 : W + 3 ≤ x + 1 := by omega
        have hcube_eq : x ^ 3 = x * x * x := by ring
        have h2 : x + 1 ≤ x ^ 3 := by nlinarith
        omega
      have hsum_le : v' + (W + 1) + 2 ≤ 33 * x ^ 3 := by omega
      have hcube : 4 * (v' + (W + 1) + 2) ^ 3 ≤ 4 * 33 ^ 3 * x ^ 9 := by
        calc 4 * (v' + (W + 1) + 2) ^ 3
            ≤ 4 * (33 * x ^ 3) ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hsum_le 3)
          _ = 4 * 33 ^ 3 * x ^ 9 := by ring
      have hW2_le : W + 2 ≤ x ^ 9 := by
        have h1 : W + 2 ≤ x := by omega
        have h2 : x ≤ x ^ 9 := le_self_pow₀ (by omega) (by norm_num)
        omega
      have hlhs : 4 * (v' + (W + 1) + 2) ^ 3 + (W + 2) ≤ 144000 * x ^ 9 := by omega
      have hx3 : 144000 ≤ x ^ 3 := by
        have : 102 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx102 3
        omega
      have hpow12 : 144000 * x ^ 9 ≤ x ^ 12 := by
        calc 144000 * x ^ 9 ≤ x ^ 3 * x ^ 9 := Nat.mul_le_mul_right _ hx3
          _ = x ^ 12 := by ring
      have hpowW : x ^ 12 ≤ x ^ W := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    refine ⟨v', by omega, by omega, fun r hr => ?_⟩
    have h1 : ∏ m ∈ Finset.Ico v (v + W), P m ≤ g (v' + r) :=
      Nat.le_of_dvd (g_pos _) (hprod_dvd r hr)
    have hW1 : 12 + (n + 1) = W + 1 := by omega
    rw [hW1]
    exact le_trans hdom (le_trans hprod_ge h1)

lemma exists_runsAt_card (k : ℕ) : ∃ j, (runsAt j).card = k := by
  obtain ⟨v, _, _, hbound⟩ := amplify_blocks k
  set W := 12 + k
  let J := S (v + W - 1)
  have hsub : Finset.Ico v (v + W) ⊆ runsAt J := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [mem_runsAt_iff, inFirstRun_g_iff]
    have hsm_le : S m ≤ J := S_strictMono.monotone (by omega)
    have hgm := hbound (m - v) (by omega)
    rw [show v + (m - v) = m by omega] at hgm
    have hJ_le : J ≤ 4 * (v + W + 2) ^ 3 := by
      have := S_le_four_cube (v + W - 1)
      have h1 : v + W - 1 + 2 ≤ v + W + 2 := by omega
      exact le_trans this (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 3))
    omega
  have hge : k ≤ (runsAt J).card := by
    have hcard := Finset.card_le_card hsub
    simp [Nat.card_Ico] at hcard
    omega
  obtain ⟨j, _, hj⟩ := discrete_ivt (fun i => (runsAt i).card)
    (by rw [runsAt_zero]; simp) runsAt_card_le_succ hge
  exact ⟨j, hj⟩

end Amplification

end A282999Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a282999.main := by
  refine ⟨A282999Proof.g, A282999Proof.valid_g, A282999Proof.g_lexLeast, ?_⟩
  intro k
  obtain ⟨j, hj⟩ := A282999Proof.exists_runsAt_card k
  exact ⟨j, A282999Proof.runsAt j, hj, A282999Proof.mem_runsAt_iff j⟩
