import OMAStatements.S_oeis_a394791
import Mathlib

/-
This shorter proof adapts the accepted A395156 formalization
(https://github.com/lefttosolve2/open-math-agents/pull/67339).
The transfer reconciles the two definitions of the center and of the nearest divisors.
SPDX-License-Identifier: Apache-2.0
-/

/-!
# OEIS A395156

Square array read by antidiagonals upwards: `T(n, k)` is the `n`-th positive integer `j`
such that the symmetric representation of `sigma(j)` (OEIS A237270 / A249351) has `2 * k`
parts and two parts meet at the center of the Dyck paths (`n >= 1, k >= 1`).

OEIS conjecture:
> Conjecture: T(n,k) is the n-th number j with exactly 2*k 2-dense sublists of divisors
> and 2*A033676(j) = A033677(j) - 1.
-/

namespace OMA.S_oeis_a395156

/-- OEIS A003056(`j`): largest `c` with `c * (c + 1) <= 2 * j`. -/
def q0 (j : ℕ) : ℕ :=
  (Nat.sqrt (8 * j + 1) - 1) / 2

/-- OEIS A235791(`j`, `k`) = `ceil((j + 1) / k - (k + 1) / 2)` for `1 <= k <= q0 j`,
and `0` otherwise. -/
def q1 (j k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k * (k + 1) ≤ 2 * j then
    (2 * (j + 1) - k * (k + 1) + 2 * k - 1) / (2 * k)
  else
    0

/-- OEIS A237048(`j`, `i`): `1` if `i` is odd and `i | j`, or `i` is even and `i | (j - i / 2)`;
otherwise `0`. -/
def q2 (j i : ℕ) : ℤ :=
  if i % 2 = 1 then
    if i ∣ j then 1 else 0
  else
    if i ∣ (j - i / 2) then 1 else 0

/-- OEIS A249223(`j`, `k`): width of the `k`-th leg of `SRS(j)`. -/
def q3 (j k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then q2 j i else -q2 j i)

/-- The left half (length `j`) of the full width list of `SRS(j)` (OEIS A249351),
repeating each leg width `q3 j k` by its leg length `q1 j k - q1 j (k + 1)`. -/
def q4 (j : ℕ) : List ℤ :=
  ((List.range (q0 j)).map fun idx =>
    let k := idx + 1
    List.replicate (q1 j k - q1 j (k + 1)) (q3 j k)).flatten

/-- The full palindromic width list (length `2 * j - 1`) of `SRS(j)` (OEIS A249351). -/
def q5 (j : ℕ) : List ℤ :=
  let h := q4 j
  h ++ h.reverse.tail

/-- Count the number of maximal contiguous runs of strictly positive entries in a list. -/
def q6 (inRun : Bool) : List ℤ → ℕ
  | [] => 0
  | x :: xs =>
      if 0 < x then
        (if inRun then 0 else 1) + q6 true xs
      else
        q6 false xs

/-- Number of parts in the symmetric representation of `sigma(j)` (OEIS A237271). -/
def q7 (j : ℕ) : ℕ :=
  q6 false (q5 j)

/-- Two parts of `SRS(j)` meet at the center of the Dyck paths iff the center width
(at index `j - 1`) is `0` and its immediate neighbor (at index `j - 2`) is positive. -/
def q8 (j : ℕ) : Prop :=
  2 ≤ j ∧ (q5 j)[j - 1]? = some 0 ∧
    ∃ w : ℤ, (q5 j)[j - 2]? = some w ∧ 0 < w

/-- Sorted list of positive divisors of `j`. -/
def q9 (j : ℕ) : List ℕ :=
  (List.range (j + 1)).filter fun d => 1 ≤ d ∧ d ∣ j

/-- Number of maximal 2-dense sublists of the sorted divisors of `j` (OEIS A174973):
`1` plus the number of consecutive divisor pairs `(d_i, d_{i+1})` with `d_{i+1} > 2 * d_i`. -/
def q10 : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if 2 * a < b then 1 else 0) + q10 (b :: rest)

def q11 (j : ℕ) : ℕ :=
  if j = 0 then 0 else 1 + q10 (q9 j)

/-- OEIS A033676(`j`): largest divisor of `j` not exceeding `sqrt(j)`. -/
def q12 (j : ℕ) : ℕ :=
  ((q9 j).filter fun d => d * d ≤ j).getLastD 0

/-- OEIS A033677(`j`): smallest divisor of `j` at least `sqrt(j)` (`j / q12 j`). -/
def q13 (j : ℕ) : ℕ :=
  j / q12 j

end OMA.S_oeis_a395156

/-!
# OEIS A395156

Proves for all `k ≥ 1` and `j ≥ 1` that the symmetric representation of `σ(j)` has `2 * k`
parts with two parts meeting at the center iff the sorted positive divisors of `j` split into
`2 * k` maximal 2-dense sublists and `2 * A033676(j) = A033677(j) - 1`.
-/

namespace OMA.P_oeis_a395156

open OMA.S_oeis_a395156

private lemma q14 (j : ℕ) (hj : 1 ≤ j) :
    ∃ a m : ℕ, Odd m ∧ j = 2 ^ a * m := by
  induction j using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have hn2 : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨a, m, hm, h⟩ := ih (n / 2) hlt hn2
      refine ⟨a + 1, m, hm, ?_⟩
      rw [pow_succ', mul_assoc, ← h]
      omega
    · refine ⟨0, n, Nat.odd_iff.mpr (by omega), by simp⟩

private lemma q15 {j : ℕ} (hj : 1 ≤ j) :
    let R := q0 j
    1 ≤ R ∧ R * (R + 1) ≤ 2 * j ∧ 2 * j < (R + 1) * (R + 2) := by
  dsimp only [q0]
  set s := Nat.sqrt (8 * j + 1)
  have hs_le : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs_lt : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs3 : 3 ≤ s := by
    have : 9 ≤ 8 * j + 1 := by omega
    nlinarith
  set R := (s - 1) / 2
  have h1 : 2 * R + 1 ≤ s := by omega
  have h2 : s + 1 ≤ 2 * (R + 1) + 1 := by omega
  have hR1 : 1 ≤ R := by omega
  have hlo : (2 * R + 1) * (2 * R + 1) ≤ 8 * j + 1 :=
    le_trans (Nat.mul_le_mul h1 h1) hs_le
  have hhi : 8 * j + 1 < (2 * (R + 1) + 1) * (2 * (R + 1) + 1) :=
    lt_of_lt_of_le hs_lt (Nat.mul_le_mul h2 h2)
  refine ⟨hR1, ?_, ?_⟩ <;> nlinarith

private lemma q16 {j : ℕ} (hj : 1 ≤ j) : q1 j 1 = j := by
  rw [q1, if_pos ⟨le_rfl, by omega⟩]
  omega

private lemma q17 (j : ℕ) (hj : 1 ≤ j) :
    q1 j (q0 j + 1) = 0 := by
  have hlt := (q15 hj).2.2
  rw [q1, if_neg]
  intro h
  have h2 : (q0 j + 1) * (q0 j + 2) ≤ 2 * j := by
    simpa [Nat.add_assoc] using h.2
  omega

private lemma q18 {j k : ℕ} (hk1 : 1 ≤ k) (hk2 : k * (k + 1) ≤ 2 * j) :
    1 ≤ q1 j k := by
  rw [q1, if_pos ⟨hk1, hk2⟩]
  exact Nat.div_pos (by omega) (by omega)

private lemma q19 {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkR : k ≤ q0 j) :
    q1 j (k + 1) < q1 j k := by
  have hR := q15 hj
  by_cases hkr : k = q0 j
  · subst hkr
    rw [q17 j hj]
    exact q18 hk1 hR.2.1
  · have hk_lt : k < q0 j := lt_of_le_of_ne hkR hkr
    have hk2 : k * (k + 1) ≤ 2 * j := le_trans (Nat.mul_le_mul hkR (by omega)) hR.2.1
    have hk1_le : k + 1 ≤ q0 j := hk_lt
    have hk3 : (k + 1) * (k + 2) ≤ 2 * j :=
      le_trans (Nat.mul_le_mul hk1_le (by omega)) hR.2.1
    rw [q1, if_pos ⟨by omega, hk3⟩, q1, if_pos ⟨hk1, hk2⟩]
    set A := 2 * (j + 1) - k * (k + 1)
    set B := 2 * (j + 1) - (k + 1) * (k + 2)
    have hk_diff : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    have hk3' : k * (k + 1) + 2 * (k + 1) ≤ 2 * (j + 1) := by rw [← hk_diff]; omega
    have hAB : A = B + 2 * (k + 1) := by dsimp only [A, B]; rw [hk_diff]; omega
    set m := (A + 2 * k - 1) / (2 * k)
    have hm_pos : 1 ≤ m := by
      change 1 ≤ (A + 2 * k - 1) / (2 * k)
      exact Nat.div_pos (by omega) (by omega)
    have hA_le : A ≤ 2 * k * m := by
      have hlt : A + 2 * k - 1 < 2 * k * (m + 1) := by
        change A + 2 * k - 1 < 2 * k * ((A + 2 * k - 1) / (2 * k) + 1)
        exact Nat.lt_mul_div_succ (A + 2 * k - 1) (by omega)
      have hmul : 2 * k * (m + 1) = 2 * k * m + 2 * k := by ring
      omega
    have hB_lt : B + 2 * (k + 1) - 1 < m * (2 * (k + 1)) := by
      have h2m : 2 * (k + 1) * m = 2 * k * m + 2 * m := by ring
      have hsub : B + 2 * (k + 1) - 1 < B + 2 * (k + 1) := by omega
      rw [mul_comm m _]
      linarith
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hB_lt

private lemma q20 {j a b : ℕ} (hj : 1 ≤ j) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ q0 j + 1) : q1 j b ≤ q1 j a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ c hca ih =>
    exact le_trans (q19 hj (by omega) (by omega)).le (ih (by omega))

private lemma q21 {j n : ℕ} (hj : 1 ≤ j) (hn : n ≤ q0 j) :
    (((List.range n).map fun idx =>
      List.replicate (q1 j (idx + 1) - q1 j (idx + 2))
        (q3 j (idx + 1))).flatten).length =
    q1 j 1 - q1 j (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      ih (by omega), List.map_singleton, List.flatten_singleton, List.length_replicate]
    have hdec : q1 j (n + 2) < q1 j (n + 1) :=
      q19 hj (by omega) (by omega)
    have hle1 : q1 j (n + 1) ≤ q1 j 1 :=
      q20 hj le_rfl (by omega) (by omega)
    have hle : q1 j (n + 1 + 1) ≤ q1 j (n + 1) := by
      simpa [Nat.add_assoc] using hdec.le
    rw [show n + 1 + 1 = n + 2 by omega] at hle ⊢
    omega

private lemma q22 {j : ℕ} (hj : 1 ≤ j) : (q4 j).length = j := by
  rw [q4, q21 hj le_rfl, q16 hj,
    q17 j hj, Nat.sub_zero]

private lemma q23 {j : ℕ} (hj : 1 ≤ j) : q4 j ≠ [] := by
  intro h
  have hl := q22 hj
  rw [h, List.length_nil] at hl
  omega

private lemma q24 {j s : ℕ} (_hs1 : 1 ≤ s) (hsj : s < j) :
    2 * s ∣ (j - s) ↔ ∃ q : ℕ, j = s * (2 * q + 1) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hj_eq : j = s + 2 * s * q := by omega
    rw [hj_eq]; ring
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    have : s * (2 * q + 1) - s = 2 * s * q := by
      calc s * (2 * q + 1) - s = (2 * s * q + s) - s := by ring_nf
        _ = 2 * s * q := Nat.add_sub_cancel _ _
    rw [this]

private lemma q25 {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkR : k ≤ q0 j) :
    q3 j k =
      ((j.divisors.filter fun d => d ≤ k ∧ k < 2 * d).card : ℤ) := by
  obtain ⟨a, m, hm_odd, hj_eq⟩ := q14 j hj
  have hm_pos : 1 ≤ m := hm_odd.pos
  have hR := q15 hj
  have hk2j : k * (k + 1) ≤ 2 * j := le_trans (Nat.mul_le_mul hkR (by omega)) hR.2.1
  have hi_half_lt : ∀ i ∈ Finset.Icc 1 k, i / 2 < j := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h2div : 2 * (i / 2) ≤ i := Nat.mul_div_le i 2
    by_cases hk2 : k ≤ 2
    · have : i / 2 ≤ 1 := by omega
      by_cases hi1 : i = 1
      · subst hi1; omega
      · have h2k : k = 2 := by omega
        subst h2k
        nlinarith
    · nlinarith
  have hsplit : q3 j k =
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), if i ∣ j then (1 : ℤ) else 0) -
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
        if i ∣ (j - i / 2) then (1 : ℤ) else 0) := by
    rw [q3]
    have h1 : ∀ i ∈ Finset.Icc 1 k,
        (if i % 2 = 1 then q2 j i else -q2 j i) =
        (if i % 2 = 1 then (if i ∣ j then (1 : ℤ) else 0) else 0) -
        (if i % 2 = 0 then (if i ∣ (j - i / 2) then (1 : ℤ) else 0) else 0) := by
      intro i _
      rw [q2]
      by_cases h : i % 2 = 1
      · simp [h]
      · have h0 : i % 2 = 0 := by omega
        simp [h0]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    congr 1 <;> rw [← Finset.sum_filter]
  have hodd_sum :
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), if i ∣ j then (1 : ℤ) else 0) =
      ∑ d ∈ m.divisors, if d ≤ k then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_r : (∑ d ∈ m.divisors, if d ≤ k then (1 : ℤ) else 0) =
        ((m.divisors.filter fun d => d ≤ k).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_r]
    congr 1
    refine Finset.card_nbij' (fun i => i) (fun d => d) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hi ⊢
      have hiodd : Odd i := Nat.odd_iff.mpr hi.1.2
      have hid : i ∣ m := by
        rw [hj_eq] at hi
        exact (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hiodd)).symm.dvd_of_dvd_mul_left
          hi.2
      exact ⟨⟨hid, by omega⟩, hi.1.1.2⟩
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
      have hdodd : Odd d := hm_odd.of_dvd_nat hd.1.1
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hm_pos
      exact ⟨⟨⟨hdpos, hd.2⟩, Nat.odd_iff.mp hdodd⟩, hd.1.1.trans ⟨2 ^ a, by rw [hj_eq]; ring⟩⟩
  have heven_sum :
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
        if i ∣ (j - i / 2) then (1 : ℤ) else 0) =
      ∑ d ∈ m.divisors, if 2 ^ (a + 1) * d ≤ k then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_r : (∑ d ∈ m.divisors, if 2 ^ (a + 1) * d ≤ k then (1 : ℤ) else 0) =
        ((m.divisors.filter fun d => 2 ^ (a + 1) * d ≤ k).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_r]
    congr 1
    refine Finset.card_nbij' (fun i => m / (j / (i / 2)))
        (fun d => 2 ^ (a + 1) * d) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi
      have hi1k : i ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr hi.1.1
      have hs_lt : i / 2 < j := hi_half_lt i hi1k
      have hs1 : 1 ≤ i / 2 := by omega
      have h2s : 2 * (i / 2) = i := by omega
      have hdvd_s : 2 * (i / 2) ∣ j - i / 2 := by rw [h2s]; exact hi.2
      obtain ⟨q, hq⟩ := (q24 hs1 hs_lt).mp hdvd_s
      set d0 := 2 * q + 1
      have hd0_odd : Odd d0 := ⟨q, rfl⟩
      have hd0_dvd_j : d0 ∣ j := ⟨i / 2, by rw [hq, mul_comm]⟩
      have hd0_dvd_m : d0 ∣ m :=
        (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hd0_odd)).symm.dvd_of_dvd_mul_left
          (hj_eq ▸ hd0_dvd_j)
      have hj_div : j / (i / 2) = d0 := Nat.div_eq_of_eq_mul_left hs1 (by rw [hq, mul_comm])
      have hpow_mul : 2 ^ (a + 1) * (m / d0) = i := by
        have hm_mul : d0 * (m / d0) = m := Nat.mul_div_cancel' hd0_dvd_m
        have h1 : d0 * (2 ^ (a + 1) * (m / d0)) = 2 * j := by
          calc d0 * (2 ^ (a + 1) * (m / d0)) = 2 ^ (a + 1) * (d0 * (m / d0)) := by ring
            _ = 2 * (2 ^ a * m) := by rw [hm_mul, pow_succ']; ring
            _ = 2 * j := by rw [hj_eq]
        have h2 : d0 * i = 2 * j := by
          calc d0 * i = d0 * (2 * (i / 2)) := by rw [h2s]
            _ = 2 * ((i / 2) * d0) := by ring
            _ = 2 * j := by rw [← hq]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d0) (h1.trans h2.symm)
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨by rw [hj_div]; exact Nat.div_dvd_of_dvd hd0_dvd_m, by omega⟩,
        by rw [hj_div, hpow_mul]; exact hi.1.1.2⟩
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hm_pos
      have hi1 : 1 ≤ 2 ^ (a + 1) * d := Nat.mul_pos (by positivity) hd_pos
      have hmod : (2 ^ (a + 1) * d) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; omega
      have hhalf : (2 ^ (a + 1) * d) / 2 = 2 ^ a * d := by
        rw [pow_succ', mul_assoc]; omega
      have hmd : d * (m / d) = m := Nat.mul_div_cancel' hd.1.1
      have hmd_odd : Odd (m / d) := hm_odd.of_dvd_nat (Nat.div_dvd_of_dvd hd.1.1)
      obtain ⟨q, hq⟩ := hmd_odd
      have hj_prod : j = (2 ^ a * d) * (2 * q + 1) := by
        calc j = 2 ^ a * m := hj_eq
          _ = 2 ^ a * (d * (m / d)) := by rw [hmd]
          _ = (2 ^ a * d) * (2 * q + 1) := by rw [hq]; ring
      have hhalf_lt : 2 ^ a * d < j := by
        rw [← hhalf]
        exact hi_half_lt _ (Finset.mem_Icc.mpr ⟨hi1, hd.2⟩)
      have hdvd : (2 ^ (a + 1) * d) ∣ (j - (2 ^ (a + 1) * d) / 2) := by
        rw [hhalf]
        have hmul : 2 * (2 ^ a * d) = 2 ^ (a + 1) * d := by rw [pow_succ']; ring
        have hpos_ad : 1 ≤ 2 ^ a * d := Nat.mul_pos (by positivity) hd_pos
        rw [← hmul]
        exact (q24 hpos_ad hhalf_lt).mpr ⟨q, hj_prod⟩
      exact ⟨⟨⟨hi1, hd.2⟩, hmod⟩, hdvd⟩
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi
      have hi1k : i ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr hi.1.1
      have hs_lt : i / 2 < j := hi_half_lt i hi1k
      have hs1 : 1 ≤ i / 2 := by omega
      have h2s : 2 * (i / 2) = i := by omega
      have hdvd_s : 2 * (i / 2) ∣ j - i / 2 := by rw [h2s]; exact hi.2
      obtain ⟨q, hq⟩ := (q24 hs1 hs_lt).mp hdvd_s
      set d0 := 2 * q + 1
      have hd0_odd : Odd d0 := ⟨q, rfl⟩
      have hd0_dvd_j : d0 ∣ j := ⟨i / 2, by rw [hq, mul_comm]⟩
      have hd0_dvd_m : d0 ∣ m :=
        (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hd0_odd)).symm.dvd_of_dvd_mul_left
          (hj_eq ▸ hd0_dvd_j)
      have hj_div : j / (i / 2) = d0 := Nat.div_eq_of_eq_mul_left hs1 (by rw [hq, mul_comm])
      have hm_mul : d0 * (m / d0) = m := Nat.mul_div_cancel' hd0_dvd_m
      dsimp only
      rw [hj_div]
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < d0)
      calc d0 * (2 ^ (a + 1) * (m / d0)) = 2 ^ (a + 1) * (d0 * (m / d0)) := by ring
        _ = 2 * (2 ^ a * m) := by rw [hm_mul, pow_succ']; ring
        _ = 2 * ((i / 2) * d0) := by rw [← hj_eq, hq]
        _ = d0 * i := by rw [mul_comm (i / 2) d0, mul_left_comm, h2s]
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hm_pos
      have hhalf : (2 ^ (a + 1) * d) / 2 = 2 ^ a * d := by
        rw [pow_succ', mul_assoc]; omega
      have hmd : d * (m / d) = m := Nat.mul_div_cancel' hd.1.1
      have hj_prod : j = (2 ^ a * d) * (m / d) := by
        calc j = 2 ^ a * m := hj_eq
          _ = 2 ^ a * (d * (m / d)) := by rw [hmd]
          _ = (2 ^ a * d) * (m / d) := by ring
      have hpos : 0 < 2 ^ a * d := Nat.mul_pos (by positivity) hd_pos
      have hjdiv : j / (2 ^ a * d) = m / d := Nat.div_eq_of_eq_mul_left hpos (by rw [hj_prod, mul_comm])
      dsimp only
      rw [hhalf, hjdiv]
      exact Nat.div_eq_of_eq_mul_right (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd.1.1) hm_pos)
        (by rw [mul_comm, hmd])
  rw [hsplit, hodd_sum, heven_sum, ← Finset.sum_sub_distrib]
  have htel : ∀ d ∈ m.divisors,
      (if d ≤ k then (1 : ℤ) else 0) - (if 2 ^ (a + 1) * d ≤ k then (1 : ℤ) else 0) =
      ∑ e ∈ Finset.range (a + 1), if 2 ^ e * d ≤ k ∧ k < 2 ^ (e + 1) * d then (1 : ℤ) else 0 := by
    intro d _
    have hstep : ∀ e : ℕ,
        (if 2 ^ e * d ≤ k ∧ k < 2 ^ (e + 1) * d then (1 : ℤ) else 0) =
        (if 2 ^ e * d ≤ k then (1 : ℤ) else 0) -
          (if 2 ^ (e + 1) * d ≤ k then (1 : ℤ) else 0) := by
      intro e
      have hle : 2 ^ e * d ≤ 2 ^ (e + 1) * d :=
        Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) (by omega))
      by_cases h1 : 2 ^ e * d ≤ k <;> by_cases h2 : 2 ^ (e + 1) * d ≤ k
      · have hklt : ¬ k < 2 ^ (e + 1) * d := by omega
        simp [h1, h2, hklt]
      · have hklt : k < 2 ^ (e + 1) * d := by omega
        simp [h1, h2, hklt]
      · omega
      · simp [h1, h2]
    rw [Finset.sum_congr rfl fun e _ => hstep e,
      Finset.sum_range_sub' (fun e => if 2 ^ e * d ≤ k then (1 : ℤ) else 0) (a + 1)]
    simp
  rw [Finset.sum_congr rfl htel]
  have hdiv_bij :
      ((Finset.range (a + 1) ×ˢ m.divisors).filter
        fun p => 2 ^ p.1 * p.2 ≤ k ∧ k < 2 * (2 ^ p.1 * p.2)).card =
      (j.divisors.filter fun d => d ≤ k ∧ k < 2 * d).card := by
    refine Finset.card_nbij' (fun p => 2 ^ p.1 * p.2)
        (fun d => (padicValNat 2 d, d / 2 ^ padicValNat 2 d)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Nat.mem_divisors] at hp ⊢
      have hdvd : 2 ^ p.1 * p.2 ∣ j := by
        rw [hj_eq]
        exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) hp.1.2.1
      exact ⟨⟨hdvd, by omega⟩, hp.2⟩
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, Finset.mem_product,
        Finset.mem_range] at hd ⊢
      have hd_pos : d ≠ 0 := by
        intro h0; subst h0; simp at hd
      have h2p : 2 ^ padicValNat 2 d ∣ d := pow_padicValNat_dvd
      have hud_odd : Odd (d / 2 ^ padicValNat 2 d) := by
        by_contra he
        have h2u : 2 ∣ d / 2 ^ padicValNat 2 d :=
          even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)
        have hdvd2 : 2 ^ (padicValNat 2 d + 1) ∣ d := by
          rw [pow_succ]
          exact Nat.mul_dvd_of_dvd_div h2p h2u
        have hlt := Nat.lt_succ_self (padicValNat 2 d)
        have hp_fact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hle := (padicValNat_dvd_iff_le hd_pos).mp hdvd2
        omega
      have hud_dvd_m : d / 2 ^ padicValNat 2 d ∣ m := by
        have hud_dvd_j : d / 2 ^ padicValNat 2 d ∣ 2 ^ a * m :=
          (Nat.div_dvd_of_dvd h2p).trans (hj_eq ▸ hd.1.1)
        exact (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hud_odd)).symm.dvd_of_dvd_mul_left
          hud_dvd_j
      have hpa : padicValNat 2 d ≤ a := by
        have hp_dvd_j : 2 ^ padicValNat 2 d ∣ 2 ^ a * m := h2p.trans (hj_eq ▸ hd.1.1)
        have hcop : Nat.Coprime (2 ^ padicValNat 2 d) m :=
          Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm_odd)
        exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp
          (hcop.dvd_of_dvd_mul_right hp_dvd_j)
      have hmul : 2 ^ padicValNat 2 d * (d / 2 ^ padicValNat 2 d) = d :=
        Nat.mul_div_cancel' h2p
      refine ⟨⟨Nat.lt_succ_of_le hpa, hud_dvd_m, by omega⟩, ?_⟩
      rw [hmul]
      exact hd.2
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Nat.mem_divisors] at hp
      have hp_odd : Odd p.2 := hm_odd.of_dvd_nat hp.1.2.1
      have hp_ne : p.2 ≠ 0 := hp_odd.pos.ne'
      have hp_fact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hval2 : padicValNat 2 (2 ^ p.1 * p.2) = p.1 := by
        rw [padicValNat.mul (by positivity) hp_ne, padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hp_odd)),
          add_zero]
      ext <;> dsimp
      · exact hval2
      · rw [hval2]
        exact Nat.mul_div_cancel_left p.2 (by positivity)
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.mul_div_cancel' pow_padicValNat_dvd
  have hsum_eq : (∑ d ∈ m.divisors, ∑ e ∈ Finset.range (a + 1),
      if 2 ^ e * d ≤ k ∧ k < 2 ^ (e + 1) * d then (1 : ℤ) else 0) =
      ((j.divisors.filter fun d => d ≤ k ∧ k < 2 * d).card : ℤ) := by
    rw [Finset.sum_comm, ← Finset.sum_product']
    have hlhs : (∑ p ∈ Finset.range (a + 1) ×ˢ m.divisors,
        if 2 ^ p.1 * p.2 ≤ k ∧ k < 2 ^ (p.1 + 1) * p.2 then (1 : ℤ) else 0) =
        (((Finset.range (a + 1) ×ˢ m.divisors).filter
          fun p => 2 ^ p.1 * p.2 ≤ k ∧ k < 2 * (2 ^ p.1 * p.2)).card : ℤ) := by
      have hcongr : ∀ p ∈ Finset.range (a + 1) ×ˢ m.divisors,
          (if 2 ^ p.1 * p.2 ≤ k ∧ k < 2 ^ (p.1 + 1) * p.2 then (1 : ℤ) else 0) =
          (if 2 ^ p.1 * p.2 ≤ k ∧ k < 2 * (2 ^ p.1 * p.2) then (1 : ℤ) else 0) := by
        intro p _
        rw [pow_succ', mul_assoc]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hlhs, hdiv_bij]
  exact hsum_eq

private lemma q26 {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkR : k ≤ q0 j) :
    0 ≤ q3 j k := by
  rw [q25 hj hk1 hkR]
  exact Nat.cast_nonneg _

private lemma q27 {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkR : k ≤ q0 j) :
    0 < q3 j k ↔ ∃ d ∈ j.divisors, d ≤ k ∧ k < 2 * d := by
  rw [q25 hj hk1 hkR, Nat.cast_pos, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter]

private def q28 (b : Bool) : List ℤ → Bool
  | [] => b
  | x :: xs => q28 (decide (0 < x)) xs

private lemma q29 (b : Bool) (l : List ℤ) (hl : l ≠ []) :
    q28 b l = decide (0 < l.getLast hl) := by
  induction l generalizing b with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [q28, List.getLast_cons (List.cons_ne_nil y ys)]
      exact ih (decide (0 < x)) (List.cons_ne_nil y ys)

private lemma q30 (b : Bool) (l1 l2 : List ℤ) :
    q6 b (l1 ++ l2) =
      q6 b l1 + q6 (q28 b l1) l2 := by
  induction l1 generalizing b with
  | nil => simp [q6, q28]
  | cons x xs ih =>
    simp only [List.cons_append, q6, q28]
    by_cases hx : 0 < x
    · simp only [hx, decide_true, ↓reduceIte]
      rw [ih true, add_assoc]
    · simp only [hx, decide_false, ↓reduceIte]
      exact ih false

private lemma q31 (l : List ℤ) :
    q6 false l =
      (match l with | [] => 0 | x :: _ => if 0 < x then 1 else 0) +
        q6 true l := by
  cases l with
  | nil => simp [q6]
  | cons x xs =>
    by_cases hx : 0 < x
    · simp [q6, hx]
    · simp [q6, hx]

private lemma q32 (b : Bool) (m : ℕ) (x : ℤ) (xs : List ℤ) :
    q6 b (List.replicate (m + 1) x ++ xs) =
      q6 b (x :: xs) := by
  induction m with
  | zero => rfl
  | succ m _ =>
    change q6 b (x :: (List.replicate (m + 1) x ++ xs)) = q6 b (x :: xs)
    by_cases hx : 0 < x
    · simp only [q6, hx, ↓reduceIte]
      have iht := q30 true (List.replicate (m + 1) x) xs
      have hrep : ∀ k : ℕ, q6 true (List.replicate k x) = 0 ∧
          q28 true (List.replicate k x) = true := by
        intro k
        induction k with
        | zero => simp [q6, q28]
        | succ k ihk =>
          simp only [List.replicate_succ, q6, q28, hx, decide_true, ↓reduceIte]
          exact ⟨by simp [ihk.1], ihk.2⟩
      rw [iht, (hrep (m + 1)).1, (hrep (m + 1)).2, zero_add]
    · simp only [q6, hx, ↓reduceIte]
      have iht := q30 false (List.replicate (m + 1) x) xs
      have hrep : ∀ k : ℕ, q6 false (List.replicate k x) = 0 ∧
          q28 false (List.replicate k x) = false := by
        intro k
        induction k with
        | zero => simp [q6, q28]
        | succ k ihk =>
          simp only [List.replicate_succ, q6, q28, hx, decide_false, ↓reduceIte]
          exact ⟨ihk.1, ihk.2⟩
      rw [iht, (hrep (m + 1)).1, (hrep (m + 1)).2, zero_add]

private lemma q33 (b : Bool) (ps : List (ℕ × ℤ))
    (hps : ∀ p ∈ ps, 1 ≤ p.1) :
    q6 b (ps.map fun p => List.replicate p.1 p.2).flatten =
      q6 b (ps.map Prod.snd) := by
  induction ps generalizing b with
  | nil => simp [q6]
  | cons p ps ih =>
    have hp1 : 1 ≤ p.1 := hps p (by simp)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hp1
    simp only [List.map_cons, List.flatten_cons, hm]
    rw [q32]
    cases ps with
    | nil => simp [q6]
    | cons q qs =>
      by_cases hx : 0 < p.2
      · simp only [q6, hx, ↓reduceIte]
        congr 1
        exact ih true fun r hr => hps r (by simp [hr])
      · simp only [q6, hx, ↓reduceIte]
        exact ih false fun r hr => hps r (by simp [hr])

private lemma q34 (l : List ℤ) :
    q6 false l.reverse = q6 false l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.reverse_append, List.reverse_singleton]
    conv_lhs => rw [q30]
    conv_rhs => rw [q30]
    have hendx : q28 false [x] = decide (0 < x) := rfl
    rw [hendx]
    cases l with
    | nil => simp [q6, q28]
    | cons a as =>
      have hne : a :: as ≠ [] := List.cons_ne_nil a as
      have hne_rev : (a :: as).reverse ≠ [] := by simp
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne_rev
      have hhead : y = (a :: as).getLast hne := by
        rw [← List.head_reverse hne_rev]
        simp [hy]
      rw [q29 false (a :: as) hne]
      by_cases hx : 0 < x
      · have htrue := q31 (a :: as).reverse
        rw [ih] at htrue
        rw [hy] at htrue ⊢
        rw [← hhead]
        rw [show q6 false [x] = 1 from by simp [q6, hx],
          show decide (0 < x) = true from decide_eq_true hx,
          show q6 (decide (0 < y)) [x] = if 0 < y then 0 else 1 from by
            simp only [q6, hx, ↓reduceIte, add_zero]
            by_cases hy' : 0 < y <;> simp [hy']]
        rw [htrue]
        by_cases hlast : 0 < y
        · simp [q6, hlast]
        · simp [q6, hlast]; omega
      · simp only [q6, hx, ↓reduceIte, decide_false, zero_add, add_zero, ih]

private lemma q35 {h : List ℤ} (hne : h ≠ []) :
    q6 false (h ++ h.reverse.tail) =
      2 * q6 false h - if 0 < h.getLast hne then 1 else 0 := by
  set u := h.dropLast
  set y := h.getLast hne
  have heq : h = u ++ [y] := (List.dropLast_append_getLast hne).symm
  have hne' : u ++ [y] ≠ [] := List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil y [])
  have hrev : (u ++ [y]).reverse.tail = u.reverse := by
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]
  conv_lhs => rw [heq, hrev]
  conv_rhs => rw [heq]
  rw [q30, q29 false (u ++ [y]) hne',
    List.getLast_append_singleton, q30]
  by_cases hy : 0 < y
  · simp only [q6, hy, ↓reduceIte, decide_true]
    have htrue := q31 u.reverse
    rw [q34] at htrue
    cases hu : u with
    | nil => simp [q6, q28]
    | cons a as =>
      have hne_u : u ≠ [] := by rw [hu]; exact List.cons_ne_nil a as
      have hne_rev : u.reverse ≠ [] := by simp [hu]
      obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hne_rev
      have hhead : z = u.getLast hne_u := by
        rw [← List.head_reverse hne_rev]
        simp [hz]
      rw [← hu]
      rw [hz] at htrue ⊢
      rw [q29 false u hne_u, ← hhead]
      by_cases hzpos : 0 < z
      · simp [q6, hzpos] at htrue ⊢; omega
      · simp [q6, hzpos] at htrue ⊢; omega
  · simp only [q6, hy, ↓reduceIte, decide_false, add_zero]
    rw [q34]
    omega

private lemma q36 (n : ℕ) (g : ℕ → ℤ) :
    q6 false ((List.range n).map g) =
      ((Finset.range n).filter fun i => 0 < g i ∧ (i = 0 ∨ g (i - 1) ≤ 0)).card := by
  induction n with
  | zero => simp [q6]
  | succ n ih =>
    rw [List.range_succ, List.map_append, q30, ih, List.map_singleton]
    have hends : q28 false ((List.range n).map g) = false ↔ n = 0 ∨ g (n - 1) ≤ 0 := by
      cases n with
      | zero => simp [q28]
      | succ m =>
        have hmap : (List.range (m + 1)).map g = (List.range m).map g ++ [g m] := by
          rw [List.range_succ, List.map_append, List.map_singleton]
        rw [hmap, q29 false _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.getLast_append_singleton]
        simp [not_lt]
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hlast : 0 < g n ∧ (n = 0 ∨ g (n - 1) ≤ 0)
    · rw [if_pos hlast, Finset.card_insert_of_notMem (by simp)]
      have he : q28 false ((List.range n).map g) = false := hends.mpr hlast.2
      rw [he]
      simp [q6, hlast.1]
    · rw [if_neg hlast]
      by_cases hgn : 0 < g n
      · have hnot : ¬ (n = 0 ∨ g (n - 1) ≤ 0) := fun h => hlast ⟨hgn, h⟩
        have he : q28 false ((List.range n).map g) = true := by
          cases hb : q28 false ((List.range n).map g)
          · exact absurd (hends.mp hb) hnot
          · rfl
        rw [he]
        simp [q6, hgn]
      · simp [q6, hgn]

private lemma q37 (j : ℕ) (hj : 1 ≤ j) :
    (q9 j).Pairwise (· < ·) ∧ (q9 j).toFinset = j.divisors ∧
      q9 j ≠ [] := by
  refine ⟨?_, ?_, ?_⟩
  · exact (List.pairwise_lt_range).filter _
  · ext d
    simp only [List.mem_toFinset, q9, List.mem_filter, List.mem_range,
      Nat.mem_divisors, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hd1, hdj⟩; exact ⟨hdj, by omega⟩
    · rintro ⟨hdj, _⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hj hdj), Nat.pos_of_dvd_of_pos hdj hj, hdj⟩
  · intro h
    have h1 : 1 ∈ q9 j := by
      simp only [q9, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, le_rfl, one_dvd j⟩
    rw [h] at h1
    simp at h1

private lemma q38 {l : List ℕ} (hpw : l.Pairwise (· < ·)) (hne : l ≠ []) :
    q10 l =
      (l.toFinset.filter fun a => a < l.getLast hne ∧ ∀ x ∈ l.toFinset, a < x → 2 * a < x).card := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [q10, Finset.filter_singleton]
    | cons b tail =>
      have hpw' : (b :: tail).Pairwise (· < ·) := List.Pairwise.of_cons hpw
      have hne' : b :: tail ≠ [] := List.cons_ne_nil b tail
      have hab : a < b := List.rel_of_pairwise_cons hpw (by simp)
      have ha_tail : ∀ x ∈ b :: tail, a < x := fun x hx => List.rel_of_pairwise_cons hpw hx
      have hb_le : ∀ x ∈ b :: tail, b ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact (List.rel_of_pairwise_cons hpw' hx').le
      have hlast : (a :: b :: tail).getLast hne = (b :: tail).getLast hne' := rfl
      have hlast_mem : (b :: tail).getLast hne' ∈ b :: tail := List.getLast_mem hne'
      have ha_lt_last : a < (a :: b :: tail).getLast hne := by
        rw [hlast]; exact ha_tail _ hlast_mem
      have ha_iff : (∀ x ∈ (a :: b :: tail).toFinset, a < x → 2 * a < x) ↔ 2 * a < b := by
        constructor
        · intro h; exact h b (by simp) hab
        · intro h x hx hax
          rw [List.mem_toFinset, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · exact lt_of_lt_of_le h (hb_le x hx')
      set S := (b :: tail).toFinset.filter fun u =>
        u < (b :: tail).getLast hne' ∧ ∀ x ∈ (b :: tail).toFinset, u < x → 2 * u < x
      have ha_not_in_S : a ∉ S := by
        simp only [S, Finset.mem_filter, List.mem_toFinset]
        intro h
        exact absurd (ha_tail a h.1) (lt_irrefl a)
      have hcongr :
          ((b :: tail).toFinset.filter fun u =>
            u < (a :: b :: tail).getLast hne ∧
              ∀ x ∈ (a :: b :: tail).toFinset, u < x → 2 * u < x) = S := by
        refine Finset.filter_congr fun u hu => ?_
        rw [List.mem_toFinset] at hu
        have hau : a < u := ha_tail u hu
        constructor
        · rintro ⟨hlt, hall⟩
          exact ⟨by rwa [← hlast], fun x hx hux =>
            hall x (by rw [List.mem_toFinset, List.mem_cons]; exact Or.inr (List.mem_toFinset.mp hx)) hux⟩
        · rintro ⟨hlt, hall⟩
          refine ⟨by rwa [hlast], fun x hx hux => ?_⟩
          rw [List.mem_toFinset, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · exact hall x (List.mem_toFinset.mpr hx') hux
      rw [q10, ih hpw' hne']
      conv_rhs =>
        rw [List.toFinset_cons, Finset.filter_insert]
        simp only [← List.toFinset_cons]
        rw [hcongr]
      by_cases h2ab : 2 * a < b
      · have hPa : a < (a :: b :: tail).getLast hne ∧
            ∀ x ∈ (a :: b :: tail).toFinset, a < x → 2 * a < x := ⟨ha_lt_last, ha_iff.mpr h2ab⟩
        rw [if_pos h2ab, if_pos hPa, Finset.card_insert_of_notMem ha_not_in_S]
        dsimp only [S]
        omega
      · have hnPa : ¬ (a < (a :: b :: tail).getLast hne ∧
            ∀ x ∈ (a :: b :: tail).toFinset, a < x → 2 * a < x) :=
          fun ⟨_, h⟩ => h2ab (ha_iff.mp h)
        rw [if_neg h2ab, if_neg hnPa, zero_add]

private lemma q39 {l : List ℕ} (hpw : l.Pairwise (· < ·)) (hne : l ≠ []) :
    q10 l =
      (l.toFinset.filter fun b => l.head hne < b ∧ ∀ d ∈ l.toFinset, d < b → 2 * d < b).card := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [q10, Finset.filter_singleton]
    | cons b tail =>
      have hpw' : (b :: tail).Pairwise (· < ·) := List.Pairwise.of_cons hpw
      have hne' : b :: tail ≠ [] := List.cons_ne_nil b tail
      have hab : a < b := List.rel_of_pairwise_cons hpw (by simp)
      have hb_le : ∀ x ∈ b :: tail, b ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact (List.rel_of_pairwise_cons hpw' hx').le
      have hb_iff : (∀ d ∈ (a :: b :: tail).toFinset, d < b → 2 * d < b) ↔ 2 * a < b := by
        constructor
        · intro h; exact h a (by simp) hab
        · intro h d hd hdb
          rw [List.mem_toFinset, List.mem_cons] at hd
          rcases hd with rfl | hd'
          · exact h
          · exact absurd hdb (not_lt.mpr (hb_le d hd'))
      set S := (b :: tail).toFinset.filter fun u =>
        (b :: tail).head hne' < u ∧ ∀ d ∈ (b :: tail).toFinset, d < u → 2 * d < u
      have hb_not_in_S : b ∉ S := by
        simp [S]
      have hcongr :
          (tail.toFinset.filter fun u =>
            (a :: b :: tail).head hne < u ∧
              ∀ d ∈ (a :: b :: tail).toFinset, d < u → 2 * d < u) = S := by
        ext u
        simp only [Finset.mem_filter, List.mem_toFinset, List.head_cons, S]
        constructor
        · rintro ⟨hu, _, hall⟩
          have hbu : b < u := List.rel_of_pairwise_cons hpw' hu
          exact ⟨List.mem_cons_of_mem b hu, hbu, fun d hd hdu =>
            hall d (List.mem_cons_of_mem a hd) hdu⟩
        · rintro ⟨hu', hbu, hall⟩
          rcases List.mem_cons.mp hu' with rfl | hut
          · omega
          · refine ⟨hut, lt_trans hab hbu, fun d hd hdu => ?_⟩
            rcases List.mem_cons.mp hd with rfl | hd'
            · have h2b : 2 * b < u := hall b (by simp) hbu
              omega
            · exact hall d hd' hdu
      rw [q10, ih hpw' hne']
      conv_rhs =>
        rw [List.toFinset_cons, Finset.filter_insert, if_neg (by simp [List.head_cons]),
          List.toFinset_cons, Finset.filter_insert]
        simp only [← List.toFinset_cons]
        rw [hcongr]
      by_cases h2ab : 2 * a < b
      · have hPb : (a :: b :: tail).head hne < b ∧
            ∀ d ∈ (a :: b :: tail).toFinset, d < b → 2 * d < b := by
          simp only [List.head_cons]
          exact ⟨hab, hb_iff.mpr h2ab⟩
        rw [if_pos h2ab, if_pos hPb, Finset.card_insert_of_notMem hb_not_in_S]
        dsimp only [S]
        omega
      · have hnPb : ¬ ((a :: b :: tail).head hne < b ∧
            ∀ d ∈ (a :: b :: tail).toFinset, d < b → 2 * d < b) := by
          simp only [List.head_cons]
          exact fun ⟨_, h⟩ => h2ab (hb_iff.mp h)
        rw [if_neg h2ab, if_neg hnPb, zero_add]

private lemma q40 {l : List ℕ} (hpw : l.Pairwise (· < ·)) (hne : l ≠ [])
    {x : ℕ} (hx : x ∈ l) : x ≤ l.getLast hne := by
  have he := List.dropLast_append_getLast hne
  rw [← he] at hpw hx
  rw [List.pairwise_append] at hpw
  rcases List.mem_append.mp hx with h | h
  · exact (hpw.2.2 x h _ (by simp)).le
  · simp at h; omega

private lemma q41 {l : List ℕ} (hpw : l.Pairwise (· < ·)) (hne : l ≠ [])
    {x : ℕ} (hx : x ∈ l) : l.head hne ≤ x := by
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head_cons]
  rcases List.mem_cons.mp hx with rfl | h
  · exact le_rfl
  · exact (List.rel_of_pairwise_cons hpw h).le

private lemma q42 {l : List ℕ} (hne : l ≠ []) (d : ℕ) :
    l.getLastD d = l.getLast hne := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons y ys =>
      simp only [List.getLastD, List.getLast_cons (List.cons_ne_nil y ys)]

private lemma q43 {j : ℕ} (hj : 1 ≤ j) :
    let d_lo := q12 j
    let d_hi := q13 j
    d_lo ∈ j.divisors ∧ d_lo * d_lo ≤ j ∧ 1 ≤ d_lo ∧
      (∀ d ∈ j.divisors, d * d ≤ j → d ≤ d_lo) ∧
      d_lo * d_hi = j ∧ d_hi ∈ j.divisors ∧ d_lo ≤ d_hi ∧
      (∀ d ∈ j.divisors, d ≤ d_lo ∨ d_hi ≤ d) := by
  have hsd := q37 j hj
  set fl := (q9 j).filter fun d => decide (d * d ≤ j)
  have h1_mem : 1 ∈ fl := by
    simp only [fl, List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, by omega⟩
    rw [← List.mem_toFinset, hsd.2.1, Nat.mem_divisors]
    exact ⟨one_dvd j, by omega⟩
  have hfl_ne : fl ≠ [] := by
    intro h; rw [h] at h1_mem; simp at h1_mem
  have hfl_pw : fl.Pairwise (· < ·) := hsd.1.filter _
  have hdlo_eq : q12 j = fl.getLast hfl_ne := by
    rw [q12]
    exact q42 hfl_ne 0
  have hdlo_mem : q12 j ∈ fl := hdlo_eq ▸ List.getLast_mem hfl_ne
  have hdlo_div : q12 j ∈ j.divisors := by
    rw [← hsd.2.1, List.mem_toFinset]
    exact (List.mem_filter.mp hdlo_mem).1
  have hdlo_sq : q12 j * q12 j ≤ j := by
    simpa using (List.mem_filter.mp hdlo_mem).2
  have hdlo_pos : 1 ≤ q12 j := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdlo_div) hj
  have hdlo_max : ∀ d ∈ j.divisors, d * d ≤ j → d ≤ q12 j := by
    intro d hd hdsq
    have hd_fl : d ∈ fl := by
      rw [List.mem_filter]
      exact ⟨by rw [← List.mem_toFinset, hsd.2.1]; exact hd, by simpa using hdsq⟩
    rw [hdlo_eq]
    exact q40 hfl_pw hfl_ne hd_fl
  have hprod : q12 j * q13 j = j := by
    rw [q13]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdlo_div)
  have hdhi_div : q13 j ∈ j.divisors :=
    Nat.mem_divisors.mpr ⟨⟨q12 j, by rw [mul_comm, hprod]⟩, by omega⟩
  have hd_le : q12 j ≤ q13 j := by
    nlinarith
  have hd_dich : ∀ d ∈ j.divisors, d ≤ q12 j ∨ q13 j ≤ d := by
    intro d hd
    by_cases hle : d ≤ q12 j
    · exact Or.inl hle
    · right
      have hsq : j < d * d := by
        by_contra hnsq
        exact hle (hdlo_max d hd (not_lt.mp hnsq))
      have hd_dvd : d ∣ j := Nat.dvd_of_mem_divisors hd
      have hqd_mul : d * (j / d) = j := Nat.mul_div_cancel' hd_dvd
      have hqd_lt : j / d < d := by nlinarith
      have hqd_sq : (j / d) * (j / d) ≤ j := by nlinarith
      have hqd_div : j / d ∈ j.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, by omega⟩
      have hqd_le : j / d ≤ q12 j := hdlo_max (j / d) hqd_div hqd_sq
      have hmul_le : q12 j * q13 j ≤ q12 j * d := by
        conv_lhs => rw [hprod, ← hqd_mul, mul_comm d (j / d)]
        exact Nat.mul_le_mul_right d hqd_le
      exact Nat.le_of_mul_le_mul_left hmul_le hdlo_pos
  exact ⟨hdlo_div, hdlo_sq, hdlo_pos, hdlo_max, hprod, hdhi_div, hd_le, hd_dich⟩

private lemma q44 {j : ℕ} (hj : 1 ≤ j) : q12 j ≤ q0 j := by
  have hspec := q43 hj
  have hR := q15 hj
  set d_lo := q12 j
  have h1 : d_lo * (d_lo + 1) ≤ 2 * j := by nlinarith [hspec.2.1, hspec.2.2.1]
  by_contra hlt
  have hge : q0 j + 1 ≤ d_lo := by omega
  have h2 : (q0 j + 1) * (q0 j + 2) ≤ d_lo * (d_lo + 1) :=
    Nat.mul_le_mul hge (by omega)
  omega

private lemma q45 {j : ℕ} (hj : 1 ≤ j) :
    q3 j (q0 j) = 0 ↔ 2 * q12 j < q13 j := by
  have hR := q15 hj
  have hspec := q43 hj
  set R := q0 j
  set d_lo := q12 j
  set d_hi := q13 j
  have hw_nonneg : 0 ≤ q3 j R := q26 hj hR.1 le_rfl
  constructor
  · intro hw0
    by_contra hle
    have hge : d_hi ≤ 2 * d_lo := by omega
    have hRlt : R < 2 * d_lo := by
      by_contra hRge
      have h2le : 2 * d_lo ≤ R := by omega
      have : 2 * d_lo * (2 * d_lo + 1) ≤ R * (R + 1) := Nat.mul_le_mul h2le (by omega)
      nlinarith [hR.2.1, hspec.2.2.2.2.1, hspec.2.2.1]
    have hpos : 0 < q3 j R :=
      (q27 hj hR.1 le_rfl).mpr ⟨d_lo, hspec.1, q44 hj, hRlt⟩
    omega
  · intro hlt
    have h2le : 2 * d_lo ≤ R := by
      by_contra hRlt
      have hge : R + 1 ≤ 2 * d_lo := by omega
      have : (R + 1) * (R + 2) ≤ 2 * d_lo * (2 * d_lo + 1) := Nat.mul_le_mul hge (by omega)
      nlinarith [hR.2.2, hspec.2.2.2.2.1]
    have hRdhi : R < d_hi := by
      by_contra hge
      have hdle : d_hi ≤ R := by omega
      have : d_hi * (d_hi + 1) ≤ R * (R + 1) := Nat.mul_le_mul hdle (by omega)
      nlinarith [hR.2.1, hspec.2.2.2.2.1]
    have hnpos : ¬ 0 < q3 j R := by
      rw [q27 hj hR.1 le_rfl]
      rintro ⟨d, hd, hdR, hR2d⟩
      rcases hspec.2.2.2.2.2.2.2 d hd with hdl | hdh
      · omega
      · omega
    omega

private lemma q46 {j : ℕ} (hj : 1 ≤ j) :
    (q4 j).getLast (q23 hj) = q3 j (q0 j) := by
  have hR := q15 hj
  set R := q0 j
  have hrange : List.range R = List.range (R - 1) ++ [R - 1] := by
    have : R = (R - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [List.range_succ]
  have htail : q1 j R - q1 j (R + 1) = q1 j R := by
    rw [q17 j hj, Nat.sub_zero]
  have hpos : 1 ≤ q1 j R := q18 hR.1 hR.2.1
  have hsplit : q4 j =
      ((List.range (R - 1)).map fun idx =>
        List.replicate (q1 j (idx + 1) - q1 j (idx + 2))
          (q3 j (idx + 1))).flatten ++
      List.replicate (q1 j R) (q3 j R) := by
    rw [q4, hrange, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    dsimp only
    rw [show R - 1 + 1 = R by omega, show R + 1 = R + 1 from rfl, htail]
  have hrep_ne : List.replicate (q1 j R) (q3 j R) ≠ [] := by
    intro h
    have hl := List.length_replicate (n := q1 j R) (a := q3 j R)
    rw [h, List.length_nil] at hl
    omega
  conv_lhs =>
    simp only [hsplit]
    rw [List.getLast_append_right hrep_ne, List.getLast_replicate]

private lemma q47 (j : ℕ) (hj : 1 ≤ j) :
    q7 j = q11 j := by
  have hR := q15 hj
  have hspec := q43 hj
  have hsd := q37 j hj
  set R := q0 j
  set d_lo := q12 j
  set d_hi := q13 j
  have hhalf_runs :
      q6 false (q4 j) =
        1 + (j.divisors.filter fun b =>
          2 ≤ b ∧ b ≤ d_lo ∧ ∀ d ∈ j.divisors, d < b → 2 * d < b).card := by
    rw [q4]
    have hps : ∀ p ∈ (List.range R).map (fun idx =>
        (q1 j (idx + 1) - q1 j (idx + 2), q3 j (idx + 1))), 1 ≤ p.1 := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨idx, hidx, rfl⟩ := hp
      rw [List.mem_range] at hidx
      have hgt := q19 hj (by omega : 1 ≤ idx + 1) (by omega : idx + 1 ≤ R)
      rw [show idx + 1 + 1 = idx + 2 by omega] at hgt
      omega
    have heq_map :
        ((List.range R).map fun idx =>
          List.replicate (q1 j (idx + 1) - q1 j (idx + 2))
            (q3 j (idx + 1))) =
        ((List.range R).map fun idx =>
          (q1 j (idx + 1) - q1 j (idx + 2),
            q3 j (idx + 1))).map (fun p => List.replicate p.1 p.2) := by
      rw [List.map_map]; rfl
    rw [heq_map, q33 false _ hps, List.map_map]
    change q6 false ((List.range R).map fun idx => q3 j (idx + 1)) = _
    rw [q36]
    have h0_in : 0 ∈ (Finset.range R).filter fun i =>
        0 < q3 j (i + 1) ∧ (i = 0 ∨ q3 j (i - 1 + 1) ≤ 0) := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hR.1, ?_, Or.inl rfl⟩
      exact (q27 hj le_rfl hR.1).mpr
        ⟨1, Nat.mem_divisors.mpr ⟨one_dvd j, by omega⟩, le_rfl, by omega⟩
    have hsplit0 := Finset.card_erase_add_one h0_in
    rw [← hsplit0, add_comm]
    congr 1
    refine Finset.card_nbij' (fun i => i + 1) (fun b => b - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hi ⊢
      obtain ⟨hi0, hiR, hwi, hprev⟩ := hi
      have hprev0 := hprev.resolve_left hi0
      rw [show i - 1 + 1 = i by omega] at hprev0
      have hk1 : 1 ≤ i + 1 := by omega
      have hkR : i + 1 ≤ R := by omega
      have h1i : 1 ≤ i := by omega
      have hiR' : i ≤ R := by omega
      have hpos : ∃ d ∈ j.divisors, d ≤ i + 1 ∧ i + 1 < 2 * d :=
        (q27 hj hk1 hkR).mp hwi
      have hnpos : ¬ ∃ d ∈ j.divisors, d ≤ i ∧ i < 2 * d := by
        rw [← q27 hj h1i hiR']
        omega
      obtain ⟨d, hd, hdi, hid2⟩ := hpos
      have hd_eq : d = i + 1 := by
        by_contra hne
        have hdi' : d ≤ i := by omega
        exact hnpos ⟨d, hd, hdi', by omega⟩
      have hgap : ∀ x ∈ j.divisors, x < d → 2 * x < d := by
        intro x hx hxd
        by_contra hge
        have : x ≤ d - 1 := by omega
        have : d - 1 < 2 * x := by omega
        exact hnpos ⟨x, hx, by omega, by omega⟩
      have hd_lo_le : d ≤ d_lo := by
        by_contra hd_gt
        rcases hspec.2.2.2.2.2.2.2 d hd with hdl | hdh
        · exact hd_gt hdl
        · have hquot_div : j / d ∈ j.divisors :=
            Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩
          have hquot_mul : d * (j / d) = j := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hquot_le : j / d ≤ d_lo := by
            have : d_lo * d_hi = d * (j / d) := hspec.2.2.2.2.1.trans hquot_mul.symm
            nlinarith [hspec.2.2.1]
          have hquot_lt : j / d < d := by omega
          have hq2 : 2 * (j / d) < d := hgap (j / d) hquot_div hquot_lt
          have hd2j : d * (d + 1) ≤ 2 * j :=
            le_trans (Nat.mul_le_mul (hd_eq ▸ hkR) (by omega)) hR.2.1
          nlinarith
      rw [← hd_eq]
      exact ⟨hd, by omega, hd_lo_le, hgap⟩
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hb ⊢
      obtain ⟨hb_div, hb2, hbdlo, hgap⟩ := hb
      have hbR : b ≤ R := le_trans hbdlo (q44 hj)
      have hbpos : 0 < q3 j b :=
        (q27 hj (by omega) hbR).mpr ⟨b, hb_div, le_rfl, by omega⟩
      have hprev : q3 j (b - 1) ≤ 0 := by
        by_contra hgt
        have hpos' : 0 < q3 j (b - 1) := by omega
        obtain ⟨d, hd, hdb, hbd⟩ := (q27 hj (by omega) (by omega)).mp hpos'
        have h2d := hgap d hd (by omega)
        omega
      refine ⟨by omega, by omega, ?_, Or.inr ?_⟩
      · rwa [show b - 1 + 1 = b by omega]
      · rwa [show b - 1 - 1 + 1 = b - 1 by omega]
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_erase] at hi
      dsimp only
      omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter] at hb
      have hb2 : 2 ≤ b := hb.2.1
      dsimp only
      omega
  rw [q7, q5, q35 (q23 hj),
    q46 hj, hhalf_runs]
  have hwpos_iff : 0 < q3 j R ↔ ¬ 2 * d_lo < d_hi := by
    have hnn := q26 hj hR.1 le_rfl
    have hz := q45 hj
    dsimp only [R, d_lo, d_hi] at hnn hz ⊢
    omega
  have hfin : (q9 j).toFinset = j.divisors := hsd.2.1
  have hlast_eq : (q9 j).getLast hsd.2.2 = j := by
    have hm : j ∈ q9 j := by
      rw [← List.mem_toFinset, hsd.2.1, Nat.mem_divisors]
      exact ⟨dvd_rfl, by omega⟩
    have hle : j ≤ (q9 j).getLast hsd.2.2 :=
      q40 hsd.1 hsd.2.2 hm
    have hmem : (q9 j).getLast hsd.2.2 ∈ j.divisors :=
      (Finset.ext_iff.mp hsd.2.1 _).mp (List.mem_toFinset.mpr (List.getLast_mem hsd.2.2))
    rw [Nat.mem_divisors] at hmem
    exact le_antisymm (Nat.le_of_dvd hj hmem.1) hle
  conv_rhs =>
    rw [q11, if_neg (Nat.ne_of_gt hj), q38 hsd.1 hsd.2.2,
      hlast_eq, hfin]
  set G := j.divisors.filter fun a => a < j ∧ ∀ x ∈ j.divisors, a < x → 2 * a < x
  set G_lt := G.filter (· < d_lo)
  set G_mid := G.filter (fun a => a = d_lo ∧ d_lo < d_hi)
  set G_gt := G.filter (d_hi ≤ ·)
  have hG_part : G_lt ∪ G_mid ∪ G_gt = G := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, G_lt, G_mid, G_gt]
    constructor
    · rintro ((ha | ha) | ha) <;> exact ha.1
    · intro ha
      rcases hspec.2.2.2.2.2.2.2 a (Finset.mem_filter.mp ha).1 with hal | hah
      · by_cases heq : a = d_lo
        · subst heq
          by_cases hlt : d_lo < d_hi
          · exact Or.inl (Or.inr ⟨ha, rfl, hlt⟩)
          · have hdh_eq : d_hi = d_lo := le_antisymm (not_lt.mp hlt) hspec.2.2.2.2.2.2.1
            exact Or.inr ⟨ha, by omega⟩
        · exact Or.inl (Or.inl ⟨ha, by omega⟩)
      · exact Or.inr ⟨ha, hah⟩
  have hdisj1 : Disjoint G_lt G_mid := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter, G_lt, G_mid] at h1 h2
    omega
  have hdisj2 : Disjoint (G_lt ∪ G_mid) G_gt := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, G_lt, G_mid, G_gt] at h1 h2
    rcases h1 with h | h <;> omega
  have hG_card : G.card = G_lt.card + G_mid.card + G_gt.card := by
    rw [← hG_part, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hG_mid_card : G_mid.card = if 2 * d_lo < d_hi then 1 else 0 := by
    by_cases h2 : 2 * d_lo < d_hi
    · have hmem : d_lo ∈ G := by
        simp only [G, Finset.mem_filter]
        refine ⟨hspec.1, by nlinarith [hspec.2.2.2.2.1], fun x hx hdx => ?_⟩
        rcases hspec.2.2.2.2.2.2.2 x hx with hxl | hxh
        · omega
        · omega
      have hsingle : G_mid = {d_lo} := by
        ext a
        simp only [G_mid, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl, _⟩; rfl
        · rintro rfl; exact ⟨hmem, rfl, by omega⟩
      rw [hsingle, Finset.card_singleton, if_pos h2]
    · have hemp : G_mid = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [G_mid, G, Finset.mem_filter] at ha
        obtain ⟨⟨_, _, hgap⟩, rfl, hlt⟩ := ha
        have : 2 * d_lo < d_hi := hgap d_hi hspec.2.2.2.2.2.1 hlt
        exact h2 this
      rw [hemp, Finset.card_empty, if_neg h2]
  set H_lo := j.divisors.filter fun b => 2 ≤ b ∧ b ≤ d_lo ∧ ∀ d ∈ j.divisors, d < b → 2 * d < b
  have hG_gt_card : G_gt.card = H_lo.card := by
    refine Finset.card_nbij' (fun a => j / a) (fun b => j / b) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, G_gt, G, H_lo, Finset.mem_filter] at ha ⊢
      obtain ⟨⟨ha_div, haj, hgap⟩, hdhi⟩ := ha
      obtain ⟨hdvd, hj0⟩ := Nat.mem_divisors.mp ha_div
      have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos hdvd hj
      have hmul : a * (j / a) = j := Nat.mul_div_cancel' hdvd
      have hb_div : j / a ∈ j.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hj0⟩
      have hb2 : 2 ≤ j / a := by nlinarith
      have hbdlo : j / a ≤ d_lo := by nlinarith [hspec.2.2.2.2.1]
      refine ⟨hb_div, hb2, hbdlo, fun d hd hdb => ?_⟩
      have hd_dvd : d ∣ j := Nat.dvd_of_mem_divisors hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hj
      have hdmul : d * (j / d) = j := Nat.mul_div_cancel' hd_dvd
      have hjd_div : j / d ∈ j.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hj0⟩
      have hlt_a : a < j / d := by nlinarith
      have hgap' : 2 * a < j / d := hgap (j / d) hjd_div hlt_a
      nlinarith
    · intro b hb
      simp only [Finset.mem_coe, H_lo, G_gt, G, Finset.mem_filter] at hb ⊢
      obtain ⟨hb_div, hb2, hbdlo, hgap⟩ := hb
      obtain ⟨hdvd, hj0⟩ := Nat.mem_divisors.mp hb_div
      have hmul : b * (j / b) = j := Nat.mul_div_cancel' hdvd
      have ha_div : j / b ∈ j.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hj0⟩
      have haj : j / b < j := by nlinarith
      have hadhi : d_hi ≤ j / b := by nlinarith [hspec.2.2.2.2.1]
      refine ⟨⟨ha_div, haj, fun x hx hax => ?_⟩, hadhi⟩
      have hx_dvd : x ∣ j := Nat.dvd_of_mem_divisors hx
      have hx_pos : 1 ≤ x := Nat.pos_of_dvd_of_pos hx_dvd hj
      have hxmul : x * (j / x) = j := Nat.mul_div_cancel' hx_dvd
      have hjx_div : j / x ∈ j.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hx_dvd, hj0⟩
      have hlt_b : j / x < b := by nlinarith
      have hgap' : 2 * (j / x) < b := hgap (j / x) hjx_div hlt_b
      nlinarith
    · intro a ha
      simp only [Finset.mem_coe, G_gt, G, Finset.mem_filter, Nat.mem_divisors] at ha
      exact Nat.div_div_self ha.1.1.1 (by omega)
    · intro b hb
      simp only [Finset.mem_coe, H_lo, Finset.mem_filter, Nat.mem_divisors] at hb
      exact Nat.div_div_self hb.1.1 (by omega)
  have hG_lt_card : G_lt.card = H_lo.card := by
    set l_lo := (q9 j).filter fun d => decide (d ≤ d_lo)
    set D_lo := j.divisors.filter (· ≤ d_lo)
    have hmemD : ∀ {u : ℕ}, u ∈ D_lo ↔ u ∈ j.divisors ∧ u ≤ d_lo := fun {_} => Finset.mem_filter
    have hl_pw : l_lo.Pairwise (· < ·) := hsd.1.filter _
    have hl_1 : 1 ∈ l_lo := by
      simp only [l_lo, List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, hspec.2.2.1⟩
      rw [← List.mem_toFinset, hfin, Nat.mem_divisors]
      exact ⟨one_dvd j, by omega⟩
    have hl_ne : l_lo ≠ [] := by
      intro h; rw [h] at hl_1; simp at hl_1
    have hl_fin : l_lo.toFinset = D_lo := by
      ext d
      simp only [l_lo, D_lo, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_filter]
      rw [← hfin, List.mem_toFinset]
    have hl_last : l_lo.getLast hl_ne = d_lo := by
      have hm : d_lo ∈ l_lo := by
        rw [← List.mem_toFinset, hl_fin, hmemD]
        exact ⟨hspec.1, le_rfl⟩
      have h1 : d_lo ≤ l_lo.getLast hl_ne := q40 hl_pw hl_ne hm
      have h2 := List.getLast_mem hl_ne
      rw [← List.mem_toFinset, hl_fin, hmemD] at h2
      exact le_antisymm h2.2 h1
    have hl_head : l_lo.head hl_ne = 1 := by
      have h1 : l_lo.head hl_ne ≤ 1 := q41 hl_pw hl_ne hl_1
      have h2 := List.head_mem hl_ne
      rw [← List.mem_toFinset, hl_fin, hmemD, Nat.mem_divisors] at h2
      have := Nat.pos_of_dvd_of_pos h2.1.1 hj
      omega
    have hL := q38 hl_pw hl_ne
    have hR' := q39 hl_pw hl_ne
    rw [hl_last, hl_fin] at hL
    rw [hl_head, hl_fin] at hR'
    have hGlt_eq : G_lt = D_lo.filter
        fun a => a < d_lo ∧ ∀ x ∈ D_lo, a < x → 2 * a < x := by
      ext a
      simp only [G_lt, G, Finset.mem_filter]
      constructor
      · rintro ⟨⟨ha, _, hgap⟩, hadlo⟩
        exact ⟨hmemD.mpr ⟨ha, hadlo.le⟩, hadlo, fun x hx hax => hgap x (hmemD.mp hx).1 hax⟩
      · rintro ⟨haD, hadlo, hgap⟩
        obtain ⟨ha, _⟩ := hmemD.mp haD
        have h2d : 2 * a < d_lo := hgap d_lo (hmemD.mpr ⟨hspec.1, le_rfl⟩) hadlo
        refine ⟨⟨ha, lt_of_lt_of_le hadlo (le_trans hspec.2.2.2.2.2.2.1
          (Nat.le_of_dvd hj (Nat.dvd_of_mem_divisors hspec.2.2.2.2.2.1))), fun x hx hax => ?_⟩,
          hadlo⟩
        by_cases hxd : x ≤ d_lo
        · exact hgap x (hmemD.mpr ⟨hx, hxd⟩) hax
        · omega
    have hHlo_eq : H_lo = D_lo.filter
        fun b => 1 < b ∧ ∀ d ∈ D_lo, d < b → 2 * d < b := by
      ext b
      simp only [H_lo, Finset.mem_filter]
      constructor
      · rintro ⟨hb, hb2, hbdlo, hgap⟩
        exact ⟨hmemD.mpr ⟨hb, hbdlo⟩, by omega, fun d hd hdb => hgap d (hmemD.mp hd).1 hdb⟩
      · rintro ⟨hbD, hb1, hgap⟩
        obtain ⟨hb, hbdlo⟩ := hmemD.mp hbD
        exact ⟨hb, by omega, hbdlo, fun d hd hdb =>
          hgap d (hmemD.mpr ⟨hd, by omega⟩) hdb⟩
    rw [← hGlt_eq] at hL
    rw [← hHlo_eq] at hR'
    exact hL.symm.trans hR'
  rw [hG_card, hG_lt_card, hG_mid_card, hG_gt_card]
  dsimp only [R, d_lo, d_hi] at hwpos_iff ⊢
  by_cases h2 : 2 * q12 j < q13 j
  · have hnw : ¬ 0 < q3 j (q0 j) := by rw [hwpos_iff]; simp [h2]
    rw [if_neg hnw, if_pos h2]
    omega
  · have hw : 0 < q3 j (q0 j) := hwpos_iff.mpr h2
    rw [if_pos hw, if_neg h2]
    omega

private lemma q48 {j : ℕ} (hj : 1 ≤ j) :
    (q5 j)[j - 1]? = some (q3 j (q0 j)) := by
  have hhalf_len : (q4 j).length = j := q22 hj
  rw [q5, List.getElem?_append_left (by omega)]
  have hlast : (q4 j)[j - 1]? =
      some ((q4 j).getLast (q23 hj)) := by
    rw [List.getLast_eq_getElem, List.getElem?_eq_getElem (by omega)]
    simp [hhalf_len]
  rw [hlast, q46 hj]

private lemma q49 {j : ℕ} (hj2 : 2 ≤ j)
    (htR1 : q1 j (q0 j) = 1) :
    2 ≤ q0 j ∧
      (q5 j)[j - 2]? = some (q3 j (q0 j - 1)) := by
  have hj : 1 ≤ j := by omega
  have hR := q15 hj
  set R := q0 j
  have hR2 : 2 ≤ R := by
    by_contra hR1
    have hReq1 : R = 1 := by omega
    rw [hReq1, q16 hj] at htR1
    omega
  refine ⟨hR2, ?_⟩
  have hhalf_len : (q4 j).length = j := q22 hj
  have hrange1 : List.range R = List.range (R - 2) ++ [R - 2, R - 1] := by
    have : R = (R - 2) + 1 + 1 := by omega
    conv_lhs => rw [this]
    rw [List.range_succ, List.range_succ, List.append_assoc, List.singleton_append,
      show R - 2 + 1 = R - 1 by omega]
  have hsplit2 : q4 j =
      ((List.range (R - 2)).map fun idx =>
        List.replicate (q1 j (idx + 1) - q1 j (idx + 2))
          (q3 j (idx + 1))).flatten ++
      List.replicate (q1 j (R - 1) - 1) (q3 j (R - 1)) ++
      [q3 j R] := by
    rw [q4, hrange1, List.map_append, List.flatten_append, List.map_cons,
      List.map_singleton, List.flatten_cons, List.flatten_singleton]
    dsimp only
    rw [show R - 2 + 1 = R - 1 by omega, show R - 1 + 1 = R by omega,
      q17 j hj, Nat.sub_zero, htR1, List.replicate_one, List.append_assoc]
  have hlen1 : (((List.range (R - 2)).map fun idx =>
      List.replicate (q1 j (idx + 1) - q1 j (idx + 2))
        (q3 j (idx + 1))).flatten ++
      List.replicate (q1 j (R - 1) - 1) (q3 j (R - 1))).length = j - 1 := by
    have hlen_full := q22 hj
    rw [hsplit2, List.length_append, List.length_singleton] at hlen_full
    omega
  have hrep1_ne : List.replicate (q1 j (R - 1) - 1) (q3 j (R - 1)) ≠ [] := by
    have hgt := q19 hj (by omega : 1 ≤ R - 1) (by omega)
    rw [show R - 1 + 1 = R by omega, htR1] at hgt
    intro h
    have hl := List.length_replicate (n := q1 j (R - 1) - 1) (a := q3 j (R - 1))
    rw [h, List.length_nil] at hl
    omega
  rw [q5, List.getElem?_append_left (by omega), hsplit2,
    List.getElem?_append_left (by omega)]
  have hlast_p : (((List.range (R - 2)).map fun idx =>
      List.replicate (q1 j (idx + 1) - q1 j (idx + 2))
        (q3 j (idx + 1))).flatten ++
      List.replicate (q1 j (R - 1) - 1) (q3 j (R - 1))).getLast
        (List.append_ne_nil_of_right_ne_nil _ hrep1_ne) = q3 j (R - 1) := by
    rw [List.getLast_append_right hrep1_ne, List.getLast_replicate]
  rw [List.getLast_eq_getElem] at hlast_p
  rw [List.getElem?_eq_getElem (by omega)]
  have hidx : j - 2 = (((List.range (R - 2)).map fun idx =>
      List.replicate (q1 j (idx + 1) - q1 j (idx + 2))
        (q3 j (idx + 1))).flatten ++
      List.replicate (q1 j (R - 1) - 1) (q3 j (R - 1))).length - 1 := by omega
  simp_rw [hidx]
  rw [hlast_p]

private lemma q50 (j : ℕ) (hj : 1 ≤ j) :
    q8 j ↔ 2 * q12 j = q13 j - 1 := by
  have hspec := q43 hj
  have hR := q15 hj
  set R := q0 j
  set d_lo := q12 j
  set d_hi := q13 j
  have hhalf_len : (q4 j).length = j := q22 hj
  constructor
  · rintro ⟨hj2, hj1, w, hj2w, hwpos⟩
    rw [q48 hj, Option.some.injEq] at hj1
    have h2lt : 2 * d_lo < d_hi := (q45 hj).mp hj1
    have h2le : 2 * d_lo ≤ R := by
      by_contra hlt
      have : R + 1 ≤ 2 * d_lo := by omega
      have : (R + 1) * (R + 2) ≤ 2 * d_lo * (2 * d_lo + 1) := Nat.mul_le_mul this (by omega)
      nlinarith [hR.2.2, hspec.2.2.2.2.1]
    have hRdhi : R < d_hi := by
      by_contra hge
      have : d_hi ≤ R := by omega
      have : d_hi * (d_hi + 1) ≤ R * (R + 1) := Nat.mul_le_mul this (by omega)
      nlinarith [hR.2.1, hspec.2.2.2.2.1]
    have htR1 : q1 j R = 1 := by
      by_contra hne
      have hpos : 1 ≤ q1 j R := q18 hR.1 hR.2.1
      have h2t : 2 ≤ q1 j R := by omega
      have hrange : List.range R = List.range (R - 1) ++ [R - 1] := by
        have : R = (R - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [List.range_succ]
      have htail : q1 j R - q1 j (R + 1) = q1 j R := by
        rw [q17 j hj, Nat.sub_zero]
      have hsplit : q4 j =
          ((List.range (R - 1)).map fun idx =>
            List.replicate (q1 j (idx + 1) - q1 j (idx + 2))
              (q3 j (idx + 1))).flatten ++
          List.replicate (q1 j R) (q3 j R) := by
        rw [q4, hrange, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton]
        dsimp only
        rw [show R - 1 + 1 = R by omega, show R + 1 = R + 1 from rfl, htail]
      have hpref_len : (((List.range (R - 1)).map fun idx =>
          List.replicate (q1 j (idx + 1) - q1 j (idx + 2))
            (q3 j (idx + 1))).flatten).length = j - q1 j R := by
        rw [q21 hj (by omega), q16 hj,
          show R - 1 + 1 = R by omega]
      have ht_le : q1 j R ≤ j :=
        le_trans (q20 hj le_rfl hR.1 (by omega)) (q16 hj).le
      have hget2 : (q5 j)[j - 2]? = some (q3 j R) := by
        rw [q5, List.getElem?_append_left (by omega), hsplit,
          List.getElem?_append_right (by omega), hpref_len]
        have : j - 2 - (j - q1 j R) < q1 j R := by omega
        simp [this]
      rw [hget2, Option.some.injEq] at hj2w
      subst hj2w
      rw [hj1] at hwpos
      exact absurd hwpos (lt_irrefl 0)
    obtain ⟨hR2, hget2⟩ := q49 hj2 htR1
    rw [hget2, Option.some.injEq] at hj2w
    subst hj2w
    have hReq : R = 2 * d_lo := by
      by_contra hne
      have h2le' : 2 * d_lo ≤ R - 1 := by omega
      have hnpos : ¬ 0 < q3 j (R - 1) := by
        rw [q27 hj (by omega) (by omega)]
        rintro ⟨d, hd, hdr, hrd⟩
        rcases hspec.2.2.2.2.2.2.2 d hd with hdl | hdh
        · omega
        · omega
      exact hnpos hwpos
    rw [hReq, q1, if_pos ⟨by omega, by rw [← hReq]; exact hR.2.1⟩] at htR1
    have hnum_lt : 2 * (j + 1) - 2 * d_lo * (2 * d_lo + 1) + 2 * (2 * d_lo) - 1 <
        2 * (2 * (2 * d_lo)) := by
      have : (2 * (j + 1) - 2 * d_lo * (2 * d_lo + 1) + 2 * (2 * d_lo) - 1) /
          (2 * (2 * d_lo)) < 2 := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp this
    have h2le_prod : 2 * d_lo * (2 * d_lo + 1) ≤ 2 * j := by rw [← hReq]; exact hR.2.1
    have hnum_lt' : 2 * j - 2 * d_lo * (2 * d_lo + 1) + 4 * d_lo + 1 < 8 * d_lo := by omega
    have hsub : (2 * j - 2 * d_lo * (2 * d_lo + 1)) + 2 * d_lo * (2 * d_lo + 1) =
        2 * d_lo * d_hi := by
      rw [Nat.sub_add_cancel h2le_prod, ← hspec.2.2.2.2.1]; ring
    have hdiff_lt : d_hi < 2 * d_lo + 3 := by nlinarith [hspec.2.2.1]
    have hne_2p2 : d_hi ≠ 2 * d_lo + 2 := by
      intro heq
      have hdiv1 : d_lo + 1 ∣ j := ⟨2 * d_lo, by rw [← hspec.2.2.2.2.1, heq]; ring⟩
      have hsq : (d_lo + 1) * (d_lo + 1) ≤ j := by
        rw [← hspec.2.2.2.2.1, heq]
        nlinarith [hspec.2.2.1]
      have hle_max := hspec.2.2.2.1 (d_lo + 1)
        (Nat.mem_divisors.mpr ⟨hdiv1, by omega⟩) hsq
      omega
    omega
  · intro heq
    have hdhi : d_hi = 2 * d_lo + 1 := by omega
    have hj_eq : j = d_lo * (2 * d_lo + 1) := by rw [← hspec.2.2.2.2.1, hdhi]
    have hj2 : 2 ≤ j := by nlinarith [hspec.2.2.1]
    have hReq : R = 2 * d_lo := by
      have hlo : 2 * d_lo * (2 * d_lo + 1) ≤ 2 * j := by rw [hj_eq]; ring_nf; exact le_rfl
      have hhi : 2 * j < (2 * d_lo + 1) * (2 * d_lo + 2) := by nlinarith [hj_eq, hspec.2.2.1]
      nlinarith [hR.2.1, hR.2.2]
    have h2lt : 2 * d_lo < d_hi := by omega
    have hwR0 : q3 j R = 0 := (q45 hj).mpr h2lt
    have htR1 : q1 j R = 1 := by
      rw [hReq, q1, if_pos ⟨by omega, by rw [← hReq]; exact hR.2.1⟩]
      have h2j_eq : 2 * (j + 1) = 2 * d_lo * (2 * d_lo + 1) + 2 := by rw [hj_eq]; ring
      rw [h2j_eq, Nat.add_sub_cancel_left, show 2 + 2 * (2 * d_lo) - 1 = 4 * d_lo + 1 by omega,
        show 2 * (2 * d_lo) = 4 * d_lo by omega]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    obtain ⟨hR2, hget2⟩ := q49 hj2 htR1
    have hwRm1 : 0 < q3 j (R - 1) := by
      rw [q27 hj (by omega) (by omega)]
      refine ⟨d_lo, hspec.1, by omega, by omega⟩
    have hget1 : (q5 j)[j - 1]? = some 0 := by
      rw [q48 hj, hwR0]
    exact ⟨hj2, hget1, q3 j (R - 1), hget2, hwRm1⟩

private theorem q51 :
    ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, 1 ≤ j →
      ((q7 j = 2 * k ∧ q8 j) ↔
       (q11 j = 2 * k ∧ 2 * q12 j = q13 j - 1)) := by
  intro k _ j hj
  rw [q47 j hj, q50 j hj]

end OMA.P_oeis_a395156

open OMA.S_oeis_a395156 in
theorem OMA.transfer_source_A395156 :
    ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, 1 ≤ j →
      ((q7 j = 2 * k ∧ q8 j) ↔
       (q11 j = 2 * k ∧ 2 * q12 j = q13 j - 1)) :=
  OMA.P_oeis_a395156.q51

namespace OMA.P_oeis_a395156

open OMA.S_oeis_a395156

private theorem q52 (j : ℕ) (hj : 1 ≤ j) :
    OMA.S_oeis_a394791.srsMeetAtCenter j ↔ q8 j := by
  change (2 ≤ j ∧ (q4 j).getD (j - 1) 0 = 0 ∧
    0 < (q4 j).getD (j - 2) 0) ↔ q8 j
  have len := q22 hj
  have full (i : ℕ) (hi : i < j) :
      (q5 j)[i]? = some ((q4 j).getD i 0) := by
    have ih : i < (q4 j).length := by omega
    rw [q5, List.getElem?_append_left ih, List.getElem?_eq_getElem ih, List.getD_eq_getElem _ _ ih]
  unfold q8
  by_cases hj2 : 2 ≤ j
  · simp [hj2, full (j - 1) (by omega), full (j - 2) (by omega)]
  · simp [hj2]

private theorem q53 (j : ℕ) (hj : 1 ≤ j) :
    OMA.S_oeis_a394791.a033676 j = q12 j ∧
    OMA.S_oeis_a394791.a033677 j = q13 j := by
  obtain ⟨hlo, hlosq, hlopos, hlomax, hprod, hhi, hlohi, hsplit⟩ := q43 hj
  have lo_mem : q12 j ∈ j.divisors.filter (fun d => d * d ≤ j) :=
    Finset.mem_filter.mpr ⟨hlo, hlosq⟩
  have hi_mem : q13 j ∈ j.divisors.filter (fun d => j ≤ d * d) := by
    refine Finset.mem_filter.mpr ⟨hhi, ?_⟩
    calc
      j = q12 j * q13 j := hprod.symm
      _ ≤ q13 j * q13 j := Nat.mul_le_mul_right _ hlohi
  have lo_nonempty : (j.divisors.filter fun d => d * d ≤ j).Nonempty := ⟨_, lo_mem⟩
  have hi_nonempty : (j.divisors.filter fun d => j ≤ d * d).Nonempty := ⟨_, hi_mem⟩
  constructor
  · rw [OMA.S_oeis_a394791.a033676, dif_pos lo_nonempty]
    apply le_antisymm
    · have hmem := Finset.mem_filter.mp (Finset.max'_mem _ lo_nonempty)
      exact hlomax _ hmem.1 hmem.2
    · exact Finset.le_max' _ _ lo_mem
  · rw [OMA.S_oeis_a394791.a033677, dif_pos hi_nonempty]
    apply le_antisymm
    · exact Finset.min'_le _ _ hi_mem
    · apply Finset.le_min'
      intro d hd
      obtain ⟨hdiv, hsq⟩ := Finset.mem_filter.mp hd
      rcases hsplit d hdiv with hle | hge
      · have hdlo2 : d * d ≤ q12 j * q12 j := Nat.mul_le_mul hle hle
        have hprodbound : q12 j * q13 j ≤ q12 j * q12 j :=
          hprod.trans_le (hsq.trans hdlo2)
        have heq : q13 j = q12 j :=
          le_antisymm (Nat.le_of_mul_le_mul_left hprodbound hlopos) hlohi
        rw [heq]
        have hsqlo : q12 j * q12 j ≤ d * d := by simpa [heq] using hprod.le.trans hsq
        nlinarith
      · exact hge

private theorem q54 (xs : List ℤ) (b : Bool) :
    OMA.S_oeis_a394791.countPosRunsAux b xs = q6 b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp [OMA.S_oeis_a394791.countPosRunsAux, q6, ih]

private theorem q55 : ∀ xs : List ℕ,
    OMA.S_oeis_a394791.countDenseGaps xs = q10 xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [OMA.S_oeis_a394791.countDenseGaps, q10, q55 (b :: rest)]

private theorem q56 (j : ℕ) :
    OMA.S_oeis_a394791.srsNumParts j = q7 j := by
  exact q54 (q5 j) false

private theorem q57 (j : ℕ) :
    OMA.S_oeis_a394791.numTwoDenseSublists j = q11 j := by
  simp [OMA.S_oeis_a394791.numTwoDenseSublists, q11, q55,
    show OMA.S_oeis_a394791.sortedDivisors j = q9 j from rfl]

end OMA.P_oeis_a395156

theorem OMA.solution : type_of% @OMA.S_oeis_a394791.main := by
  intro n hn
  unfold OMA.S_oeis_a394791.a OMA.S_oeis_a394791.a_dense
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq]
  by_cases hj : 1 ≤ j
  · have hp := OMA.transfer_source_A395156 n hn j hj
    obtain ⟨hlo, hhi⟩ := OMA.P_oeis_a395156.q53 j hj
    have hapos : 0 < OMA.S_oeis_a395156.q13 j := by
      obtain ⟨_, _, hpos, _, hprod, _⟩ := OMA.P_oeis_a395156.q43 hj
      by_contra! hz
      simp [show OMA.S_oeis_a395156.q13 j = 0 by omega] at hprod
      omega
    rw [OMA.P_oeis_a395156.q56, OMA.P_oeis_a395156.q57,
      OMA.P_oeis_a395156.q52 j hj, hlo, hhi]
    change ((1 ≤ j ∧ OMA.S_oeis_a395156.q7 j = 2 * n ∧
      OMA.S_oeis_a395156.q8 j) ↔
      (1 ≤ j ∧ OMA.S_oeis_a395156.q11 j = 2 * n ∧
       2 * OMA.S_oeis_a395156.q12 j + 1 = OMA.S_oeis_a395156.q13 j))
    have he : (2 * OMA.S_oeis_a395156.q12 j + 1 = OMA.S_oeis_a395156.q13 j) ↔
      (2 * OMA.S_oeis_a395156.q12 j = OMA.S_oeis_a395156.q13 j - 1) := by omega
    simpa [hj, he] using hp
  · simp [hj]

