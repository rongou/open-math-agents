import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R2
import Mathlib

-- Step Goormaghtigh.goormaghtigh_conjecture.R1.H1.R2.H1: hypothesis H1 of reduction
-- Goormaghtigh.goormaghtigh_conjecture.R1.H1.R2
-- Credit: @mjkang-estrella
-- H1 := ∀ x n : ℕ, 3 ≤ x → 5 ≤ n → Odd n → n ≠ 5 → n ≠ 13 →
--     x ^ 2 + x + 1 = 2 ^ n - 1 → False
--
-- Source and change notice: the integer proof of the Ramanujan--Nagell theorem below is
-- adapted from `OMArn202274H1` in `proofs/oeis-a202274.R1.H1.lean` (step
-- `oeis-a202274.R1.H1`, main blob 5e4f2d1927ba8e34f5c02ace8c50c93bf6a206e6), whose
-- `ramanujan_nagell` theorem is at line 375 of that file. The adaptation is confined to
-- the surrounding statement and namespace, the header explanation, and the final
-- application in `OMA.solution`; the auxiliary definitions and proofs are retained with
-- their original comments. The donor file's own reduction import and its `OMA.solution`
-- are excluded, so this file depends only on the Goormaghtigh parent reduction above
-- (and Mathlib): there is no cyclic dependency on the oeis-a202274 step. Licensed under
-- the repository licence (Apache-2.0, see `LICENSE`); original comments retained.

/-!
# Step Goormaghtigh.goormaghtigh_conjecture.R1.H1.R2.H1: the Ramanujan-Nagell case `y = 2`

We show that `x^2 + x + 1 = 2^n - 1` with `3 ≤ x`, `5 ≤ n` odd and `n ≠ 5`, `n ≠ 13`
is impossible. The hypothesis gives `x^2 + x + 2 = 2^n`, hence
`(2x + 1)^2 + 7 = 2^(n + 2)`. By the Ramanujan-Nagell theorem (Nagell 1948) the only
solutions of `X^2 + 7 = 2^N` in natural numbers have `X ∈ {1, 3, 5, 11, 181}`. With
`X = 2x + 1 ≥ 7` this leaves `x ∈ {5, 90}`, which force `n = 5` and `n = 13`
respectively, contradicting the hypotheses.

Proof of Ramanujan-Nagell (classical, organized to use only integer arithmetic):
* `n` even: `(2^(n/2) - x)(2^(n/2) + x) = 7`, so `x = 3`.
* `n = k + 2` odd: write `ω = (1 + √-7)/2`, so `ω^2 = ω - 2`, and `ω^j = A j + B j ω`. The norm
  of `u + vω` is `u^2 + uv + 2v^2`. A descent on the norm (`descent`) shows that every primitive
  element of norm `2^j` is `±ω^j` or `±conj(ω)^j`. The element `(x-1)/2 + ω` has norm `2^k`, so
  `B k = ±1`. Modulo 4 the sequence `B` alternates (`B_mod`), so `B k = -1` for odd `k ≥ 3`.
* With `S k = ∑_{j odd} C(k,j) (-7)^((j-1)/2)` one has `2 S k = 2^k B k` (`ST`). If
  `B k = B k0 = -1` with `k ≡ k0 (mod 3)` and `k0 < k`, then `2 (S k - S k0) = -2^k0 (8^s - 1)` is
  divisible by `7^(v+1)` (`v` the 7-adic valuation of `k - k0`), while `S k - S k0 ≡ k - k0`
  modulo `7^(v+1)` because `7^v` divides `j! (C(k,j) - C(k0,j))` and `v_7((2i+1)!) ≤ i - 1`
  (`no_two`). Since `B 3 = B 5 = B 13 = -1` and `3, 5, 13` fill the classes modulo 3, every
  solution of `B k = -1` is `3`, `5` or `13`, so `n ∈ {5, 7, 15}`.
-/

namespace OMArnGoormaghtighR1H1R2H1

open Finset

/-- `ω ^ j = (AB j).1 + (AB j).2 * ω` for `ω = (1 + √-7)/2`, which satisfies `ω ^ 2 = ω - 2`. -/
def AB : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => (-2 * (AB j).2, (AB j).1 + (AB j).2)

/-- The rational coordinate of `ω ^ j`. -/
def A (j : ℕ) : ℤ := (AB j).1

/-- The `ω`-coordinate of `ω ^ j`. -/
def B (j : ℕ) : ℤ := (AB j).2

theorem A_zero : A 0 = 1 := rfl

theorem B_zero : B 0 = 0 := rfl

theorem A_succ (j : ℕ) : A (j + 1) = -2 * B j := rfl

theorem B_succ (j : ℕ) : B (j + 1) = A j + B j := rfl

theorem B_two_step (j : ℕ) : B (j + 2) = -2 * B j + B (j + 1) := by
  rw [show j + 2 = (j + 1) + 1 by ring, B_succ, A_succ]

/-- Descent: a primitive element `x + yω` of norm `2^j` is `±ω^j` or `±conj(ω)^j`, where
`conj(ω)^j = (A j + B j) - B j ω`. -/
theorem descent (j : ℕ) : ∀ x y : ℤ, x ^ 2 + x * y + 2 * y ^ 2 = 2 ^ j → (x % 2 = 1 ∨ y % 2 = 1) →
    (x = A j ∧ y = B j) ∨ (x = -A j ∧ y = -B j) ∨ (x = A j + B j ∧ y = -B j) ∨
      (x = -(A j + B j) ∧ y = B j) := by
  induction j with
  | zero =>
    intro x y h _
    have hy1 : y < 1 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hy2 : -1 < y := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hy : y = 0 := by omega
    subst hy
    have hx : (x - 1) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx with hx | hx
    · left
      rw [A_zero, B_zero]
      constructor <;> omega
    · right; left
      rw [A_zero, B_zero]
      constructor <;> omega
  | succ j ih =>
    intro x y h hodd
    have h' : x ^ 2 + x * y + 2 * y ^ 2 = 2 * 2 ^ j := by rw [h]; ring
    have hev : Even (x * (x + y)) := ⟨2 ^ j - y ^ 2, by linear_combination h'⟩
    rcases Int.even_mul.mp hev with ⟨c, hc⟩ | ⟨d, hd⟩
    · -- `x = 2c`, so `x + yω = ω (u + vω)` with `u = y + c`, `v = -c`
      have hN : (y + c) ^ 2 + (y + c) * (-c) + 2 * (-c) ^ 2 = 2 ^ j := by
        have h2 : 2 * ((y + c) ^ 2 + (y + c) * (-c) + 2 * (-c) ^ 2) = 2 * 2 ^ j := by
          rw [← h', hc]; ring
        linarith
      have hodd' : (y + c) % 2 = 1 ∨ (-c) % 2 = 1 := by omega
      rcases ih (y + c) (-c) hN hodd' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left
        rw [A_succ, B_succ]
        constructor <;> omega
      · right; left
        rw [A_succ, B_succ]
        constructor <;> omega
      · cases j with
        | zero =>
          left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · cases j with
        | zero =>
          right; left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
    · -- `x + y = 2d`, so `x + yω = conj(ω) (u + vω)` with `u = -y`, `v = d`
      have hN : (-y) ^ 2 + (-y) * d + 2 * d ^ 2 = 2 ^ j := by
        have h2 : 2 * ((-y) ^ 2 + (-y) * d + 2 * d ^ 2) = 2 * 2 ^ j := by
          rw [← h']
          have hx : x = d + d - y := by linarith
          rw [hx]; ring
        linarith
      have hodd' : (-y) % 2 = 1 ∨ d % 2 = 1 := by omega
      rcases ih (-y) d hN hodd' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · cases j with
        | zero =>
          right; right; left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · cases j with
        | zero =>
          right; right; right
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · right; right; left
        rw [A_succ, B_succ]
        constructor <;> omega
      · right; right; right
        rw [A_succ, B_succ]
        constructor <;> omega

/-- Modulo 4, `B` alternates between `1` (even index) and `3` (odd index) from index 2 on. -/
theorem B_mod (i : ℕ) : B (2 * i + 2) % 4 = 1 ∧ B (2 * i + 2 + 1) % 4 = 3 := by
  induction i with
  | zero => exact ⟨by decide, by decide⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : B (2 * (i + 1) + 2) = -2 * B (2 * i + 2) + B (2 * i + 2 + 1) := by
      rw [show 2 * (i + 1) + 2 = 2 * i + 2 + 2 by ring]
      exact B_two_step _
    have e2 : B (2 * (i + 1) + 2 + 1) = -2 * B (2 * i + 2 + 1) + B (2 * (i + 1) + 2) := by
      rw [show 2 * (i + 1) + 2 + 1 = 2 * i + 2 + 1 + 2 by ring, B_two_step,
        show 2 * i + 2 + 1 + 1 = 2 * (i + 1) + 2 by ring]
    rw [e2, e1]
    constructor <;> omega

/-- The odd-index part of the binomial expansion of `(1 + √-7)^k`. -/
def fS (j : ℕ) : ℤ := if j % 2 = 1 then (-7) ^ (j / 2) else 0

/-- The even-index part of the binomial expansion of `(1 + √-7)^k`. -/
def fT (j : ℕ) : ℤ := if j % 2 = 0 then (-7) ^ (j / 2) else 0

/-- `(1 + √-7)^k = T k + S k √-7`. -/
def S (k : ℕ) : ℤ := ∑ j ∈ range (k + 1), (k.choose j : ℤ) * fS j

/-- `(1 + √-7)^k = T k + S k √-7`. -/
def T (k : ℕ) : ℤ := ∑ j ∈ range (k + 1), (k.choose j : ℤ) * fT j

theorem fS_succ (j : ℕ) : fS (j + 1) = fT j := by
  unfold fS fT
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [if_pos (by omega), if_pos (by omega), show (2 * i + 1) / 2 = i by omega,
      show 2 * i / 2 = i by omega]
  · rw [if_neg (by omega), if_neg (by omega)]

theorem fT_succ (j : ℕ) : fT (j + 1) = -7 * fS j := by
  unfold fS fT
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [if_neg (by omega), if_neg (by omega)]
    ring
  · rw [if_pos (by omega), if_pos (by omega), show (2 * i + 1 + 1) / 2 = i + 1 by omega,
      show (2 * i + 1) / 2 = i by omega, pow_succ]
    ring

/-- Pascal's rule for weighted binomial sums. -/
theorem pascal (f : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ range (k + 1 + 1), ((k + 1).choose j : ℤ) * f j =
      ∑ j ∈ range (k + 1), (k.choose j : ℤ) * f j +
        ∑ j ∈ range (k + 1), (k.choose j : ℤ) * f (j + 1) := by
  rw [sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  have hlast : ((k.choose (k + 1) : ℕ) : ℤ) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have e := sum_range_succ' (fun j => (k.choose j : ℤ) * f j) (k + 1)
  have e2 := sum_range_succ (fun j => (k.choose j : ℤ) * f j) (k + 1)
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at e
  simp only [hlast, zero_mul, add_zero] at e2
  linarith

theorem S_succ (k : ℕ) : S (k + 1) = S k + T k := by
  unfold S T
  rw [pascal]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [fS_succ])

theorem T_succ (k : ℕ) : T (k + 1) = T k - 7 * S k := by
  unfold S T
  rw [pascal, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [fT_succ]; ring)

/-- `(1 + √-7)^k = 2^k ω^k`, read in coordinates. -/
theorem ST (k : ℕ) : T k - S k = 2 ^ k * A k ∧ 2 * S k = 2 ^ k * B k := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [S_succ, T_succ, A_succ, B_succ, pow_succ]
    constructor
    · linear_combination (-4 : ℤ) * h2
    · linear_combination 2 * h1 + 2 * h2

/-- `k - k0` divides `j! (C(k,j) - C(k0,j))`: both are values of one integer polynomial. -/
theorem choose_diff (k k0 j : ℕ) :
    ((k : ℤ) - (k0 : ℤ)) ∣ (j.factorial : ℤ) * ((k.choose j : ℤ) - (k0.choose j : ℤ)) := by
  have h := Polynomial.sub_dvd_eval_sub (k : ℤ) (k0 : ℤ) (descPochhammer ℤ j)
  rw [descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  rwa [mul_sub]

/-- If `7^v` divides `(2i+1)! E` with `i ≥ 1`, then `7^(v+1)` divides `(-7)^i E`, because
`v_7((2i+1)!) ≤ i - 1`. -/
theorem seven_gain (v i : ℕ) (E : ℤ) (hi : 1 ≤ i)
    (h : (7 : ℤ) ^ v ∣ ((2 * i + 1).factorial : ℤ) * E) : (7 : ℤ) ^ (v + 1) ∣ (-7) ^ i * E := by
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  by_cases hE : E = 0
  · simp [hE]
  have hF : ((2 * i + 1).factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h' := (padicValInt_dvd_iff (p := 7) v (((2 * i + 1).factorial : ℤ) * E)).mp
    (by exact_mod_cast h)
  rcases h' with h0 | hle
  · exact absurd h0 (mul_ne_zero hF hE)
  rw [padicValInt.mul hF hE, padicValInt.of_nat] at hle
  have hfac : 6 * padicValNat 7 (2 * i + 1).factorial ≤ 2 * i + 1 := by
    have := sub_one_mul_padicValNat_factorial (p := 7) (2 * i + 1)
    omega
  have hne : ((-7 : ℤ) ^ i) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h7i : padicValInt 7 ((-7 : ℤ) ^ i) = i := by
    rw [padicValInt, Int.natAbs_pow]
    simp
  have goal := (padicValInt_dvd_iff (p := 7) (v + 1) ((-7 : ℤ) ^ i * E)).mpr
    (Or.inr (by rw [padicValInt.mul hne hE, h7i]; omega))
  exact_mod_cast goal

/-- `7^(v+1)` divides `8^(7^v) - 1`. -/
theorem eight_pow (v : ℕ) : (7 : ℤ) ^ (v + 1) ∣ 8 ^ (7 ^ v) - 1 := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    obtain ⟨q, hq⟩ := ih
    have hy0 : (8 : ℤ) ^ (7 ^ v) = 1 + 7 ^ (v + 1) * q := by linarith
    have hy : (8 : ℤ) ^ (7 ^ (v + 1)) = ((8 : ℤ) ^ (7 ^ v)) ^ 7 := by
      rw [← pow_mul, ← pow_succ]
    rw [hy, hy0]
    exact ⟨q * (1 + 3 * (7 ^ (v + 1) * q) + 5 * (7 ^ (v + 1) * q) ^ 2 + 5 * (7 ^ (v + 1) * q) ^ 3 +
      3 * (7 ^ (v + 1) * q) ^ 4 + (7 ^ (v + 1) * q) ^ 5 + 7 ^ (6 * v + 5) * q ^ 6), by ring⟩

/-- Two solutions of `B k = -1` in one residue class modulo 3 coincide. -/
theorem no_two (k0 k : ℕ) (hlt : k0 < k) (h3 : 3 ∣ k - k0) (hb0 : B k0 = -1) (hb : B k = -1) :
    False := by
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  obtain ⟨s, hs⟩ := h3
  have hD0 : k - k0 ≠ 0 := by omega
  have hnd : ¬ 7 ^ (padicValNat 7 (k - k0) + 1) ∣ k - k0 := pow_succ_padicValNat_not_dvd hD0
  have hdD : 7 ^ padicValNat 7 (k - k0) ∣ k - k0 := pow_padicValNat_dvd
  set v := padicValNat 7 (k - k0) with hv
  have hds : 7 ^ v ∣ s := by
    have h3s : 7 ^ v ∣ 3 * s := hs ▸ hdD
    exact (Nat.Coprime.pow_left v (by norm_num : Nat.Coprime 7 3)).dvd_of_dvd_mul_left h3s
  have hDZ : ((k : ℤ) - (k0 : ℤ)) = ((k - k0 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le]
  -- `7^(v+1)` divides `S k - S k0`
  have hA : (7 : ℤ) ^ (v + 1) ∣ S k - S k0 := by
    have e1 : 2 * (S k - S k0) = -(2 ^ k0 * (8 ^ s - 1)) := by
      have h1 := (ST k).2
      have h2 := (ST k0).2
      rw [hb] at h1
      rw [hb0] at h2
      have hk : k = k0 + 3 * s := by omega
      have hpow : (2 : ℤ) ^ k = 2 ^ k0 * 8 ^ s := by
        rw [hk, pow_add, pow_mul]
        norm_num
      linear_combination h1 - h2 - hpow
    have h8 : (7 : ℤ) ^ (v + 1) ∣ 8 ^ s - 1 := by
      obtain ⟨t, ht⟩ := hds
      rw [ht, pow_mul]
      have := sub_dvd_pow_sub_pow ((8 : ℤ) ^ 7 ^ v) 1 t
      rw [one_pow] at this
      exact dvd_trans (eight_pow v) this
    have h2X : (7 : ℤ) ^ (v + 1) ∣ 2 * (S k - S k0) := by
      rw [e1]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right h8 _)
    have hcop : IsCoprime ((7 : ℤ) ^ (v + 1)) 2 :=
      IsCoprime.pow_left ⟨1, -3, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left h2X
  -- `S k - S k0 ≡ k - k0` modulo `7^(v+1)`
  have hB : (7 : ℤ) ^ (v + 1) ∣ (S k - S k0) - ((k - k0 : ℕ) : ℤ) := by
    have hext : S k0 = ∑ j ∈ range (k + 1), (k0.choose j : ℤ) * fS j := by
      unfold S
      apply sum_subset
      · intro j hj
        simp only [mem_range] at hj ⊢
        omega
      · intro j hj hj'
        simp only [mem_range] at hj hj'
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    have hsum : S k - S k0 =
        ∑ j ∈ range (k + 1), ((k.choose j : ℤ) - (k0.choose j : ℤ)) * fS j := by
      rw [hext]
      unfold S
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun j _ => by ring)
    have h1mem : 1 ∈ range (k + 1) := by
      simp only [mem_range]
      omega
    rw [hsum, ← add_sum_erase _ _ h1mem]
    have hf1 : fS 1 = 1 := by decide
    rw [hf1, Nat.choose_one_right, Nat.choose_one_right, mul_one, hDZ, add_sub_cancel_left]
    apply dvd_sum
    intro j hj
    rw [mem_erase] at hj
    unfold fS
    split_ifs with hodd
    · have hj2 : j = 2 * (j / 2) + 1 := by omega
      have hi : 1 ≤ j / 2 := by omega
      have hdiv : (7 : ℤ) ^ v ∣ ((2 * (j / 2) + 1).factorial : ℤ) *
          ((k.choose j : ℤ) - (k0.choose j : ℤ)) := by
        rw [← hj2]
        have h7 : ((7 ^ v : ℕ) : ℤ) ∣ ((k - k0 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdD
        push_cast at h7
        have hc := choose_diff k k0 j
        rw [hDZ] at hc
        exact dvd_trans h7 hc
      rw [mul_comm]
      exact seven_gain v (j / 2) _ hi hdiv
    · simp
  have hD : (7 : ℤ) ^ (v + 1) ∣ ((k - k0 : ℕ) : ℤ) := by
    have := dvd_sub hA hB
    simpa using this
  exact hnd (by exact_mod_cast hD)

/-- The solutions of `B k = -1` are `3`, `5` and `13`. -/
theorem B_neg_one (k : ℕ) (h : B k = -1) : k = 3 ∨ k = 5 ∨ k = 13 := by
  have hB3 : B 3 = -1 := by decide
  have hB5 : B 5 = -1 := by decide
  have hB13 : B 13 = -1 := by decide
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
  · rcases lt_trichotomy k 3 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inl heq
    · exact (no_two 3 k hgt (by omega) hB3 h).elim
  · rcases lt_trichotomy k 13 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inr (Or.inr heq)
    · exact (no_two 13 k hgt (by omega) hB13 h).elim
  · rcases lt_trichotomy k 5 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inr (Or.inl heq)
    · exact (no_two 5 k hgt (by omega) hB5 h).elim

/-- The Ramanujan-Nagell theorem: `x^2 + 7 = 2^n` only for `x = 1, 3, 5, 11, 181`. -/
theorem ramanujan_nagell (x n : ℕ) (h : x ^ 2 + 7 = 2 ^ n) :
    x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 11 ∨ x = 181 := by
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hM : x ^ 2 + 7 = (2 ^ q) ^ 2 := by rw [h, ← pow_mul]; ring_nf
    have hpos : 0 < 2 ^ q := by positivity
    generalize 2 ^ q = M at hM hpos
    have hxM : x < M := by nlinarith
    have hx3 : x ≤ 3 := by nlinarith
    have hM4 : M ≤ 4 := by nlinarith
    interval_cases x <;> interval_cases M <;> simp_all
  · rcases Nat.even_or_odd' x with ⟨c, rfl | rfl⟩
    · exfalso
      have e : (2 * c) ^ 2 + 7 = 2 * (2 * c ^ 2 + 3) + 1 := by ring
      have e2 : (2 : ℕ) ^ (2 * q + 1) = 2 * 2 ^ (2 * q) := by ring
      rw [e, e2] at h
      omega
    · rcases q with _ | r
      · exfalso
        norm_num at h
        omega
      · have hk : (c : ℤ) ^ 2 + c * 1 + 2 * 1 ^ 2 = 2 ^ (2 * r + 1) := by
          have hz : ((2 * c + 1 : ℕ) : ℤ) ^ 2 + 7 = ((2 : ℕ) : ℤ) ^ (2 * (r + 1) + 1) := by
            exact_mod_cast h
          push_cast at hz
          have e : (2 : ℤ) ^ (2 * (r + 1) + 1) = 4 * 2 ^ (2 * r + 1) := by ring
          rw [e] at hz
          have h4 : 4 * ((c : ℤ) ^ 2 + c * 1 + 2 * 1 ^ 2) = 4 * 2 ^ (2 * r + 1) := by
            linear_combination hz
          linarith
        have hd := descent (2 * r + 1) (c : ℤ) 1 hk (Or.inr (by norm_num))
        have hB : B (2 * r + 1) = 1 ∨ B (2 * r + 1) = -1 := by
          rcases hd with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
        rcases r with _ | r
        · -- `n = 3`
          left
          have : c = 0 := by norm_num at h; nlinarith
          omega
        · have hm := (B_mod r).2
          rw [show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by ring] at hB
          have hBm : B (2 * r + 2 + 1) = -1 := by omega
          rcases B_neg_one _ hBm with h3 | h5 | h13
          · have hr : r = 0 := by omega
            subst hr
            norm_num at h
            right; right; left
            have h1 : 2 * c + 1 ≤ 5 := by nlinarith
            have h2 : 5 ≤ 2 * c + 1 := by nlinarith
            omega
          · have hr : r = 1 := by omega
            subst hr
            norm_num at h
            right; right; right; left
            have h1 : 2 * c + 1 ≤ 11 := by nlinarith
            have h2 : 11 ≤ 2 * c + 1 := by nlinarith
            omega
          · have hr : r = 5 := by omega
            subst hr
            norm_num at h
            right; right; right; right
            have h1 : 2 * c + 1 ≤ 181 := by nlinarith
            have h2 : 181 ≤ 2 * c + 1 := by nlinarith
            omega


end OMArnGoormaghtighR1H1R2H1

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R2.H1 := by
  intro x n hx hn _hodd hn5 hn13 heq
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have h2n : 2 ^ n = x ^ 2 + x + 2 := by omega
  have hRN : (2 * x + 1) ^ 2 + 7 = 2 ^ (n + 2) := by
    calc (2 * x + 1) ^ 2 + 7 = 4 * (x ^ 2 + x + 2) := by ring
      _ = 4 * 2 ^ n := by rw [← h2n]
      _ = 2 ^ (n + 2) := by rw [pow_add]; ring
  rcases OMArnGoormaghtighR1H1R2H1.ramanujan_nagell (2 * x + 1) (n + 2) hRN with
    h | h | h | h | h
  · omega
  · omega
  · omega
  · -- `2 * x + 1 = 11`, so `x = 5` and `2 ^ n = 32`, giving `n = 5`.
    have hx5 : x = 5 := by omega
    subst hx5
    norm_num at heq
    have h32 : 2 ^ n = 2 ^ 5 := by omega
    exact hn5 (Nat.pow_right_injective (by norm_num) h32)
  · -- `2 * x + 1 = 181`, so `x = 90` and `2 ^ n = 8192 = 2 ^ 13`, giving `n = 13`.
    have hx90 : x = 90 := by omega
    subst hx90
    norm_num at heq
    have h8192 : 2 ^ n = 2 ^ 13 := by omega
    exact hn13 (Nat.pow_right_injective (by norm_num) h8192)
