import OMAStatements.S_arxiv_2609_09917

namespace OMA.Arxiv260909917

open Finset Polynomial

theorem alternating_choose_sum (n m : ℕ) (hm : m ≤ n) :
    (∑ k ∈ range (m + 1), ((n + 1).choose k : ℤ) * (-1) ^ k *
      ((n - k).choose (m - k) : ℤ)) = (-1) ^ m := by
  let p : ℤ[X] := ∑ k ∈ range (n + 1),
    (-X) ^ k * (1 + X) ^ (n - k) * ((n + 1).choose k : ℤ[X])
  -- Multiplying by 1 + X completes the binomial expansion except for its last term.
  have hmul : p * (1 + X) + (-X) ^ (n + 1) = 1 := by
    have hsum : p * (1 + X) = ∑ k ∈ range (n + 1),
        (-X) ^ k * (1 + X) ^ (n + 1 - k) * ((n + 1).choose k : ℤ[X]) := by
      dsimp only [p]
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      have h : n + 1 - k = n - k + 1 := by
        have := mem_range.mp hk
        omega
      rw [h, pow_succ]
      ring
    have hbinom := add_pow (-X : ℤ[X]) (1 + X) (n + 1)
    have hone : (-X : ℤ[X]) + (1 + X) = 1 := by ring
    rw [hone, one_pow, sum_range_succ] at hbinom
    rw [hsum]
    simpa only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
      using hbinom.symm
  have hneg (k : ℕ) : (-X : ℤ[X]) ^ k = C ((-1 : ℤ) ^ k) * X ^ k := by
    rw [neg_eq_neg_one_mul (X : ℤ[X]), mul_pow, map_pow, map_neg, map_one]
  have hzero (j : ℕ) (hj : j ≤ n) : ((-X : ℤ[X]) ^ (n + 1)).coeff j = 0 := by
    rw [hneg, coeff_C_mul, coeff_X_pow, if_neg (by omega : j ≠ n + 1), mul_zero]
  -- Below degree n + 1, the coefficients alternate starting with 1.
  have hcoeff (j : ℕ) (hj : j ≤ n) : p.coeff j = (-1 : ℤ) ^ j := by
    induction j with
    | zero =>
      have h := congrArg (fun q : ℤ[X] => q.coeff 0) hmul
      simpa [mul_add, hzero 0 hj] using h
    | succ j ih =>
      have h := congrArg (fun q : ℤ[X] => q.coeff (j + 1)) hmul
      have hprev := ih (by omega)
      simp only [mul_add, mul_one, coeff_add, coeff_mul_X, coeff_one,
        if_neg (Nat.succ_ne_zero j), hzero (j + 1) hj, add_zero, hprev] at h
      calc
        p.coeff (j + 1) = -((-1 : ℤ) ^ j) := eq_neg_of_add_eq_zero_left h
        _ = (-1) ^ (j + 1) := by rw [pow_succ, mul_neg_one]
  have hterm (k : ℕ) :
      ((-X : ℤ[X]) ^ k * (1 + X) ^ (n - k) * ((n + 1).choose k : ℤ[X])).coeff m =
        if k ≤ m then ((n + 1).choose k : ℤ) * (-1) ^ k *
          ((n - k).choose (m - k) : ℤ) else 0 := by
    rw [← C_eq_natCast, coeff_mul_C, hneg, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · rw [coeff_one_add_X_pow]
      ring
    · simp
  rw [← hcoeff m hm]
  simp only [p, finsetSum_coeff]
  calc
    _ = ∑ k ∈ range (m + 1),
        ((-X : ℤ[X]) ^ k * (1 + X) ^ (n - k) * ((n + 1).choose k : ℤ[X])).coeff m := by
      apply sum_congr rfl
      intro k hk
      rw [hterm, if_pos (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = _ := by
      apply sum_subset (range_mono (Nat.succ_le_succ hm))
      intro k _ hkm
      rw [hterm, if_neg (by simpa only [mem_range, Nat.lt_succ_iff] using hkm)]

theorem binomial_sum_value (d m B : ℕ) :
    (∑ k ∈ range (m + 1), ((B + k).choose k : ℤ) * ((d + (m - k)).choose (m - k) : ℤ) *
      (-1) ^ k * ((B + (d + m + 1)).choose (B + k) : ℤ)) =
    ((B + (d + m + 1)).choose B : ℤ) * (-1) ^ m := by
  rw [← alternating_choose_sum (d + m) m (by omega), mul_sum]
  apply sum_congr rfl
  intro k hk
  have h := Nat.choose_mul (n := B + (d + m + 1)) (k := B + k) (s := B) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.choose_symm_add] at h
  have hcast : ((B + (d + m + 1)).choose (B + k) : ℤ) * ((B + k).choose k : ℤ) =
      ((B + (d + m + 1)).choose B : ℤ) * ((d + m + 1).choose k : ℤ) := by
    exact_mod_cast h
  have htop : d + (m - k) = d + m - k := by
    have := mem_range.mp hk
    omega
  rw [htop]
  calc
    _ = (((B + (d + m + 1)).choose (B + k) : ℤ) * ((B + k).choose k : ℤ)) *
        (((d + m - k).choose (m - k) : ℤ) * (-1) ^ k) := by ring
    _ = _ := by rw [hcast]; ring

end OMA.Arxiv260909917

open OMA.Arxiv260909917 (binomial_sum_value)

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09917.main := by
  intro a b ha hb
  have hshift (k : ℕ) : 2 * b + k - 1 = (2 * b - 1) + k := by omega
  have hleft := binomial_sum_value (2 * a) 2 (2 * b - 1)
  have hright := binomial_sum_value 2 (2 * a) (2 * b - 1)
  rw [show (2 * b - 1) + (2 * a + 2 + 1) = 2 * a + 2 * b + 2 by omega] at hleft
  rw [show (2 * b - 1) + (2 + 2 * a + 1) = 2 * a + 2 * b + 2 by omega] at hright
  have hsign : (-1 : ℤ) ^ 2 = 1 := by norm_num
  rw [hsign, mul_one] at hleft
  rw [pow_mul, hsign, one_pow, mul_one] at hright
  simpa only [hshift] using hleft.trans hright.symm
