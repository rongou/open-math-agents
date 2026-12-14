import OMAStatements.S_mo_145101

open OMA.S_mo_145101

namespace OMA.P_mo_145101

open LaurentPolynomial

/-! ### Laurent polynomial and quantum integer helpers -/

lemma T_ne_zero (a : ℤ) : (T a : LaurentPolynomial ℚ) ≠ 0 := by
  intro h
  have := congr_arg (fun p : LaurentPolynomial ℚ => p.coeff a) h
  simp at this

lemma T_inj {a b : ℤ} (h : (T a : LaurentPolynomial ℚ) = T b) : a = b := by
  have h1 := congr_arg (fun p : LaurentPolynomial ℚ => p.coeff a) h
  simp only [T_apply, ↓reduceIte] at h1
  split_ifs at h1 with hba
  · exact hba.symm
  · norm_num at h1

lemma T_sub_inv_ne_zero : (T 1 - T (-1) : LaurentPolynomial ℚ) ≠ 0 := by
  intro h
  have := congr_arg (fun p : LaurentPolynomial ℚ => p.coeff 1) h
  simp at this

lemma laurent_mul_eq_zero {p q : LaurentPolynomial ℚ} (h : p * q = 0) : p = 0 ∨ q = 0 := by
  rcases exists_T_pow p with ⟨np, p', hp⟩
  rcases exists_T_pow q with ⟨nq, q', hq⟩
  have hpq : Polynomial.toLaurent (p' * q') = 0 := by
    rw [map_mul, hp, hq]
    calc
      (p * T (np : ℤ)) * (q * T (nq : ℤ)) = (p * q) * (T (np : ℤ) * T (nq : ℤ)) := by ring
      _ = 0 := by rw [h, zero_mul]
  rw [Polynomial.toLaurent_eq_zero, mul_eq_zero] at hpq
  rcases hpq with rfl | rfl
  · left
    have h1 := congr_arg (· * T (-(np : ℤ))) hp
    simp only [map_zero, zero_mul, mul_T_assoc, add_neg_cancel, T_zero, mul_one] at h1
    exact h1.symm
  · right
    have h1 := congr_arg (· * T (-(nq : ℤ))) hq
    simp only [map_zero, zero_mul, mul_T_assoc, add_neg_cancel, T_zero, mul_one] at h1
    exact h1.symm

lemma laurent_mul_left_cancel {a b c : LaurentPolynomial ℚ} (ha : a ≠ 0) (h : a * b = a * c) :
    b = c := by
  have h0 : a * (b - c) = 0 := by
    rw [mul_sub, h, sub_self]
  rcases laurent_mul_eq_zero h0 with rfl | hbc
  · contradiction
  · exact sub_eq_zero.mp hbc

lemma T_mul_eq_T_mul {a b : ℤ} {c : LaurentPolynomial ℚ} (hab : a ≠ b)
    (h : (T a : LaurentPolynomial ℚ) * c = T b * c) : c = 0 := by
  have h0 : (T a - T b : LaurentPolynomial ℚ) * c = 0 := by
    rw [sub_mul, h, sub_self]
  rcases laurent_mul_eq_zero h0 with hT | hc
  · exfalso
    exact hab (T_inj (sub_eq_zero.mp hT))
  · exact hc

lemma qInt_zero : qInt 0 = 0 := by
  simp [qInt]

lemma qInt_three : qInt 3 = T 2 + 1 + T (-2) := by
  simp only [qInt, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

lemma qInt_succ_left (m : ℕ) : qInt (m + 1) = T (m : ℤ) + T (-1) * qInt m := by
  rw [qInt, Fin.sum_univ_succ]
  congr 1
  · simp
  · rw [qInt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← T_add]
    congr 1
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring

lemma qInt_succ_right (m : ℕ) : qInt (m + 1) = T 1 * qInt m + T (-(m : ℤ)) := by
  rw [qInt, Fin.sum_univ_castSucc]
  congr 1
  · rw [qInt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← T_add]
    congr 1
    simp only [Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

lemma mul_qInt (m : ℕ) :
    (T 1 - T (-1) : LaurentPolynomial ℚ) * qInt m = T (m : ℤ) - T (-(m : ℤ)) := by
  cases m with
  | zero =>
    simp [qInt_zero]
  | succ m =>
    rw [sub_mul]
    conv_lhs =>
      arg 1
      rw [qInt_succ_left]
    conv_lhs =>
      arg 2
      rw [qInt_succ_right]
    have h1 : (T 1 : LaurentPolynomial ℚ) * T (-1) = 1 := by
      rw [← T_add]
      norm_num
    have h2 : (T (-1) : LaurentPolynomial ℚ) * T 1 = 1 := by
      rw [← T_add]
      norm_num
    have h3 : (T 1 : LaurentPolynomial ℚ) * T (m : ℤ) = T ((m + 1 : ℕ) : ℤ) := by
      rw [← T_add, Nat.cast_add, Nat.cast_one, add_comm]
    have h4 : (T (-1) : LaurentPolynomial ℚ) * T (-(m : ℤ)) = T (-((m + 1 : ℕ) : ℤ)) := by
      rw [← T_add, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    calc
      T 1 * (T (m : ℤ) + T (-1) * qInt m) - T (-1) * (T 1 * qInt m + T (-(m : ℤ)))
          = T 1 * T (m : ℤ) + (T 1 * T (-1)) * qInt m -
              ((T (-1) * T 1) * qInt m + T (-1) * T (-(m : ℤ))) := by ring
      _ = T ((m + 1 : ℕ) : ℤ) + qInt m - (qInt m + T (-((m + 1 : ℕ) : ℤ))) := by
            rw [h1, h2, h3, h4, one_mul]
      _ = T ((m + 1 : ℕ) : ℤ) - T (-((m + 1 : ℕ) : ℤ)) := by ring

lemma qInt_comm (n k : ℕ) (hk : k ≤ n) :
    (T 1 - T (-1) : LaurentPolynomial ℚ) *
        (qInt (k + 1) * qInt (n - k) - qInt (n - k + 1) * qInt k) =
      T ((n : ℤ) - 2 * (k : ℤ)) - T (2 * (k : ℤ) - (n : ℤ)) := by
  apply laurent_mul_left_cancel T_sub_inv_ne_zero
  set D : LaurentPolynomial ℚ := T 1 - T (-1)
  have h1 : D * (D * (qInt (k + 1) * qInt (n - k) - qInt (n - k + 1) * qInt k)) =
      (D * qInt (k + 1)) * (D * qInt (n - k)) -
        (D * qInt (n - k + 1)) * (D * qInt k) := by ring
  rw [h1, mul_qInt, mul_qInt, mul_qInt, mul_qInt]
  have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hk
  have hnk1 : ((n - k + 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) + 1 := by omega
  have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
  rw [hnk, hnk1, hk1]
  have e1 : (T ((k : ℤ) + 1) : LaurentPolynomial ℚ) * T ((n : ℤ) - (k : ℤ)) = T ((n : ℤ) + 1) := by
    rw [← T_add]; congr 1; ring
  have e2 : (T ((k : ℤ) + 1) : LaurentPolynomial ℚ) * T (-((n : ℤ) - (k : ℤ))) =
      T (2 * (k : ℤ) - (n : ℤ) + 1) := by
    rw [← T_add]; congr 1; ring
  have e3 : (T (-((k : ℤ) + 1)) : LaurentPolynomial ℚ) * T ((n : ℤ) - (k : ℤ)) =
      T ((n : ℤ) - 2 * (k : ℤ) - 1) := by
    rw [← T_add]; congr 1; ring
  have e4 : (T (-((k : ℤ) + 1)) : LaurentPolynomial ℚ) * T (-((n : ℤ) - (k : ℤ))) =
      T (-((n : ℤ) + 1)) := by
    rw [← T_add]; congr 1; ring
  have e5 : (T ((n : ℤ) - (k : ℤ) + 1) : LaurentPolynomial ℚ) * T (k : ℤ) = T ((n : ℤ) + 1) := by
    rw [← T_add]; congr 1; ring
  have e6 : (T ((n : ℤ) - (k : ℤ) + 1) : LaurentPolynomial ℚ) * T (-(k : ℤ)) =
      T ((n : ℤ) - 2 * (k : ℤ) + 1) := by
    rw [← T_add]; congr 1; ring
  have e7 : (T (-((n : ℤ) - (k : ℤ) + 1)) : LaurentPolynomial ℚ) * T (k : ℤ) =
      T (2 * (k : ℤ) - (n : ℤ) - 1) := by
    rw [← T_add]; congr 1; ring
  have e8 : (T (-((n : ℤ) - (k : ℤ) + 1)) : LaurentPolynomial ℚ) * T (-(k : ℤ)) =
      T (-((n : ℤ) + 1)) := by
    rw [← T_add]; congr 1; ring
  have r1 : (T 1 : LaurentPolynomial ℚ) * T ((n : ℤ) - 2 * (k : ℤ)) =
      T ((n : ℤ) - 2 * (k : ℤ) + 1) := by
    rw [← T_add]; congr 1; ring
  have r2 : (T 1 : LaurentPolynomial ℚ) * T (2 * (k : ℤ) - (n : ℤ)) =
      T (2 * (k : ℤ) - (n : ℤ) + 1) := by
    rw [← T_add]; congr 1; ring
  have r3 : (T (-1) : LaurentPolynomial ℚ) * T ((n : ℤ) - 2 * (k : ℤ)) =
      T ((n : ℤ) - 2 * (k : ℤ) - 1) := by
    rw [← T_add]; congr 1; ring
  have r4 : (T (-1) : LaurentPolynomial ℚ) * T (2 * (k : ℤ) - (n : ℤ)) =
      T (2 * (k : ℤ) - (n : ℤ) - 1) := by
    rw [← T_add]; congr 1; ring
  calc
    (T ((k : ℤ) + 1) - T (-((k : ℤ) + 1))) * (T ((n : ℤ) - (k : ℤ)) - T (-((n : ℤ) - (k : ℤ)))) -
        (T ((n : ℤ) - (k : ℤ) + 1) - T (-((n : ℤ) - (k : ℤ) + 1))) * (T (k : ℤ) - T (-(k : ℤ)))
        = (T ((k : ℤ) + 1) * T ((n : ℤ) - (k : ℤ)) - T ((k : ℤ) + 1) * T (-((n : ℤ) - (k : ℤ))) -
            T (-((k : ℤ) + 1)) * T ((n : ℤ) - (k : ℤ)) +
            T (-((k : ℤ) + 1)) * T (-((n : ℤ) - (k : ℤ)))) -
          (T ((n : ℤ) - (k : ℤ) + 1) * T (k : ℤ) - T ((n : ℤ) - (k : ℤ) + 1) * T (-(k : ℤ)) -
            T (-((n : ℤ) - (k : ℤ) + 1)) * T (k : ℤ) +
            T (-((n : ℤ) - (k : ℤ) + 1)) * T (-(k : ℤ))) := by ring
    _ = (T ((n : ℤ) + 1) - T (2 * (k : ℤ) - (n : ℤ) + 1) - T ((n : ℤ) - 2 * (k : ℤ) - 1) +
            T (-((n : ℤ) + 1))) -
          (T ((n : ℤ) + 1) - T ((n : ℤ) - 2 * (k : ℤ) + 1) - T (2 * (k : ℤ) - (n : ℤ) - 1) +
            T (-((n : ℤ) + 1))) := by rw [e1, e2, e3, e4, e5, e6, e7, e8]
    _ = (T ((n : ℤ) - 2 * (k : ℤ) + 1) - T (2 * (k : ℤ) - (n : ℤ) + 1)) -
          (T ((n : ℤ) - 2 * (k : ℤ) - 1) - T (2 * (k : ℤ) - (n : ℤ) - 1)) := by ring
    _ = D * (T ((n : ℤ) - 2 * (k : ℤ)) - T (2 * (k : ℤ) - (n : ℤ))) := by
          dsimp [D]
          rw [sub_mul, mul_sub, mul_sub, r1, r2, r3, r4]

lemma T_cast_add (a : ℕ) (k : ℤ) :
    (T ((a : ℤ) + k) : LaurentPolynomial ℚ) = T (a : ℤ) * T k :=
  T_add (a : ℤ) k

lemma T_neg_cast_add (a : ℕ) (k : ℤ) :
    (T (-((a : ℤ) + k)) : LaurentPolynomial ℚ) = T (-(a : ℤ)) * T (-k) := by
  rw [neg_add, T_add]

lemma qInt_cubic_serre (a b : ℕ) :
    qInt a * qInt (b + 3)
      - qInt 3 * qInt (a + 1) * qInt (b + 2)
      + qInt 3 * qInt (a + 2) * qInt (b + 1)
      - qInt (a + 3) * qInt b = 0 := by
  apply laurent_mul_left_cancel T_sub_inv_ne_zero
  apply laurent_mul_left_cancel T_sub_inv_ne_zero
  set D : LaurentPolynomial ℚ := T 1 - T (-1)
  have hl : D * (D * (qInt a * qInt (b + 3)
      - qInt 3 * qInt (a + 1) * qInt (b + 2)
      + qInt 3 * qInt (a + 2) * qInt (b + 1)
      - qInt (a + 3) * qInt b)) =
      (D * qInt a) * (D * qInt (b + 3))
      - qInt 3 * (D * qInt (a + 1)) * (D * qInt (b + 2))
      + qInt 3 * (D * qInt (a + 2)) * (D * qInt (b + 1))
      - (D * qInt (a + 3)) * (D * qInt b) := by ring
  rw [mul_zero, mul_zero, hl, mul_qInt, mul_qInt, mul_qInt, mul_qInt, mul_qInt, mul_qInt,
    mul_qInt, mul_qInt, qInt_three]
  push_cast
  rw [T_cast_add a 1, T_neg_cast_add a 1, T_cast_add a 2, T_neg_cast_add a 2,
    T_cast_add a 3, T_neg_cast_add a 3, T_cast_add b 1, T_neg_cast_add b 1,
    T_cast_add b 2, T_neg_cast_add b 2, T_cast_add b 3, T_neg_cast_add b 3]
  have hq3 : ((T 2 + 1 + T (-2) : LaurentPolynomial ℚ) *
      (T (a : ℤ) * T 1 - T (-(a : ℤ)) * T (-1)) *
      (T (b : ℤ) * T 2 - T (-(b : ℤ)) * T (-2))) =
      (T (a : ℤ) * T (b : ℤ)) * (T 5 + T 3 + T 1)
      - (T (a : ℤ) * T (-(b : ℤ))) * (T 1 + T (-1) + T (-3))
      - (T (-(a : ℤ)) * T (b : ℤ)) * (T 3 + T 1 + T (-1))
      + (T (-(a : ℤ)) * T (-(b : ℤ))) * (T (-1) + T (-3) + T (-5)) := by
    have m21 : (T 2 : LaurentPolynomial ℚ) * T 1 = T 3 := by rw [← T_add]; norm_num
    have m22 : (T 2 : LaurentPolynomial ℚ) * T 2 = T 4 := by rw [← T_add]; norm_num
    have m2m1 : (T 2 : LaurentPolynomial ℚ) * T (-1) = T 1 := by rw [← T_add]; norm_num
    have m2m2 : (T 2 : LaurentPolynomial ℚ) * T (-2) = 1 := by rw [← T_add]; norm_num
    have mm21 : (T (-2) : LaurentPolynomial ℚ) * T 1 = T (-1) := by rw [← T_add]; norm_num
    have mm22 : (T (-2) : LaurentPolynomial ℚ) * T 2 = 1 := by rw [← T_add]; norm_num
    have mm2m1 : (T (-2) : LaurentPolynomial ℚ) * T (-1) = T (-3) := by rw [← T_add]; norm_num
    have mm2m2 : (T (-2) : LaurentPolynomial ℚ) * T (-2) = T (-4) := by rw [← T_add]; norm_num
    have m32 : (T 3 : LaurentPolynomial ℚ) * T 2 = T 5 := by rw [← T_add]; norm_num
    have m12 : (T 1 : LaurentPolynomial ℚ) * T 2 = T 3 := by rw [← T_add]; norm_num
    have mm12 : (T (-1) : LaurentPolynomial ℚ) * T 2 = T 1 := by rw [← T_add]; norm_num
    have m3m2 : (T 3 : LaurentPolynomial ℚ) * T (-2) = T 1 := by rw [← T_add]; norm_num
    have m1m2 : (T 1 : LaurentPolynomial ℚ) * T (-2) = T (-1) := by rw [← T_add]; norm_num
    have mm1m2 : (T (-1) : LaurentPolynomial ℚ) * T (-2) = T (-3) := by rw [← T_add]; norm_num
    have mm32 : (T (-3) : LaurentPolynomial ℚ) * T 2 = T (-1) := by rw [← T_add]; norm_num
    have mm3m2 : (T (-3) : LaurentPolynomial ℚ) * T (-2) = T (-5) := by rw [← T_add]; norm_num
    calc
      (T 2 + 1 + T (-2)) * (T (a : ℤ) * T 1 - T (-(a : ℤ)) * T (-1)) *
          (T (b : ℤ) * T 2 - T (-(b : ℤ)) * T (-2))
          = (T (a : ℤ) * T (b : ℤ)) * ((T 2 * T 1 + T 1 + T (-2) * T 1) * T 2)
            - (T (a : ℤ) * T (-(b : ℤ))) * ((T 2 * T 1 + T 1 + T (-2) * T 1) * T (-2))
            - (T (-(a : ℤ)) * T (b : ℤ)) * ((T 2 * T (-1) + T (-1) + T (-2) * T (-1)) * T 2)
            + (T (-(a : ℤ)) * T (-(b : ℤ))) *
                ((T 2 * T (-1) + T (-1) + T (-2) * T (-1)) * T (-2)) := by ring
      _ = (T (a : ℤ) * T (b : ℤ)) * ((T 3 + T 1 + T (-1)) * T 2)
            - (T (a : ℤ) * T (-(b : ℤ))) * ((T 3 + T 1 + T (-1)) * T (-2))
            - (T (-(a : ℤ)) * T (b : ℤ)) * ((T 1 + T (-1) + T (-3)) * T 2)
            + (T (-(a : ℤ)) * T (-(b : ℤ))) * ((T 1 + T (-1) + T (-3)) * T (-2)) := by
            rw [m21, mm21, m2m1, mm2m1]
      _ = (T (a : ℤ) * T (b : ℤ)) * (T 3 * T 2 + T 1 * T 2 + T (-1) * T 2)
            - (T (a : ℤ) * T (-(b : ℤ))) * (T 3 * T (-2) + T 1 * T (-2) + T (-1) * T (-2))
            - (T (-(a : ℤ)) * T (b : ℤ)) * (T 1 * T 2 + T (-1) * T 2 + T (-3) * T 2)
            + (T (-(a : ℤ)) * T (-(b : ℤ))) *
                (T 1 * T (-2) + T (-1) * T (-2) + T (-3) * T (-2)) := by ring
      _ = (T (a : ℤ) * T (b : ℤ)) * (T 5 + T 3 + T 1)
            - (T (a : ℤ) * T (-(b : ℤ))) * (T 1 + T (-1) + T (-3))
            - (T (-(a : ℤ)) * T (b : ℤ)) * (T 3 + T 1 + T (-1))
            + (T (-(a : ℤ)) * T (-(b : ℤ))) * (T (-1) + T (-3) + T (-5)) := by
            rw [m32, m12, mm12, m3m2, m1m2, mm1m2, mm32, mm3m2]
  have hq3' : ((T 2 + 1 + T (-2) : LaurentPolynomial ℚ) *
      (T (a : ℤ) * T 2 - T (-(a : ℤ)) * T (-2)) *
      (T (b : ℤ) * T 1 - T (-(b : ℤ)) * T (-1))) =
      (T (a : ℤ) * T (b : ℤ)) * (T 5 + T 3 + T 1)
      - (T (a : ℤ) * T (-(b : ℤ))) * (T 3 + T 1 + T (-1))
      - (T (-(a : ℤ)) * T (b : ℤ)) * (T 1 + T (-1) + T (-3))
      + (T (-(a : ℤ)) * T (-(b : ℤ))) * (T (-1) + T (-3) + T (-5)) := by
    have m22 : (T 2 : LaurentPolynomial ℚ) * T 2 = T 4 := by rw [← T_add]; norm_num
    have mm22 : (T (-2) : LaurentPolynomial ℚ) * T 2 = 1 := by rw [← T_add]; norm_num
    have m2m2 : (T 2 : LaurentPolynomial ℚ) * T (-2) = 1 := by rw [← T_add]; norm_num
    have mm2m2 : (T (-2) : LaurentPolynomial ℚ) * T (-2) = T (-4) := by rw [← T_add]; norm_num
    have m41 : (T 4 : LaurentPolynomial ℚ) * T 1 = T 5 := by rw [← T_add]; norm_num
    have m21 : (T 2 : LaurentPolynomial ℚ) * T 1 = T 3 := by rw [← T_add]; norm_num
    have m4m1 : (T 4 : LaurentPolynomial ℚ) * T (-1) = T 3 := by rw [← T_add]; norm_num
    have m2m1 : (T 2 : LaurentPolynomial ℚ) * T (-1) = T 1 := by rw [← T_add]; norm_num
    have mm41 : (T (-4) : LaurentPolynomial ℚ) * T 1 = T (-3) := by rw [← T_add]; norm_num
    have mm21 : (T (-2) : LaurentPolynomial ℚ) * T 1 = T (-1) := by rw [← T_add]; norm_num
    have mm4m1 : (T (-4) : LaurentPolynomial ℚ) * T (-1) = T (-5) := by rw [← T_add]; norm_num
    have mm2m1 : (T (-2) : LaurentPolynomial ℚ) * T (-1) = T (-3) := by rw [← T_add]; norm_num
    calc
      (T 2 + 1 + T (-2)) * (T (a : ℤ) * T 2 - T (-(a : ℤ)) * T (-2)) *
          (T (b : ℤ) * T 1 - T (-(b : ℤ)) * T (-1))
          = (T (a : ℤ) * T (b : ℤ)) * ((T 2 * T 2 + T 2 + T (-2) * T 2) * T 1)
            - (T (a : ℤ) * T (-(b : ℤ))) * ((T 2 * T 2 + T 2 + T (-2) * T 2) * T (-1))
            - (T (-(a : ℤ)) * T (b : ℤ)) * ((T 2 * T (-2) + T (-2) + T (-2) * T (-2)) * T 1)
            + (T (-(a : ℤ)) * T (-(b : ℤ))) *
                ((T 2 * T (-2) + T (-2) + T (-2) * T (-2)) * T (-1)) := by ring
      _ = (T (a : ℤ) * T (b : ℤ)) * ((T 4 + T 2 + 1) * T 1)
            - (T (a : ℤ) * T (-(b : ℤ))) * ((T 4 + T 2 + 1) * T (-1))
            - (T (-(a : ℤ)) * T (b : ℤ)) * ((1 + T (-2) + T (-4)) * T 1)
            + (T (-(a : ℤ)) * T (-(b : ℤ))) * ((1 + T (-2) + T (-4)) * T (-1)) := by
            rw [m22, mm22, m2m2, mm2m2]
      _ = (T (a : ℤ) * T (b : ℤ)) * (T 4 * T 1 + T 2 * T 1 + T 1)
            - (T (a : ℤ) * T (-(b : ℤ))) * (T 4 * T (-1) + T 2 * T (-1) + T (-1))
            - (T (-(a : ℤ)) * T (b : ℤ)) * (T 1 + T (-2) * T 1 + T (-4) * T 1)
            + (T (-(a : ℤ)) * T (-(b : ℤ))) *
                (T (-1) + T (-2) * T (-1) + T (-4) * T (-1)) := by ring
      _ = (T (a : ℤ) * T (b : ℤ)) * (T 5 + T 3 + T 1)
            - (T (a : ℤ) * T (-(b : ℤ))) * (T 3 + T 1 + T (-1))
            - (T (-(a : ℤ)) * T (b : ℤ)) * (T 1 + T (-1) + T (-3))
            + (T (-(a : ℤ)) * T (-(b : ℤ))) * (T (-1) + T (-3) + T (-5)) := by
            rw [m41, m21, m4m1, m2m1, mm21, mm41, mm2m1, mm4m1]
  rw [hq3, hq3']
  ring

/-! ### Part 1: EvalMod relations -/

lemma eval_t0_t1 (n : ℕ) (v : EvalMod n) : evalT0 n (evalT1 n v) = v := by
  refine funext fun k => ?_
  simp only [evalT0, evalT1, ← mul_assoc, ← T_add]
  have h0 : (2 * (k.val : ℤ) - (n : ℤ)) + ((n : ℤ) - 2 * (k.val : ℤ)) = 0 := by ring
  rw [h0, T_zero, one_mul]

lemma eval_t1_t0 (n : ℕ) (v : EvalMod n) : evalT1 n (evalT0 n v) = v := by
  refine funext fun k => ?_
  simp only [evalT0, evalT1, ← mul_assoc, ← T_add]
  have h0 : ((n : ℤ) - 2 * (k.val : ℤ)) + (2 * (k.val : ℤ) - (n : ℤ)) = 0 := by ring
  rw [h0, T_zero, one_mul]

lemma eval_t1_e1 (n : ℕ) (v : EvalMod n) :
    evalT1 n (evalE1 n v) = (T 2 : LaurentPolynomial ℚ) • evalE1 n (evalT1 n v) := by
  refine funext fun k => ?_
  simp only [evalT1, evalE1, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · have hmul : T ((n : ℤ) - 2 * (k.val : ℤ)) * (qInt (n - k.val) * v ⟨k.val + 1, h⟩) =
        qInt (n - k.val) * (T ((n : ℤ) - 2 * (k.val : ℤ)) * v ⟨k.val + 1, h⟩) := by ring
    have hmul2 : T 2 * (qInt (n - k.val) * (T ((n : ℤ) - 2 * ((k.val + 1 : ℕ) : ℤ)) *
        v ⟨k.val + 1, h⟩)) =
        qInt (n - k.val) * ((T 2 * T ((n : ℤ) - 2 * ((k.val + 1 : ℕ) : ℤ))) *
          v ⟨k.val + 1, h⟩) := by ring
    rw [hmul, hmul2, ← T_add]
    congr 3
    push_cast
    ring
  · rw [mul_zero, mul_zero]

lemma eval_t1_f1 (n : ℕ) (v : EvalMod n) :
    evalT1 n (evalF1 n v) = (T (-2) : LaurentPolynomial ℚ) • evalF1 n (evalT1 n v) := by
  refine funext fun k => ?_
  simp only [evalT1, evalF1, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · have hmul : T ((n : ℤ) - 2 * (k.val : ℤ)) *
        (qInt k.val * v ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩) =
        qInt k.val * (T ((n : ℤ) - 2 * (k.val : ℤ)) *
          v ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩) := by ring
    have hmul2 : T (-2) * (qInt k.val * (T ((n : ℤ) - 2 * ((k.val - 1 : ℕ) : ℤ)) *
        v ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩)) =
        qInt k.val * ((T (-2) * T ((n : ℤ) - 2 * ((k.val - 1 : ℕ) : ℤ))) *
          v ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩) := by ring
    rw [hmul, hmul2, ← T_add]
    congr 3
    have hsub : ((k.val - 1 : ℕ) : ℤ) = (k.val : ℤ) - 1 := Int.ofNat_sub h
    rw [hsub]
    ring
  · rw [mul_zero, mul_zero]

lemma eval_t0_e0 (n : ℕ) (v : EvalMod n) :
    evalT0 n (evalE0 n v) = (T 2 : LaurentPolynomial ℚ) • evalE0 n (evalT0 n v) := by
  refine funext fun k => ?_
  simp only [evalT0, evalE0, evalF1, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · have hmul : T (2 * (k.val : ℤ) - (n : ℤ)) *
        (qInt k.val * v ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩) =
        qInt k.val * (T (2 * (k.val : ℤ) - (n : ℤ)) *
          v ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩) := by ring
    have hmul2 : T 2 * (qInt k.val * (T (2 * ((k.val - 1 : ℕ) : ℤ) - (n : ℤ)) *
        v ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩)) =
        qInt k.val * ((T 2 * T (2 * ((k.val - 1 : ℕ) : ℤ) - (n : ℤ))) *
          v ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩) := by ring
    rw [hmul, hmul2, ← T_add]
    congr 3
    have hsub : ((k.val - 1 : ℕ) : ℤ) = (k.val : ℤ) - 1 := Int.ofNat_sub h
    rw [hsub]
    ring
  · rw [mul_zero, mul_zero]

lemma eval_t0_f0 (n : ℕ) (v : EvalMod n) :
    evalT0 n (evalF0 n v) = (T (-2) : LaurentPolynomial ℚ) • evalF0 n (evalT0 n v) := by
  refine funext fun k => ?_
  simp only [evalT0, evalF0, evalE1, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · have hmul : T (2 * (k.val : ℤ) - (n : ℤ)) * (qInt (n - k.val) * v ⟨k.val + 1, h⟩) =
        qInt (n - k.val) * (T (2 * (k.val : ℤ) - (n : ℤ)) * v ⟨k.val + 1, h⟩) := by ring
    have hmul2 : T (-2) * (qInt (n - k.val) * (T (2 * ((k.val + 1 : ℕ) : ℤ) - (n : ℤ)) *
        v ⟨k.val + 1, h⟩)) =
        qInt (n - k.val) * ((T (-2) * T (2 * ((k.val + 1 : ℕ) : ℤ) - (n : ℤ))) *
          v ⟨k.val + 1, h⟩) := by ring
    rw [hmul, hmul2, ← T_add]
    congr 3
    push_cast
    ring
  · rw [mul_zero, mul_zero]

lemma evalE1_evalF1_apply (n : ℕ) (v : EvalMod n) (k : Fin (n + 1)) :
    evalE1 n (evalF1 n v) k = qInt (k.val + 1) * qInt (n - k.val) * v k := by
  dsimp only [evalE1, evalF1]
  by_cases h1 : k.val + 1 < n + 1
  · rw [dif_pos h1, if_pos (by omega)]
    have heq : (⟨k.val + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) h1⟩ : Fin (n + 1)) = k :=
      Fin.ext (by dsimp; try omega)
    rw [heq]
    ring
  · rw [dif_neg h1]
    have hn : n - k.val = 0 := by omega
    rw [hn, qInt_zero, mul_zero, zero_mul]

lemma evalF1_evalE1_apply (n : ℕ) (v : EvalMod n) (k : Fin (n + 1)) :
    evalF1 n (evalE1 n v) k = qInt (n - k.val + 1) * qInt k.val * v k := by
  dsimp only [evalE1, evalF1]
  by_cases hpos : 0 < k.val
  · rw [if_pos hpos, dif_pos (by omega)]
    have heq : (⟨k.val - 1 + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
    have hnk : n - (k.val - 1) = n - k.val + 1 := by omega
    rw [heq, hnk]
    ring
  · rw [if_neg hpos]
    have hk : k.val = 0 := by omega
    rw [hk, qInt_zero, mul_zero, zero_mul]

lemma eval_comm_1 (n : ℕ) (v : EvalMod n) :
    (T 1 - T (-1) : LaurentPolynomial ℚ) • (evalE1 n (evalF1 n v) - evalF1 n (evalE1 n v)) =
      evalT1 n v - evalT0 n v := by
  refine funext fun k => ?_
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, evalE1_evalF1_apply, evalF1_evalE1_apply,
    evalT1, evalT0]
  have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  calc
    (T 1 - T (-1)) * (qInt (k.val + 1) * qInt (n - k.val) * v k -
        qInt (n - k.val + 1) * qInt k.val * v k)
        = ((T 1 - T (-1)) * (qInt (k.val + 1) * qInt (n - k.val) -
            qInt (n - k.val + 1) * qInt k.val)) * v k := by ring
    _ = (T ((n : ℤ) - 2 * (k.val : ℤ)) - T (2 * (k.val : ℤ) - (n : ℤ))) * v k := by
          rw [qInt_comm n k.val hk]
    _ = T ((n : ℤ) - 2 * (k.val : ℤ)) * v k - T (2 * (k.val : ℤ) - (n : ℤ)) * v k := by ring

lemma eval_comm_0 (n : ℕ) (v : EvalMod n) :
    (T 1 - T (-1) : LaurentPolynomial ℚ) • (evalE0 n (evalF0 n v) - evalF0 n (evalE0 n v)) =
      evalT0 n v - evalT1 n v := by
  have h1 := eval_comm_1 n v
  have he : evalE0 n (evalF0 n v) - evalF0 n (evalE0 n v) =
      -(evalE1 n (evalF1 n v) - evalF1 n (evalE1 n v)) := by
    simp only [evalE0, evalF0, neg_sub]
  rw [he, smul_neg, h1, neg_sub]

lemma evalE1_3_evalE0_apply (n : ℕ) (v : EvalMod n) (k : Fin (n + 1)) (h2 : k.val + 2 < n + 1) :
    evalE1 n (evalE1 n (evalE1 n (evalE0 n v))) k =
      qInt (n - k.val) * qInt (n - k.val - 1) * qInt (n - k.val - 2) * qInt (k.val + 3) *
        v ⟨k.val + 2, h2⟩ := by
  dsimp only [evalE1, evalE0, evalF1]
  rw [dif_pos (by omega)]
  rw [dif_pos (by omega)]
  by_cases h3 : k.val + 1 + 1 + 1 < n + 1
  · rw [dif_pos h3]
    rw [if_pos (by omega)]
    have heq : (⟨k.val + 1 + 1 + 1 - 1, by omega⟩ : Fin (n + 1)) =
        ⟨k.val + 2, h2⟩ := Fin.ext (by dsimp; try omega)
    have e1 : n - (k.val + 1) = n - k.val - 1 := by omega
    have e2 : n - (k.val + 1 + 1) = n - k.val - 2 := by omega
    have e3 : k.val + 1 + 1 + 1 = k.val + 3 := by omega
    rw [heq, e1, e2, e3]
    ring
  · rw [dif_neg h3]
    have e2 : n - k.val - 2 = 0 := by omega
    have hz : qInt (n - k.val - 2) = 0 := by rw [e2, qInt_zero]
    rw [hz]; simp only [mul_zero, zero_mul]

lemma evalE1_2_evalE0_evalE1_apply (n : ℕ) (v : EvalMod n) (k : Fin (n + 1))
    (h2 : k.val + 2 < n + 1) :
    evalE1 n (evalE1 n (evalE0 n (evalE1 n v))) k =
      qInt (n - k.val) * qInt (n - k.val - 1) * qInt (k.val + 2) * qInt (n - k.val - 1) *
        v ⟨k.val + 2, h2⟩ := by
  dsimp only [evalE1, evalE0, evalF1]
  rw [dif_pos (by omega)]
  rw [dif_pos (by omega)]
  rw [if_pos (by omega)]
  rw [dif_pos (by omega)]
  have heq : (⟨k.val + 1 + 1 - 1 + 1, by omega⟩ : Fin (n + 1)) =
      ⟨k.val + 2, h2⟩ := Fin.ext (by dsimp; try omega)
  have e1 : n - (k.val + 1) = n - k.val - 1 := by omega
  have e2 : n - (k.val + 1 + 1 - 1) = n - k.val - 1 := by omega
  have e3 : qInt (k.val + 1 + 1) = qInt (k.val + 2) := rfl
  rw [heq, e1, e2, e3]
  ring

lemma evalE1_evalE0_evalE1_2_apply (n : ℕ) (v : EvalMod n) (k : Fin (n + 1))
    (h2 : k.val + 2 < n + 1) :
    evalE1 n (evalE0 n (evalE1 n (evalE1 n v))) k =
      qInt (n - k.val) * qInt (k.val + 1) * qInt (n - k.val) * qInt (n - k.val - 1) *
        v ⟨k.val + 2, h2⟩ := by
  dsimp only [evalE1, evalE0, evalF1]
  rw [dif_pos (by omega)]
  rw [if_pos (by omega)]
  rw [dif_pos (by omega)]
  rw [dif_pos (by omega)]
  have heq : (⟨k.val + 1 - 1 + 1 + 1, by omega⟩ : Fin (n + 1)) =
      ⟨k.val + 2, h2⟩ := Fin.ext (by dsimp; try omega)
  have e1 : n - (k.val + 1 - 1) = n - k.val := by omega
  have e2 : n - (k.val + 1 - 1 + 1) = n - k.val - 1 := by omega
  rw [heq, e1, e2]
  ring

lemma evalE0_evalE1_3_apply (n : ℕ) (v : EvalMod n) (k : Fin (n + 1)) (h2 : k.val + 2 < n + 1) :
    evalE0 n (evalE1 n (evalE1 n (evalE1 n v))) k =
      qInt k.val * qInt (n - k.val + 1) * qInt (n - k.val) * qInt (n - k.val - 1) *
        v ⟨k.val + 2, h2⟩ := by
  dsimp only [evalE1, evalE0, evalF1]
  by_cases hpos : 0 < k.val
  · rw [if_pos hpos]
    rw [dif_pos (by omega)]
    rw [dif_pos (by omega)]
    rw [dif_pos (by omega)]
    have heq : (⟨k.val - 1 + 1 + 1 + 1, by omega⟩ : Fin (n + 1)) =
        ⟨k.val + 2, h2⟩ := Fin.ext (by dsimp; omega)
    have e1 : n - (k.val - 1) = n - k.val + 1 := by omega
    have e2 : n - (k.val - 1 + 1) = n - k.val := by omega
    have e3 : n - (k.val - 1 + 1 + 1) = n - k.val - 1 := by omega
    rw [heq, e1, e2, e3]
    ring
  · rw [if_neg hpos]
    have hk : k.val = 0 := by omega
    have hz : qInt k.val = 0 := by rw [hk, qInt_zero]
    rw [hz]; simp only [zero_mul]

lemma eval_serre_1 (n : ℕ) (v : EvalMod n) :
    evalE1 n (evalE1 n (evalE1 n (evalE0 n v)))
      - qInt 3 • evalE1 n (evalE1 n (evalE0 n (evalE1 n v)))
      + qInt 3 • evalE1 n (evalE0 n (evalE1 n (evalE1 n v)))
      - evalE0 n (evalE1 n (evalE1 n (evalE1 n v))) = 0 := by
  refine funext fun k => ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases h2 : k.val + 2 < n + 1
  · rw [evalE1_3_evalE0_apply n v k h2, evalE1_2_evalE0_evalE1_apply n v k h2,
      evalE1_evalE0_evalE1_2_apply n v k h2, evalE0_evalE1_3_apply n v k h2]
    set a := n - k.val - 2
    have ha1 : n - k.val - 1 = a + 1 := by omega
    have ha2 : n - k.val = a + 2 := by omega
    have ha3 : n - k.val + 1 = a + 3 := by omega
    rw [ha3, ha1, ha2]
    have hs := qInt_cubic_serre a k.val
    calc
      qInt (a + 2) * qInt (a + 1) * qInt a * qInt (k.val + 3) * v ⟨k.val + 2, h2⟩
        - qInt 3 * (qInt (a + 2) * qInt (a + 1) * qInt (k.val + 2) * qInt (a + 1) *
            v ⟨k.val + 2, h2⟩)
        + qInt 3 * (qInt (a + 2) * qInt (k.val + 1) * qInt (a + 2) * qInt (a + 1) *
            v ⟨k.val + 2, h2⟩)
        - qInt k.val * qInt (a + 3) * qInt (a + 2) * qInt (a + 1) * v ⟨k.val + 2, h2⟩
          = qInt (a + 2) * qInt (a + 1) * v ⟨k.val + 2, h2⟩ *
              (qInt a * qInt (k.val + 3) - qInt 3 * qInt (a + 1) * qInt (k.val + 2)
                + qInt 3 * qInt (a + 2) * qInt (k.val + 1) - qInt (a + 3) * qInt k.val) := by ring
      _ = 0 := by rw [hs, mul_zero]
  · have t1 : evalE1 n (evalE1 n (evalE1 n (evalE0 n v))) k = 0 := by
      dsimp only [evalE1]
      by_cases h1 : k.val + 1 < n + 1
      · rw [dif_pos h1, dif_neg (by omega)]; simp only [mul_zero]
      · rw [dif_neg h1]
    have t2 : evalE1 n (evalE1 n (evalE0 n (evalE1 n v))) k = 0 := by
      dsimp only [evalE1]
      by_cases h1 : k.val + 1 < n + 1
      · rw [dif_pos h1, dif_neg (by omega)]; simp only [mul_zero]
      · rw [dif_neg h1]
    have t3 : evalE1 n (evalE0 n (evalE1 n (evalE1 n v))) k = 0 := by
      dsimp only [evalE1, evalE0, evalF1]
      by_cases h1 : k.val + 1 < n + 1
      · rw [dif_pos h1, if_pos (by omega), dif_pos (by omega), dif_neg (by omega)]
        simp only [mul_zero]
      · rw [dif_neg h1]
    have t4 : evalE0 n (evalE1 n (evalE1 n (evalE1 n v))) k = 0 := by
      dsimp only [evalE1, evalE0, evalF1]
      by_cases hpos : 0 < k.val
      · rw [if_pos hpos, dif_pos (by omega)]
        by_cases h1 : k.val + 1 < n + 1
        · rw [dif_pos (by omega), dif_neg (by omega)]
          simp only [mul_zero]
        · rw [dif_neg (by omega)]
          simp only [mul_zero]
      · rw [if_neg hpos]
    rw [t1, t2, t3, t4]
    simp only [mul_zero, sub_zero, add_zero]

lemma evalE0_3_evalE1_apply (n : ℕ) (v : EvalMod n) (k : Fin (n + 1)) (h2 : 2 ≤ k.val) :
    evalE0 n (evalE0 n (evalE0 n (evalE1 n v))) k =
      qInt k.val * qInt (k.val - 1) * qInt (k.val - 2) * qInt (n - k.val + 3) *
        v ⟨k.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) k.isLt⟩ := by
  dsimp only [evalE1, evalE0, evalF1]
  rw [if_pos (by omega)]
  rw [if_pos (by omega)]
  by_cases h3 : 0 < k.val - 1 - 1
  · rw [if_pos h3]
    rw [dif_pos (by omega)]
    have heq : (⟨k.val - 1 - 1 - 1 + 1, by omega⟩ : Fin (n + 1)) =
        ⟨k.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) k.isLt⟩ := Fin.ext (by dsimp; omega)
    have e1 : k.val - 1 - 1 = k.val - 2 := by omega
    have e2 : n - (k.val - 1 - 1 - 1) = n - k.val + 3 := by omega
    rw [heq, e2, e1]
    ring
  · rw [if_neg h3]
    have e1 : k.val - 2 = 0 := by omega
    have hz : qInt (k.val - 2) = 0 := by rw [e1, qInt_zero]
    rw [hz]; simp only [mul_zero, zero_mul]

lemma evalE0_2_evalE1_evalE0_apply (n : ℕ) (v : EvalMod n) (k : Fin (n + 1)) (h2 : 2 ≤ k.val) :
    evalE0 n (evalE0 n (evalE1 n (evalE0 n v))) k =
      qInt k.val * qInt (k.val - 1) * qInt (n - k.val + 2) * qInt (k.val - 1) *
        v ⟨k.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) k.isLt⟩ := by
  dsimp only [evalE1, evalE0, evalF1]
  rw [if_pos (by omega)]
  rw [if_pos (by omega)]
  rw [dif_pos (by omega)]
  rw [if_pos (by omega)]
  have heq : (⟨k.val - 1 - 1 + 1 - 1, by omega⟩ : Fin (n + 1)) =
      ⟨k.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) k.isLt⟩ := Fin.ext (by dsimp; omega)
  have e1 : n - (k.val - 1 - 1) = n - k.val + 2 := by omega
  have e2 : k.val - 1 - 1 + 1 = k.val - 1 := by omega
  rw [heq, e1, e2]
  ring

lemma evalE0_evalE1_evalE0_2_apply (n : ℕ) (v : EvalMod n) (k : Fin (n + 1)) (h2 : 2 ≤ k.val) :
    evalE0 n (evalE1 n (evalE0 n (evalE0 n v))) k =
      qInt k.val * qInt (n - k.val + 1) * qInt k.val * qInt (k.val - 1) *
        v ⟨k.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) k.isLt⟩ := by
  dsimp only [evalE1, evalE0, evalF1]
  rw [if_pos (by omega)]
  rw [dif_pos (by omega)]
  rw [if_pos (by omega)]
  rw [if_pos (by omega)]
  have heq : (⟨k.val - 1 + 1 - 1 - 1, by omega⟩ : Fin (n + 1)) =
      ⟨k.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) k.isLt⟩ := Fin.ext (by dsimp; omega)
  have e1 : n - (k.val - 1) = n - k.val + 1 := by omega
  have e2 : k.val - 1 + 1 = k.val := by omega
  rw [heq, e1, e2]
  ring

lemma evalE1_evalE0_3_apply (n : ℕ) (v : EvalMod n) (k : Fin (n + 1)) (h2 : 2 ≤ k.val) :
    evalE1 n (evalE0 n (evalE0 n (evalE0 n v))) k =
      qInt (n - k.val) * qInt (k.val + 1) * qInt k.val * qInt (k.val - 1) *
        v ⟨k.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) k.isLt⟩ := by
  dsimp only [evalE1, evalE0, evalF1]
  by_cases hlt : k.val + 1 < n + 1
  · rw [dif_pos hlt]
    rw [if_pos (by omega)]
    rw [if_pos (by omega)]
    rw [if_pos (by omega)]
    have heq : (⟨k.val + 1 - 1 - 1 - 1, by omega⟩ : Fin (n + 1)) =
        ⟨k.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) k.isLt⟩ := Fin.ext (by dsimp; omega)
    have e1 : k.val + 1 - 1 = k.val := by omega
    rw [heq, e1]
    ring
  · rw [dif_neg hlt]
    have hn : n - k.val = 0 := by omega
    rw [hn, qInt_zero, zero_mul, zero_mul, zero_mul, zero_mul]

lemma eval_serre_0 (n : ℕ) (v : EvalMod n) :
    evalE0 n (evalE0 n (evalE0 n (evalE1 n v)))
      - qInt 3 • evalE0 n (evalE0 n (evalE1 n (evalE0 n v)))
      + qInt 3 • evalE0 n (evalE1 n (evalE0 n (evalE0 n v)))
      - evalE1 n (evalE0 n (evalE0 n (evalE0 n v))) = 0 := by
  refine funext fun k => ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases h2 : 2 ≤ k.val
  · rw [evalE0_3_evalE1_apply n v k h2, evalE0_2_evalE1_evalE0_apply n v k h2,
      evalE0_evalE1_evalE0_2_apply n v k h2, evalE1_evalE0_3_apply n v k h2]
    set a := k.val - 2
    set b := n - k.val
    have ha1 : k.val - 1 = a + 1 := by omega
    have ha2 : k.val = a + 2 := by omega
    have ha3 : k.val + 1 = a + 3 := by omega
    have hb1 : n - k.val + 1 = b + 1 := by omega
    have hb2 : n - k.val + 2 = b + 2 := by omega
    have hb3 : n - k.val + 3 = b + 3 := by omega
    have hserre : qInt (k.val - 2) * qInt (n - k.val + 3)
        - qInt 3 * qInt (k.val - 1) * qInt (n - k.val + 2)
        + qInt 3 * qInt k.val * qInt (n - k.val + 1)
        - qInt (k.val + 1) * qInt (n - k.val) = 0 := by
      have ha2' : qInt k.val = qInt (a + 2) := by rw [ha2]
      have ha0' : qInt (k.val - 2) = qInt a := rfl
      have hb0' : qInt (n - k.val) = qInt b := rfl
      rw [ha1, ha3, hb1, hb2, hb3, ha2', ha0', hb0']
      exact qInt_cubic_serre a b
    calc
      qInt k.val * qInt (k.val - 1) * qInt (k.val - 2) * qInt (n - k.val + 3) *
          v ⟨k.val - 2, _⟩
        - qInt 3 * (qInt k.val * qInt (k.val - 1) * qInt (n - k.val + 2) * qInt (k.val - 1) *
            v ⟨k.val - 2, _⟩)
        + qInt 3 * (qInt k.val * qInt (n - k.val + 1) * qInt k.val * qInt (k.val - 1) *
            v ⟨k.val - 2, _⟩)
        - qInt (n - k.val) * qInt (k.val + 1) * qInt k.val * qInt (k.val - 1) *
            v ⟨k.val - 2, _⟩
          = qInt k.val * qInt (k.val - 1) * v ⟨k.val - 2, _⟩ *
              (qInt (k.val - 2) * qInt (n - k.val + 3)
                - qInt 3 * qInt (k.val - 1) * qInt (n - k.val + 2)
                + qInt 3 * qInt k.val * qInt (n - k.val + 1)
                - qInt (k.val + 1) * qInt (n - k.val)) := by ring
      _ = 0 := by rw [hserre, mul_zero]
  · have t1 : evalE0 n (evalE0 n (evalE0 n (evalE1 n v))) k = 0 := by
      dsimp only [evalE0, evalF1]
      by_cases hpos : 0 < k.val
      · rw [if_pos hpos, if_neg (by omega)]; simp only [mul_zero]
      · rw [if_neg hpos]
    have t2 : evalE0 n (evalE0 n (evalE1 n (evalE0 n v))) k = 0 := by
      dsimp only [evalE0, evalF1]
      by_cases hpos : 0 < k.val
      · rw [if_pos hpos, if_neg (by omega)]; simp only [mul_zero]
      · rw [if_neg hpos]
    have t3 : evalE0 n (evalE1 n (evalE0 n (evalE0 n v))) k = 0 := by
      dsimp only [evalE1, evalE0, evalF1]
      by_cases hpos : 0 < k.val
      · rw [if_pos hpos, dif_pos (by omega), if_pos (by omega), if_neg (by omega)]
        simp only [mul_zero]
      · rw [if_neg hpos]
    have t4 : evalE1 n (evalE0 n (evalE0 n (evalE0 n v))) k = 0 := by
      dsimp only [evalE1, evalE0, evalF1]
      by_cases hlt : k.val + 1 < n + 1
      · rw [dif_pos hlt, if_pos (by omega)]
        by_cases hpos : 0 < k.val
        · rw [if_pos (by omega), if_neg (by omega)]
          simp only [mul_zero]
        · rw [if_neg (by omega)]
          simp only [mul_zero]
      · rw [dif_neg hlt]
    rw [t1, t2, t3, t4]
    simp only [mul_zero, sub_zero, add_zero]

/-! ### Part 2: Crystal basis of EvalMod -/

lemma isRegularAtZero_zero : IsRegularAtZero 0 := by
  intro k _
  simp

lemma isRegularAtZero_one : IsRegularAtZero 1 := by
  intro k hk
  rw [← T_zero, T_apply]
  split_ifs with h
  · exfalso; omega
  · rfl

lemma evalZero_zero : evalZero 0 = 0 := by
  simp [evalZero]

lemma evalZero_one : evalZero 1 = 1 := by
  rw [evalZero, ← T_zero, T_apply]
  simp

lemma eval_crystal_part (n : ℕ) :
    (∀ v : EvalMod n, InEvalLattice n v →
      InEvalLattice n (evalKashiwaraE1 n v) ∧
      InEvalLattice n (evalKashiwaraF1 n v) ∧
      InEvalLattice n (evalKashiwaraE0 n v) ∧
      InEvalLattice n (evalKashiwaraF0 n v)) ∧
    (∀ k : Fin (n + 1),
      InEvalLattice n (evalBasis n k) ∧
      evalModQ n (evalBasis n k) = evalCrystalBasis n k ∧
      evalModQ n (evalKashiwaraE1 n (evalBasis n k)) =
        (evalCrystalE n true k).elim 0 (evalCrystalBasis n) ∧
      evalModQ n (evalKashiwaraF1 n (evalBasis n k)) =
        (evalCrystalF n true k).elim 0 (evalCrystalBasis n) ∧
      evalModQ n (evalKashiwaraE0 n (evalBasis n k)) =
        (evalCrystalE n false k).elim 0 (evalCrystalBasis n) ∧
      evalModQ n (evalKashiwaraF0 n (evalBasis n k)) =
        (evalCrystalF n false k).elim 0 (evalCrystalBasis n)) ∧
    (∀ (i : Bool) (b b' : Fin (n + 1)),
      evalCrystalF n i b = some b' ↔ evalCrystalE n i b' = some b) ∧
    (∀ (b b' : Fin (n + 1)),
      evalCrystalF n false b = some b' ↔ evalCrystalF n true b' = some b) ∧
    (∀ (i : Bool) (b : Fin (n + 1)),
      (evalPhi n i b : ℤ) - (evalEps n i b : ℤ) = evalWt n i b) ∧
    (∀ b : Fin (n + 1),
      evalEps n false b + evalEps n true b = n ∧
      evalPhi n false b + evalPhi n true b = n) ∧
    (∀ a : Fin (n + 1),
      ∃! b : Fin (n + 1), evalEps n false b = n - a.val ∧ evalEps n true b = a.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have he1 : InEvalLattice n (evalKashiwaraE1 n v) := by
      intro k
      dsimp [evalKashiwaraE1]
      split_ifs
      · exact hv _
      · exact isRegularAtZero_zero
    have hf1 : InEvalLattice n (evalKashiwaraF1 n v) := by
      intro k
      dsimp [evalKashiwaraF1]
      split_ifs
      · exact hv _
      · exact isRegularAtZero_zero
    exact ⟨he1, hf1, hf1, he1⟩
  · intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp [evalBasis]
      split_ifs
      · exact isRegularAtZero_one
      · exact isRegularAtZero_zero
    · ext j
      simp only [evalModQ, evalBasis, evalCrystalBasis]
      split_ifs
      · exact evalZero_one
      · exact evalZero_zero
    · ext j
      by_cases hk : 0 < k.val
      · simp only [evalModQ, evalKashiwaraE1, evalBasis, evalCrystalE, evalCrystalBasis,
          ↓reduceIte, hk, Option.elim]
        split_ifs <;> first
          | exact evalZero_one
          | exact evalZero_zero
          | (exfalso; simp only [Fin.ext_iff] at *; omega)
      · simp only [evalModQ, evalKashiwaraE1, evalBasis, evalCrystalE,
          ↓reduceIte, hk, Option.elim, Pi.zero_apply]
        split_ifs <;> first
          | exact evalZero_zero
          | (exfalso; simp only [Fin.ext_iff] at *; omega)
    · ext j
      by_cases hk : k.val + 1 < n + 1
      · simp only [evalModQ, evalKashiwaraF1, evalBasis, evalCrystalF, evalCrystalBasis,
          ↓reduceIte, hk, dif_pos, Option.elim]
        split_ifs <;> first
          | exact evalZero_one
          | exact evalZero_zero
          | (exfalso; simp only [Fin.ext_iff] at *; omega)
      · simp only [evalModQ, evalKashiwaraF1, evalBasis, evalCrystalF,
          ↓reduceIte, hk, dif_neg, not_false_eq_true, Option.elim, Pi.zero_apply]
        split_ifs <;> first
          | exact evalZero_zero
          | (exfalso; simp only [Fin.ext_iff] at *; omega)
    · ext j
      by_cases hk : k.val + 1 < n + 1
      · simp only [evalModQ, evalKashiwaraE0, evalKashiwaraF1, evalBasis, evalCrystalE,
          evalCrystalBasis, Bool.false_eq_true, ↓reduceIte, hk, dif_pos, Option.elim]
        split_ifs <;> first
          | exact evalZero_one
          | exact evalZero_zero
          | (exfalso; simp only [Fin.ext_iff] at *; omega)
      · simp only [evalModQ, evalKashiwaraE0, evalKashiwaraF1, evalBasis, evalCrystalE,
          Bool.false_eq_true, ↓reduceIte, hk, dif_neg, not_false_eq_true, Option.elim,
          Pi.zero_apply]
        split_ifs <;> first
          | exact evalZero_zero
          | (exfalso; simp only [Fin.ext_iff] at *; omega)
    · ext j
      by_cases hk : 0 < k.val
      · simp only [evalModQ, evalKashiwaraF0, evalKashiwaraE1, evalBasis, evalCrystalF,
          evalCrystalBasis, Bool.false_eq_true, ↓reduceIte, hk, Option.elim]
        split_ifs <;> first
          | exact evalZero_one
          | exact evalZero_zero
          | (exfalso; simp only [Fin.ext_iff] at *; omega)
      · simp only [evalModQ, evalKashiwaraF0, evalKashiwaraE1, evalBasis, evalCrystalF,
          Bool.false_eq_true, ↓reduceIte, hk, Option.elim, Pi.zero_apply]
        split_ifs <;> first
          | exact evalZero_zero
          | (exfalso; simp only [Fin.ext_iff] at *; omega)
  · intro i b b'
    cases i <;> simp only [evalCrystalF, evalCrystalE, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> simp [Fin.ext_iff] <;> omega
  · intro b b'
    simp only [evalCrystalF, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  · intro i b
    cases i <;> simp only [evalPhi, evalEps, evalWt, Bool.false_eq_true, ↓reduceIte] <;> omega
  · intro b
    simp only [evalEps, evalPhi, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro a
    refine ⟨a, ⟨rfl, rfl⟩, fun b ⟨_, hb⟩ => Fin.ext hb⟩

/-! ### Part 3 & 4: AffMod pointwise helpers -/

lemma finsupp_sum_single_ite {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (v : α →₀ M) (P : α → Prop) [DecidablePred P]
    (f : ∀ a, P a → α) (w : α → M → M) (hw0 : ∀ a, w a 0 = 0)
    (x : α) (y : Option α)
    (hy : ∀ a, (∃ ha : P a, f a ha = x) ↔ y = some a) :
    (v.sum fun a c => if ha : P a then Finsupp.single (f a ha) (w a c) else 0) x =
      match y with | some a => w a (v a) | none => 0 := by
  rw [Finsupp.sum_apply]
  dsimp only [Finsupp.sum]
  cases y with
  | none =>
    dsimp only
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with ha
    · rw [Finsupp.single_apply]
      split_ifs with hfx
      · exfalso
        have hnone : (none : Option α) = some a := (hy a).mp ⟨ha, hfx⟩
        cases hnone
      · rfl
    · simp
  | some a0 =>
    dsimp only
    by_cases ha0 : a0 ∈ v.support
    · obtain ⟨hp, hfx⟩ := (hy a0).mpr rfl
      trans (if ha : P a0 then Finsupp.single (f a0 ha) (w a0 (v a0)) else 0) x
      · refine Finset.sum_eq_single a0 ?_ ?_
        · intro a _ hne
          split_ifs with ha
          · rw [Finsupp.single_apply]
            split_ifs with hfx'
            · exfalso
              have hsome : some a0 = some a := (hy a).mp ⟨ha, hfx'⟩
              exact hne (Option.some.inj hsome).symm
            · rfl
          · simp
        · intro hnot; contradiction
      · rw [dif_pos hp, Finsupp.single_apply, if_pos hfx]
    · have hv0 : v a0 = 0 := Finsupp.notMem_support_iff.mp ha0
      rw [hv0, hw0 a0]
      refine Finset.sum_eq_zero fun a ha_mem => ?_
      split_ifs with ha
      · rw [Finsupp.single_apply]
        split_ifs with hfx
        · exfalso
          have hsome : some a0 = some a := (hy a).mp ⟨ha, hfx⟩
          rw [← Option.some.inj hsome] at ha_mem
          exact ha0 ha_mem
        · rfl
      · simp

lemma affT1_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affT1 n v p = T ((n : ℤ) - 2 * (p.1.val : ℤ)) * v p := by
  have h := finsupp_sum_single_ite v (fun _ => True) (fun a _ => a)
    (fun a c => T ((n : ℤ) - 2 * (a.1.val : ℤ)) * c) (fun _ => mul_zero _)
    p (some p) (fun a => by simp [eq_comm])
  simpa [affT1] using h

lemma affT0_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affT0 n v p = T (2 * (p.1.val : ℤ) - (n : ℤ)) * v p := by
  have h := finsupp_sum_single_ite v (fun _ => True) (fun a _ => a)
    (fun a c => T (2 * (a.1.val : ℤ) - (n : ℤ)) * c) (fun _ => mul_zero _)
    p (some p) (fun a => by simp [eq_comm])
  simpa [affT0] using h

lemma affD_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affD n v p = T p.2 * v p := by
  have h := finsupp_sum_single_ite v (fun _ => True) (fun a _ => a)
    (fun a c => T a.2 * c) (fun _ => mul_zero _)
    p (some p) (fun a => by simp [eq_comm])
  simpa [affD] using h

lemma affE1_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affE1 n v p =
      if h : p.1.val + 1 < n + 1 then
        qInt (n - p.1.val) * v (⟨p.1.val + 1, h⟩, p.2)
      else 0 := by
  by_cases hlt : p.1.val + 1 < n + 1
  · rw [dif_pos hlt]
    have h := finsupp_sum_single_ite v (fun a => 0 < a.1.val)
      (fun a _ => (⟨a.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1.val 1) a.1.isLt⟩, a.2))
      (fun a c => qInt (n + 1 - a.1.val) * c) (fun _ => mul_zero _)
      p (some (⟨p.1.val + 1, hlt⟩, p.2)) (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hlt ⊢
        constructor
        · rintro ⟨hpos, heq⟩
          simp only [Prod.mk.injEq, Fin.ext_iff] at heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, heq.2.symm⟩
        · intro heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          refine ⟨by omega, ?_⟩
          simp only [Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, heq.2.symm⟩)
    dsimp only at h
    rw [show n + 1 - (p.1.val + 1) = n - p.1.val by omega] at h
    simp only [affE1]
    exact h
  · rw [dif_neg hlt]
    have h := finsupp_sum_single_ite v (fun a => 0 < a.1.val)
      (fun a _ => (⟨a.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1.val 1) a.1.isLt⟩, a.2))
      (fun a c => qInt (n + 1 - a.1.val) * c) (fun _ => mul_zero _)
      p none (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hlt ⊢
        constructor
        · rintro ⟨hpos, heq⟩; simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
        · intro heq; cases heq)
    simp only [affE1]
    exact h

lemma affF1_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affF1 n v p =
      if 0 < p.1.val then
        qInt p.1.val * v (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2)
      else 0 := by
  by_cases hpos : 0 < p.1.val
  · rw [if_pos hpos]
    have h := finsupp_sum_single_ite v (fun a => a.1.val + 1 < n + 1)
      (fun a ha => (⟨a.1.val + 1, ha⟩, a.2))
      (fun a c => qInt (a.1.val + 1) * c) (fun _ => mul_zero _)
      p (some (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2))
      (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hpos ⊢
        constructor
        · rintro ⟨hlt, heq⟩
          simp only [Prod.mk.injEq, Fin.ext_iff] at heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, heq.2.symm⟩
        · intro heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          refine ⟨by omega, ?_⟩
          simp only [Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, heq.2.symm⟩)
    dsimp only at h
    rw [show p.1.val - 1 + 1 = p.1.val by omega] at h
    simp only [affF1]
    exact h
  · rw [if_neg hpos]
    have h := finsupp_sum_single_ite v (fun a => a.1.val + 1 < n + 1)
      (fun a ha => (⟨a.1.val + 1, ha⟩, a.2))
      (fun a c => qInt (a.1.val + 1) * c) (fun _ => mul_zero _)
      p none (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hpos ⊢
        constructor
        · rintro ⟨hlt, heq⟩; simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
        · intro heq; cases heq)
    simp only [affF1]
    exact h

lemma affE0_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affE0 n v p =
      if 0 < p.1.val then
        qInt p.1.val *
          v (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2 - 1)
      else 0 := by
  by_cases hpos : 0 < p.1.val
  · rw [if_pos hpos]
    have h := finsupp_sum_single_ite v (fun a => a.1.val + 1 < n + 1)
      (fun a ha => (⟨a.1.val + 1, ha⟩, a.2 + 1))
      (fun a c => qInt (a.1.val + 1) * c) (fun _ => mul_zero _)
      p (some (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2 - 1))
      (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hpos ⊢
        constructor
        · rintro ⟨hlt, heq⟩
          simp only [Prod.mk.injEq, Fin.ext_iff] at heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, by omega⟩
        · intro heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          refine ⟨by omega, ?_⟩
          simp only [Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, by omega⟩)
    dsimp only at h
    rw [show p.1.val - 1 + 1 = p.1.val by omega] at h
    simp only [affE0]
    exact h
  · rw [if_neg hpos]
    have h := finsupp_sum_single_ite v (fun a => a.1.val + 1 < n + 1)
      (fun a ha => (⟨a.1.val + 1, ha⟩, a.2 + 1))
      (fun a c => qInt (a.1.val + 1) * c) (fun _ => mul_zero _)
      p none (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hpos ⊢
        constructor
        · rintro ⟨hlt, heq⟩; simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
        · intro heq; cases heq)
    simp only [affE0]
    exact h

lemma affF0_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affF0 n v p =
      if h : p.1.val + 1 < n + 1 then
        qInt (n - p.1.val) * v (⟨p.1.val + 1, h⟩, p.2 + 1)
      else 0 := by
  by_cases hlt : p.1.val + 1 < n + 1
  · rw [dif_pos hlt]
    have h := finsupp_sum_single_ite v (fun a => 0 < a.1.val)
      (fun a _ => (⟨a.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1.val 1) a.1.isLt⟩, a.2 - 1))
      (fun a c => qInt (n + 1 - a.1.val) * c) (fun _ => mul_zero _)
      p (some (⟨p.1.val + 1, hlt⟩, p.2 + 1)) (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hlt ⊢
        constructor
        · rintro ⟨hpos, heq⟩
          simp only [Prod.mk.injEq, Fin.ext_iff] at heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, by omega⟩
        · intro heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          refine ⟨by omega, ?_⟩
          simp only [Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, by omega⟩)
    dsimp only at h
    rw [show n + 1 - (p.1.val + 1) = n - p.1.val by omega] at h
    simp only [affF0]
    exact h
  · rw [dif_neg hlt]
    have h := finsupp_sum_single_ite v (fun a => 0 < a.1.val)
      (fun a _ => (⟨a.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1.val 1) a.1.isLt⟩, a.2 - 1))
      (fun a c => qInt (n + 1 - a.1.val) * c) (fun _ => mul_zero _)
      p none (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hlt ⊢
        constructor
        · rintro ⟨hpos, heq⟩; simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
        · intro heq; cases heq)
    simp only [affF0]
    exact h

lemma affKashiwaraE1_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affKashiwaraE1 n v p =
      if h : p.1.val + 1 < n + 1 then v (⟨p.1.val + 1, h⟩, p.2) else 0 := by
  by_cases hlt : p.1.val + 1 < n + 1
  · rw [dif_pos hlt]
    have h := finsupp_sum_single_ite v (fun a => 0 < a.1.val)
      (fun a _ => (⟨a.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1.val 1) a.1.isLt⟩, a.2))
      (fun _ c => c) (fun _ => rfl)
      p (some (⟨p.1.val + 1, hlt⟩, p.2)) (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hlt ⊢
        constructor
        · rintro ⟨hpos, heq⟩
          simp only [Prod.mk.injEq, Fin.ext_iff] at heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, heq.2.symm⟩
        · intro heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          refine ⟨by omega, ?_⟩
          simp only [Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, heq.2.symm⟩)
    simp only [affKashiwaraE1]
    exact h
  · rw [dif_neg hlt]
    have h := finsupp_sum_single_ite v (fun a => 0 < a.1.val)
      (fun a _ => (⟨a.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1.val 1) a.1.isLt⟩, a.2))
      (fun _ c => c) (fun _ => rfl)
      p none (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hlt ⊢
        constructor
        · rintro ⟨hpos, heq⟩; simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
        · intro heq; cases heq)
    simp only [affKashiwaraE1]
    exact h

lemma affKashiwaraF1_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affKashiwaraF1 n v p =
      if 0 < p.1.val then
        v (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2)
      else 0 := by
  by_cases hpos : 0 < p.1.val
  · rw [if_pos hpos]
    have h := finsupp_sum_single_ite v (fun a => a.1.val + 1 < n + 1)
      (fun a ha => (⟨a.1.val + 1, ha⟩, a.2))
      (fun _ c => c) (fun _ => rfl)
      p (some (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2))
      (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hpos ⊢
        constructor
        · rintro ⟨hlt, heq⟩
          simp only [Prod.mk.injEq, Fin.ext_iff] at heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, heq.2.symm⟩
        · intro heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          refine ⟨by omega, ?_⟩
          simp only [Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, heq.2.symm⟩)
    simp only [affKashiwaraF1]
    exact h
  · rw [if_neg hpos]
    have h := finsupp_sum_single_ite v (fun a => a.1.val + 1 < n + 1)
      (fun a ha => (⟨a.1.val + 1, ha⟩, a.2))
      (fun _ c => c) (fun _ => rfl)
      p none (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hpos ⊢
        constructor
        · rintro ⟨hlt, heq⟩; simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
        · intro heq; cases heq)
    simp only [affKashiwaraF1]
    exact h

lemma affKashiwaraE0_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affKashiwaraE0 n v p =
      if 0 < p.1.val then
        v (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2 - 1)
      else 0 := by
  by_cases hpos : 0 < p.1.val
  · rw [if_pos hpos]
    have h := finsupp_sum_single_ite v (fun a => a.1.val + 1 < n + 1)
      (fun a ha => (⟨a.1.val + 1, ha⟩, a.2 + 1))
      (fun _ c => c) (fun _ => rfl)
      p (some (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le p.1.val 1) p.1.isLt⟩, p.2 - 1))
      (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hpos ⊢
        constructor
        · rintro ⟨hlt, heq⟩
          simp only [Prod.mk.injEq, Fin.ext_iff] at heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, by omega⟩
        · intro heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          refine ⟨by omega, ?_⟩
          simp only [Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, by omega⟩)
    simp only [affKashiwaraE0]
    exact h
  · rw [if_neg hpos]
    have h := finsupp_sum_single_ite v (fun a => a.1.val + 1 < n + 1)
      (fun a ha => (⟨a.1.val + 1, ha⟩, a.2 + 1))
      (fun _ c => c) (fun _ => rfl)
      p none (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hpos ⊢
        constructor
        · rintro ⟨hlt, heq⟩; simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
        · intro heq; cases heq)
    simp only [affKashiwaraE0]
    exact h

lemma affKashiwaraF0_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affKashiwaraF0 n v p =
      if h : p.1.val + 1 < n + 1 then v (⟨p.1.val + 1, h⟩, p.2 + 1) else 0 := by
  by_cases hlt : p.1.val + 1 < n + 1
  · rw [dif_pos hlt]
    have h := finsupp_sum_single_ite v (fun a => 0 < a.1.val)
      (fun a _ => (⟨a.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1.val 1) a.1.isLt⟩, a.2 - 1))
      (fun _ c => c) (fun _ => rfl)
      p (some (⟨p.1.val + 1, hlt⟩, p.2 + 1)) (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hlt ⊢
        constructor
        · rintro ⟨hpos, heq⟩
          simp only [Prod.mk.injEq, Fin.ext_iff] at heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, by omega⟩
        · intro heq
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          refine ⟨by omega, ?_⟩
          simp only [Prod.mk.injEq, Fin.ext_iff]
          exact ⟨by omega, by omega⟩)
    simp only [affKashiwaraF0]
    exact h
  · rw [dif_neg hlt]
    have h := finsupp_sum_single_ite v (fun a => 0 < a.1.val)
      (fun a _ => (⟨a.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le a.1.val 1) a.1.isLt⟩, a.2 - 1))
      (fun _ c => c) (fun _ => rfl)
      p none (fun a => by
        rcases a with ⟨⟨ja, hja⟩, ra⟩; rcases p with ⟨⟨kp, hkp⟩, rp⟩
        dsimp only at hlt ⊢
        constructor
        · rintro ⟨hpos, heq⟩; simp only [Prod.mk.injEq, Fin.ext_iff] at heq; omega
        · intro heq; cases heq)
    simp only [affKashiwaraF0]
    exact h

/-! ### Part 3: AffMod module relations, infinite dimensionality, weight spaces -/

lemma affE1_affF1_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affE1 n (affF1 n v) p = qInt (p.1.val + 1) * qInt (n - p.1.val) * v p := by
  rw [affE1_apply]
  split_ifs with h1
  · rw [affF1_apply, if_pos (by dsimp only; omega)]
    dsimp only
    have heq : (⟨p.1.val + 1 - 1, by omega⟩, p.2) = p := by
      ext <;> simp
    rw [heq]
    ring
  · have hn : n - p.1.val = 0 := by omega
    rw [hn, qInt_zero, mul_zero, zero_mul]

lemma affF1_affE1_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affF1 n (affE1 n v) p = qInt (n - p.1.val + 1) * qInt p.1.val * v p := by
  rw [affF1_apply]
  split_ifs with hpos
  · rw [affE1_apply, dif_pos (by dsimp only; omega)]
    dsimp only
    have heq : (⟨p.1.val - 1 + 1, by omega⟩, p.2) = p := by
      ext <;> simp; omega
    rw [heq]
    have hnk : n - (p.1.val - 1) = n - p.1.val + 1 := by omega
    rw [hnk]
    ring
  · have hk : p.1.val = 0 := by omega
    rw [hk, qInt_zero, mul_zero, zero_mul]

lemma affE0_affF0_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affE0 n (affF0 n v) p = qInt (n - p.1.val + 1) * qInt p.1.val * v p := by
  rw [affE0_apply]
  split_ifs with hpos
  · rw [affF0_apply, dif_pos (by dsimp only; omega)]
    dsimp only
    have heq : (⟨p.1.val - 1 + 1, by omega⟩, p.2 - 1 + 1) = p := by
      ext <;> simp <;> omega
    rw [heq]
    have hnk : n - (p.1.val - 1) = n - p.1.val + 1 := by omega
    rw [hnk]
    ring
  · have hk : p.1.val = 0 := by omega
    rw [hk, qInt_zero, mul_zero, zero_mul]

lemma affF0_affE0_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) :
    affF0 n (affE0 n v) p = qInt (p.1.val + 1) * qInt (n - p.1.val) * v p := by
  rw [affF0_apply]
  split_ifs with h1
  · rw [affE0_apply, if_pos (by dsimp only; omega)]
    dsimp only
    have heq : (⟨p.1.val + 1 - 1, by omega⟩, p.2 + 1 - 1) = p := by
      ext <;> simp
    rw [heq]
    ring
  · have hn : n - p.1.val = 0 := by omega
    rw [hn, qInt_zero, mul_zero, zero_mul]

lemma affE1_3_affE0_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) (h2 : p.1.val + 2 < n + 1) :
    affE1 n (affE1 n (affE1 n (affE0 n v))) p =
      qInt (n - p.1.val) * qInt (n - p.1.val - 1) * qInt (n - p.1.val - 2) * qInt (p.1.val + 3) *
        v (⟨p.1.val + 2, h2⟩, p.2 - 1) := by
  rw [affE1_apply]
  split_ifs with h1
  · rw [affE1_apply]
    split_ifs with h2'
    · dsimp only
      rw [affE1_apply]
      split_ifs with h3
      · dsimp only
        rw [affE0_apply, if_pos (by dsimp only [Prod.fst]; omega)]
        dsimp only
        have e1 : n - (p.1.val + 1) = n - p.1.val - 1 := by omega
        have e2 : n - (p.1.val + 2) = n - p.1.val - 2 := by omega
        have e3 : (⟨p.1.val + 1 + 1 + 1 - 1, by omega⟩ : Fin (n + 1)) =
            ⟨p.1.val + 2, h2⟩ := Fin.ext (by dsimp; try omega)
        rw [e1, e2, e3]
        ring
      · dsimp only at h3
        have e2 : n - p.1.val - 2 = 0 := by omega
        have hz : qInt (n - p.1.val - 2) = 0 := by rw [e2, qInt_zero]
        rw [hz]
        simp only [mul_zero, zero_mul]
    · dsimp only at h2'; exfalso; omega
  · exfalso; omega

lemma affE1_2_affE0_affE1_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ)
    (h2 : p.1.val + 2 < n + 1) :
    affE1 n (affE1 n (affE0 n (affE1 n v))) p =
      qInt (n - p.1.val) * qInt (n - p.1.val - 1) * qInt (p.1.val + 2) * qInt (n - p.1.val - 1) *
        v (⟨p.1.val + 2, h2⟩, p.2 - 1) := by
  rw [affE1_apply, dif_pos (by omega)]
  rw [affE1_apply, dif_pos (by dsimp only [Prod.fst]; omega)]
  dsimp only
  rw [affE0_apply, if_pos (by dsimp only [Prod.fst]; omega)]
  dsimp only
  rw [affE1_apply, dif_pos (by dsimp only [Prod.fst]; omega)]
  dsimp only
  have e1 : n - (p.1.val + 1) = n - p.1.val - 1 := by omega
  have e2 : n - (p.1.val + 1 + 1 - 1) = n - p.1.val - 1 := by omega
  have e4 : (⟨p.1.val + 1 + 1 - 1 + 1, by omega⟩ : Fin (n + 1)) =
      ⟨p.1.val + 2, h2⟩ := Fin.ext (by dsimp; try omega)
  rw [e1, e2, e4]
  ring

lemma affE1_affE0_affE1_2_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ)
    (h2 : p.1.val + 2 < n + 1) :
    affE1 n (affE0 n (affE1 n (affE1 n v))) p =
      qInt (n - p.1.val) * qInt (p.1.val + 1) * qInt (n - p.1.val) * qInt (n - p.1.val - 1) *
        v (⟨p.1.val + 2, h2⟩, p.2 - 1) := by
  rw [affE1_apply, dif_pos (by omega)]
  rw [affE0_apply, if_pos (by dsimp only [Prod.fst]; omega)]
  dsimp only
  rw [affE1_apply, dif_pos (by dsimp only [Prod.fst]; omega)]
  dsimp only
  rw [affE1_apply, dif_pos (by dsimp only [Prod.fst]; omega)]
  dsimp only
  have e1 : n - (p.1.val + 1 - 1) = n - p.1.val := by omega
  have e2 : n - (p.1.val + 1 - 1 + 1) = n - p.1.val - 1 := by omega
  have e3 : (⟨p.1.val + 1 - 1 + 1 + 1, by omega⟩ : Fin (n + 1)) =
      ⟨p.1.val + 2, h2⟩ := Fin.ext (by dsimp; try omega)
  rw [e1, e2, e3]
  ring

lemma affE0_affE1_3_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ)
    (h2 : p.1.val + 2 < n + 1) :
    affE0 n (affE1 n (affE1 n (affE1 n v))) p =
      qInt p.1.val * qInt (n - p.1.val + 1) * qInt (n - p.1.val) * qInt (n - p.1.val - 1) *
        v (⟨p.1.val + 2, h2⟩, p.2 - 1) := by
  rw [affE0_apply]
  split_ifs with hpos
  · rw [affE1_apply, dif_pos (by dsimp only [Prod.fst]; omega)]
    dsimp only
    rw [affE1_apply, dif_pos (by dsimp only [Prod.fst]; omega)]
    dsimp only
    rw [affE1_apply, dif_pos (by dsimp only [Prod.fst]; omega)]
    dsimp only
    have e1 : n - (p.1.val - 1) = n - p.1.val + 1 := by omega
    have e2 : n - (p.1.val - 1 + 1) = n - p.1.val := by omega
    have e3 : n - (p.1.val - 1 + 1 + 1) = n - p.1.val - 1 := by omega
    have e4 : (⟨p.1.val - 1 + 1 + 1 + 1, by omega⟩ : Fin (n + 1)) =
        ⟨p.1.val + 2, h2⟩ := Fin.ext (by dsimp; omega)
    rw [e1, e2, e3, e4]
    ring
  · have hk : p.1.val = 0 := by omega
    have hz : qInt p.1.val = 0 := by rw [hk, qInt_zero]
    rw [hz, zero_mul, zero_mul, zero_mul, zero_mul]

lemma affE0_3_affE1_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) (h2 : 2 ≤ p.1.val) :
    affE0 n (affE0 n (affE0 n (affE1 n v))) p =
      qInt p.1.val * qInt (p.1.val - 1) * qInt (p.1.val - 2) * qInt (n - p.1.val + 3) *
        v (⟨p.1.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) p.1.isLt⟩, p.2 - 3) := by
  rw [affE0_apply, if_pos (by omega)]
  rw [affE0_apply, if_pos (by dsimp only; omega)]
  dsimp only
  rw [affE0_apply]
  split_ifs with hp3
  · dsimp only at hp3
    rw [affE1_apply, dif_pos (by dsimp only; omega)]
    dsimp only
    have e2 : n - (p.1.val - 1 - 1 - 1) = n - p.1.val + 3 := by omega
    have e3 : (⟨p.1.val - 1 - 1 - 1 + 1, by omega⟩ : Fin (n + 1)) =
        ⟨p.1.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) p.1.isLt⟩ := by
      ext; dsimp; omega
    have e4 : p.2 - 1 - 1 - 1 = p.2 - 3 := by ring
    rw [e2, e3, e4]
    have e1 : p.1.val - 1 - 1 = p.1.val - 2 := by omega
    rw [e1]
    ring
  · dsimp only at hp3
    have e1 : p.1.val - 2 = 0 := by omega
    have hz : qInt (p.1.val - 2) = 0 := by rw [e1, qInt_zero]
    rw [hz]
    simp only [mul_zero, zero_mul]

lemma affE0_2_affE1_affE0_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) (h2 : 2 ≤ p.1.val) :
    affE0 n (affE0 n (affE1 n (affE0 n v))) p =
      qInt p.1.val * qInt (p.1.val - 1) * qInt (n - p.1.val + 2) * qInt (p.1.val - 1) *
        v (⟨p.1.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) p.1.isLt⟩, p.2 - 3) := by
  rw [affE0_apply, if_pos (by omega)]
  rw [affE0_apply, if_pos (by dsimp only; omega)]
  dsimp only
  rw [affE1_apply, dif_pos (by dsimp only; omega)]
  dsimp only
  rw [affE0_apply, if_pos (by dsimp only; omega)]
  dsimp only
  have e1 : n - (p.1.val - 1 - 1) = n - p.1.val + 2 := by omega
  have e3 : (⟨p.1.val - 1 - 1 + 1 - 1, by omega⟩ : Fin (n + 1)) =
      ⟨p.1.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) p.1.isLt⟩ := by
    ext; dsimp; omega
  have e4 : p.2 - 1 - 1 - 1 = p.2 - 3 := by ring
  rw [e1, e3, e4]
  have e2 : p.1.val - 1 - 1 + 1 = p.1.val - 1 := by omega
  rw [e2]
  ring

lemma affE0_affE1_affE0_2_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) (h2 : 2 ≤ p.1.val) :
    affE0 n (affE1 n (affE0 n (affE0 n v))) p =
      qInt p.1.val * qInt (n - p.1.val + 1) * qInt p.1.val * qInt (p.1.val - 1) *
        v (⟨p.1.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) p.1.isLt⟩, p.2 - 3) := by
  rw [affE0_apply, if_pos (by omega)]
  rw [affE1_apply, dif_pos (by dsimp only; omega)]
  dsimp only
  rw [affE0_apply, if_pos (by dsimp only; omega)]
  dsimp only
  rw [affE0_apply, if_pos (by dsimp only; omega)]
  dsimp only
  have e1 : n - (p.1.val - 1) = n - p.1.val + 1 := by omega
  have e3 : (⟨p.1.val - 1 + 1 - 1 - 1, by omega⟩ : Fin (n + 1)) =
      ⟨p.1.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) p.1.isLt⟩ := by
    ext; dsimp; omega
  have e4 : p.2 - 1 - 1 - 1 = p.2 - 3 := by ring
  rw [e1, e3, e4]
  have e2 : p.1.val - 1 + 1 = p.1.val := by omega
  have e2' : p.1.val - 1 + 1 - 1 = p.1.val - 1 := by omega
  rw [e2', e2]
  ring

lemma affE1_affE0_3_apply (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) (h2 : 2 ≤ p.1.val) :
    affE1 n (affE0 n (affE0 n (affE0 n v))) p =
      qInt (n - p.1.val) * qInt (p.1.val + 1) * qInt p.1.val * qInt (p.1.val - 1) *
        v (⟨p.1.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) p.1.isLt⟩, p.2 - 3) := by
  rw [affE1_apply]
  split_ifs with hlt
  · rw [affE0_apply, if_pos (by dsimp only; omega)]
    dsimp only
    rw [affE0_apply, if_pos (by dsimp only; omega)]
    dsimp only
    rw [affE0_apply, if_pos (by dsimp only; omega)]
    dsimp only
    have e2 : (⟨p.1.val + 1 - 1 - 1 - 1, by omega⟩ : Fin (n + 1)) =
        ⟨p.1.val - 2, Nat.lt_of_le_of_lt (Nat.sub_le _ 2) p.1.isLt⟩ := by
      ext; dsimp; omega
    have e3 : p.2 - 1 - 1 - 1 = p.2 - 3 := by ring
    rw [e2, e3]
    have e1 : p.1.val + 1 - 1 = p.1.val := by omega
    have e1' : p.1.val + 1 - 1 - 1 = p.1.val - 1 := by omega
    rw [e1', e1]
    ring
  · have hn : n - p.1.val = 0 := by omega
    have hz : qInt (n - p.1.val) = 0 := by rw [hn, qInt_zero]
    rw [hz, zero_mul, zero_mul, zero_mul, zero_mul]

lemma aff_serre1_tail (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) (h2 : ¬ p.1.val + 2 < n + 1) :
    affE1 n (affE1 n (affE1 n (affE0 n v))) p = 0 ∧
    affE1 n (affE1 n (affE0 n (affE1 n v))) p = 0 ∧
    affE1 n (affE0 n (affE1 n (affE1 n v))) p = 0 ∧
    affE0 n (affE1 n (affE1 n (affE1 n v))) p = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [affE1_apply]; split_ifs with ha1
    · rw [affE1_apply]; split_ifs with ha2
      · dsimp only at ha2; exfalso; omega
      · rw [mul_zero]
    · rfl
  · rw [affE1_apply]; split_ifs with ha1
    · rw [affE1_apply]; split_ifs with ha2
      · dsimp only at ha2; exfalso; omega
      · rw [mul_zero]
    · rfl
  · rw [affE1_apply]; split_ifs with ha1
    · rw [affE0_apply]; split_ifs with ha2
      · rw [affE1_apply]; split_ifs with ha3
        · rw [affE1_apply]; split_ifs with ha4
          · dsimp only at ha4; exfalso; omega
          · rw [mul_zero, mul_zero, mul_zero]
        · dsimp only at ha3; exfalso; omega
      · dsimp only at ha2; exfalso; omega
    · rfl
  · rw [affE0_apply]; split_ifs with ha1
    · rw [affE1_apply]; split_ifs with ha2
      · rw [affE1_apply]; split_ifs with ha3
        · rw [affE1_apply]; split_ifs with ha4
          · dsimp only [Prod.fst] at ha4; try simp only [Fin.val_mk] at ha4
            exfalso; omega
          · rw [mul_zero, mul_zero, mul_zero]
        · rw [mul_zero, mul_zero]
      · dsimp only [Prod.fst] at ha2; try simp only [Fin.val_mk] at ha2
        exfalso; omega
    · rfl

lemma aff_serre0_tail (n : ℕ) (v : AffMod n) (p : Fin (n + 1) × ℤ) (h2 : ¬ 2 ≤ p.1.val) :
    affE0 n (affE0 n (affE0 n (affE1 n v))) p = 0 ∧
    affE0 n (affE0 n (affE1 n (affE0 n v))) p = 0 ∧
    affE0 n (affE1 n (affE0 n (affE0 n v))) p = 0 ∧
    affE1 n (affE0 n (affE0 n (affE0 n v))) p = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [affE0_apply]; split_ifs with ha1
    · rw [affE0_apply]; split_ifs with ha2
      · dsimp only at ha2; exfalso; omega
      · rw [mul_zero]
    · rfl
  · rw [affE0_apply]; split_ifs with ha1
    · rw [affE0_apply]; split_ifs with ha2
      · dsimp only at ha2; exfalso; omega
      · rw [mul_zero]
    · rfl
  · rw [affE0_apply]; split_ifs with ha1
    · rw [affE1_apply]; split_ifs with ha2
      · rw [affE0_apply]; split_ifs with ha3
        · rw [affE0_apply]; split_ifs with ha4
          · dsimp only at ha4; exfalso; omega
          · rw [mul_zero, mul_zero, mul_zero]
        · rw [mul_zero, mul_zero]
      · dsimp only at ha2; exfalso; omega
    · rfl
  · rw [affE1_apply]; split_ifs with ha1
    · rw [affE0_apply]; split_ifs with ha2
      · rw [affE0_apply]; split_ifs with ha3
        · rw [affE0_apply]; split_ifs with ha4
          · dsimp only [Prod.fst] at ha4; try simp only [Fin.val_mk] at ha4
            exfalso; omega
          · rw [mul_zero, mul_zero, mul_zero]
        · rw [mul_zero, mul_zero]
      · dsimp only [Prod.fst] at ha2; try simp only [Fin.val_mk] at ha2
        exfalso; omega
    · rfl

lemma aff_module_part (n : ℕ) :
    (∀ v : AffMod n,
      affT0 n (affT1 n v) = v ∧
      affT1 n (affT0 n v) = v ∧
      affD n (affE1 n v) = affE1 n (affD n v) ∧
      affD n (affF1 n v) = affF1 n (affD n v) ∧
      affD n (affE0 n v) = (T 1 : LaurentPolynomial ℚ) • affE0 n (affD n v) ∧
      affD n (affF0 n v) = (T (-1) : LaurentPolynomial ℚ) • affF0 n (affD n v) ∧
      (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE1 n (affF1 n v) - affF1 n (affE1 n v)) =
        affT1 n v - affT0 n v ∧
      (T 1 - T (-1) : LaurentPolynomial ℚ) • (affE0 n (affF0 n v) - affF0 n (affE0 n v)) =
        affT0 n v - affT1 n v ∧
      affE0 n (affF1 n v) = affF1 n (affE0 n v) ∧
      affE1 n (affF0 n v) = affF0 n (affE1 n v) ∧
      affE1 n (affE1 n (affE1 n (affE0 n v)))
        - qInt 3 • affE1 n (affE1 n (affE0 n (affE1 n v)))
        + qInt 3 • affE1 n (affE0 n (affE1 n (affE1 n v)))
        - affE0 n (affE1 n (affE1 n (affE1 n v))) = 0 ∧
      affE0 n (affE0 n (affE0 n (affE1 n v)))
        - qInt 3 • affE0 n (affE0 n (affE1 n (affE0 n v)))
        + qInt 3 • affE0 n (affE1 n (affE0 n (affE0 n v)))
        - affE1 n (affE0 n (affE0 n (affE0 n v))) = 0) ∧
    (∀ S : Finset (AffMod n), ∃ w : AffMod n,
      ∀ c : S → LaurentPolynomial ℚ, ∑ s : S, c s • (s : AffMod n) ≠ w) ∧
    (∀ (μ m : ℤ) (v : AffMod n),
      affT1 n v = (T μ : LaurentPolynomial ℚ) • v → affD n v = (T m : LaurentPolynomial ℚ) • v →
      (∃ k : Fin (n + 1), (n : ℤ) - 2 * (k.val : ℤ) = μ ∧
        v = (v (k, m)) • affBasis n k m) ∨ v = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Finsupp.ext fun p => ?_
      rw [affT0_apply, affT1_apply, ← mul_assoc, ← T_add]
      have h0 : (2 * (p.1.val : ℤ) - (n : ℤ)) + ((n : ℤ) - 2 * (p.1.val : ℤ)) = 0 := by ring
      rw [h0, T_zero, one_mul]
    · refine Finsupp.ext fun p => ?_
      rw [affT1_apply, affT0_apply, ← mul_assoc, ← T_add]
      have h0 : ((n : ℤ) - 2 * (p.1.val : ℤ)) + (2 * (p.1.val : ℤ) - (n : ℤ)) = 0 := by ring
      rw [h0, T_zero, one_mul]
    · refine Finsupp.ext fun p => ?_
      rw [affD_apply, affE1_apply, affE1_apply]
      split_ifs with h
      · rw [affD_apply]; dsimp; ring
      · rw [mul_zero]
    · refine Finsupp.ext fun p => ?_
      rw [affD_apply, affF1_apply, affF1_apply]
      split_ifs with h
      · rw [affD_apply]; dsimp; ring
      · rw [mul_zero]
    · refine Finsupp.ext fun p => ?_
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, affD_apply, affE0_apply]
      split_ifs with h
      · have h1 : (T 1 : LaurentPolynomial ℚ) * T (p.2 - 1) = T p.2 := by
          rw [← T_add]; congr 1; ring
        calc
          T p.2 * (qInt p.1.val * v _) = qInt p.1.val * (T p.2 * v _) := by ring
          _ = qInt p.1.val * ((T 1 * T (p.2 - 1)) * v _) := by rw [h1]
          _ = T 1 * (qInt p.1.val * (T (p.2 - 1) * v _)) := by ring
      · rw [mul_zero, mul_zero]
    · refine Finsupp.ext fun p => ?_
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, affD_apply, affF0_apply]
      split_ifs with h
      · have h1 : (T (-1) : LaurentPolynomial ℚ) * T (p.2 + 1) = T p.2 := by
          rw [← T_add]; congr 1; ring
        calc
          T p.2 * (qInt (n - p.1.val) * v _) = qInt (n - p.1.val) * (T p.2 * v _) := by ring
          _ = qInt (n - p.1.val) * ((T (-1) * T (p.2 + 1)) * v _) := by rw [h1]
          _ = T (-1) * (qInt (n - p.1.val) * (T (p.2 + 1) * v _)) := by ring
      · rw [mul_zero, mul_zero]
    · refine Finsupp.ext fun p => ?_
      simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        affE1_affF1_apply, affF1_affE1_apply, affT1_apply, affT0_apply]
      have hk : p.1.val ≤ n := Nat.lt_succ_iff.mp p.1.isLt
      calc
        (T 1 - T (-1)) * (qInt (p.1.val + 1) * qInt (n - p.1.val) * v p -
            qInt (n - p.1.val + 1) * qInt p.1.val * v p)
            = ((T 1 - T (-1)) * (qInt (p.1.val + 1) * qInt (n - p.1.val) -
                qInt (n - p.1.val + 1) * qInt p.1.val)) * v p := by ring
        _ = (T ((n : ℤ) - 2 * (p.1.val : ℤ)) - T (2 * (p.1.val : ℤ) - (n : ℤ))) * v p := by
              rw [qInt_comm n p.1.val hk]
        _ = T ((n : ℤ) - 2 * (p.1.val : ℤ)) * v p - T (2 * (p.1.val : ℤ) - (n : ℤ)) * v p := by
              ring
    · refine Finsupp.ext fun p => ?_
      simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        affE0_affF0_apply, affF0_affE0_apply, affT0_apply, affT1_apply]
      have hk : p.1.val ≤ n := Nat.lt_succ_iff.mp p.1.isLt
      calc
        (T 1 - T (-1)) * (qInt (n - p.1.val + 1) * qInt p.1.val * v p -
            qInt (p.1.val + 1) * qInt (n - p.1.val) * v p)
            = -(((T 1 - T (-1)) * (qInt (p.1.val + 1) * qInt (n - p.1.val) -
                qInt (n - p.1.val + 1) * qInt p.1.val)) * v p) := by ring
        _ = -(T ((n : ℤ) - 2 * (p.1.val : ℤ)) - T (2 * (p.1.val : ℤ) - (n : ℤ))) * v p := by
              rw [qInt_comm n p.1.val hk]; ring
        _ = T (2 * (p.1.val : ℤ) - (n : ℤ)) * v p - T ((n : ℤ) - 2 * (p.1.val : ℤ)) * v p := by
              ring
    · refine Finsupp.ext fun p => ?_
      conv_lhs => rw [affE0_apply]
      conv_rhs => rw [affF1_apply]
      split_ifs with h1
      · conv_lhs => rw [affF1_apply]
        conv_rhs => rw [affE0_apply]
      · rfl
    · refine Finsupp.ext fun p => ?_
      conv_lhs => rw [affE1_apply]
      conv_rhs => rw [affF0_apply]
      split_ifs with h1
      · conv_lhs => rw [affF0_apply]
        conv_rhs => rw [affE1_apply]
      · rfl
    · refine Finsupp.ext fun p => ?_
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
      by_cases h2 : p.1.val + 2 < n + 1
      · rw [affE1_3_affE0_apply n v p h2, affE1_2_affE0_affE1_apply n v p h2,
          affE1_affE0_affE1_2_apply n v p h2, affE0_affE1_3_apply n v p h2]
        set a := n - p.1.val - 2
        have ha1 : n - p.1.val - 1 = a + 1 := by omega
        have ha2 : n - p.1.val = a + 2 := by omega
        have ha3 : n - p.1.val + 1 = a + 3 := by omega
        rw [ha3, ha1, ha2]
        have hs := qInt_cubic_serre a p.1.val
        calc
          qInt (a + 2) * qInt (a + 1) * qInt a * qInt (p.1.val + 3) * v (⟨p.1.val + 2, h2⟩, p.2 - 1)
            - qInt 3 * (qInt (a + 2) * qInt (a + 1) * qInt (p.1.val + 2) * qInt (a + 1) *
                v (⟨p.1.val + 2, h2⟩, p.2 - 1))
            + qInt 3 * (qInt (a + 2) * qInt (p.1.val + 1) * qInt (a + 2) * qInt (a + 1) *
                v (⟨p.1.val + 2, h2⟩, p.2 - 1))
            - qInt p.1.val * qInt (a + 3) * qInt (a + 2) * qInt (a + 1) *
                v (⟨p.1.val + 2, h2⟩, p.2 - 1)
              = qInt (a + 2) * qInt (a + 1) * v (⟨p.1.val + 2, h2⟩, p.2 - 1) *
                  (qInt a * qInt (p.1.val + 3) - qInt 3 * qInt (a + 1) * qInt (p.1.val + 2)
                    + qInt 3 * qInt (a + 2) * qInt (p.1.val + 1) - qInt (a + 3) * qInt p.1.val) := by
                  ring
          _ = 0 := by rw [hs, mul_zero]
      · obtain ⟨t1, t2, t3, t4⟩ := aff_serre1_tail n v p h2
        simp only [t1, t2, t3, t4, mul_zero, sub_zero, add_zero]
    · refine Finsupp.ext fun p => ?_
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
      by_cases h2 : 2 ≤ p.1.val
      · rw [affE0_3_affE1_apply n v p h2, affE0_2_affE1_affE0_apply n v p h2,
          affE0_affE1_affE0_2_apply n v p h2, affE1_affE0_3_apply n v p h2]
        set a := p.1.val - 2
        set b := n - p.1.val
        have ha1 : p.1.val - 1 = a + 1 := by omega
        have ha2 : p.1.val = a + 2 := by omega
        have ha3 : p.1.val + 1 = a + 3 := by omega
        have hb1 : n - p.1.val + 1 = b + 1 := by omega
        have hb2 : n - p.1.val + 2 = b + 2 := by omega
        have hb3 : n - p.1.val + 3 = b + 3 := by omega
        have hserre : qInt (p.1.val - 2) * qInt (n - p.1.val + 3)
            - qInt 3 * qInt (p.1.val - 1) * qInt (n - p.1.val + 2)
            + qInt 3 * qInt p.1.val * qInt (n - p.1.val + 1)
            - qInt (p.1.val + 1) * qInt (n - p.1.val) = 0 := by
          have ha2' : qInt p.1.val = qInt (a + 2) := by rw [ha2]
          have ha0' : qInt (p.1.val - 2) = qInt a := rfl
          have hb0' : qInt (n - p.1.val) = qInt b := rfl
          rw [ha1, ha3, hb1, hb2, hb3, ha2', ha0', hb0']
          exact qInt_cubic_serre a b
        calc
          qInt p.1.val * qInt (p.1.val - 1) * qInt (p.1.val - 2) * qInt (n - p.1.val + 3) *
              v (⟨p.1.val - 2, _⟩, p.2 - 3)
            - qInt 3 * (qInt p.1.val * qInt (p.1.val - 1) * qInt (n - p.1.val + 2) *
                qInt (p.1.val - 1) * v (⟨p.1.val - 2, _⟩, p.2 - 3))
            + qInt 3 * (qInt p.1.val * qInt (n - p.1.val + 1) * qInt p.1.val *
                qInt (p.1.val - 1) * v (⟨p.1.val - 2, _⟩, p.2 - 3))
            - qInt (n - p.1.val) * qInt (p.1.val + 1) * qInt p.1.val * qInt (p.1.val - 1) *
                v (⟨p.1.val - 2, _⟩, p.2 - 3)
              = qInt p.1.val * qInt (p.1.val - 1) * v (⟨p.1.val - 2, _⟩, p.2 - 3) *
                  (qInt (p.1.val - 2) * qInt (n - p.1.val + 3)
                    - qInt 3 * qInt (p.1.val - 1) * qInt (n - p.1.val + 2)
                    + qInt 3 * qInt p.1.val * qInt (n - p.1.val + 1)
                    - qInt (p.1.val + 1) * qInt (n - p.1.val)) := by ring
          _ = 0 := by rw [hserre, mul_zero]
      · obtain ⟨t1, t2, t3, t4⟩ := aff_serre0_tail n v p h2
        simp only [t1, t2, t3, t4, mul_zero, sub_zero, add_zero]
  · intro S
    let m : ℤ := ((∑ s ∈ S, ∑ p ∈ s.support, p.2.natAbs : ℕ) : ℤ) + 1
    refine ⟨affBasis n 0 m, fun c hc => ?_⟩
    have hval := congr_arg (fun f : AffMod n => f (0, m)) hc
    have hlhs : (∑ s : S, c s • (s : AffMod n)) (0, m) = 0 := by
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hs0 : (s : AffMod n) (0, m) = 0 := by
        by_contra hne
        have hmem : ((0 : Fin (n + 1)), m) ∈ (s : AffMod n).support :=
          Finsupp.mem_support_iff.mpr hne
        have hle1 : m.natAbs ≤ ∑ p ∈ (s : AffMod n).support, p.2.natAbs :=
          Finset.single_le_sum (f := fun p : Fin (n + 1) × ℤ => p.2.natAbs)
            (fun p _ => Nat.zero_le _) hmem
        have hle2 : (∑ p ∈ (s : AffMod n).support, p.2.natAbs) ≤
            ∑ t ∈ S, ∑ p ∈ t.support, p.2.natAbs :=
          Finset.single_le_sum (f := fun t : AffMod n => ∑ p ∈ t.support, p.2.natAbs)
            (fun t _ => Nat.zero_le _) s.2
        omega
      rw [hs0, mul_zero]
    have hrhs : affBasis n 0 m (0, m) = 1 := by
      simp [affBasis]
    rw [hlhs, hrhs] at hval
    exact zero_ne_one hval
  · intro μ m v hT hD
    by_cases hv : v = 0
    · right; exact hv
    · left
      obtain ⟨p0, hp0⟩ := Finsupp.support_nonempty_iff.mpr hv
      have hv0 : v p0 ≠ 0 := Finsupp.mem_support_iff.mp hp0
      have hTp0 : T ((n : ℤ) - 2 * (p0.1.val : ℤ)) * v p0 = T μ * v p0 := by
        have h := congr_arg (fun f : AffMod n => f p0) hT
        simpa [affT1_apply] using h
      have hDp0 : T p0.2 * v p0 = T m * v p0 := by
        have h := congr_arg (fun f : AffMod n => f p0) hD
        simpa [affD_apply] using h
      have hmu : (n : ℤ) - 2 * (p0.1.val : ℤ) = μ := by
        by_contra hne
        exact hv0 (T_mul_eq_T_mul hne hTp0)
      have hm : p0.2 = m := by
        by_contra hne
        exact hv0 (T_mul_eq_T_mul hne hDp0)
      refine ⟨p0.1, hmu, ?_⟩
      refine Finsupp.ext fun q => ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, affBasis, Finsupp.single_apply]
      split_ifs with hq
      · subst hq; rw [mul_one]
      · rw [mul_zero]
        by_contra hq0
        have hTq : T ((n : ℤ) - 2 * (q.1.val : ℤ)) * v q = T μ * v q := by
          have h := congr_arg (fun f : AffMod n => f q) hT
          simpa [affT1_apply] using h
        have hDq : T q.2 * v q = T m * v q := by
          have h := congr_arg (fun f : AffMod n => f q) hD
          simpa [affD_apply] using h
        have hmuq : (n : ℤ) - 2 * (q.1.val : ℤ) = μ := by
          by_contra hne
          exact hq0 (T_mul_eq_T_mul hne hTq)
        have hmq : q.2 = m := by
          by_contra hne
          exact hq0 (T_mul_eq_T_mul hne hDq)
        apply hq
        ext
        · dsimp only; omega
        · exact hmq.symm

/-! ### Part 4: Crystal basis and connectivity of AffMod -/

lemma evalZero_ite (c : Prop) [Decidable c] (a b : LaurentPolynomial ℚ) :
    evalZero (if c then a else b) = if c then evalZero a else evalZero b := by
  split_ifs <;> rfl

lemma affCrystalAdj_symm (n : ℕ) : ∀ p r, AffCrystalAdj n p r → AffCrystalAdj n r p := by
  intro p r ⟨i, h⟩
  exact ⟨i, h.symm⟩

lemma aff_crystal_part (n : ℕ) :
    (∀ v : AffMod n, InAffLattice n v →
      InAffLattice n (affKashiwaraE1 n v) ∧
      InAffLattice n (affKashiwaraF1 n v) ∧
      InAffLattice n (affKashiwaraE0 n v) ∧
      InAffLattice n (affKashiwaraF0 n v)) ∧
    (∀ p : Fin (n + 1) × ℤ,
      InAffLattice n (affBasis n p.1 p.2) ∧
      affModQ n (affBasis n p.1 p.2) = affCrystalBasis n p ∧
      affModQ n (affKashiwaraE1 n (affBasis n p.1 p.2)) =
        (affCrystalE n true p).elim 0 (affCrystalBasis n) ∧
      affModQ n (affKashiwaraF1 n (affBasis n p.1 p.2)) =
        (affCrystalF n true p).elim 0 (affCrystalBasis n) ∧
      affModQ n (affKashiwaraE0 n (affBasis n p.1 p.2)) =
        (affCrystalE n false p).elim 0 (affCrystalBasis n) ∧
      affModQ n (affKashiwaraF0 n (affBasis n p.1 p.2)) =
        (affCrystalF n false p).elim 0 (affCrystalBasis n)) ∧
    (∀ (i : Bool) (p r : Fin (n + 1) × ℤ),
      affCrystalF n i p = some r ↔ affCrystalE n i r = some p) ∧
    (∀ (p r : Fin (n + 1) × ℤ),
      affCrystalF n true p = some r →
        affWt n r = ((affWt n p).1 - 2, (affWt n p).2)) ∧
    (∀ (p r : Fin (n + 1) × ℤ),
      affCrystalF n false p = some r →
        affWt n r = ((affWt n p).1 + 2, (affWt n p).2 - 1)) ∧
    (∀ (i : Bool) (p : Fin (n + 1) × ℤ),
      (affCrystalF n i p).map Prod.fst = evalCrystalF n i p.1 ∧
      (affCrystalE n i p).map Prod.fst = evalCrystalE n i p.1) ∧
    ((∀ p r : Fin (n + 1) × ℤ, Relation.ReflTransGen (AffCrystalAdj n) p r) ↔ 1 ≤ n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p; rw [affKashiwaraE1_apply]; split_ifs; exact hv _; exact isRegularAtZero_zero
    · intro p; rw [affKashiwaraF1_apply]; split_ifs; exact hv _; exact isRegularAtZero_zero
    · intro p; rw [affKashiwaraE0_apply]; split_ifs; exact hv _; exact isRegularAtZero_zero
    · intro p; rw [affKashiwaraF0_apply]; split_ifs; exact hv _; exact isRegularAtZero_zero
  · intro p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      dsimp [affBasis]
      rw [Finsupp.single_apply]
      split_ifs
      · exact isRegularAtZero_one
      · exact isRegularAtZero_zero
    · ext r
      simp only [affModQ, affBasis, affCrystalBasis, Finsupp.single_apply, eq_comm (a := p)]
      split_ifs
      · exact evalZero_one
      · exact evalZero_zero
    · ext r
      by_cases hp : 0 < p.1.val
      · simp only [affModQ, affKashiwaraE1_apply, affBasis, affCrystalE, affCrystalBasis,
          Finsupp.single_apply, ↓reduceIte, hp, Option.elim]
        split_ifs <;> first
          | exact evalZero_one
          | exact evalZero_zero
          | (exfalso; simp only [Prod.ext_iff, Fin.ext_iff] at *; omega)
      · simp only [affModQ, affKashiwaraE1_apply, affBasis, affCrystalE,
          Finsupp.single_apply, ↓reduceIte, hp, Option.elim, Pi.zero_apply]
        split_ifs <;> first
          | exact evalZero_zero
          | (exfalso; simp only [Prod.ext_iff, Fin.ext_iff] at *; omega)
    · ext r
      by_cases hp : p.1.val + 1 < n + 1
      · simp only [affModQ, affKashiwaraF1_apply, affBasis, affCrystalF, affCrystalBasis,
          Finsupp.single_apply, ↓reduceIte, hp, dif_pos, Option.elim]
        split_ifs <;> first
          | exact evalZero_one
          | exact evalZero_zero
          | (exfalso; simp only [Prod.ext_iff, Fin.ext_iff] at *; omega)
      · simp only [affModQ, affKashiwaraF1_apply, affBasis, affCrystalF,
          Finsupp.single_apply, ↓reduceIte, hp, dif_neg, not_false_eq_true, Option.elim,
          Pi.zero_apply]
        split_ifs <;> first
          | exact evalZero_zero
          | (exfalso; simp only [Prod.ext_iff, Fin.ext_iff] at *; omega)
    · ext r
      by_cases hp : p.1.val + 1 < n + 1
      · simp only [affModQ, affKashiwaraE0_apply, affBasis, affCrystalE, affCrystalBasis,
          Finsupp.single_apply, Bool.false_eq_true, ↓reduceIte, hp, dif_pos, Option.elim]
        split_ifs <;> first
          | exact evalZero_one
          | exact evalZero_zero
          | (exfalso; simp only [Prod.ext_iff, Fin.ext_iff] at *; omega)
      · simp only [affModQ, affKashiwaraE0_apply, affBasis, affCrystalE,
          Finsupp.single_apply, Bool.false_eq_true, ↓reduceIte, hp, dif_neg, not_false_eq_true,
          Option.elim, Pi.zero_apply]
        split_ifs <;> first
          | exact evalZero_zero
          | (exfalso; simp only [Prod.ext_iff, Fin.ext_iff] at *; omega)
    · ext r
      by_cases hp : 0 < p.1.val
      · simp only [affModQ, affKashiwaraF0_apply, affBasis, affCrystalF, affCrystalBasis,
          Finsupp.single_apply, Bool.false_eq_true, ↓reduceIte, hp, Option.elim]
        split_ifs <;> first
          | exact evalZero_one
          | exact evalZero_zero
          | (exfalso; simp only [Prod.ext_iff, Fin.ext_iff] at *; omega)
      · simp only [affModQ, affKashiwaraF0_apply, affBasis, affCrystalF,
          Finsupp.single_apply, Bool.false_eq_true, ↓reduceIte, hp, Option.elim, Pi.zero_apply]
        split_ifs <;> first
          | exact evalZero_zero
          | (exfalso; simp only [Prod.ext_iff, Fin.ext_iff] at *; omega)
  · intro i p r
    cases i <;> simp only [affCrystalF, affCrystalE, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff] <;> omega
  · intro p r hr
    simp only [affCrystalF, ↓reduceIte] at hr
    split_ifs at hr with hlt
    · simp only [Option.some.injEq] at hr
      subst hr
      simp only [affWt, Prod.mk.injEq, and_true]
      push_cast
      ring
  · intro p r hr
    simp only [affCrystalF, Bool.false_eq_true, ↓reduceIte] at hr
    split_ifs at hr with hpos
    · simp only [Option.some.injEq] at hr
      subst hr
      simp only [affWt, Prod.mk.injEq, and_true]
      have hsub : ((p.1.val - 1 : ℕ) : ℤ) = (p.1.val : ℤ) - 1 := Int.ofNat_sub hpos
      rw [hsub]; ring
  · intro i p
    constructor <;> cases i <;>
      simp only [affCrystalF, affCrystalE, evalCrystalF, evalCrystalE,
        Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> simp
  · constructor
    · intro hconn
      by_contra hlt
      have hn : n = 0 := by omega
      subst hn
      have h01 := hconn (⟨0, Nat.zero_lt_succ 0⟩, 0) (⟨0, Nat.zero_lt_succ 0⟩, 1)
      have hno : ∀ x y : Fin 1 × ℤ, ¬ AffCrystalAdj 0 x y := by
        intro x y ⟨i, hi⟩
        cases i <;> simp only [affCrystalF, Bool.false_eq_true, ↓reduceIte] at hi <;>
          split_ifs at hi <;> first | (exfalso; omega) | simp at hi
      cases h01 with
      | tail _ hlast => exact hno _ _ hlast
    · intro hn
      have hsym := affCrystalAdj_symm n
      have hrt_sym : ∀ {a b}, Relation.ReflTransGen (AffCrystalAdj n) a b →
          Relation.ReflTransGen (AffCrystalAdj n) b a := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih =>
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hsym _ _ hbc)) ih
      have hreach_k : ∀ (m : ℤ) (k : Fin (n + 1)),
          Relation.ReflTransGen (AffCrystalAdj n) (⟨0, Nat.zero_lt_succ n⟩, m) (k, m) := by
        intro m ⟨k, hk⟩
        induction k with
        | zero => exact Relation.ReflTransGen.refl
        | succ k ih =>
          have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
          refine Relation.ReflTransGen.tail (ih hk') ⟨true, Or.inl ?_⟩
          simp [affCrystalF, hk]
      have h1_lt : 1 < n + 1 := by omega
      have hstep_down : ∀ m : ℤ,
          Relation.ReflTransGen (AffCrystalAdj n)
            (⟨0, Nat.zero_lt_succ n⟩, m) (⟨0, Nat.zero_lt_succ n⟩, m - 1) := by
        intro m
        refine Relation.ReflTransGen.tail (hreach_k m ⟨1, h1_lt⟩) ⟨false, Or.inl ?_⟩
        simp [affCrystalF]
      have hstep_up : ∀ m : ℤ,
          Relation.ReflTransGen (AffCrystalAdj n)
            (⟨0, Nat.zero_lt_succ n⟩, m) (⟨0, Nat.zero_lt_succ n⟩, m + 1) := by
        intro m
        have h := hrt_sym (hstep_down (m + 1))
        simpa [add_sub_cancel_right] using h
      have hreach_nat : ∀ d : ℕ,
          Relation.ReflTransGen (AffCrystalAdj n)
            (⟨0, Nat.zero_lt_succ n⟩, 0) (⟨0, Nat.zero_lt_succ n⟩, (d : ℤ)) := by
        intro d
        induction d with
        | zero => exact Relation.ReflTransGen.refl
        | succ d ih =>
          have h := Relation.ReflTransGen.trans ih (hstep_up (d : ℤ))
          simpa [Nat.cast_add, Nat.cast_one] using h
      have hreach_neg : ∀ d : ℕ,
          Relation.ReflTransGen (AffCrystalAdj n)
            (⟨0, Nat.zero_lt_succ n⟩, 0) (⟨0, Nat.zero_lt_succ n⟩, -(d : ℤ)) := by
        intro d
        induction d with
        | zero => exact Relation.ReflTransGen.refl
        | succ d ih =>
          have h := Relation.ReflTransGen.trans ih (hstep_down (-(d : ℤ)))
          have heq : -(d : ℤ) - 1 = -((d + 1 : ℕ) : ℤ) := by push_cast; ring
          simpa [heq] using h
      have hreach_all : ∀ p : Fin (n + 1) × ℤ,
          Relation.ReflTransGen (AffCrystalAdj n) (⟨0, Nat.zero_lt_succ n⟩, 0) p := by
        rintro ⟨k, m⟩
        have hm0 : Relation.ReflTransGen (AffCrystalAdj n)
            (⟨0, Nat.zero_lt_succ n⟩, 0) (⟨0, Nat.zero_lt_succ n⟩, m) := by
          rcases Int.eq_nat_or_neg m with ⟨d, rfl | rfl⟩
          · exact hreach_nat d
          · exact hreach_neg d
        exact Relation.ReflTransGen.trans hm0 (hreach_k m k)
      intro p r
      exact Relation.ReflTransGen.trans (hrt_sym (hreach_all p)) (hreach_all r)

end OMA.P_mo_145101

theorem OMA.solution : type_of% @OMA.S_mo_145101.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n v
    exact ⟨OMA.P_mo_145101.eval_t0_t1 n v,
      OMA.P_mo_145101.eval_t1_t0 n v,
      OMA.P_mo_145101.eval_t1_e1 n v,
      OMA.P_mo_145101.eval_t1_f1 n v,
      OMA.P_mo_145101.eval_t0_e0 n v,
      OMA.P_mo_145101.eval_t0_f0 n v,
      OMA.P_mo_145101.eval_comm_1 n v,
      OMA.P_mo_145101.eval_comm_0 n v,
      rfl,
      rfl,
      OMA.P_mo_145101.eval_serre_1 n v,
      OMA.P_mo_145101.eval_serre_0 n v⟩
  · exact OMA.P_mo_145101.eval_crystal_part
  · exact OMA.P_mo_145101.aff_module_part
  · exact OMA.P_mo_145101.aff_crystal_part
