import OMAStatements.S_oeis_a288236

open PowerSeries

noncomputable abbrev r0 : ℝ := -4 / 5 + Real.sqrt 6

lemma r0_lower : (16494 / 10000 : ℝ) < r0 := by
  have hsq : (24494 / 10000 : ℝ) ^ 2 < 6 := by norm_num
  have hsqrt : (24494 / 10000 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt hsq
  dsimp [r0]
  linarith

lemma r0_upper : r0 < (16495 / 10000 : ℝ) := by
  have hsq : (6 : ℝ) < (24495 / 10000 : ℝ) ^ 2 := by norm_num
  have hsqrt : Real.sqrt 6 < (24495 / 10000 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr hsq
  dsimp [r0]
  linarith

lemma weight_eq_of_bounds (k : ℕ) (z : ℤ)
    (h1 : (z : ℝ) ≤ ((k : ℝ) + 1) * (16494 / 10000))
    (h2 : ((k : ℝ) + 1) * (16495 / 10000) ≤ (z : ℝ) + 1) :
    OMA.S_oeis_a288236.weight r0 k = (z : ℚ) := by
  unfold OMA.S_oeis_a288236.weight
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlow : (z : ℝ) ≤ ((k : ℝ) + 1) * r0 :=
    h1.trans (mul_le_mul_of_nonneg_left r0_lower.le hk.le)
  have hhigh : ((k : ℝ) + 1) * r0 < (z : ℝ) + 1 :=
    (mul_lt_mul_of_pos_left r0_upper hk).trans_le h2
  rw [Int.floor_eq_iff.mpr ⟨hlow, hhigh⟩]

lemma weight_0 : OMA.S_oeis_a288236.weight r0 0 = 1 := by
  apply weight_eq_of_bounds 0 1 <;> norm_num

lemma weight_1 : OMA.S_oeis_a288236.weight r0 1 = 3 := by
  apply weight_eq_of_bounds 1 3 <;> norm_num

lemma weight_2 : OMA.S_oeis_a288236.weight r0 2 = 4 := by
  apply weight_eq_of_bounds 2 4 <;> norm_num

lemma weight_3 : OMA.S_oeis_a288236.weight r0 3 = 6 := by
  apply weight_eq_of_bounds 3 6 <;> norm_num

lemma weight_4 : OMA.S_oeis_a288236.weight r0 4 = 8 := by
  apply weight_eq_of_bounds 4 8 <;> norm_num

lemma weight_5 : OMA.S_oeis_a288236.weight r0 5 = 9 := by
  apply weight_eq_of_bounds 5 9 <;> norm_num

lemma weight_6 : OMA.S_oeis_a288236.weight r0 6 = 11 := by
  apply weight_eq_of_bounds 6 11 <;> norm_num

lemma weight_7 : OMA.S_oeis_a288236.weight r0 7 = 13 := by
  apply weight_eq_of_bounds 7 13 <;> norm_num

lemma weight_8 : OMA.S_oeis_a288236.weight r0 8 = 14 := by
  apply weight_eq_of_bounds 8 14 <;> norm_num

lemma weight_9 : OMA.S_oeis_a288236.weight r0 9 = 16 := by
  apply weight_eq_of_bounds 9 16 <;> norm_num

lemma weight_10 : OMA.S_oeis_a288236.weight r0 10 = 18 := by
  apply weight_eq_of_bounds 10 18 <;> norm_num

lemma weight_11 : OMA.S_oeis_a288236.weight r0 11 = 19 := by
  apply weight_eq_of_bounds 11 19 <;> norm_num

lemma weight_12 : OMA.S_oeis_a288236.weight r0 12 = 21 := by
  apply weight_eq_of_bounds 12 21 <;> norm_num

lemma weight_13 : OMA.S_oeis_a288236.weight r0 13 = 23 := by
  apply weight_eq_of_bounds 13 23 <;> norm_num

lemma weight_14 : OMA.S_oeis_a288236.weight r0 14 = 24 := by
  apply weight_eq_of_bounds 14 24 <;> norm_num

lemma weight_15 : OMA.S_oeis_a288236.weight r0 15 = 26 := by
  apply weight_eq_of_bounds 15 26 <;> norm_num

lemma weight_16 : OMA.S_oeis_a288236.weight r0 16 = 28 := by
  apply weight_eq_of_bounds 16 28 <;> norm_num

lemma weight_17 : OMA.S_oeis_a288236.weight r0 17 = 29 := by
  apply weight_eq_of_bounds 17 29 <;> norm_num

lemma weight_18 : OMA.S_oeis_a288236.weight r0 18 = 31 := by
  apply weight_eq_of_bounds 18 31 <;> norm_num

lemma weight_diff_bounds (k : ℕ) :
    1 ≤ OMA.S_oeis_a288236.weight r0 (k + 1) - OMA.S_oeis_a288236.weight r0 k ∧
    OMA.S_oeis_a288236.weight r0 (k + 1) - OMA.S_oeis_a288236.weight r0 k ≤ 2 := by
  unfold OMA.S_oeis_a288236.weight
  have hr1 : (1 : ℝ) < r0 := by linarith [r0_lower]
  have hr2 : r0 < (2 : ℝ) := by linarith [r0_upper]
  set x : ℝ := ((k : ℝ) + 1) * r0
  have hnext : (((k + 1 : ℕ) : ℝ) + 1) * r0 = x + r0 := by
    push_cast
    dsimp [x]
    ring
  rw [hnext]
  have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hfl_lt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hlow_int : ⌊x⌋ + 1 ≤ ⌊x + r0⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith
  have hhigh_int : ⌊x + r0⌋ ≤ ⌊x⌋ + 2 := by
    have hlt : ⌊x + r0⌋ < ⌊x⌋ + 3 := by
      rw [Int.floor_lt]
      push_cast
      linarith
    omega
  constructor
  · exact_mod_cast (by omega : (1 : ℤ) ≤ ⌊x + r0⌋ - ⌊x⌋)
  · exact_mod_cast (by omega : ⌊x + r0⌋ - ⌊x⌋ ≤ 2)

noncomputable def D : PowerSeries ℚ := OMA.S_oeis_a288236.denominator r0
noncomputable def P : PowerSeries ℚ := (1 + X) * (1 + X ^ 3)
noncomputable def D1 : PowerSeries ℚ := (1 + X) * D
noncomputable def H : PowerSeries ℚ := (1 + X ^ 3) * D1
noncomputable def C : PowerSeries ℚ := H⁻¹

lemma H_eq_P_mul_D : H = P * D := by
  unfold H D1 P
  rw [← mul_assoc, mul_comm (1 + X ^ 3) (1 + X)]

lemma coeff_D (n : ℕ) :
    coeff n D = (-1 : ℚ) ^ n * OMA.S_oeis_a288236.weight r0 n := by
  unfold D OMA.S_oeis_a288236.denominator
  simp

lemma coeff_D1_zero : coeff 0 D1 = 1 := by
  unfold D1
  rw [add_mul, one_mul, map_add, show (X : PowerSeries ℚ) * D = X ^ 1 * D by rw [pow_one]]
  rw [coeff_X_pow_mul']
  simp [coeff_D, weight_0]

lemma coeff_D1_succ (n : ℕ) :
    coeff (n + 1) D1 = (-1 : ℚ) ^ (n + 1) * (OMA.S_oeis_a288236.weight r0 (n + 1) - OMA.S_oeis_a288236.weight r0 n) := by
  unfold D1
  rw [add_mul, one_mul, map_add, show (X : PowerSeries ℚ) * D = X ^ 1 * D by rw [pow_one]]
  rw [coeff_X_pow_mul']
  simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, ↓reduceIte, Nat.add_sub_cancel, coeff_D]
  rw [pow_succ]
  ring

lemma coeff_H_lt_three {k : ℕ} (hk : k < 3) : coeff k H = coeff k D1 := by
  unfold H
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul', if_neg (not_le.mpr hk), add_zero]

lemma coeff_H_add_three (m : ℕ) :
    coeff (m + 3) H = coeff (m + 3) D1 + coeff m D1 := by
  unfold H
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul', if_pos (Nat.le_add_left 3 m), Nat.add_sub_cancel]

lemma coeff_H_0 : coeff 0 H = 1 := by
  rw [coeff_H_lt_three (by omega), coeff_D1_zero]

lemma coeff_H_1 : coeff 1 H = -2 := by
  rw [coeff_H_lt_three (by omega), coeff_D1_succ 0, weight_0, weight_1]
  norm_num

lemma coeff_H_2 : coeff 2 H = 1 := by
  rw [coeff_H_lt_three (by omega), coeff_D1_succ 1, weight_1, weight_2]
  norm_num

lemma coeff_H_3 : coeff 3 H = -1 := by
  rw [coeff_H_add_three 0, coeff_D1_succ 2, coeff_D1_zero, weight_2, weight_3]
  norm_num

lemma coeff_H_small (k : ℕ) (hk1 : 4 ≤ k) (hk2 : k ≤ 18) : coeff k H = 0 := by
  rcases eq_or_ne k 4 with rfl | h4
  · rw [coeff_H_add_three 1, coeff_D1_succ 3, coeff_D1_succ 0, weight_0, weight_1, weight_3, weight_4]; norm_num
  rcases eq_or_ne k 5 with rfl | h5
  · rw [coeff_H_add_three 2, coeff_D1_succ 4, coeff_D1_succ 1, weight_1, weight_2, weight_4, weight_5]; norm_num
  rcases eq_or_ne k 6 with rfl | h6
  · rw [coeff_H_add_three 3, coeff_D1_succ 5, coeff_D1_succ 2, weight_2, weight_3, weight_5, weight_6]; norm_num
  rcases eq_or_ne k 7 with rfl | h7
  · rw [coeff_H_add_three 4, coeff_D1_succ 6, coeff_D1_succ 3, weight_3, weight_4, weight_6, weight_7]; norm_num
  rcases eq_or_ne k 8 with rfl | h8
  · rw [coeff_H_add_three 5, coeff_D1_succ 7, coeff_D1_succ 4, weight_4, weight_5, weight_7, weight_8]; norm_num
  rcases eq_or_ne k 9 with rfl | h9
  · rw [coeff_H_add_three 6, coeff_D1_succ 8, coeff_D1_succ 5, weight_5, weight_6, weight_8, weight_9]; norm_num
  rcases eq_or_ne k 10 with rfl | h10
  · rw [coeff_H_add_three 7, coeff_D1_succ 9, coeff_D1_succ 6, weight_6, weight_7, weight_9, weight_10]; norm_num
  rcases eq_or_ne k 11 with rfl | h11
  · rw [coeff_H_add_three 8, coeff_D1_succ 10, coeff_D1_succ 7, weight_7, weight_8, weight_10, weight_11]; norm_num
  rcases eq_or_ne k 12 with rfl | h12
  · rw [coeff_H_add_three 9, coeff_D1_succ 11, coeff_D1_succ 8, weight_8, weight_9, weight_11, weight_12]; norm_num
  rcases eq_or_ne k 13 with rfl | h13
  · rw [coeff_H_add_three 10, coeff_D1_succ 12, coeff_D1_succ 9, weight_9, weight_10, weight_12, weight_13]; norm_num
  rcases eq_or_ne k 14 with rfl | h14
  · rw [coeff_H_add_three 11, coeff_D1_succ 13, coeff_D1_succ 10, weight_10, weight_11, weight_13, weight_14]; norm_num
  rcases eq_or_ne k 15 with rfl | h15
  · rw [coeff_H_add_three 12, coeff_D1_succ 14, coeff_D1_succ 11, weight_11, weight_12, weight_14, weight_15]; norm_num
  rcases eq_or_ne k 16 with rfl | h16
  · rw [coeff_H_add_three 13, coeff_D1_succ 15, coeff_D1_succ 12, weight_12, weight_13, weight_15, weight_16]; norm_num
  rcases eq_or_ne k 17 with rfl | h17
  · rw [coeff_H_add_three 14, coeff_D1_succ 16, coeff_D1_succ 13, weight_13, weight_14, weight_16, weight_17]; norm_num
  have h18 : k = 18 := by omega
  subst h18
  rw [coeff_H_add_three 15, coeff_D1_succ 17, coeff_D1_succ 14, weight_14, weight_15, weight_17, weight_18]
  norm_num

lemma abs_coeff_H_le_one (k : ℕ) (hk : 4 ≤ k) : |coeff k H| ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 4 = (m + 1) + 3 by omega, coeff_H_add_three (m + 1)]
  rw [show m + 1 + 3 = (m + 3) + 1 by omega, coeff_D1_succ (m + 3), coeff_D1_succ m]
  obtain ⟨h1a, h1b⟩ := weight_diff_bounds (m + 3)
  obtain ⟨h2a, h2b⟩ := weight_diff_bounds m
  have hp : (-1 : ℚ) ^ (m + 3 + 1) = - ((-1 : ℚ) ^ (m + 1)) := by
    rw [show m + 3 + 1 = m + 1 + 3 by omega, pow_add]
    norm_num
  rw [hp]
  have hlin : -((-1 : ℚ) ^ (m + 1)) * (OMA.S_oeis_a288236.weight r0 (m + 3 + 1) - OMA.S_oeis_a288236.weight r0 (m + 3)) +
      (-1 : ℚ) ^ (m + 1) * (OMA.S_oeis_a288236.weight r0 (m + 1) - OMA.S_oeis_a288236.weight r0 m) =
      (-1 : ℚ) ^ (m + 1) * ((OMA.S_oeis_a288236.weight r0 (m + 1) - OMA.S_oeis_a288236.weight r0 m) -
        (OMA.S_oeis_a288236.weight r0 (m + 3 + 1) - OMA.S_oeis_a288236.weight r0 (m + 3))) := by
    ring
  rw [hlin, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
  constructor <;> linarith

lemma H_mul_C : H * C = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [← coeff_zero_eq_constantCoeff, coeff_H_0]
  norm_num

lemma D_inv_eq : D⁻¹ = P * C := by
  have hD : D * D⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [← coeff_zero_eq_constantCoeff, coeff_D, weight_0]
    norm_num
  have hPC : D * (P * C) = 1 := by
    rw [← mul_assoc, mul_comm D P, ← H_eq_P_mul_D, H_mul_C]
  calc D⁻¹ = D⁻¹ * 1 := (mul_one D⁻¹).symm
    _ = D⁻¹ * (D * (P * C)) := by rw [hPC]
    _ = (D⁻¹ * D) * (P * C) := (mul_assoc _ _ _).symm
    _ = 1 * (P * C) := by rw [mul_comm D⁻¹ D, hD]
    _ = P * C := one_mul _

noncomputable def c (n : ℕ) : ℚ := coeff n C

lemma c_0 : c 0 = 1 := by
  have h := congr_arg (coeff 0) H_mul_C
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
  change coeff 0 H * c 0 = coeff 0 (1 : PowerSeries ℚ) at h
  rw [coeff_H_0, coeff_zero_one, one_mul] at h
  exact h

lemma c_rec (n : ℕ) (hn : 1 ≤ n) :
    c n = - ∑ k ∈ Finset.Icc 1 n, coeff k H * c (n - k) := by
  have h := congr_arg (coeff n) H_mul_C
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i H * coeff j C)] at h
  have h0 : coeff n (1 : PowerSeries ℚ) = 0 := by
    rw [coeff_one, if_neg (by omega)]
  rw [h0, Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero, coeff_H_0, one_mul] at h
  have hsum : ∑ x ∈ Finset.range n, coeff (x + 1) H * coeff (n - (x + 1)) C =
      ∑ k ∈ Finset.Icc 1 n, coeff k H * c (n - k) := by
    apply Finset.sum_bij (fun x _ => x + 1)
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Icc]
      omega
    · intro x _ y _ hxy
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x _
      rfl
  rw [hsum] at h
  change _ + c n = 0 at h
  linarith

lemma c_1 : c 1 = 2 := by
  rw [c_rec 1 (by omega)]
  norm_num [Finset.Icc_self, coeff_H_1, c_0]

lemma c_2 : c 2 = 3 := by
  rw [c_rec 2 (by omega)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by omega)]
  norm_num [coeff_H_1, coeff_H_2, c_1, c_0]

lemma c_3 : c 3 = 5 := by
  rw [c_rec 3 (by omega)]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by omega)]
  norm_num [coeff_H_1, coeff_H_2, coeff_H_3, c_2, c_1, c_0]

lemma c_rec_ge4 (n : ℕ) (hn : 4 ≤ n) :
    c n = 2 * c (n - 1) - c (n - 2) + c (n - 3) - ∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k) := by
  rw [c_rec n (by omega)]
  have hsplit1 : Finset.Icc 1 n = {1, 2, 3} ∪ Finset.Icc 4 n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    simp only [Finset.mem_Icc] at hk2
    omega
  rw [hsplit1, Finset.sum_union hdisj1]
  have h123 : ∑ k ∈ ({1, 2, 3} : Finset ℕ), coeff k H * c (n - k) =
      -2 * c (n - 1) + c (n - 2) - c (n - 3) := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by omega), coeff_H_1, coeff_H_2, coeff_H_3]
    ring
  have htail : ∑ k ∈ Finset.Icc 4 n, coeff k H * c (n - k) =
      ∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k) := by
    by_cases h19 : n < 19
    · have hzero1 : ∑ k ∈ Finset.Icc 4 n, coeff k H * c (n - k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [coeff_H_small k hk.1 (by omega), zero_mul]
      have hzero2 : ∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Icc] at hk
        omega
      rw [hzero1, hzero2]
    · have hle : 19 ≤ n := by omega
      have hsplit2 : Finset.Icc 4 n = Finset.Icc 4 18 ∪ Finset.Icc 19 n := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj2 : Disjoint (Finset.Icc 4 18) (Finset.Icc 19 n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      rw [hsplit2, Finset.sum_union hdisj2]
      have hzero : ∑ k ∈ Finset.Icc 4 18, coeff k H * c (n - k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [coeff_H_small k hk.1 hk.2, zero_mul]
      rw [hzero, zero_add]
  rw [h123, htail]
  ring

lemma geom_two_thirds_sum (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 / 3 : ℚ) ^ i ≤ 3 := by
  have h : ∑ i ∈ Finset.range m, (2 / 3 : ℚ) ^ i = 3 * (1 - (2 / 3 : ℚ) ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h]
  have hpos : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ m := by positivity
  linarith

lemma c_ratio_and_pos :
    ∀ n : ℕ, 0 < c n ∧ (1 ≤ n → (3 / 2 : ℚ) * c (n - 1) ≤ c n ∧ c n ≤ 2 * c (n - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨by rw [c_0]; norm_num, fun h => by omega⟩
    rcases eq_or_ne n 1 with rfl | hn1
    · exact ⟨by rw [c_1]; norm_num, fun _ => by rw [c_1, c_0]; norm_num⟩
    rcases eq_or_ne n 2 with rfl | hn2
    · exact ⟨by rw [c_2]; norm_num, fun _ => by rw [c_2, c_1]; norm_num⟩
    rcases eq_or_ne n 3 with rfl | hn3
    · exact ⟨by rw [c_3]; norm_num, fun _ => by rw [c_3, c_2]; norm_num⟩
    have hn4 : 4 ≤ n := by omega
    have hprev1 := ih (n - 1) (by omega)
    have hprev2 := ih (n - 2) (by omega)
    have hprev3 := ih (n - 3) (by omega)
    have hc1_pos : 0 < c (n - 1) := hprev1.1
    have hc1_bnd := hprev1.2 (by omega)
    have hc2_bnd := hprev2.2 (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at hc1_bnd
    rw [show n - 2 - 1 = n - 3 by omega] at hc2_bnd
    have hc2_l : (1 / 2 : ℚ) * c (n - 1) ≤ c (n - 2) := by linarith [hc1_bnd.2]
    have hc2_u : c (n - 2) ≤ (2 / 3 : ℚ) * c (n - 1) := by linarith [hc1_bnd.1]
    have hc3_l : (1 / 4 : ℚ) * c (n - 1) ≤ c (n - 3) := by linarith [hc2_bnd.2]
    have hc3_u : c (n - 3) ≤ (4 / 9 : ℚ) * c (n - 1) := by linarith [hc2_bnd.1]
    have hback : ∀ i : ℕ, i ≤ n - 1 → c (n - 1 - i) ≤ (2 / 3 : ℚ) ^ i * c (n - 1) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ihi =>
        have hi' : i ≤ n - 1 := by omega
        have hstep := (ih (n - 1 - i) (by omega)).2 (by omega)
        have hle : c (n - 1 - (i + 1)) ≤ (2 / 3 : ℚ) * c (n - 1 - i) := by
          rw [show n - 1 - (i + 1) = (n - 1 - i) - 1 by omega]
          linarith [hstep.1]
        calc c (n - 1 - (i + 1)) ≤ (2 / 3 : ℚ) * c (n - 1 - i) := hle
          _ ≤ (2 / 3 : ℚ) * ((2 / 3 : ℚ) ^ i * c (n - 1)) :=
            mul_le_mul_of_nonneg_left (ihi hi') (by norm_num)
          _ = (2 / 3 : ℚ) ^ (i + 1) * c (n - 1) := by rw [← mul_assoc, ← pow_succ']
    have htail_abs : |∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k)| ≤ (1 / 100 : ℚ) * c (n - 1) := by
      by_cases h19 : n < 19
      · have hzero : ∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [Finset.mem_Icc] at hk
          omega
        rw [hzero, abs_zero]
        positivity
      · have hle19 : 19 ≤ n := by omega
        calc |∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k)|
            ≤ ∑ k ∈ Finset.Icc 19 n, |coeff k H * c (n - k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 19 n, (2 / 3 : ℚ) ^ (k - 1) * c (n - 1) := by
              apply Finset.sum_le_sum
              intro k hk
              rw [Finset.mem_Icc] at hk
              have hc_nk_pos : 0 < c (n - k) := (ih (n - k) (by omega)).1
              have hH : |coeff k H| ≤ 1 := abs_coeff_H_le_one k (by omega)
              rw [abs_mul, abs_of_pos hc_nk_pos]
              have hle_ck : c (n - k) ≤ (2 / 3 : ℚ) ^ (k - 1) * c (n - 1) := by
                rw [show n - k = n - 1 - (k - 1) by omega]
                exact hback (k - 1) (by omega)
              calc |coeff k H| * c (n - k) ≤ 1 * c (n - k) :=
                    mul_le_mul_of_nonneg_right hH hc_nk_pos.le
                _ = c (n - k) := one_mul _
                _ ≤ (2 / 3 : ℚ) ^ (k - 1) * c (n - 1) := hle_ck
          _ = (∑ k ∈ Finset.Icc 19 n, (2 / 3 : ℚ) ^ (k - 1)) * c (n - 1) := by
              rw [← Finset.sum_mul]
          _ ≤ (1 / 100 : ℚ) * c (n - 1) := by
              apply mul_le_mul_of_nonneg_right _ hc1_pos.le
              have hsum_shift : ∑ k ∈ Finset.Icc 19 n, (2 / 3 : ℚ) ^ (k - 1) =
                  (2 / 3 : ℚ) ^ 18 * ∑ j ∈ Finset.range (n - 18), (2 / 3 : ℚ) ^ j := by
                rw [Finset.mul_sum]
                apply Finset.sum_bij (fun k _ => k - 19)
                · intro k hk
                  rw [Finset.mem_Icc] at hk
                  rw [Finset.mem_range]
                  omega
                · intro k1 hk1 k2 hk2 heq
                  rw [Finset.mem_Icc] at hk1 hk2
                  omega
                · intro j hj
                  rw [Finset.mem_range] at hj
                  refine ⟨j + 19, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro k hk
                  rw [Finset.mem_Icc] at hk
                  rw [← pow_add, show 18 + (k - 19) = k - 1 by omega]
              rw [hsum_shift]
              exact (mul_le_mul_of_nonneg_left (geom_two_thirds_sum (n - 18)) (by positivity)).trans (by norm_num)
    rw [abs_le] at htail_abs
    have hrec := c_rec_ge4 n hn4
    have hlow : (3 / 2 : ℚ) * c (n - 1) ≤ c n := by linarith [htail_abs.2]
    have hhigh : c n ≤ 2 * c (n - 1) := by linarith [htail_abs.1]
    have hpos : 0 < c n := by linarith
    exact ⟨hpos, fun _ => ⟨hlow, hhigh⟩⟩

lemma c_strictMono : StrictMono c := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := c_ratio_and_pos (n + 1)
  have hpos := (c_ratio_and_pos n).1
  have hratio := (h.2 (by omega)).1
  simp only [Nat.add_sub_cancel] at hratio
  linarith

lemma a_eq_c_sum (n : ℕ) :
    OMA.S_oeis_a288236.a r0 n =
      c n + (if 1 ≤ n then c (n - 1) else 0) +
      (if 3 ≤ n then c (n - 3) else 0) + (if 4 ≤ n then c (n - 4) else 0) := by
  unfold OMA.S_oeis_a288236.a
  change coeff n D⁻¹ = _
  rw [D_inv_eq]
  have hP : P = 1 + X ^ 1 + X ^ 3 + X ^ 4 := by
    unfold P
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, pow_one]
    rw [show (X : PowerSeries ℚ) * X ^ 3 = X ^ 4 by rw [← pow_succ']]
    abel
  rw [hP, add_mul, add_mul, add_mul, one_mul, map_add, map_add, map_add]
  rw [coeff_X_pow_mul' C 1 n, coeff_X_pow_mul' C 3 n, coeff_X_pow_mul' C 4 n]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a288236.main := by
  apply strictMono_nat_of_lt_succ
  intro n
  change OMA.S_oeis_a288236.a r0 n <
    OMA.S_oeis_a288236.a r0 (n + 1)
  rw [a_eq_c_sum n, a_eq_c_sum (n + 1)]
  have h0 : c n < c (n + 1) :=
    c_strictMono (Nat.lt_succ_self n)
  have h1 : (if 1 ≤ n then c (n - 1) else 0) ≤
      (if 1 ≤ n + 1 then c (n + 1 - 1) else 0) := by
    split_ifs with hle1 hle2
    · exact (c_strictMono (by omega)).le
    · omega
    · exact (c_ratio_and_pos (n + 1 - 1)).1.le
    · exact le_rfl
  have h3 : (if 3 ≤ n then c (n - 3) else 0) ≤
      (if 3 ≤ n + 1 then c (n + 1 - 3) else 0) := by
    split_ifs with hle1 hle2
    · exact (c_strictMono (by omega)).le
    · omega
    · exact (c_ratio_and_pos (n + 1 - 3)).1.le
    · exact le_rfl
  have h4 : (if 4 ≤ n then c (n - 4) else 0) ≤
      (if 4 ≤ n + 1 then c (n + 1 - 4) else 0) := by
    split_ifs with hle1 hle2
    · exact (c_strictMono (by omega)).le
    · omega
    · exact (c_ratio_and_pos (n + 1 - 4)).1.le
    · exact le_rfl
  linarith
