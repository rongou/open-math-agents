import OMAStatements.S_oeis_a270090
import Mathlib

open OMA.S_oeis_a270090 PowerSeries

/-- If all five cells of a neighbourhood are in the blinking state, so is the centre one step later. -/
theorem OMA.a270090_step (t : ℕ) (i j : ℤ)
    (h0 : cell 73 t i j = decide (t % 2 = 1)) (h1 : cell 73 t (i + 1) j = decide (t % 2 = 1))
    (h2 : cell 73 t (i - 1) j = decide (t % 2 = 1)) (h3 : cell 73 t i (j + 1) = decide (t % 2 = 1))
    (h4 : cell 73 t i (j - 1) = decide (t % 2 = 1)) :
    cell 73 (t + 1) i j = decide ((t + 1) % 2 = 1) := by
  show Nat.testBit 73 ((cell 73 t i j).toNat + 2 * ((cell 73 t (i + 1) j).toNat +
      (cell 73 t (i - 1) j).toNat + (cell 73 t i (j + 1)).toNat + (cell 73 t i (j - 1)).toNat)) = _
  rw [h0, h1, h2, h3, h4]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; decide
  · rw [show (t + 1) % 2 = 0 by omega, h]; decide

/-- Outside the light cone the cells are in the background state, which blinks. -/
theorem OMA.a270090_bg : ∀ t : ℕ, ∀ i j : ℤ,
    ((t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j) →
    cell 73 t i j = decide (t % 2 = 1) := by
  intro t
  induction t with
  | zero =>
    intro i j h
    show decide (i = 0 ∧ j = 0) = decide (0 % 2 = 1)
    have h' : ¬ (i = 0 ∧ j = 0) := by omega
    rw [decide_eq_false h']
    decide
  | succ t ih =>
    intro i j h
    push_cast at h
    exact OMA.a270090_step t i j (ih i j (by omega)) (ih (i + 1) j (by omega)) (ih (i - 1) j (by omega))
      (ih i (j + 1) (by omega)) (ih i (j - 1) (by omega))

/-- From step 4 on, the whole plane blinks. -/
theorem OMA.a270090_unif : ∀ t : ℕ, 4 ≤ t → ∀ i j : ℤ, cell 73 t i j = decide (t % 2 = 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro i j
    by_cases hout : ((4 : ℕ) : ℤ) < i + j ∨ ((4 : ℕ) : ℤ) < i - j ∨ ((4 : ℕ) : ℤ) < -i + j ∨ ((4 : ℕ) : ℤ) < -i - j
    · exact OMA.a270090_bg 4 i j hout
    · have hi1 : -4 ≤ i := by omega
      have hi2 : i ≤ 4 := by omega
      have hj1 : -4 ≤ j := by omega
      have hj2 : j ≤ 4 := by omega
      interval_cases i <;> interval_cases j <;> decide
  | succ t ht ih =>
    intro i j
    exact OMA.a270090_step t i j (ih i j) (ih (i + 1) j) (ih (i - 1) j) (ih i (j + 1)) (ih i (j - 1))

theorem OMA.a270090_cnt (t : ℕ) (ht : 4 ≤ t) :
    onCount 73 t = if t % 2 = 1 then (2 * t + 1) ^ 2 else 0 := by
  unfold onCount
  simp only [OMA.a270090_unif t ht]
  by_cases h : t % 2 = 1
  · simp [h, pow_two]
  · simp [h]

theorem OMA.a270090_cntq (t : ℕ) (ht : 4 ≤ t) :
    (onCount 73 t : ℚ) = (2 * (t : ℚ) ^ 2 + 2 * (t : ℚ) + (1 / 2)) + (-1 : ℚ) ^ t * (-2 * (t : ℚ) ^ 2 - 2 * (t : ℚ) - (1 / 2)) := by
  rw [OMA.a270090_cnt t ht]
  rcases Nat.even_or_odd t with he | ho
  · rw [if_neg (by have := Nat.even_iff.1 he; omega), Even.neg_one_pow he]; push_cast; ring
  · rw [if_pos (Nat.odd_iff.1 ho), Odd.neg_one_pow ho]; push_cast; ring

theorem OMA.a270090_c0 : onCount 73 0 = 1 := by decide

theorem OMA.a270090_c1 : onCount 73 1 = 4 := by decide

theorem OMA.a270090_c2 : onCount 73 2 = 5 := by decide

theorem OMA.a270090_c3 : onCount 73 3 = 40 := by decide

theorem OMA.a270090_c4 : onCount 73 4 = 0 := by
  rw [OMA.a270090_cnt 4 (by norm_num)]
  norm_num

theorem OMA.a270090_cf (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℚ) = (4 * (n : ℚ) + 4) + (-1 : ℚ) ^ n * (4 * (n : ℚ) ^ 2 + 8 * (n : ℚ) + 5) := by
  unfold a
  push_cast
  rw [OMA.a270090_cntq (n + 1) (by omega), OMA.a270090_cntq n hn, pow_succ]
  push_cast
  ring

theorem OMA.a270090_v0 : a 0 = 3 := by
  unfold a
  rw [OMA.a270090_c1, OMA.a270090_c0]
  norm_num

theorem OMA.a270090_v1 : a 1 = 1 := by
  unfold a
  rw [OMA.a270090_c2, OMA.a270090_c1]
  norm_num

theorem OMA.a270090_v2 : a 2 = 35 := by
  unfold a
  rw [OMA.a270090_c3, OMA.a270090_c2]
  norm_num

theorem OMA.a270090_v3 : a 3 = -40 := by
  unfold a
  rw [OMA.a270090_c4, OMA.a270090_c3]
  norm_num

theorem OMA.solution : type_of% @OMA.S_oeis_a270090.main := by
  have v0 := OMA.a270090_v0
  have v1 := OMA.a270090_v1
  have v2 := OMA.a270090_v2
  have v3 := OMA.a270090_v3
  have v4 : a 4 = 121 := by
    have h := OMA.a270090_cf 4 (by norm_num)
    have h2 : (a 4 : ℚ) = 121 := by rw [h]; norm_num
    exact_mod_cast h2
  have v5 : a 5 = -121 := by
    have h := OMA.a270090_cf 5 (by norm_num)
    have h2 : (a 5 : ℚ) = -121 := by rw [h]; norm_num
    exact_mod_cast h2
  have v6 : a 6 = 225 := by
    have h := OMA.a270090_cf 6 (by norm_num)
    have h2 : (a 6 : ℚ) = 225 := by rw [h]; norm_num
    exact_mod_cast h2
  have v7 : a 7 = -225 := by
    have h := OMA.a270090_cf 7 (by norm_num)
    have h2 : (a 7 : ℚ) = -225 := by rw [h]; norm_num
    exact_mod_cast h2
  have v8 : a 8 = 361 := by
    have h := OMA.a270090_cf 8 (by norm_num)
    have h2 : (a 8 : ℚ) = 361 := by rw [h]; norm_num
    exact_mod_cast h2
  have hgf : ∀ m : ℕ, (a (m + 9) : ℚ) = -(a (m + 8) : ℚ) + 2 * (a (m + 7) : ℚ) + 2 * (a (m + 6) : ℚ) - (a (m + 5) : ℚ) - (a (m + 4) : ℚ) := by
    intro m
    rw [OMA.a270090_cf (m + 9) (by omega), OMA.a270090_cf (m + 8) (by omega), OMA.a270090_cf (m + 7) (by omega), OMA.a270090_cf (m + 6) (by omega), OMA.a270090_cf (m + 5) (by omega), OMA.a270090_cf (m + 4) (by omega)]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [OMA.a270090_cf n (by omega)]
    rcases Nat.even_or_odd n with he | ho
    · rw [Even.neg_one_pow he]; ring
    · rw [Odd.neg_one_pow ho]; ring
  · intro n hn he
    rw [OMA.a270090_cf n (by omega), Even.neg_one_pow he]; ring
  · intro n hn ho
    rw [OMA.a270090_cf n (by omega), Odd.neg_one_pow ho]; ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp only [Nat.reduceSubDiff]
    rw [OMA.a270090_cf (m + 9) (by omega), OMA.a270090_cf (m + 8) (by omega), OMA.a270090_cf (m + 7) (by omega), OMA.a270090_cf (m + 6) (by omega), OMA.a270090_cf (m + 5) (by omega), OMA.a270090_cf (m + 4) (by omega)]
    push_cast
    ring
  · have hP : (((1 - X) ^ 2 * (1 + X) ^ 3) : ℚ⟦X⟧) = 1 + X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4 + X ^ 5 := by ring
    have hN : ((3 + 4 * X + 30 * X ^ 2 - 13 * X ^ 3 + 12 * X ^ 4 + 14 * X ^ 5 - 22 * X ^ 6 - 5 * X ^ 7 + 9 * X ^ 8) : ℚ⟦X⟧) = 3 + 4 * X + 30 * X ^ 2 - 13 * X ^ 3 + 12 * X ^ 4 + 14 * X ^ 5 - 22 * X ^ 6 - 5 * X ^ 7 + 9 * X ^ 8 := by ring
    rw [hP, hN]
    have k2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
    have k3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
    have k4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
    have k5 : (5 : ℚ⟦X⟧) = C (5 : ℚ) := (map_ofNat C 5).symm
    have k9 : (9 : ℚ⟦X⟧) = C (9 : ℚ) := (map_ofNat C 9).symm
    have k12 : (12 : ℚ⟦X⟧) = C (12 : ℚ) := (map_ofNat C 12).symm
    have k13 : (13 : ℚ⟦X⟧) = C (13 : ℚ) := (map_ofNat C 13).symm
    have k14 : (14 : ℚ⟦X⟧) = C (14 : ℚ) := (map_ofNat C 14).symm
    have k22 : (22 : ℚ⟦X⟧) = C (22 : ℚ) := (map_ofNat C 22).symm
    have k30 : (30 : ℚ⟦X⟧) = C (30 : ℚ) := (map_ofNat C 30).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * (1 + X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4 + X ^ 5) =
    PowerSeries.mk (fun n => (a n : ℚ)) + PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1 - (2 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2) - (2 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 3) + PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4 + PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 5 := by ring
    have e2 : (3 + 4 * X + 30 * X ^ 2 - 13 * X ^ 3 + 12 * X ^ 4 + 14 * X ^ 5 - 22 * X ^ 6 - 5 * X ^ 7 + 9 * X ^ 8 : ℚ⟦X⟧) =
    (3 : ℚ⟦X⟧) * (1 * X ^ 0) + (4 : ℚ⟦X⟧) * (1 * X ^ 1) + (30 : ℚ⟦X⟧) * (1 * X ^ 2) - (13 : ℚ⟦X⟧) * (1 * X ^ 3) + (12 : ℚ⟦X⟧) * (1 * X ^ 4) + (14 : ℚ⟦X⟧) * (1 * X ^ 5) - (22 : ℚ⟦X⟧) * (1 * X ^ 6) - (5 : ℚ⟦X⟧) * (1 * X ^ 7) + (9 : ℚ⟦X⟧) * (1 * X ^ 8) := by ring
    rw [e1, e2, k2, k3, k4, k5, k9, k12, k13, k14, k22, k30]
    ext n
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [v0] <;> norm_num
    | 1 => simp [v0, v1] <;> norm_num
    | 2 => simp [v0, v1, v2] <;> norm_num
    | 3 => simp [v0, v1, v2, v3] <;> norm_num
    | 4 => simp [v0, v1, v2, v3, v4] <;> norm_num
    | 5 => simp [v0, v1, v2, v3, v4, v5] <;> norm_num
    | 6 => simp [v0, v1, v2, v3, v4, v5, v6] <;> norm_num
    | 7 => simp [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num
    | 8 => simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
    | (m + 9) =>
      have hq := hgf m
      simp
      linear_combination hq
