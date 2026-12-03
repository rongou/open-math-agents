import OMAStatements.S_mo_308969

-- Problem: mo-308969 (statement written in this run, statements/mo-308969.lean)
-- Credit: @julianibarz

open Finset Filter Topology OMA.S_mo_308969

namespace OMA.Mo308969
private lemma log_choose_upper (m t : ℕ) :
    Real.log (m.choose t : ℝ) ≤ (m : ℝ) * Real.log 2 := by
  by_cases h : t ≤ m
  · have hc : (m.choose t : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.choose_le_two_pow m t
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.choose_pos h) hc
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
    positivity

-- Compare with the middle coefficient of the row of length twice the smaller index.
private lemma log_choose_lower (m t l : ℕ) (ht : t ≤ m) (hl : m + 1 ≤ 2 ^ l) :
    ((m : ℝ) - |(m : ℝ) - 2 * (t : ℝ)| - (l : ℝ)) * Real.log 2 ≤
      Real.log (m.choose t : ℝ) := by
  let s := min t (m - t)
  have hs : 2 * s ≤ m := by
    have h₁ := min_le_left t (m - t)
    have h₂ := min_le_right t (m - t)
    dsimp [s]
    omega
  have hsym : m.choose s = m.choose t := by
    dsimp [s]
    rcases le_total t (m - t) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Nat.choose_symm ht]
  have habs : (2 * s : ℕ) = m - |(m : ℝ) - 2 * (t : ℝ)| := by
    dsimp [s]
    rcases le_total (2 * t) m with h | h
    · rw [min_eq_left (show t ≤ m - t by omega), abs_of_nonneg]
      · push_cast; ring
      · exact sub_nonneg.mpr (by exact_mod_cast h)
    · rw [min_eq_right (show m - t ≤ t by omega), abs_of_nonpos]
      · push_cast [Nat.cast_sub ht]; ring
      · exact sub_nonpos.mpr (by exact_mod_cast h)
  have hsum : (2 : ℕ) ^ (2 * s) ≤ (2 * s + 1) * (2 * s).choose s := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ i ∈ range (2 * s + 1), (2 * s).choose s := by
        apply sum_le_sum
        intro i _
        simpa using Nat.choose_le_middle i (2 * s)
      _ = _ := by simp [Nat.mul_comm]
  have hprod : (2 : ℝ) ^ (2 * s) ≤ (2 : ℝ) ^ l * (m.choose t : ℝ) := by
    exact_mod_cast hsum.trans (Nat.mul_le_mul (by omega : 2 * s + 1 ≤ 2 ^ l)
      ((Nat.choose_le_choose s hs).trans_eq hsym))
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * s)) hprod
  rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.choose_pos ht).ne'), Real.log_pow,
    Real.log_pow, habs] at hlog
  linarith

private noncomputable def centralRatio (n : ℕ) : ℝ :=
  (n.centralBinom : ℝ) / (4 : ℝ) ^ n

private lemma centralRatio_nonneg (n : ℕ) : 0 ≤ centralRatio n := by
  unfold centralRatio
  positivity

private lemma centralRatio_succ (n : ℕ) :
    centralRatio (n + 1) = centralRatio n * ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) := by
  have he : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold centralRatio
  rw [pow_succ]
  field_simp
  linear_combination 2 * he

-- Squaring the recurrence gives a bound that decays as the reciprocal of the index.
private lemma centralRatio_sq_mul_le (n : ℕ) :
    centralRatio n ^ 2 * ((n : ℝ) + 1) ≤ 1 := by
  induction n with
  | zero => norm_num [centralRatio]
  | succ n ih =>
      rw [centralRatio_succ, mul_pow]
      push_cast
      have hf : ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * ((n : ℝ) + 1 + 1)
          ≤ (n : ℝ) + 1 := by
        rw [div_pow, div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [show 0 ≤ (n : ℝ) by positivity]
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans ih

private lemma centralRatio_tendsto : Tendsto centralRatio atTop (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    apply Tendsto.const_div_atTop
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ => centralRatio n ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => sq_nonneg _) (fun n => (le_div_iff₀ (by positivity)).2 (centralRatio_sq_mul_le n))
  have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun n => ?_
  exact Real.sqrt_sq (centralRatio_nonneg n)

private lemma choose_middle_bound (n : ℕ) :
    (n.choose (n / 2) : ℝ) ≤ 2 * centralRatio ((n + 1) / 2) * (2 : ℝ) ^ n := by
  let a := (n + 1) / 2
  have h₁ : n ≤ 2 * a := by dsimp [a]; omega
  have h₂ : 2 * a ≤ n + 1 := by dsimp [a]; omega
  have hc : (n.choose (n / 2) : ℝ) ≤ (a.centralBinom : ℝ) := by
    exact_mod_cast (Nat.choose_le_choose (n / 2) h₁).trans (Nat.choose_le_centralBinom (n / 2) a)
  have hp : (4 : ℝ) ^ a ≤ 2 * 2 ^ n := by
    calc
      (4 : ℝ) ^ a = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) h₂
      _ = _ := by rw [pow_succ, mul_comm]
  calc
    _ ≤ (a.centralBinom : ℝ) := hc
    _ = centralRatio a * (4 : ℝ) ^ a := by
      unfold centralRatio
      field_simp
    _ ≤ centralRatio a * (2 * 2 ^ n) := mul_le_mul_of_nonneg_left hp (centralRatio_nonneg a)
    _ = _ := by ring

private lemma choose_step_down (n j : ℕ) (h : n / 2 ≤ j) :
    n.choose (j + 1) ≤ n.choose j := by
  have hj : n - j ≤ j + 1 := by omega
  have he := Nat.choose_succ_right_eq n j
  have hm : n.choose j * (n - j) ≤ n.choose j * (j + 1) :=
    Nat.mul_le_mul_left _ hj
  exact Nat.le_of_mul_le_mul_right (he.trans_le hm) (by omega)

-- The absolute differences telescope on each side of the middle coefficient.
private lemma choose_variation_aux (n m : ℕ) :
    (∑ j ∈ range m, |(n.choose (j + 1) : ℝ) - (n.choose j : ℝ)|) + 1 =
      2 * (n.choose (min m (n / 2)) : ℝ) - (n.choose m : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [sum_range_succ]
      by_cases hm : m < n / 2
      · have hs : (n.choose m : ℝ) ≤ (n.choose (m + 1) : ℝ) := by
          exact_mod_cast Nat.choose_le_succ_of_lt_half_left hm
        rw [min_eq_left hm.le] at ih
        rw [min_eq_left (show m + 1 ≤ n / 2 by omega), abs_of_nonneg (sub_nonneg.mpr hs)]
        linarith
      · have hs : (n.choose (m + 1) : ℝ) ≤ (n.choose m : ℝ) := by
          exact_mod_cast choose_step_down n m (by omega)
        rw [min_eq_right (show n / 2 ≤ m by omega)] at ih
        rw [min_eq_right (show n / 2 ≤ m + 1 by omega), abs_of_nonpos (sub_nonpos.mpr hs)]
        linarith


private lemma shift_succ (n i s : ℕ) :
    shiftedChoose n (i + 1) (s + 1) = shiftedChoose n i s := by
  simp [shiftedChoose, show s + 1 ≤ i + 1 ↔ s ≤ i by omega,
    show i + 1 - (s + 1) = i - s by omega]

private lemma shift_zero (n i : ℕ) : shiftedChoose n i 0 = n.choose i := by
  simp [shiftedChoose]

private lemma shift_at_zero (n s : ℕ) : shiftedChoose n 0 (s + 1) = 0 := by
  simp [shiftedChoose]

private lemma shift_variation (n m s : ℕ) :
    (∑ i ∈ range m, |(shiftedChoose n i (s + 1) : ℝ) - (shiftedChoose n i s : ℝ)|)
      ≤ 2 * (n.choose (n / 2) : ℝ) := by
  induction s generalizing m with
  | zero =>
      cases m with
      | zero => simp
      | succ m =>
          rw [sum_range_succ']
          simp only [shift_at_zero, shift_succ, shift_zero, Nat.choose_zero_right, Nat.cast_zero,
            Nat.cast_one, zero_sub, abs_neg, abs_one]
          have hswap : (∑ j ∈ range m, |(n.choose j : ℝ) - (n.choose (j + 1) : ℝ)|) =
              ∑ j ∈ range m, |(n.choose (j + 1) : ℝ) - (n.choose j : ℝ)| :=
            sum_congr rfl (fun j _ => abs_sub_comm _ _)
          rw [hswap]
          have hh := choose_variation_aux n m
          have hc : (n.choose (min m (n / 2)) : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
            exact_mod_cast Nat.choose_le_middle (min m (n / 2)) n
          have hn : (0 : ℝ) ≤ (n.choose m : ℝ) := by positivity
          linarith
  | succ s ih =>
      cases m with
      | zero => simp
      | succ m =>
          rw [sum_range_succ']
          simpa only [shift_at_zero, shift_succ, Nat.cast_zero, sub_zero, abs_zero, add_zero]
            using ih m

private lemma shift_distance (n m s : ℕ) :
    (∑ i ∈ range m, |(shiftedChoose n i s : ℝ) - (shiftedChoose n i 0 : ℝ)|)
      ≤ (s : ℝ) * (2 * (n.choose (n / 2) : ℝ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
      calc
        _ ≤ ∑ i ∈ range m, (|(shiftedChoose n i (s + 1) : ℝ) - (shiftedChoose n i s : ℝ)| +
            |(shiftedChoose n i s : ℝ) - (shiftedChoose n i 0 : ℝ)|) :=
          sum_le_sum (fun i _ => abs_sub_le _ _ _)
        _ ≤ 2 * (n.choose (n / 2) : ℝ) + (s : ℝ) * (2 * (n.choose (n / 2) : ℝ)) := by
          rw [sum_add_distrib]
          exact add_le_add (shift_variation n m s) ih
        _ = _ := by push_cast; ring

private lemma shift_distance_one (n m s : ℕ) :
    (∑ i ∈ range m, |(shiftedChoose n i s : ℝ) - (shiftedChoose n i 1 : ℝ)|)
      ≤ ((s : ℝ) + 1) * (2 * (n.choose (n / 2) : ℝ)) := by
  calc
    _ ≤ ∑ i ∈ range m, (|(shiftedChoose n i s : ℝ) - (shiftedChoose n i 0 : ℝ)| +
        |(shiftedChoose n i 0 : ℝ) - (shiftedChoose n i 1 : ℝ)|) :=
      sum_le_sum (fun i _ => abs_sub_le _ _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, add_mul, one_mul]
      apply add_le_add (shift_distance n m s)
      simpa only [abs_sub_comm (shiftedChoose n _ 0 : ℝ)] using shift_variation n m 0

private lemma pascal_shift (n i : ℕ) :
    (n + 1).choose i = n.choose i + shiftedChoose n i 1 := by
  cases i with
  | zero => simp [shiftedChoose]
  | succ i => simp [shiftedChoose, Nat.choose_succ_succ', add_comm]

private lemma shifted_choose_le (n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n) :
    shiftedChoose (n - k) i k ≤ n.choose i := by
  by_cases hki : k ≤ i
  · have h₁ : i - k ≤ n - k := by omega
    rw [shiftedChoose, if_pos hki, ← Nat.choose_symm h₁, ← Nat.choose_symm hi,
      show n - k - (i - k) = n - i by omega]
    exact Nat.choose_le_choose _ (Nat.sub_le _ _)
  · simp [shiftedChoose, hki]

private lemma inner_bound (n k i : ℕ) : innerIndex n k i ≤ (n + 1).choose i := by
  have h : shiftedChoose (n - k) i 1 ≤ shiftedChoose n i 1 := by
    unfold shiftedChoose
    split
    · exact Nat.choose_le_choose _ (Nat.sub_le _ _)
    · rfl
  rw [pascal_shift, innerIndex]
  exact Nat.add_le_add (Nat.sub_le _ _) h

-- Pascal’s identity writes the imbalance as differences of shifted rows.
private lemma inner_imbalance (n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n) :
    |((n + 1).choose i : ℝ) - 2 * (innerIndex n k i : ℝ)| ≤
      |(shiftedChoose n i 1 : ℝ) - (shiftedChoose n i 0 : ℝ)| +
      2 * |(shiftedChoose (n - k) i k : ℝ) - (shiftedChoose (n - k) i 1 : ℝ)| := by
  rw [pascal_shift, innerIndex, Nat.cast_add, Nat.cast_add, Nat.cast_sub (shifted_choose_le n k i hk hi),
    shift_zero]
  rw [show (n.choose i : ℝ) + (shiftedChoose n i 1 : ℝ) -
        2 * ((n.choose i : ℝ) - (shiftedChoose (n - k) i k : ℝ) +
          (shiftedChoose (n - k) i 1 : ℝ)) =
      ((shiftedChoose n i 1 : ℝ) - (n.choose i : ℝ)) +
        2 * ((shiftedChoose (n - k) i k : ℝ) - (shiftedChoose (n - k) i 1 : ℝ)) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])

private lemma imbalance_sum (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ range (n + 1), |((n + 1).choose i : ℝ) - 2 * (innerIndex n k i : ℝ)|) ≤
      2 * (n.choose (n / 2) : ℝ) +
      2 * (((k : ℝ) + 1) * (2 * ((n - k).choose ((n - k) / 2) : ℝ))) := by
  calc
    _ ≤ ∑ i ∈ range (n+1), (|(shiftedChoose n i 1 : ℝ) - (shiftedChoose n i 0 : ℝ)| +
            2 * |(shiftedChoose (n - k) i k : ℝ) - (shiftedChoose (n - k) i 1 : ℝ)|) :=
      sum_le_sum (fun i hi => inner_imbalance n k i hk (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (shift_variation n (n + 1) 0)
        (mul_le_mul_of_nonneg_left (shift_distance_one (n-k) (n+1) k) (by norm_num))


private noncomputable def variationError (n k : ℕ) : ℝ :=
  4 * centralRatio ((n + 1) / 2) + 8 * ((k : ℝ) + 1) * centralRatio ((n - k + 1) / 2)

private lemma normalized_imbalance (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ range (n + 1), |((n + 1).choose i : ℝ) - 2 * (innerIndex n k i : ℝ)|) ≤
      variationError n k * (2 : ℝ) ^ (n + 1) := by
  have hbound (r : ℕ) (hr : r ≤ n + 1) :
      (r.choose (r / 2) : ℝ) ≤ 2 * centralRatio ((r + 1) / 2) * (2 : ℝ) ^ (n + 1) := by
    apply (choose_middle_bound r).trans
    have h := centralRatio_nonneg ((r + 1) / 2)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
  calc
    _ ≤ 2 * (n.choose (n / 2) : ℝ) +
          2 * (((k : ℝ) + 1) * (2 * ((n - k).choose ((n - k) / 2) : ℝ))) :=
      imbalance_sum n k hk
    _ ≤ 2 * (2 * centralRatio ((n + 1) / 2) * (2 : ℝ) ^ (n + 1)) +
          2 * (((k : ℝ) + 1) *
            (2 * (2 * centralRatio ((n - k + 1) / 2) * (2 : ℝ) ^ (n + 1)))) := by
      gcongr
      · exact hbound n (by omega)
      · exact hbound (n - k) (by omega)
    _ = _ := by unfold variationError; ring

private lemma sum_outer_choose (n : ℕ) :
    (∑ i ∈ range (n + 1), ((n + 1).choose i : ℝ)) = (2 : ℝ) ^ (n+1) - 1 := by
  have h : (∑ i ∈ range (n + 1 + 1), ((n + 1).choose i : ℝ)) = (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast Nat.sum_range_choose (n + 1)
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one] at h
  linarith

private lemma log_sum_upper (n k : ℕ) :
    logSum n k ≤ (2 : ℝ) ^ (n + 1) * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logSum
  calc
    _ ≤ ∑ i ∈ range (n + 1), ((n + 1).choose i : ℝ) * Real.log 2 :=
      sum_le_sum (fun i _ => log_choose_upper _ _)
    _ ≤ _ := by
      rw [← sum_mul, sum_outer_choose]
      gcongr
      linarith

private lemma log_sum_lower (n k : ℕ) (hk : k ≤ n) :
    (((2 : ℝ) ^ (n + 1) - ((n : ℝ) + 2) ^ 2) -
        variationError n k * (2 : ℝ) ^ (n + 1)) * Real.log 2 ≤ logSum n k := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : (∑ i ∈ range (n + 1),
      (((n + 1).choose i : ℝ) - |((n + 1).choose i : ℝ) - 2 * (innerIndex n k i : ℝ)| -
        ((n + 2 : ℕ) : ℝ)) * Real.log 2) ≤ logSum n k := by
    apply sum_le_sum
    intro i _
    apply log_choose_lower _ _ _ (inner_bound n k i)
    calc
      _ ≤ 2 ^ (n + 1) + 1 := Nat.add_le_add_right (Nat.choose_le_two_pow _ _) _
      _ ≤ 2 ^ (n + 2) := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
        have hp : 0 < (2 : ℕ) ^ (n + 1) := by positivity
        omega
  refine le_trans ?_ hsum
  rw [← sum_mul, sum_sub_distrib, sum_sub_distrib, sum_outer_choose, sum_const,
    card_range, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hlog.le
  have herr := normalized_imbalance n k hk
  push_cast
  nlinarith [show 0 ≤ (n : ℝ) by positivity]

private lemma half_tendsto : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop := by
  refine tendsto_atTop.2 (fun m => ?_)
  filter_upwards [eventually_ge_atTop (2 * m)] with n hn
  omega

private lemma variationError_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => variationError n k) atTop (𝓝 0) := by
  have h₁ := centralRatio_tendsto.comp half_tendsto
  have h₂ := h₁.comp (tendsto_sub_atTop_nat k)
  have h := (h₁.const_mul (4 : ℝ)).add (h₂.const_mul (8 * ((k : ℝ) + 1)))
  simpa only [variationError, Function.comp_apply, mul_zero, add_zero] using h

private lemma polynomial_error_tendsto :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 2)
  have h' := h.const_mul (2 : ℝ)
  rw [mul_zero] at h'
  refine h'.congr fun n => ?_
  change 2 * (((n + 2 : ℕ) : ℝ) ^ 2 / 2 ^ (n + 2)) = _
  push_cast
  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (2 : ℝ) (n + 1)]
  field_simp

end OMA.Mo308969

open OMA.Mo308969

theorem OMA.solution : type_of% @OMA.S_mo_308969.main := by
  intro k _
  have hl : Tendsto (fun n : ℕ =>
      1 - (((n : ℝ) + 2) ^ 2 / (2 : ℝ) ^ (n + 1) + variationError n k)) atTop (𝓝 1) := by
    simpa only [add_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (polynomial_error_tendsto.add (variationError_tendsto k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop k] with n hn
    have hp : 0 < (2 : ℝ) ^ (n + 1) := by positivity
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    apply (le_div_iff₀ (mul_pos hp hlog)).2
    calc
      _ = (((2 : ℝ) ^ (n + 1) - ((n : ℝ) + 2) ^ 2) -
          variationError n k * (2 : ℝ) ^ (n + 1)) * Real.log 2 := by
        field_simp
        ring
      _ ≤ _ := log_sum_lower n k hn
  · exact Eventually.of_forall fun n =>
      (div_le_iff₀ (mul_pos (by positivity) (Real.log_pos (by norm_num)))).2
        (by simpa only [one_mul] using log_sum_upper n k)

