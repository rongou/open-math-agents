import OMAStatements.S_oeis_a288235

namespace OMA.Solution_oeis_a288235

open OMA.S_oeis_a288235

private noncomputable def r0 : ℝ := Real.sqrt (Real.exp 1)

private lemma r0_nonneg : 0 ≤ r0 := Real.sqrt_nonneg _

private lemma r0_sq : r0 ^ 2 = Real.exp 1 := Real.sq_sqrt (Real.exp_pos 1).le

private lemma exp1_gt : (2.68 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp1_lt : Real.exp 1 < (2.77 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private lemma one_lt_r0 : 1 < r0 := by
  by_contra h
  push Not at h
  have h1 : r0 ^ 2 ≤ 1 := by nlinarith [r0_nonneg]
  linarith [exp1_gt, r0_sq]

private lemma r0_lt_two : r0 < 2 := by
  by_contra h
  push Not at h
  have h1 : 4 ≤ r0 ^ 2 := by nlinarith [r0_nonneg]
  linarith [exp1_lt, r0_sq]

private lemma floor_mul_r0 {m : ℕ} {k : ℤ} (_hk : 0 ≤ k)
    (hlo : (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * Real.exp 1)
    (hhi : (m : ℝ) ^ 2 * Real.exp 1 < ((k : ℝ) + 1) ^ 2) :
    ⌊(m : ℝ) * r0⌋ = k := by
  rw [Int.floor_eq_iff]
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hx : 0 ≤ (m : ℝ) * r0 := mul_nonneg hm r0_nonneg
  have hx2 : ((m : ℝ) * r0) ^ 2 = (m : ℝ) ^ 2 * Real.exp 1 := by
    rw [mul_pow, r0_sq]
  constructor
  · by_contra hlt
    push Not at hlt
    have hkpos : 0 < (k : ℝ) + (m : ℝ) * r0 := by linarith
    have hdiff : 0 < (k : ℝ) ^ 2 - ((m : ℝ) * r0) ^ 2 := by
      have : (k : ℝ) ^ 2 - ((m : ℝ) * r0) ^ 2 = ((k : ℝ) - (m : ℝ) * r0) * ((k : ℝ) + (m : ℝ) * r0) := by ring
      rw [this]
      exact mul_pos (sub_pos.mpr hlt) hkpos
    linarith
  · by_contra hle
    push Not at hle
    have hkpos : 0 < (m : ℝ) * r0 + ((k : ℝ) + 1) := by linarith
    have hdiff : 0 ≤ ((m : ℝ) * r0) ^ 2 - ((k : ℝ) + 1) ^ 2 := by
      have : ((m : ℝ) * r0) ^ 2 - ((k : ℝ) + 1) ^ 2 =
          ((m : ℝ) * r0 - ((k : ℝ) + 1)) * ((m : ℝ) * r0 + ((k : ℝ) + 1)) := by ring
      rw [this]
      exact mul_nonneg (sub_nonneg.mpr hle) hkpos.le
    linarith

private lemma weight_eq_of_sq {n : ℕ} {k : ℤ} (hk : 0 ≤ k)
    (hlo : (k : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * Real.exp 1)
    (hhi : ((n : ℝ) + 1) ^ 2 * Real.exp 1 < ((k : ℝ) + 1) ^ 2) :
    weight r0 n = k := by
  simp only [weight]
  have h := floor_mul_r0 (m := n + 1) hk (by push_cast; exact hlo) (by push_cast; exact hhi)
  push_cast at h
  rw [h]

private lemma weight_values :
    weight r0 0 = 1 ∧ weight r0 1 = 3 ∧ weight r0 2 = 4 ∧ weight r0 3 = 6 ∧
    weight r0 4 = 8 ∧ weight r0 5 = 9 ∧ weight r0 6 = 11 ∧ weight r0 7 = 13 ∧
    weight r0 8 = 14 ∧ weight r0 9 = 16 ∧ weight r0 10 = 18 ∧ weight r0 11 = 19 := by
  have h1 := exp1_gt
  have h2 := exp1_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact weight_eq_of_sq (by norm_num) (by norm_num) (by norm_num; linarith only [h2])
  all_goals try (exact weight_eq_of_sq (by norm_num) (by norm_num; linarith only [h1]) (by norm_num; linarith only [h2]))

private lemma weight_step_bounds (k : ℕ) :
    1 ≤ weight r0 (k + 1) - weight r0 k ∧ weight r0 (k + 1) - weight r0 k ≤ 2 := by
  have hlo : ⌊((k : ℝ) + 1) * r0⌋ + 1 ≤ ⌊(((k + 1 : ℕ) : ℝ) + 1) * r0⌋ := by
    rw [Int.le_floor]
    have hfl : (⌊((k : ℝ) + 1) * r0⌋ : ℝ) ≤ ((k : ℝ) + 1) * r0 := Int.floor_le _
    push_cast
    linarith [one_lt_r0]
  have hhi : ⌊(((k + 1 : ℕ) : ℝ) + 1) * r0⌋ < ⌊((k : ℝ) + 1) * r0⌋ + 3 := by
    rw [Int.floor_lt]
    have hfl : ((k : ℝ) + 1) * r0 < (⌊((k : ℝ) + 1) * r0⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    push_cast
    linarith [r0_lt_two]
  have hz1 : (1 : ℤ) ≤ ⌊(((k + 1 : ℕ) : ℝ) + 1) * r0⌋ - ⌊((k : ℝ) + 1) * r0⌋ := by omega
  have hz2 : ⌊(((k + 1 : ℕ) : ℝ) + 1) * r0⌋ - ⌊((k : ℝ) + 1) * r0⌋ ≤ 2 := by omega
  simp only [weight]
  constructor
  · exact_mod_cast hz1
  · exact_mod_cast hz2

private noncomputable def P : PowerSeries ℚ :=
  1 + PowerSeries.X ^ 1 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4

private noncomputable def G : PowerSeries ℚ :=
  P * denominator r0

private lemma coeff_P (n : ℕ) :
    PowerSeries.coeff n P =
      if n = 0 then 1 else if n = 1 then 1 else if n = 3 then 1 else if n = 4 then 1 else 0 := by
  simp only [P, pow_one, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  split_ifs <;> first | omega | norm_num

private lemma coeff_G_expand (k : ℕ) :
    PowerSeries.coeff k G =
      PowerSeries.coeff k (denominator r0) +
      (if 1 ≤ k then PowerSeries.coeff (k - 1) (denominator r0) else 0) +
      (if 3 ≤ k then PowerSeries.coeff (k - 3) (denominator r0) else 0) +
      (if 4 ≤ k then PowerSeries.coeff (k - 4) (denominator r0) else 0) := by
  have hG : G = denominator r0 + PowerSeries.X ^ 1 * denominator r0 +
      PowerSeries.X ^ 3 * denominator r0 + PowerSeries.X ^ 4 * denominator r0 := by
    simp only [G, P, add_mul, one_mul]
  rw [hG, map_add, map_add, map_add,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']

private lemma coeff_G_eq (k : ℕ) (hk : 4 ≤ k) :
    PowerSeries.coeff k G =
      (-1 : ℚ) ^ k * ((weight r0 k - weight r0 (k - 1)) - (weight r0 (k - 3) - weight r0 (k - 4))) := by
  rw [coeff_G_expand, if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp only [denominator, PowerSeries.coeff_mk]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hm3 : m + 4 - 1 = m + 3 := by omega
  have hm1 : m + 4 - 3 = m + 1 := by omega
  rw [hm3, hm1]
  ring

private lemma abs_coeff_G_le_one (k : ℕ) (hk : 4 ≤ k) :
    |PowerSeries.coeff k G| ≤ 1 := by
  rw [coeff_G_eq k hk]
  have hpow : |(-1 : ℚ) ^ k| = 1 := by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [abs_mul, hpow, one_mul]
  have h1 := weight_step_bounds (k - 1)
  have h2 := weight_step_bounds (k - 4)
  have hk1 : k - 1 + 1 = k := by omega
  have hk3 : k - 4 + 1 = k - 3 := by omega
  rw [hk1] at h1
  rw [hk3] at h2
  rw [abs_le]
  constructor <;> linarith

private lemma coeff_G_small :
    PowerSeries.coeff 0 G = 1 ∧
    PowerSeries.coeff 1 G = -2 ∧
    PowerSeries.coeff 2 G = 1 ∧
    PowerSeries.coeff 3 G = -1 ∧
    (∀ k, 4 ≤ k → k ≤ 11 → PowerSeries.coeff k G = 0) := by
  rcases weight_values with ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩
  have hcD : ∀ k, PowerSeries.coeff k (denominator r0) = (-1 : ℚ) ^ k * weight r0 k := by
    intro k; simp [denominator]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [coeff_G_expand, hcD, w0]; norm_num
  · simp only [coeff_G_expand, hcD, w0, w1]; norm_num
  · simp only [coeff_G_expand, hcD, w1, w2]; norm_num
  · simp only [coeff_G_expand, hcD, w0, w2, w3]; norm_num
  · intro k hk4 hk11
    rw [coeff_G_eq k hk4]
    rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]

private lemma G_mul_inv : G * (denominator r0)⁻¹ = P := by
  have hne : PowerSeries.constantCoeff (denominator r0) ≠ 0 := by
    have w0 := weight_values.1
    rw [denominator, PowerSeries.constantCoeff_mk]
    simp [w0]
  have hmul : denominator r0 * (denominator r0)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel (denominator r0) hne
  rw [G, mul_assoc, hmul, mul_one]

private lemma sum_eq_coeff_P (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k G * a r0 (n - k) = PowerSeries.coeff n P := by
  have h := congrArg (PowerSeries.coeff n) G_mul_inv
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => PowerSeries.coeff x G * PowerSeries.coeff y (denominator r0)⁻¹)] at h
  simpa [a] using h

private lemma a_recurrence_ge5 (n : ℕ) (hn : 5 ≤ n) :
    a r0 n = 2 * a r0 (n - 1) - a r0 (n - 2) + a r0 (n - 3) -
      ∑ k ∈ Finset.Ico 4 (n + 1), PowerSeries.coeff k G * a r0 (n - k) := by
  have hs := sum_eq_coeff_P n
  have hP : PowerSeries.coeff n P = 0 := by
    rw [coeff_P]
    split_ifs <;> first | omega | rfl
  rw [hP] at hs
  have hsplit : Finset.range (n + 1) = Finset.range 4 ∪ Finset.Ico 4 (n + 1) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 (n + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range] at hk1
    simp only [Finset.mem_Ico] at hk2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hs
  have hr4 : ∑ k ∈ Finset.range 4, PowerSeries.coeff k G * a r0 (n - k) =
      1 * a r0 n + (-2) * a r0 (n - 1) + 1 * a r0 (n - 2) + (-1) * a r0 (n - 3) := by
    rcases coeff_G_small with ⟨g0, g1, g2, g3, _⟩
    simp [Finset.sum_range_succ, g0, g1, g2, g3]
  rw [hr4] at hs
  linarith

private lemma a_recurrence_ge12 (n : ℕ) (hn : 12 ≤ n) :
    a r0 n = 2 * a r0 (n - 1) - a r0 (n - 2) + a r0 (n - 3) -
      ∑ k ∈ Finset.Ico 12 (n + 1), PowerSeries.coeff k G * a r0 (n - k) := by
  have hr := a_recurrence_ge5 n (by omega)
  have hsplit : Finset.Ico 4 (n + 1) = Finset.Ico 4 12 ∪ Finset.Ico 12 (n + 1) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico 4 12) (Finset.Ico 12 (n + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hr
  have hzero : ∑ k ∈ Finset.Ico 4 12, PowerSeries.coeff k G * a r0 (n - k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [coeff_G_small.2.2.2.2 k hk.1 (by omega), zero_mul]
  rw [hzero, zero_add] at hr
  exact hr

private lemma a_small_values :
    a r0 0 = 1 ∧ a r0 1 = 3 ∧ a r0 2 = 5 ∧ a r0 3 = 9 ∧
    a r0 4 = 17 ∧ a r0 5 = 30 ∧ a r0 6 = 52 ∧ a r0 7 = 91 ∧
    a r0 8 = 160 ∧ a r0 9 = 281 ∧ a r0 10 = 493 ∧ a r0 11 = 865 := by
  rcases coeff_G_small with ⟨g0, g1, g2, g3, g4⟩
  have h0 : a r0 0 = 1 := by
    have hs := sum_eq_coeff_P 0
    have hp : PowerSeries.coeff 0 P = 1 := by rw [coeff_P]; simp
    simp [g0, hp] at hs
    exact hs
  have h1 : a r0 1 = 3 := by
    have hs := sum_eq_coeff_P 1
    have hp : PowerSeries.coeff 1 P = 1 := by rw [coeff_P]; simp
    simp [Finset.sum_range_succ, g0, g1, h0, hp] at hs
    linarith
  have h2 : a r0 2 = 5 := by
    have hs := sum_eq_coeff_P 2
    have hp : PowerSeries.coeff 2 P = 0 := by rw [coeff_P]; simp
    simp [Finset.sum_range_succ, g0, g1, g2, h0, h1, hp] at hs
    linarith
  have h3 : a r0 3 = 9 := by
    have hs := sum_eq_coeff_P 3
    have hp : PowerSeries.coeff 3 P = 1 := by rw [coeff_P]; simp
    simp [Finset.sum_range_succ, g0, g1, g2, g3, h0, h1, h2, hp] at hs
    linarith
  have h4 : a r0 4 = 17 := by
    have hs := sum_eq_coeff_P 4
    have hp : PowerSeries.coeff 4 P = 1 := by rw [coeff_P]; simp
    have g4' : PowerSeries.coeff 4 G = 0 := g4 4 (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, g0, g1, g2, g3, g4', h0, h1, h2, h3, hp] at hs
    linarith
  have hrec : ∀ n, 5 ≤ n → n ≤ 11 → a r0 n = 2 * a r0 (n - 1) - a r0 (n - 2) + a r0 (n - 3) := by
    intro n hn5 hn11
    have hr := a_recurrence_ge5 n hn5
    have hzero : ∑ k ∈ Finset.Ico 4 (n + 1), PowerSeries.coeff k G * a r0 (n - k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [g4 k hk.1 (by omega), zero_mul]
    rw [hzero, sub_zero] at hr
    exact hr
  have h5 : a r0 5 = 30 := by rw [hrec 5 (by norm_num) (by norm_num)]; norm_num [h2, h3, h4]
  have h6 : a r0 6 = 52 := by rw [hrec 6 (by norm_num) (by norm_num)]; norm_num [h3, h4, h5]
  have h7 : a r0 7 = 91 := by rw [hrec 7 (by norm_num) (by norm_num)]; norm_num [h4, h5, h6]
  have h8 : a r0 8 = 160 := by rw [hrec 8 (by norm_num) (by norm_num)]; norm_num [h5, h6, h7]
  have h9 : a r0 9 = 281 := by rw [hrec 9 (by norm_num) (by norm_num)]; norm_num [h6, h7, h8]
  have h10 : a r0 10 = 493 := by rw [hrec 10 (by norm_num) (by norm_num)]; norm_num [h7, h8, h9]
  have h11 : a r0 11 = 865 := by rw [hrec 11 (by norm_num) (by norm_num)]; norm_num [h8, h9, h10]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

private lemma sum_Ico_sub_succ (f : ℕ → ℚ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f j - f (j + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma ratio_bounds (n : ℕ) :
    0 < a r0 n ∧
    (1 ≤ n → (3 : ℚ) / 2 * a r0 (n - 1) ≤ a r0 n) ∧
    (2 ≤ n → a r0 n ≤ 2 * a r0 (n - 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn12 : n ≤ 11
    · rcases a_small_values with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
        n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by rw [a0]; norm_num, fun h => by omega, fun h => by omega⟩
      · exact ⟨by rw [a1]; norm_num, fun _ => by rw [a0, a1]; norm_num, fun h => by omega⟩
      · exact ⟨by rw [a2]; norm_num, fun _ => by rw [a1, a2]; norm_num, fun _ => by rw [a1, a2]; norm_num⟩
      · exact ⟨by rw [a3]; norm_num, fun _ => by rw [a2, a3]; norm_num, fun _ => by rw [a2, a3]; norm_num⟩
      · exact ⟨by rw [a4]; norm_num, fun _ => by rw [a3, a4]; norm_num, fun _ => by rw [a3, a4]; norm_num⟩
      · exact ⟨by rw [a5]; norm_num, fun _ => by rw [a4, a5]; norm_num, fun _ => by rw [a4, a5]; norm_num⟩
      · exact ⟨by rw [a6]; norm_num, fun _ => by rw [a5, a6]; norm_num, fun _ => by rw [a5, a6]; norm_num⟩
      · exact ⟨by rw [a7]; norm_num, fun _ => by rw [a6, a7]; norm_num, fun _ => by rw [a6, a7]; norm_num⟩
      · exact ⟨by rw [a8]; norm_num, fun _ => by rw [a7, a8]; norm_num, fun _ => by rw [a7, a8]; norm_num⟩
      · exact ⟨by rw [a9]; norm_num, fun _ => by rw [a8, a9]; norm_num, fun _ => by rw [a8, a9]; norm_num⟩
      · exact ⟨by rw [a10]; norm_num, fun _ => by rw [a9, a10]; norm_num, fun _ => by rw [a9, a10]; norm_num⟩
      · exact ⟨by rw [a11]; norm_num, fun _ => by rw [a10, a11]; norm_num, fun _ => by rw [a10, a11]; norm_num⟩
    · have hn : 12 ≤ n := by omega
      have hpos_m1 : 0 < a r0 (n - 1) := (ih (n - 1) (by omega)).1
      have hlb_m1 : (3 : ℚ) / 2 * a r0 (n - 2) ≤ a r0 (n - 1) :=
        (ih (n - 1) (by omega)).2.1 (by omega)
      have hub_m1 : a r0 (n - 1) ≤ 2 * a r0 (n - 2) :=
        (ih (n - 1) (by omega)).2.2 (by omega)
      have hlb_m2 : (3 : ℚ) / 2 * a r0 (n - 3) ≤ a r0 (n - 2) :=
        (ih (n - 2) (by omega)).2.1 (by omega)
      have hub_m2 : a r0 (n - 2) ≤ 2 * a r0 (n - 3) :=
        (ih (n - 2) (by omega)).2.2 (by omega)
      have hm2_le : a r0 (n - 2) ≤ (2 : ℚ) / 3 * a r0 (n - 1) := by linarith only [hlb_m1]
      have hm2_ge : (1 : ℚ) / 2 * a r0 (n - 1) ≤ a r0 (n - 2) := by linarith only [hub_m1]
      have hm3_ge : (1 : ℚ) / 4 * a r0 (n - 1) ≤ a r0 (n - 3) := by linarith only [hm2_ge, hub_m2]
      have hm3_le : a r0 (n - 3) ≤ (4 : ℚ) / 9 * a r0 (n - 1) := by linarith only [hm2_le, hlb_m2]
      have hiter : ∀ k, 1 ≤ k → k ≤ n → a r0 (n - k) ≤ ((2 : ℚ) / 3) ^ (k - 1) * a r0 (n - 1) := by
        intro k hk1 hkn
        induction k with
        | zero => omega
        | succ k ihk =>
          by_cases hk0 : k = 0
          · subst hk0
            simp
          · have hk1' : 1 ≤ k := by omega
            have hprev := ihk hk1' (by omega)
            have hstep : (3 : ℚ) / 2 * a r0 (n - (k + 1)) ≤ a r0 (n - k) := by
              have hsub : n - (k + 1) = (n - k) - 1 := by omega
              rw [hsub]
              exact (ih (n - k) (by omega)).2.1 (by omega)
            have hstep' : a r0 (n - (k + 1)) ≤ (2 : ℚ) / 3 * a r0 (n - k) := by linarith
            calc
              a r0 (n - (k + 1)) ≤ (2 : ℚ) / 3 * a r0 (n - k) := hstep'
              _ ≤ (2 : ℚ) / 3 * (((2 : ℚ) / 3) ^ (k - 1) * a r0 (n - 1)) :=
                mul_le_mul_of_nonneg_left hprev (by norm_num)
              _ = ((2 : ℚ) / 3) ^ ((k + 1) - 1) * a r0 (n - 1) := by
                have hksub : k + 1 - 1 = (k - 1) + 1 := by omega
                rw [hksub, pow_succ']
                ring
      have htail_abs :
          |∑ k ∈ Finset.Ico 12 (n + 1), PowerSeries.coeff k G * a r0 (n - k)| ≤
            ((2048 : ℚ) / 59049) * a r0 (n - 1) := by
        calc
          |∑ k ∈ Finset.Ico 12 (n + 1), PowerSeries.coeff k G * a r0 (n - k)|
              ≤ ∑ k ∈ Finset.Ico 12 (n + 1), |PowerSeries.coeff k G * a r0 (n - k)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Ico 12 (n + 1), ((2 : ℚ) / 3) ^ (k - 1) * a r0 (n - 1) := by
            apply Finset.sum_le_sum
            intro k hk
            simp only [Finset.mem_Ico] at hk
            have ha_nonneg : 0 ≤ a r0 (n - k) := (ih (n - k) (by omega)).1.le
            have hg1 : |PowerSeries.coeff k G| ≤ 1 := abs_coeff_G_le_one k (by omega)
            rw [abs_mul, abs_of_nonneg ha_nonneg]
            calc
              |PowerSeries.coeff k G| * a r0 (n - k) ≤ 1 * a r0 (n - k) :=
                mul_le_mul_of_nonneg_right hg1 ha_nonneg
              _ = a r0 (n - k) := one_mul _
              _ ≤ ((2 : ℚ) / 3) ^ (k - 1) * a r0 (n - 1) := hiter k (by omega) (by omega)
          _ = (∑ k ∈ Finset.Ico 12 (n + 1), ((2 : ℚ) / 3) ^ (k - 1)) * a r0 (n - 1) := by
            rw [Finset.sum_mul]
          _ = (∑ j ∈ Finset.Ico 11 n, ((2 : ℚ) / 3) ^ j) * a r0 (n - 1) := by
            congr 1
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_Ico] at hk ⊢
              omega
            · intro k1 hk1 k2 hk2 h
              simp only [Finset.mem_Ico] at hk1 hk2
              omega
            · intro j hj
              simp only [Finset.mem_Ico] at hj
              refine ⟨j + 1, ?_, by omega⟩
              simp only [Finset.mem_Ico]
              omega
            · intro k _
              rfl
          _ ≤ ((2048 : ℚ) / 59049) * a r0 (n - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hpos_m1.le
            have hgeom : ∑ j ∈ Finset.Ico 11 n, ((2 : ℚ) / 3) ^ j =
                3 * (((2 : ℚ) / 3) ^ 11 - ((2 : ℚ) / 3) ^ n) := by
              have hmul : (1 - (2 : ℚ) / 3) * ∑ j ∈ Finset.Ico 11 n, ((2 : ℚ) / 3) ^ j =
                  ((2 : ℚ) / 3) ^ 11 - ((2 : ℚ) / 3) ^ n := by
                have hsum : ∑ j ∈ Finset.Ico 11 n, ((2 : ℚ) / 3) ^ j * (1 - (2 : ℚ) / 3) =
                    ∑ j ∈ Finset.Ico 11 n, (((2 : ℚ) / 3) ^ j - ((2 : ℚ) / 3) ^ (j + 1)) := by
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
                rw [mul_comm, Finset.sum_mul, hsum, sum_Ico_sub_succ (fun j => ((2 : ℚ) / 3) ^ j) (by omega)]
              linarith
            rw [hgeom]
            have hpow_nonneg : 0 ≤ ((2 : ℚ) / 3) ^ n := by positivity
            linarith [show (3 : ℚ) * ((2 : ℚ) / 3) ^ 11 = 2048 / 59049 by norm_num]
      rw [abs_le] at htail_abs
      have hrec := a_recurrence_ge12 n hn
      have hlb : (3 : ℚ) / 2 * a r0 (n - 1) ≤ a r0 n := by
        linarith only [hrec, hm2_le, hm3_ge, htail_abs.2, hpos_m1]
      have hub : a r0 n ≤ 2 * a r0 (n - 1) := by
        linarith only [hrec, hm2_ge, hm3_le, htail_abs.1, hpos_m1]
      have hpos : 0 < a r0 n := by linarith only [hlb, hpos_m1]
      exact ⟨hpos, fun _ => hlb, fun _ => hub⟩

end OMA.Solution_oeis_a288235

theorem OMA.solution : type_of% @OMA.S_oeis_a288235.main := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h := OMA.Solution_oeis_a288235.ratio_bounds (n + 1)
  have hpos : 0 < OMA.S_oeis_a288235.a OMA.Solution_oeis_a288235.r0 n :=
    (OMA.Solution_oeis_a288235.ratio_bounds n).1
  have hstep : (3 : ℚ) / 2 * OMA.S_oeis_a288235.a OMA.Solution_oeis_a288235.r0 n ≤
      OMA.S_oeis_a288235.a OMA.Solution_oeis_a288235.r0 (n + 1) := by
    simpa using h.2.1 (by omega)
  change OMA.S_oeis_a288235.a OMA.Solution_oeis_a288235.r0 n <
    OMA.S_oeis_a288235.a OMA.Solution_oeis_a288235.r0 (n + 1)
  linarith
