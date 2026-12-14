import OMAStatements.S_oeis_a292625
import Mathlib

namespace A292625Proof

open OMA.S_oeis_a292625 Filter
open scoped Topology

theorem triangular_succ (n : ℕ) : triangular (n + 1) = triangular n + (n + 1) := by
  unfold triangular
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by decide)]

theorem sum_exponents (n : ℕ) : (∑ i ∈ Finset.range n, (i + 2)) = triangular n + n := by
  induction n with
  | zero => simp [triangular]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, triangular_succ]
    omega

theorem first_abs_lower (n : ℕ) (hn : 0 < n) : (2 : ℝ) ^ triangular n ≤ |row n 0| := by
  have hprod : (2 : ℝ) ^ (triangular n + n) ≤ ∏ i ∈ Finset.range n, base i := by
    rw [← sum_exponents, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod
    · intro i _
      positivity
    · intro i _
      unfold base
      linarith
  let e := triangular n + n - 1
  have he : triangular n + n = e + 1 := by dsimp [e]; omega
  have hbase : (2 : ℝ) ^ triangular n ≤ (2 : ℝ) ^ e :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [e]; omega)
  rw [he, pow_succ] at hprod
  have hmain : (2 : ℝ) ^ triangular n ≤ (∏ i ∈ Finset.range n, base i) - 2 ^ e := by linarith
  have hnon : 0 ≤ (∏ i ∈ Finset.range n, base i) - (2 : ℝ) ^ e :=
    (by positivity : 0 ≤ (2 : ℝ) ^ triangular n).trans hmain
  rw [row, if_pos (rfl : (0 : ℕ) = 0), abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg hnon]
  exact hmain

theorem arsinh_abs_lower (x : ℝ) (hx : 0 < |x|) : Real.log |x| ≤ |Real.arsinh x| := by
  have ha : Real.arsinh |x| = |Real.arsinh x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.arsinh_nonneg_iff.mpr h)]
    · rw [abs_of_nonpos h, Real.arsinh_neg, abs_of_nonpos (Real.arsinh_nonpos_iff.mpr h)]
  rw [← ha, Real.arsinh]
  exact Real.log_le_log hx (le_add_of_nonneg_right (Real.sqrt_nonneg _))

private theorem prod_lower (n : ℕ) :
    (2 : ℝ) ^ (triangular n + n) ≤ ∏ i ∈ Finset.range n, base i := by
  rw [← sum_exponents, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intro i hi
    positivity
  · intro i hi
    simp [base]

private theorem prod_upper (n : ℕ) :
    (∏ i ∈ Finset.range n, base i) ≤ (2 : ℝ) ^ (triangular n + 2*n) := by
  have hexp : ∑ i ∈ Finset.range n, (i + 2 + 1) = triangular n + 2*n := by
    rw [Finset.sum_add_distrib, sum_exponents]
    simp
    omega
  rw [← hexp, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intro i hi
    unfold base
    positivity
  · intro i hi
    have h : (1 : ℝ) ≤ 2 ^ (i + 2) := one_le_pow₀ (by norm_num)
    unfold base
    rw [pow_succ (2 : ℝ) (i + 2)]
    linarith only [h]

private theorem abs_row_upper (n j : ℕ) :
    |row n j| ≤ (2 : ℝ) ^ (triangular n + 3*n) := by
  have prod_nonneg (s : Finset ℕ) : 0 ≤ ∏ i ∈ s, base i :=
    Finset.prod_nonneg fun i hi => by unfold base; positivity
  have hsign (k : ℕ) : |(-1 : ℝ) ^ k| = 1 := by simp
  by_cases hj : j = 0
  · subst j
    simp only [row, ↓reduceIte, abs_mul, hsign, one_mul]
    have hsub : (2 : ℝ) ^ (triangular n + n - 1) ≤ ∏ i ∈ Finset.range n, base i :=
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)).trans (prod_lower n)
    rw [abs_of_nonneg (sub_nonneg.mpr hsub)]
    exact (sub_le_self _ (by positivity)).trans ((prod_upper n).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  · simp only [row, if_neg hj, abs_mul, hsign, one_mul]
    rw [abs_of_nonneg (Finset.sum_nonneg fun s hs => prod_nonneg s)]
    calc
      _ ≤ ∑ s ∈ (Finset.range n).powersetCard (n-j), (2 : ℝ) ^ (triangular n + 2*n) := by
        apply Finset.sum_le_sum
        intro s hs
        have hsub := (Finset.mem_powersetCard.mp hs).1
        refine (Finset.prod_le_prod_of_subset_of_one_le hsub (fun i hi => ?_) (fun i hi hm => ?_)).trans
          (prod_upper n)
        · unfold base
          positivity
        · unfold base
          linarith [show (0 : ℝ) ≤ 2 ^ (i + 2) by positivity]
      _ ≤ (2 : ℝ) ^ (triangular n + 3*n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : ((Finset.range n).powersetCard (n-j)).card ≤ 2^n := by
          have hsub : (Finset.range n).powersetCard (n-j) ⊆ (Finset.range n).powerset :=
            fun s hs => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
          simpa using Finset.card_le_card hsub
        have hc' : (((Finset.range n).powersetCard (n-j)).card : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hc
        refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
        rw [← pow_add]
        rw [show n + (triangular n + 2*n) = triangular n + 3*n by omega]

private theorem arsinh_abs_eq (z : ℝ) : |Real.arsinh z| = Real.arsinh |z| := by
  by_cases h : 0 ≤ z
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arsinh_nonneg_iff.mpr h)]
  · rw [abs_of_nonpos (le_of_not_ge h), Real.arsinh_neg,
      abs_of_nonpos (Real.arsinh_nonpos_iff.mpr (le_of_not_ge h))]

theorem row_height_upper (n j : ℕ) :
    |Real.arsinh (row n j)| ≤ (triangular n + 3*n : ℕ) * Real.log 2 + Real.log 3 := by
  rw [arsinh_abs_eq]
  refine (Real.arsinh_le_arsinh.mpr (abs_row_upper n j)).trans ?_
  let w : ℝ := (2 : ℝ) ^ (triangular n + 3*n)
  have hw : 1 ≤ w := one_le_pow₀ (by norm_num)
  have hs : Real.sqrt (1 + w^2) ≤ 2*w := by
    rw [Real.sqrt_le_left (by positivity : 0 ≤ 2*w)]
    nlinarith [sq_nonneg (w-1)]
  change Real.arsinh w ≤ _
  unfold Real.arsinh
  have hl := Real.log_le_log (show 0 < w + Real.sqrt (1+w^2) by positivity)
    (show w + Real.sqrt (1+w^2) ≤ 3*w by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  simpa [w, Real.log_pow, add_comm, add_left_comm, add_assoc] using hl

private theorem second_abs_lower (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℝ) ^ (triangular n - 1) ≤ |row n 1| := by
  simp only [row, one_ne_zero, ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  have hpos (s : Finset ℕ) : 0 ≤ ∏ i ∈ s, base i :=
    Finset.prod_nonneg fun i hi => by unfold base; positivity
  rw [abs_of_nonneg (Finset.sum_nonneg fun s hs => hpos s)]
  have hmem : Finset.range (n-1) ∈ (Finset.range n).powersetCard (n-1) := by
    simp [Finset.range_mono (Nat.sub_le n 1)]
  have hterm := Finset.single_le_sum (f := fun s : Finset ℕ => ∏ i ∈ s, base i)
    (fun s hs => hpos s) hmem
  have htr : triangular (n-1) + (n-1) = triangular n - 1 := by
    have hh := triangular_succ (n-1)
    rw [show n - 1 + 1 = n by omega] at hh
    omega
  rw [← htr]
  exact (prod_lower (n-1)).trans hterm


open Filter Set
open scoped Topology

private theorem triangular_real (n : ℕ) :
    (triangular n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => norm_num [triangular]
  | succ n ih =>
    rw [triangular_succ, Nat.cast_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem triangular_mono : Monotone triangular := by
  apply monotone_nat_of_le_succ
  intro n
  rw [triangular_succ]
  omega

private theorem ratio_vanishes :
    Tendsto (fun m : ℕ => (m : ℝ) / triangular m) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have h := (tendsto_inv_atTop_zero.comp ht).const_mul (2 : ℝ)
  have h' : Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [triangular_real]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

private theorem reciprocal_vanishes :
    Tendsto (fun m : ℕ => (1 : ℝ) / triangular m) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ ratio_vanishes
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)

private theorem triangular_diff (n : ℕ) (hn : 1 ≤ n) :
    (triangular n : ℝ) = (triangular (n - 1) : ℝ) + n := by
  have h := triangular_succ (n-1)
  rw [show n - 1 + 1 = n by omega] at h
  exact_mod_cast h

private lemma point_x_range (m n j : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (hj : j < n) :
    0 ≤ (point m n j).1 ∧ (point m n j).1 ≤ 1 := by
  have hT : 0 < (triangular m : ℝ) := by
    rw [triangular_real]
    have hm : 0 < (m : ℝ) := by exact_mod_cast hn.trans hnm
    positivity
  change 0 ≤ ((triangular (n - 1) : ℝ) + j + 1) / triangular m ∧
    ((triangular (n - 1) : ℝ) + j + 1) / triangular m ≤ 1
  constructor
  · positivity
  · apply (div_le_one hT).2
    have hTn : (triangular n : ℝ) ≤ triangular m := by exact_mod_cast triangular_mono hnm
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j+1 ≤ n by omega)
    linarith only [triangular_diff n hn, hTn, hj']

private lemma point_upper (m n j : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    |(point m n j).2| ≤ Real.log 2 * (point m n j).1 +
      (4 * Real.log 2) * ((m : ℝ) / triangular m) + Real.log 3 * (1 / triangular m) := by
  have hT : 0 < (triangular m : ℝ) := by
    rw [triangular_real]
    have hm : 0 < (m : ℝ) := by exact_mod_cast hn.trans hnm
    positivity
  have hL := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hj : (0 : ℝ) ≤ j := by positivity
  unfold point
  dsimp only
  rw [abs_div, abs_of_pos hT]
  calc
    _ ≤ ((triangular n + 3*n : ℕ) * Real.log 2 + Real.log 3) / triangular m :=
      div_le_div_of_nonneg_right (row_height_upper n j) hT.le
    _ ≤ _ := by
      apply (div_le_iff₀ hT).2
      field_simp
      push_cast
      nlinarith only [triangular_diff n hn, mul_nonneg hL.le hj,
        mul_nonneg hL.le (sub_nonneg.mpr hn'), hL]

private lemma corner_abs_lower (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ 1) :
    ((triangular n : ℝ) - 1) * Real.log 2 ≤ |Real.arsinh (row n j)| := by
  have he : (2 : ℝ) ^ (triangular n - 1) ≤ |row n j| := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)).trans
        (first_abs_lower n (by omega))
    · exact second_abs_lower n hn
  have hlt : 0 < |row n j| := (by positivity : 0 < (2 : ℝ) ^ (triangular n - 1)).trans_le he
  have hlog := (Real.log_le_log (by positivity) he).trans (arsinh_abs_lower _ hlt)
  have h1 : 1 ≤ triangular n := by
    have h := triangular_mono (show 1 ≤ n by omega)
    simpa [triangular] using h
  rwa [Real.log_pow, Nat.cast_sub h1, Nat.cast_one] at hlog


private theorem gap_zero :
    Tendsto (fun m : ℕ => (4 * Real.log 2) * ((m : ℝ) / triangular m) +
      Real.log 3 * (1 / triangular m)) atTop (𝓝 0) := by
  simpa only [mul_zero, add_zero] using
    (ratio_vanishes.const_mul (4 * Real.log 2)).add (reciprocal_vanishes.const_mul (Real.log 3))

private theorem point_x_corner (k : ℕ → ℕ) (hk : ∀ᶠ m in atTop, k m ≤ 1) :
    Tendsto (fun m => (point m m (k m)).1) atTop (𝓝 1) := by
  have hlo : Tendsto (fun m : ℕ => 1 - (m : ℝ) / triangular m) atTop (𝓝 1) :=
    by simpa only [sub_zero] using tendsto_const_nhds.sub ratio_vanishes
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hT : 0 < (triangular m : ℝ) := by
      rw [triangular_real]
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      positivity
    change 1 - (m : ℝ) / triangular m ≤ ((triangular (m - 1) : ℝ) + k m + 1) / triangular m
    rw [sub_div' (by positivity : (triangular m : ℝ) ≠ 0)]
    apply (div_le_div_iff_of_pos_right hT).2
    linarith only [triangular_diff m (by omega), Nat.cast_nonneg (α := ℝ) (k m)]
  · filter_upwards [hk, eventually_ge_atTop 2] with m hm h2
    exact (point_x_range m m _ (by omega) le_rfl (by omega)).2

private theorem point_y_corner_abs (k : ℕ → ℕ) (hk : ∀ᶠ m in atTop, k m ≤ 1) :
    Tendsto (fun m => |(point m m (k m)).2|) atTop (𝓝 (Real.log 2)) := by
  have hlo : Tendsto (fun m : ℕ => Real.log 2 - Real.log 2 * (1 / triangular m))
      atTop (𝓝 (Real.log 2)) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := Real.log 2)).sub (reciprocal_vanishes.const_mul (Real.log 2))
  have hhi : Tendsto (fun m : ℕ => Real.log 2 + ((4 * Real.log 2) * ((m : ℝ) / triangular m) +
      Real.log 3 * (1 / triangular m))) atTop (𝓝 (Real.log 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := Real.log 2)).add gap_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hk, eventually_ge_atTop 2] with m hm h2
    have hT : 0 < (triangular m : ℝ) := by
      rw [triangular_real]
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      positivity
    change Real.log 2 - Real.log 2 * (1 / triangular m) ≤
      |Real.arsinh (row m (k m)) / triangular m|
    rw [abs_div, abs_of_pos hT]
    apply (le_div_iff₀ hT).mpr
    field_simp
    linarith only [corner_abs_lower m (k m) h2 hm]
  · filter_upwards [hk, eventually_ge_atTop 2] with m hm h2
    have hx := (point_x_range m m _ (by omega) le_rfl (by omega : k m < m)).2
    have hL := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    linarith only [point_upper m m (k m) (by omega) le_rfl,
      mul_le_mul_of_nonneg_left hx hL.le]

private theorem rows_opposite (m : ℕ) :
    row m 0 * row m 1 ≤ 0 := by
  have hsub : (2 : ℝ) ^ (triangular m + m - 1) ≤ ∏ i ∈ Finset.range m, base i :=
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)).trans (prod_lower m)
  have hsum : 0 ≤ ∑ s ∈ (Finset.range m).powersetCard (m-1), ∏ i ∈ s, base i :=
    Finset.sum_nonneg fun s hs => Finset.prod_nonneg fun i hi => by unfold base; positivity
  simp only [row, ↓reduceIte, one_ne_zero]
  have hs : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1 + 1) = -1 := by
    rw [← pow_add, show m + 1 + (m + 1 + 1) = 2*(m+1)+1 by omega, pow_succ, pow_mul]
    norm_num
  calc
    _ = (((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1 + 1)) *
      ((∏ i ∈ Finset.range m, base i) - 2 ^ (triangular m + m - 1))) *
      (∑ s ∈ (Finset.range m).powersetCard (m-1), ∏ i ∈ s, base i) := by ring
    _ ≤ 0 := by rw [hs]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum


private noncomputable def signedColumn (positive : Bool) (m : ℕ) : ℕ :=
  if (0 ≤ row m 0) = (positive = true) then 0 else 1

private theorem signedColumn_le (positive : Bool) (m : ℕ) : signedColumn positive m ≤ 1 := by
  unfold signedColumn
  split <;> omega

private theorem row_sign (m : ℕ) (hm : 0 < m) :
    0 ≤ row m (signedColumn true m) ∧ row m (signedColumn false m) ≤ 0 := by
  have hne : row m 0 ≠ 0 := by
    intro he
    have hl := first_abs_lower m hm
    rw [he, abs_zero] at hl
    exact (not_le_of_gt (by positivity : (0 : ℝ) < 2 ^ triangular m)) hl
  have hp := rows_opposite m
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : 0 ≤ row m 1 := by
      by_contra! hn
      exact (not_le_of_gt (mul_pos_of_neg_of_neg h hn)) hp
    simp [signedColumn, not_le.mpr h, h.le, h']
  · have h' : row m 1 ≤ 0 := by
      by_contra! hn
      exact (not_le_of_gt (mul_pos h hn)) hp
    simp [signedColumn, h.le, h']

private theorem signed_corner_tendsto (positive : Bool) :
    Tendsto (fun m : ℕ => point m m (signedColumn positive m)) atTop
      (𝓝 (1, if positive then Real.log 2 else -Real.log 2)) := by
  have hk : ∀ᶠ m : ℕ in atTop, signedColumn positive m ≤ 1 :=
    Eventually.of_forall (signedColumn_le positive)
  apply (Prod.tendsto_iff _ _).2
  refine ⟨point_x_corner _ hk, ?_⟩
  have h := point_y_corner_abs _ hk
  cases positive
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply h.neg.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hy : (point m m (signedColumn false m)).2 ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (Real.arsinh_nonpos_iff.mpr (row_sign m hm).2) (by positivity)
    simp [abs_of_nonpos hy]
  · simp only [↓reduceIte]
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hy : 0 ≤ (point m m (signedColumn true m)).2 := by
      exact div_nonneg (Real.arsinh_nonneg_iff.mpr (row_sign m hm).1) (by positivity)
    simp [abs_of_nonneg hy]

private theorem origin_tendsto :
    Tendsto (fun m : ℕ => point m 1 0) atTop (𝓝 (0,0)) := by
  apply (Prod.tendsto_iff _ _).2
  exact ⟨by simpa [point, triangular] using reciprocal_vanishes,
    by
      simpa [point, div_eq_mul_inv, triangular, mul_assoc] using
        reciprocal_vanishes.const_mul (Real.arsinh (row 1 0))⟩

/-- Any closed Hausdorff limit of these clouds lies inside a triangle and contains its corners. -/
theorem limit_support {S : Set (ℝ × ℝ)} (hclosed : IsClosed S)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      (∀ p ∈ cloud m, ∃ q ∈ S, dist p q < ε) ∧
      (∀ q ∈ S, ∃ p ∈ cloud m, dist q p < ε)) :
    (∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ |p.2| ≤ Real.log 2 * p.1) ∧
      (0,0) ∈ S ∧ (1,Real.log 2) ∈ S ∧ (1,-Real.log 2) ∈ S := by
  have corner (f : ℕ → ℝ × ℝ) (v : ℝ × ℝ) (hc : Tendsto f atTop (𝓝 v))
      (hf : ∀ᶠ m : ℕ in atTop, f m ∈ cloud m) : v ∈ S := by
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hnear : ∀ᶠ m : ℕ in atTop, dist (f m) v < ε/2 :=
      hc (Metric.ball_mem_nhds v (half_pos hε))
    obtain ⟨m, hfm, hnear', hto, _⟩ := (hf.and (hnear.and (h (ε/2) (half_pos hε)))).exists
    obtain ⟨q, hq, hqnear⟩ := hto _ hfm
    refine ⟨q, hq, ?_⟩
    have ht := dist_triangle v (f m) q
    rw [dist_comm v (f m)] at ht
    linarith
  have signed_cloud (positive : Bool) : ∀ᶠ m : ℕ in atTop, point m m (signedColumn positive m) ∈ cloud m := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact ⟨m, signedColumn positive m, by omega, le_rfl,
      lt_of_le_of_lt (signedColumn_le _ _) (by omega), rfl⟩
  refine ⟨?_, corner _ _ origin_tendsto ?_, corner _ _ (signed_corner_tendsto true) (signed_cloud true),
    corner _ _ (signed_corner_tendsto false) (signed_cloud false)⟩
  · intro q hq
    have approx (ε : ℝ) (hε : 0 < ε) :
        ∃ p : ℝ × ℝ, |q.1-p.1| < ε ∧ |q.2-p.2| < ε ∧
          0 ≤ p.1 ∧ p.1 ≤ 1 ∧ |p.2| ≤ Real.log 2 * p.1 + ε := by
      have hgap : ∀ᶠ m : ℕ in atTop, (4 * Real.log 2) * ((m : ℝ) / triangular m) + Real.log 3 * (1 / triangular m) < ε := gap_zero (Iio_mem_nhds hε)
      obtain ⟨m, hm, _, happ⟩ := (hgap.and (h ε hε)).exists
      obtain ⟨p, ⟨n,j,hn,hnm,hj,rfl⟩, hp⟩ := happ q hq
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
      have hrange := point_x_range m n j hn hnm hj
      have hup := point_upper m n j hn hnm
      exact ⟨_, hp.1, hp.2, hrange.1, hrange.2, by linarith [show _ < ε from hm]⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra! hn
      obtain ⟨p,hx,hy,hp,_,_⟩ := approx (-q.1) (by linarith)
      linarith [(abs_lt.mp hx).1]
    · by_contra! hn
      obtain ⟨p,hx,hy,_,hp,_⟩ := approx (q.1-1) (by linarith)
      linarith [(abs_lt.mp hx).2]
    · by_contra! hn
      let L := Real.log 2
      have hL : 0 < L := Real.log_pos (by norm_num)
      let ε := (|q.2| - L*q.1)/(L+2)
      have he : 0 < ε := div_pos (by linarith) (by positivity)
      have heq : ε * (L+2) = |q.2| - L*q.1 := by
        dsimp [ε]
        field_simp
      obtain ⟨p,hx,hy,_,_,hp⟩ := approx ε he
      have hxp : p.1 < q.1 + ε := by linarith [(abs_lt.mp hx).1]
      have hyq := abs_add_le (q.2 - p.2) p.2
      rw [sub_add_cancel] at hyq
      have hax := mul_lt_mul_of_pos_left hxp hL
      change |p.2| ≤ L*p.1+ε at hp
      linarith only [hyq, hy, hp, hax, heq]
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact ⟨1,0,le_rfl,hm,by decide,rfl⟩

def triangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ |p.2| ≤ Real.log 2 * p.1}

private theorem radius_eq (c u p : ℝ × ℝ) (hu : u.1^2 + u.2^2 = 1) :
    axisX c u p ^ 2 + axisY c u p ^ 2 = (p.1-c.1)^2 + (p.2-c.2)^2 := by
  unfold axisX axisY
  linear_combination ((p.1-c.1)^2 + (p.2-c.2)^2) * hu

private theorem vertex_max (a b : ℝ) (p : ℝ × ℝ) (hp : p ∈ triangle) :
    ∃ v ∈ ({(0,0), (1, Real.log 2), (1, -Real.log 2)} : Finset (ℝ × ℝ)),
      a*p.1 + b*p.2 ≤ a*v.1 + b*v.2 := by
  obtain ⟨hx0,hx1,hy⟩ := hp
  have hh : a*p.1 + b*p.2 ≤ (a+|b| *Real.log 2)*p.1 := by
    have hm : b*p.2 ≤ |b| * (Real.log 2*p.1) := (le_abs_self (b*p.2)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg b))
    linarith only [hm]
  by_cases h : a+|b| *Real.log 2 < 0
  · exact ⟨(0,0), by simp, by simpa using hh.trans (mul_nonpos_of_nonpos_of_nonneg h.le hx0)⟩
  have hm := hh.trans (mul_le_mul_of_nonneg_left hx1 (le_of_not_gt h))
  rw [mul_one] at hm
  by_cases hb : 0 ≤ b
  · exact ⟨(1,Real.log 2), by simp, by simpa [abs_of_nonneg hb] using hm⟩
  · exact ⟨(1,-Real.log 2), by simp, by simpa [abs_of_neg (lt_of_not_ge hb)] using hm⟩

private theorem disk_support_eq (c p v : ℝ × ℝ)
    (hd : (v.1-c.1)^2+(v.2-c.2)^2 ≤ (p.1-c.1)^2+(p.2-c.2)^2)
    (hs : (p.1-c.1)*p.1+(p.2-c.2)*p.2 ≤ (p.1-c.1)*v.1+(p.2-c.2)*v.2) :
    p = v := by
  have h : (p.1-v.1)^2 + (p.2-v.2)^2 ≤ 0 := by nlinarith only [hd,hs]
  have hx : (p.1-v.1)^2 = 0 := by nlinarith only [h,sq_nonneg (p.1-v.1),sq_nonneg (p.2-v.2)]
  have hy : (p.2-v.2)^2 = 0 := by nlinarith only [h,sq_nonneg (p.1-v.1),sq_nonneg (p.2-v.2)]
  exact Prod.ext (by nlinarith only [hx]) (by nlinarith only [hy])

theorem no_sector_triangle (c u : ℝ × ℝ) (r : ℝ) (hu : u.1^2+u.2^2=1) (hr : 0<r)
    (hsub : sector c u r ⊆ triangle)
    (hzero : (0,0) ∈ sector c u r) (hup : (1, Real.log 2) ∈ sector c u r)
    (hdown : (1,-Real.log 2) ∈ sector c u r) : False := by
  classical
  let V : Finset (ℝ × ℝ) := {(0,0),(1,Real.log 2),(1,-Real.log 2)}
  let slope := fun p : ℝ × ℝ => axisY c u p / axisX c u p
  have ha : 0 < Real.tan (Real.pi/9) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨t,ht,avoid⟩ := (Set.Ioo_infinite ha).exists_notMem_finset (V.image slope)
  let x := r / Real.sqrt (1+t^2)
  have hroot : 0 < Real.sqrt (1+t^2) := Real.sqrt_pos.mpr (by positivity)
  have hx : 0 < x := div_pos hr hroot
  have circle : x^2 + (t*x)^2 = r^2 := by
    dsimp [x]
    field_simp
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)]
  let p : ℝ × ℝ := (c.1 + u.1*x - u.2*(t*x), c.2 + u.2*x + u.1*(t*x))
  have hX : axisX c u p = x := by
    dsimp [axisX,p]
    linear_combination x * hu
  have hY : axisY c u p = t*x := by
    dsimp [axisY,p]
    linear_combination (t*x) * hu
  have hp : p ∈ sector c u r := by
    change 0 ≤ axisX c u p ∧ |axisY c u p| ≤ Real.tan (Real.pi/9) * axisX c u p ∧ axisX c u p ^ 2 + axisY c u p ^ 2 ≤ r^2
    rw [hX,hY,abs_of_nonneg (mul_nonneg ht.1.le hx.le)]
    exact ⟨hx.le, mul_le_mul_of_nonneg_right ht.2.le hx.le,circle.le⟩
  obtain ⟨v,hv,hm⟩ := vertex_max (p.1-c.1) (p.2-c.2) p (hsub hp)
  have hsv : v ∈ sector c u r := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hzero
    · exact hup
    · exact hdown
  have hd := hsv.2.2
  rw [radius_eq c u v hu, ← circle, ← hY, ← hX, radius_eq c u p hu] at hd
  have hpv := disk_support_eq c p v hd hm
  apply avoid
  exact Finset.mem_image.mpr ⟨v,hv,by rw [← hpv]; dsimp [slope]; rw [hY,hX]; field_simp⟩

private theorem sector_isClosed (c u : ℝ × ℝ) (r : ℝ) : IsClosed (sector c u r) := by
  have hx : Continuous (axisX c u) := by unfold axisX; fun_prop
  have hy : Continuous (axisY c u) := by unfold axisY; fun_prop
  change IsClosed ({p | (0 : ℝ) ≤ axisX c u p} ∩
    ({p | |axisY c u p| ≤ Real.tan (Real.pi / 9) * axisX c u p} ∩
      {p | axisX c u p ^ 2 + axisY c u p ^ 2 ≤ r ^ 2}))
  exact (isClosed_le continuous_const hx).inter
    ((isClosed_le (continuous_abs.comp hy) (continuous_const.mul hx)).inter
      (isClosed_le ((hx.pow 2).add (hy.pow 2)) continuous_const))

theorem result : ¬ (type_of% @OMA.S_oeis_a292625.main) := by
  rintro ⟨c, u, r, hu, hr, h⟩
  obtain ⟨hsub, hzero, hup, hdown⟩ := limit_support (sector_isClosed c u r) h
  exact no_sector_triangle c u r hu hr (by intro p hp; exact hsub p hp) hzero hup hdown

end A292625Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a292625.main) := A292625Proof.result
