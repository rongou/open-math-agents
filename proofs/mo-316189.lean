import OMAStatements.S_mo_316189
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Set
open scoped Topology BigOperators
open OMA.S_mo_316189

noncomputable section

private theorem exp_regular_series (u : ℝ) :
    HasSum (fun k : ℕ => u ^ k / (k.factorial : ℝ)) (Real.exp u) := by
  simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp u

private theorem moment_summable (a : ℕ → ℝ) (M : ℝ) (h : ∀ k, |a k| ≤ M) (u : ℝ) :
    Summable (fun k : ℕ => a k * (u ^ k / (k.factorial : ℝ))) := by
  refine ((exp_regular_series |u|).summable.mul_left M).of_norm_bounded ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow]
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact mul_le_mul_of_nonneg_right (h k) (by positivity)

private theorem moment_zero (a : ℕ → ℝ) : momentSeries a 0 = a 0 := by
  unfold momentSeries
  have h : (fun k : ℕ => a k * ((0 : ℝ) ^ k / (k.factorial : ℝ))) =
      fun k : ℕ => if k = 0 then a 0 else 0 := by
    funext k
    cases k <;> simp
  rw [h, (hasSum_ite_eq 0 (a 0)).tsum_eq]

private theorem shifted_term_bound (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ k, |a k| ≤ M) (u : ℝ) (k : ℕ) :
    ‖a (k + 2) * (u ^ (k + 2) / (Nat.factorial (k + 2) : ℝ))‖ ≤
      (M * |u| ^ 2) * (|u| ^ k / (k.factorial : ℝ)) := by
  have hFact : (k.factorial : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow]
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  calc
    _ ≤ M * (|u| ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) :=
      mul_le_mul_of_nonneg_right (h (k + 2)) (by positivity)
    _ ≤ M * (|u| ^ (k + 2) / (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hFact) hM
    _ = _ := by rw [pow_add]; ring

private theorem moment_remainder (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ k, |a k| ≤ M) (u : ℝ) :
    |momentSeries a u - a 0 - u * a 1| ≤ M * |u| ^ 2 * Real.exp |u| := by
  let f (k : ℕ) := a k * (u ^ k / (k.factorial : ℝ))
  have hF : Summable f := moment_summable a M h u
  have hSplit := hF.sum_add_tsum_nat_add 2
  change (∑ k ∈ Finset.range 2, f k) + (∑' k : ℕ, f (k + 2)) = momentSeries a u at hSplit
  have hSmall : (∑ k ∈ Finset.range 2, f k) = a 0 + u * a 1 := by
    norm_num [f, Finset.sum_range_succ]
    ring
  rw [hSmall] at hSplit
  have hSub : momentSeries a u - a 0 - u * a 1 = ∑' k : ℕ, f (k + 2) := by
    linarith
  rw [hSub, ← Real.norm_eq_abs]
  have hBound (k : ℕ) := shifted_term_bound a M hM h u k
  have hB := (exp_regular_series |u|).mul_left (M * |u| ^ 2)
  have hAbs : Summable (fun k : ℕ => ‖f (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound hB.summable
  exact (norm_tsum_le_tsum_norm hAbs).trans ((Summable.tsum_le_tsum hBound hAbs hB.summable).trans_eq hB.tsum_eq)

private theorem moment_derivative (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ k, |a k| ≤ M) :
    HasDerivAt (momentSeries a) (a 1) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, moment_zero]
  apply Asymptotics.isLittleO_iff.2
  intro ε hε
  have hLim : Tendsto (fun u : ℝ => M * |u| * Real.exp |u|) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => M * |u| * Real.exp |u|) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  filter_upwards [hLim.eventually (Iio_mem_nhds hε)] with u hu
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs]
  calc
    _ ≤ M * |u| ^ 2 * Real.exp |u| := moment_remainder a M hM h u
    _ = (M * |u| * Real.exp |u|) * |u| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu.le (abs_nonneg _)

private theorem poisson_generator (rate : ℝ) (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ k, |a k| ≤ M) :
    HasDerivAt (poissonized rate a) (rate * (a 1 - a 0)) 0 := by
  have hLin : HasDerivAt (fun t : ℝ => rate * t) rate 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul rate
  have hSeries : HasDerivAt (momentSeries a) (a 1) (rate * 0) := by
    simpa only [mul_zero] using moment_derivative a M hM h
  have hComp := hSeries.comp 0 hLin
  have hMinus : HasDerivAt (fun t : ℝ => -rate * t) (-rate) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-rate)
  have hProduct := hMinus.exp.mul hComp
  have hCoefficient :
      Real.exp (-rate * 0) * (-rate) * (momentSeries a ∘ fun t => rate * t) 0 +
        Real.exp (-rate * 0) * (a 1 * rate) =
      rate * (a 1 - a 0) := by
    simp only [Function.comp_apply, mul_zero, Real.exp_zero, one_mul, moment_zero]
    ring
  change HasDerivAt (poissonized rate a) _ 0 at hProduct
  rwa [hCoefficient] at hProduct

private theorem kernel_bound {A : Type*} [Fintype A]
    (P : A → A → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hRow : ∀ x, ∑ y : A, P x y = 1)
    (f : A → ℝ) (M : ℝ) (hF : ∀ x, |f x| ≤ M) (x : A) :
    |kernelExpectation P f x| ≤ M := by
  unfold kernelExpectation
  calc
    _ ≤ ∑ y : A, |P x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : A, P x y * M := by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_of_nonneg (hP x y)]
      exact mul_le_mul_of_nonneg_left (hF y) (hP x y)
    _ = M := by rw [← Finset.sum_mul, hRow x, one_mul]

private theorem iterated_bound {A : Type*} [Fintype A]
    (P : A → A → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hRow : ∀ x, ∑ y : A, P x y = 1)
    (f : A → ℝ) (M : ℝ) (hF : ∀ x, |f x| ≤ M) :
    ∀ (k : ℕ) (x : A), |iteratedExpectation P f k x| ≤ M := by
  intro k
  induction k with
  | zero => exact hF
  | succ k ih => exact kernel_bound P hP hRow _ M ih

private theorem finite_kernel_generator {A : Type*} [Fintype A]
    (P : A → A → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hRow : ∀ x, ∑ y : A, P x y = 1)
    (f : A → ℝ) (M : ℝ) (hM : 0 ≤ M) (hF : ∀ x, |f x| ≤ M)
    (x : A) (rate : ℝ) :
    HasDerivAt (poissonized rate (fun k => iteratedExpectation P f k x))
      (rate * (kernelExpectation P f x - f x)) 0 :=
  poisson_generator rate _ M hM (fun k => iterated_bound P hP hRow f M hF k x)

private theorem fraction_unit (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ fraction n t ∧ fraction n t < 1 := by
  unfold fraction gridIndex
  have hp : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht
  exact ⟨sub_nonneg.mpr (Nat.floor_le hp), Nat.self_sub_floor_lt_one _⟩

private theorem clock_knots (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (k : ℕ) :
    interpolatedClock n S ((k : ℝ) / n) = S k / n := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hArg : (n : ℝ) * ((k : ℝ) / n) = k := by field_simp
  have hK : gridIndex n ((k : ℝ) / n) = k := by simp [gridIndex, hArg]
  simp [interpolatedClock, fraction, hK, hArg]

private theorem clock_alignment (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (hS : StrictMono S)
    (t : ℝ) (ht : 0 ≤ t) :
    S (gridIndex n t) / n ≤ interpolatedClock n S t ∧
      interpolatedClock n S t < S (gridIndex n t + 1) / n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hF := fraction_unit n t ht
  let v := S (gridIndex n t) / (n : ℝ)
  let w := S (gridIndex n t + 1) / (n : ℝ)
  have hVW : v < w := div_lt_div_of_pos_right (hS (Nat.lt_succ_self _)) hN
  change v ≤ (1 - fraction n t) * v + fraction n t * w ∧
    (1 - fraction n t) * v + fraction n t * w < w
  constructor
  · nlinarith [mul_nonneg hF.1 (sub_nonneg.mpr hVW.le)]
  · nlinarith [mul_pos (sub_pos.mpr hF.2) (sub_pos.mpr hVW)]

private theorem clock_strict (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (hS : StrictMono S) :
    StrictMonoOn (interpolatedClock n S) (Ici 0) := by
  intro t ht u hu huT
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hMul := mul_lt_mul_of_pos_left huT hN
  have hK : gridIndex n t ≤ gridIndex n u := Nat.floor_mono hMul.le
  rcases hK.eq_or_lt with hK | hK
  · have hFrac : fraction n t < fraction n u := by
      unfold fraction
      rw [hK]
      exact sub_lt_sub_right hMul _
    have hPos : 0 < S (gridIndex n u + 1) / (n : ℝ) - S (gridIndex n u) / (n : ℝ) :=
      sub_pos.mpr (div_lt_div_of_pos_right (hS (Nat.lt_succ_self _)) hN)
    unfold interpolatedClock
    rw [hK]
    nlinarith [mul_pos (sub_pos.mpr hFrac) hPos]
  · apply (clock_alignment n hn S hS t ht).2.trans_le
    exact (div_le_div_of_nonneg_right (hS.monotone (Nat.succ_le_of_lt hK)) hN.le).trans
      (clock_alignment n hn S hS u hu).1

private theorem exact_reindexing {A : Type*} (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (hS : StrictMono S)
    (path : ℕ → A) (count : ℝ → ℕ)
    (hCount : ∀ u k, S k / n ≤ u → u < S (k + 1) / n → count u = k)
    (t : ℝ) (ht : 0 ≤ t) :
    path (count (interpolatedClock n S t)) = path (gridIndex n t) := by
  have h := clock_alignment n hn S hS t ht
  rw [hCount _ _ h.1 h.2]

private theorem clock_error_from_knots (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    |interpolatedClock n S t - t| ≤
      max (|S (gridIndex n t) - (gridIndex n t : ℝ)| / (n : ℝ))
        (|S (gridIndex n t + 1) - ((gridIndex n t : ℝ) + 1)| / (n : ℝ)) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hF := fraction_unit n t ht
  let f := fraction n t
  let k := gridIndex n t
  have hGrid : t = (1 - f) * ((k : ℝ) / n) + f * (((k : ℝ) + 1) / n) := by
    unfold f k fraction
    field_simp [hN.ne']
    ring
  let d₀ := (S k - (k : ℝ)) / (n : ℝ)
  let d₁ := (S (k + 1) - ((k : ℝ) + 1)) / (n : ℝ)
  have hEq : interpolatedClock n S t - t = (1 - f) * d₀ + f * d₁ := by
    change (1 - f) * (S k / n) + f * (S (k + 1) / n) - t = _
    rw [hGrid]
    unfold d₀ d₁
    ring
  rw [hEq]
  change |(1 - f) * d₀ + f * d₁| ≤ max (|S k - (k : ℝ)| / n) (|S (k + 1) - ((k : ℝ) + 1)| / n)
  have hF0 : 0 ≤ f := hF.1
  have hF1 : 0 ≤ 1 - f := sub_nonneg.mpr hF.2.le
  rw [← abs_of_pos hN, ← abs_div, ← abs_div]
  change |(1 - f) * d₀ + f * d₁| ≤ max |d₀| |d₁|
  calc
    _ ≤ |(1 - f) * d₀| + |f * d₁| := abs_add_le _ _
    _ = (1 - f) * |d₀| + f * |d₁| := by rw [abs_mul, abs_mul, abs_of_nonneg hF0, abs_of_nonneg hF1]
    _ ≤ (1 - f) * max |d₀| |d₁| + f * max |d₀| |d₁| := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hF1) (mul_le_mul_of_nonneg_left (le_max_right _ _) hF0)
    _ = _ := by ring

private theorem uniform_knot_error (S : ℕ → ℝ)
    (hS : Tendsto (fun k : ℕ => S k / (k : ℝ)) atTop (𝓝 1)) (T : ℝ) (hT : 0 ≤ T)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ k : ℕ, (k : ℝ) ≤ (n : ℝ) * (T + 1) →
      |S k - (k : ℝ)| / (n : ℝ) ≤ ε := by
  let δ := ε / (T + 1)
  have hT1 : 0 < T + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hT1
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hS.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ))
  let L := max 1 K
  let B : ℝ := ∑ j ∈ Finset.range L, |S j - (j : ℝ)|
  obtain ⟨N, hN⟩ := exists_nat_gt (B / ε)
  refine ⟨max 1 N, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  intro n hn k hk
  have hNpos : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hn)
  by_cases hTail : L ≤ k
  · have hk0 : (0 : ℝ) < k := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 K).trans hTail)
    have hc := hK k ((le_max_right 1 K).trans hTail)
    have hc' : |S k / (k : ℝ) - 1| ≤ δ := by
      exact (show |S k / (k : ℝ) - 1| < δ by simpa only [Metric.mem_ball, Real.dist_eq] using hc).le
    have hScale : |S k - (k : ℝ)| = |S k / (k : ℝ) - 1| * (k : ℝ) := by
      have hFactor : S k - (k : ℝ) = (S k / (k : ℝ) - 1) * k := by
        field_simp [hk0.ne']
      calc
        _ = |(S k / (k : ℝ) - 1) * k| := congrArg abs hFactor
        _ = _ := by rw [abs_mul, abs_of_pos hk0]
    have hRatio : (k : ℝ) / n ≤ T + 1 := by
      apply (div_le_iff₀ hNpos).2
      simpa only [mul_comm] using hk
    calc
      _ = |S k / (k : ℝ) - 1| * ((k : ℝ) / n) := by rw [hScale, mul_div_assoc]
      _ ≤ δ * (T + 1) := mul_le_mul hc' hRatio (by positivity) hδ.le
      _ = ε := div_mul_cancel₀ _ hT1.ne'
  · have hkL : k ∈ Finset.range L := Finset.mem_range.2 (lt_of_not_ge hTail)
    have hb : |S k - (k : ℝ)| ≤ B :=
      Finset.single_le_sum (fun j _ => abs_nonneg (S j - (j : ℝ))) hkL
    have hNext : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
    have hPred := (div_lt_iff₀ hε).1 (hN.trans_le hNext)
    apply (div_le_iff₀ hNpos).2
    exact hb.trans (by linarith)

private theorem clock_uniform_on_compact (S : ℕ → ℝ)
    (hS : Tendsto (fun k : ℕ => S k / (k : ℝ)) atTop (𝓝 1)) (T : ℝ) (hT : 0 ≤ T)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      |interpolatedClock n S t - t| ≤ ε := by
  obtain ⟨N, hN, hKnot⟩ := uniform_knot_error S hS T hT ε hε
  refine ⟨N, hN, ?_⟩
  intro n hn t ht
  have hnpos : 0 < n := hN.trans_le hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hnpos
  have htProd : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht.1
  have hF : (gridIndex n t : ℝ) ≤ (n : ℝ) * t := Nat.floor_le htProd
  have hNext : (gridIndex n t : ℝ) + 1 ≤ (n : ℝ) * (T + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (α := ℝ) n)]
  apply (clock_error_from_knots n hnpos S t ht.1).trans
  apply max_le
  · exact hKnot n hn (gridIndex n t) (by linarith)
  · have hk : ((gridIndex n t + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (T + 1) := by
      push_cast
      exact hNext
    simpa only [Nat.cast_add, Nat.cast_one] using hKnot n hn (gridIndex n t + 1) hk

private theorem clock_nonnegative (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (hS : StrictMono S)
    (hZero : S 0 = 0) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ interpolatedClock n S t := by
  apply le_trans _ (clock_alignment n hn S hS t ht).1
  exact div_nonneg (hZero ▸ hS.monotone (Nat.zero_le (gridIndex n t))) (Nat.cast_nonneg _)

private theorem clock_surjective (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (hS : StrictMono S)
    (hZero : S 0 = 0) (hTop : Tendsto S atTop atTop) :
    SurjOn (interpolatedClock n S) (Ici 0) (Ici 0) := by
  intro u hu
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hUnbounded : ∃ k : ℕ, (n : ℝ) * u < S k := by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hTop.eventually (eventually_gt_atTop ((n : ℝ) * u)))
    exact ⟨k, hk k le_rfl⟩
  let j := Nat.find hUnbounded
  have hj : (n : ℝ) * u < S j := Nat.find_spec hUnbounded
  have hZero' : 0 ≤ (n : ℝ) * u := mul_nonneg hN.le hu
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by
    intro heq
    rw [heq, hZero] at hj
    exact (not_lt_of_ge hZero') hj)
  have hLow : S k ≤ (n : ℝ) * u :=
    le_of_not_gt (Nat.find_min hUnbounded (show k < j by rw [hk]; exact Nat.lt_succ_self _))
  have hHigh : (n : ℝ) * u < S (k + 1) := by rwa [hk] at hj
  have hDiff : 0 < S (k + 1) - S k := sub_pos.mpr (hS (Nat.lt_succ_self _))
  let r := ((n : ℝ) * u - S k) / (S (k + 1) - S k)
  have hr₀ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hLow) hDiff.le
  have hr₁ : r < 1 := (div_lt_one hDiff).2 (by linarith)
  let t := ((k : ℝ) + r) / (n : ℝ)
  have ht : 0 ≤ t := div_nonneg (add_nonneg (Nat.cast_nonneg _) hr₀) hN.le
  have htProd : (n : ℝ) * t = (k : ℝ) + r := by
    unfold t
    field_simp
  have htIndex : gridIndex n t = k := by
    unfold gridIndex
    rw [htProd]
    apply Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hr₀) |>.2
    exact ⟨by linarith, by linarith⟩
  have htFrac : fraction n t = r := by
    unfold fraction
    rw [htProd, htIndex]
    ring
  refine ⟨t, ht, ?_⟩
  unfold interpolatedClock
  rw [htIndex, htFrac]
  have hNum : r * (S (k + 1) - S k) = (n : ℝ) * u - S k := by
    unfold r
    exact div_mul_cancel₀ _ hDiff.ne'
  apply (mul_left_inj' hN.ne').1
  calc
    _ = S k + r * (S (k + 1) - S k) := by field_simp; ring
    _ = (n : ℝ) * u := by rw [hNum]; ring
    _ = u * (n : ℝ) := mul_comm _ _

private def clockOrderIso (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (hS : StrictMono S)
    (hZero : S 0 = 0) (hTop : Tendsto S atTop atTop) :
    Ici (0 : ℝ) ≃o Ici (0 : ℝ) := by
  let F : Ici (0 : ℝ) → Ici (0 : ℝ) :=
    fun t => ⟨interpolatedClock n S t, clock_nonnegative n hn S hS hZero t t.property⟩
  have hStrict : StrictMono F := by
    intro t u h
    exact clock_strict n hn S hS t.property u.property h
  have hSurj : Function.Surjective F := by
    intro u
    obtain ⟨t, ht, heq⟩ := clock_surjective n hn S hS hZero hTop u.property
    exact ⟨⟨t, ht⟩, Subtype.ext heq⟩
  exact hStrict.orderIsoOfSurjective F hSurj

private theorem clock_homeomorphism (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (hS : StrictMono S)
    (hZero : S 0 = 0) (hTop : Tendsto S atTop atTop) :
    ∃ e : Ici (0 : ℝ) ≃ₜ Ici (0 : ℝ),
      ∀ t : Ici (0 : ℝ), (e t : ℝ) = interpolatedClock n S t := by
  exact ⟨(clockOrderIso n hn S hS hZero hTop).toHomeomorph, fun _ => rfl⟩

private theorem continuous_limit_transfer {A : Type*} [PseudoMetricSpace A]
    (S : ℕ → ℝ) (hS : StrictMono S) (hZero : S 0 = 0)
    (hRatio : Tendsto (fun k : ℕ => S k / (k : ℝ)) atTop (𝓝 1))
    (Y : ℕ → ℝ → A) (X : ℝ → A) (T : ℝ) (hT : 0 ≤ T)
    (hX : ContinuousOn X (Icc (0 : ℝ) (T + 1)))
    (hY : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) (T + 1),
      dist (Y n t) (X t) ≤ ε) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      dist (Y n (interpolatedClock n S t)) (X t) ≤ ε := by
  intro ε hε
  obtain ⟨NY, hNY⟩ := hY (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hContinuity⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hX) (ε / 2) (by positivity)
  have hClockTol : 0 < min δ 1 := lt_min hδ zero_lt_one
  obtain ⟨NC, hNCpos, hNC⟩ := clock_uniform_on_compact S hRatio T hT (min δ 1) hClockTol
  refine ⟨max NY NC, ?_⟩
  intro n hn t ht
  have hnC : NC ≤ n := (le_max_right _ _).trans hn
  let u := interpolatedClock n S t
  have hu₀ : 0 ≤ u := clock_nonnegative n (hNCpos.trans_le hnC) S hS hZero t ht.1
  have huClose : |u - t| ≤ min δ 1 := hNC n hnC t ht
  have hu₁ : u ≤ T + 1 := by
    have hDiff : u - t ≤ 1 := (le_abs_self _).trans (huClose.trans (min_le_right _ _))
    linarith [ht.2]
  have ht₁ : t ≤ T + 1 := by linarith [ht.2]
  have hXY : dist (Y n u) (X u) ≤ ε / 2 := hNY n ((le_max_left _ _).trans hn) u ⟨hu₀, hu₁⟩
  have hXX : dist (X u) (X t) ≤ ε / 2 := by
    apply hContinuity u ⟨hu₀, hu₁⟩ t ⟨ht.1, ht₁⟩
    rw [Real.dist_eq]
    exact huClose.trans (min_le_left _ _)
  calc
    _ ≤ dist (Y n u) (X u) + dist (X u) (X t) := dist_triangle _ _ _
    _ ≤ ε := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_316189.main := by
  exact ⟨poisson_generator, @finite_kernel_generator, clock_knots, clock_homeomorphism,
    @exact_reindexing, clock_uniform_on_compact, @continuous_limit_transfer⟩

end
