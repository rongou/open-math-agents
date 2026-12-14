import OMAStatements.S_mo_242728
open Real

open OMA.S_mo_242728

open MeasureTheory Set

theorem kernel_bound (D : ℝ → ℝ) (α : ℝ) (hα : 0 < α)
    (hD : ∀ y, 0 ≤ D y) (y : ℝ) : exp (-α * D y) ≤ 1 := by
  exact exp_le_one_iff.mpr (by nlinarith [mul_nonneg hα.le (hD y)])

theorem kernel_integrable (D : ℝ → ℝ) (α : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hα : 0 < α) (hD : Continuous D) (hD₀ : ∀ y, 0 ≤ D y) :
    Integrable (fun y => exp (-α * D y)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_eq_abs, abs_of_nonneg (exp_pos _).le]
  exact kernel_bound D α hα hD₀ y

theorem kernel_upper {D : ℝ → ℝ} {α κ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : Set ℝ} (hα : 0 < α) (hD₀ : ∀ y, 0 ≤ D y) (hGap : ∀ y, y ∉ s → κ ≤ D y)
    (hs : MeasurableSet s) (hInt : Integrable (fun y => exp (-α * D y)) μ) :
    (∫ y, exp (-α * D y) ∂μ) ≤ (μ s).toReal + exp (-α * κ) := by
  let δ := exp (-α * κ)
  have hc : Integrable (fun _ : ℝ => δ) μ := integrable_const _
  have hi : Integrable (s.indicator (fun _ : ℝ => (1 : ℝ))) μ :=
    (integrable_const _).indicator hs
  calc
    _ ≤ ∫ y, s.indicator (fun _ => (1 : ℝ)) y + δ ∂μ :=
      integral_mono hInt (hi.add hc) fun y => by
        by_cases hy : y ∈ s
        · rw [indicator_of_mem hy]
          exact (kernel_bound D α hα hD₀ y).trans (le_add_of_nonneg_right (exp_pos _).le)
        · rw [indicator_of_notMem hy, zero_add]
          exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hGap y hy) (neg_nonpos.mpr hα.le))
    _ = _ := by
      rw [integral_add hi hc, integral_indicator_const 1 hs, integral_const]
      simp [δ, Measure.real]

theorem weighted_log_le {p k : ℝ} (hp : 0 < p) (hk : 0 < k) :
    p * (log k - log p) ≤ 2*(sqrt p * sqrt k - p) := by
  have ps := sqrt_pos.2 hp
  have ks := sqrt_pos.2 hk
  have hl := log_le_sub_one_of_pos (div_pos ks ps)
  rw [log_div ks.ne' ps.ne', log_sqrt hk.le, log_sqrt hp.le] at hl
  have hprod : p * (sqrt k / sqrt p) = sqrt p * sqrt k := by
    rw [← mul_div_assoc]
    apply (div_eq_iff ps.ne').2
    rw [mul_comm (sqrt p) (sqrt k), mul_assoc, ← pow_two, sq_sqrt hp.le, mul_comm]
  have h := mul_le_mul_of_nonneg_left hl hp.le
  have hrhs : p * (sqrt k / sqrt p - 1) = sqrt p * sqrt k - p := by
    rw [mul_sub, hprod, mul_one]
  rw [hrhs] at h
  linarith

theorem square_root_sum {n : ℕ} (p k : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hk : ∀ i, 0 < k i)
    (hp1 : ∑ i, p i = 1)
    (hval : (∑ i, p i * log (p i)) ≤ ∑ i, p i * log (k i)) :
    1 ≤ ∑ i, sqrt (p i) * sqrt (k i) := by
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    weighted_log_le (hp i) (hk i))
  simp_rw [mul_sub] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hp1] at hsum
  linarith

theorem measure_sum_le_one {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : Fin n → Set ℝ} (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    ∑ i, (μ (s i)).toReal ≤ 1 := by
  have h : (∑ i, μ (s i)) ≤ μ Set.univ := by
    calc
      (∑ i, μ (s i)) = ∑' i : Fin n, μ (s i) := (tsum_fintype (L := SummationFilter.unconditional _ ) _).symm
      _ = μ (⋃ i, s i) := (measure_iUnion (μ := μ) hd hm).symm
      _ ≤ μ Set.univ := measure_mono (subset_univ _)
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ (s i))]
  simpa using ENNReal.toReal_mono (measure_ne_top μ Set.univ) h

theorem OMA.solution : type_of% @OMA.S_mo_242728.main := by
  intro n D p s α κ μ prob hα _ hD hD₀ hGap h meas hp hp1 hval
  let k := fun i => likelihood D i α μ
  let δ := exp (-α * κ)
  have hI (i : Fin n) : Integrable (fun y => exp (-α * D i y)) μ :=
    kernel_integrable (D i) α μ hα (hD i) (hD₀ i)
  have hk (i : Fin n) : 0 < k i := by
    change 0 < ∫ y, exp (-α * D i y) ∂μ
    rw [integral_pos_iff_support_of_nonneg (fun y => (exp_pos _).le) (hI i)]
    simp [Function.support]
  have hk1 (i : Fin n) : k i ≤ 1 := by
    change (∫ y, exp (-α * D i y) ∂μ) ≤ 1
    have hh := integral_mono (hI i) (integrable_const (1 : ℝ)) (kernel_bound (D i) α hα (hD₀ i))
    simpa using hh
  have hku (i : Fin n) : k i ≤ (μ (s i)).toReal + δ :=
    kernel_upper hα (hD₀ i) (hGap i) (h i) (hI i)
  have hsumk : ∑ i, k i ≤ 1 + (n : ℝ)*δ := by
    refine (Finset.sum_le_sum (fun i _ => hku i)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add_left (measure_sum_le_one (μ := μ) h meas) _
  have hr := square_root_sum p k hp hk hp1 hval
  have hsquares : (∑ i, (sqrt (p i) - sqrt (k i))^2) ≤ (n : ℝ)*δ := by
    have hterm (i : Fin n) : (sqrt (p i) - sqrt (k i))^2 =
        p i + k i - 2*(sqrt (p i)*sqrt (k i)) := by
      nlinarith only [sq_sqrt (hp i).le,sq_sqrt (hk i).le]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp1]
    linarith
  intro i
  have hsquare : (sqrt (p i) - sqrt (k i))^2 ≤ (n : ℝ)*δ :=
    (Finset.single_le_sum
      (f := fun j : Fin n => (sqrt (p j) - sqrt (k j))^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hsquares
  have hpᵢ : p i ≤ 1 :=
    (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => (hp j).le) (Finset.mem_univ i)).trans_eq hp1
  have hsp : sqrt (p i) ≤ 1 := by simpa using sqrt_le_sqrt hpᵢ
  have hsk : sqrt (k i) ≤ 1 := by simpa using sqrt_le_sqrt (hk1 i)
  have hδ : 0 ≤ (n : ℝ)*δ := by dsimp [δ]; positivity
  have hdiff : sqrt (p i)-sqrt (k i) ≤ sqrt ((n : ℝ)*δ) := by
    by_cases hsg : 0 ≤ sqrt (p i)-sqrt (k i)
    · apply (sq_le_sq₀ hsg (sqrt_nonneg _)).mp
      rw [sq_sqrt hδ]
      exact hsquare
    · exact (le_of_not_ge hsg).trans (sqrt_nonneg _)
  have hm := mul_le_mul hdiff (show sqrt (p i)+sqrt (k i) ≤ 2 by linarith)
    (by positivity) (sqrt_nonneg _)
  have hbound : p i-k i ≤ 2 * sqrt ((n : ℝ)*δ) := by
    nlinarith only [hm,sq_sqrt (hp i).le,sq_sqrt (hk i).le]
  change p i - 2 * sqrt ((n : ℝ)*δ) - δ ≤ (μ (s i)).toReal
  linarith [hku i]

