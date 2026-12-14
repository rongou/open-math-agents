import OMAStatements.S_mo_304040

noncomputable section

open Filter Finset MeasureTheory Set SummationFilter
open scoped Topology
open OMA.S_mo_304040

private theorem residue_pos (x : ℝ) (n : ℕ) : 0 < residue x n := Real.exp_pos _

private theorem weight_succ (x : ℝ) (m : ℕ) :
    weight x (m + 1) = weight x m + residue x m := sum_range_succ _ _

private theorem weight_nonneg (x : ℝ) (m : ℕ) : 0 ≤ weight x m :=
  sum_nonneg fun _ _ => (residue_pos _ _).le

private theorem weight_pos (x : ℝ) (m : ℕ) : 0 < weight x (m + 1) := by
  rw [weight_succ]
  exact add_pos_of_nonneg_of_pos (weight_nonneg _ _) (residue_pos _ _)

private theorem weight_strictMono (x : ℝ) : StrictMono (weight x) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [weight_succ]
    exact lt_add_of_pos_right _ (residue_pos x n)

private theorem residue_succ (x : ℝ) (n : ℕ) :
    residue x (n + 1) = residue x n * Real.exp (tower x n) := by
  simp only [residue, sum_range_succ, Real.exp_add]

private theorem tower_step (x : ℝ) (n : ℕ) : tower x n ≤ tower x (n + 1) := by
  change tower x n ≤ Real.exp (tower x n)
  linarith [Real.add_one_le_exp (tower x n)]

private theorem weight_bound (x : ℝ) (m : ℕ) :
    weight x m ≤ (Real.exp x)⁻¹ * residue x m := by
  induction m with
  | zero => simp [weight, residue, (Real.exp_pos x).le]
  | succ m ih =>
    rw [weight_succ, residue_succ]
    have h := Real.exp_pos x
    cases m with
    | zero => simp [weight, residue, tower, h.ne']
    | succ m =>
      have ht : Real.exp x ≤ tower x (m + 1) := by
        change tower x 1 ≤ tower x (m + 1)
        exact (monotone_nat_of_le_succ (tower_step x)) (by omega)
      have he := Real.add_one_le_exp (tower x (m + 1))
      have he' : 1 + Real.exp x ≤ Real.exp (tower x (m + 1)) := by linarith
      have hu : (Real.exp x)⁻¹ * (1 + Real.exp x) = (Real.exp x)⁻¹ + 1 := by
        field_simp
      calc
        weight x (m + 1) + residue x (m + 1)
            ≤ (Real.exp x)⁻¹ * residue x (m + 1) + residue x (m + 1) :=
              add_le_add_left ih _
        _ = (Real.exp x)⁻¹ * (residue x (m + 1) * (1 + Real.exp x)) := by
          rw [← mul_assoc, mul_right_comm, hu, add_mul, one_mul]
        _ ≤ _ := by gcongr; exact (residue_pos _ _).le

private theorem weight_growth (x : ℝ) (m : ℕ) :
    (1 + Real.exp x) * weight x m ≤ weight x (m + 1) := by
  have hl : Real.exp x * weight x m ≤ residue x m := by
    have h := mul_le_mul_of_nonneg_left (weight_bound x m) (Real.exp_pos x).le
    rwa [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos x).ne', one_mul] at h
  rw [weight_succ, add_mul, one_mul]
  exact add_le_add_right hl _

private theorem weight_ratio (x : ℝ) (m j : ℕ) :
    weight x m / weight x (m + j) ≤ ((1 + Real.exp x)⁻¹) ^ j := by
  have hg : 0 < 1 + Real.exp x := by positivity
  cases m with
  | zero => simp [weight]; positivity
  | succ m =>
    have hp : 0 < weight x (m + 1 + j) := by simpa [Nat.add_right_comm] using weight_pos x (m + j)
    apply (div_le_iff₀ hp).2
    clear hp
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc]
      refine ih.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ hg).2
      simpa [div_eq_inv_mul, mul_comm (1 + Real.exp x), Nat.add_assoc]
        using weight_growth x (m + 1 + j)

private theorem conditionalSum_iff {f : ℕ → ℂ} {L : ℂ} :
    HasSum f L (conditional ℕ) ↔
      Tendsto (fun n => ∑ j ∈ range n, f j) atTop (𝓝 L) := by
  simp only [HasSum, conditional_filter_eq_map_range, tendsto_map'_iff, Function.comp_def]

private theorem conditional_tail_hasSum {f : ℕ → ℂ} {L : ℂ}
    (h : HasSum f L (conditional ℕ)) (m : ℕ) :
    HasSum (fun i => f (i + m)) (L - ∑ j ∈ range m, f j) (conditional ℕ) := by
  apply conditionalSum_iff.2
  have ht := ((conditionalSum_iff.1 h).comp (tendsto_add_atTop_nat m)).sub
    (tendsto_const_nhds (x := ∑ j ∈ range m, f j))
  apply ht.congr
  intro n
  rw [Function.comp_apply, Nat.add_comm n m, Finset.sum_range_add]
  simp [Nat.add_comm m]

private theorem tail_step (x : ℝ) (a : ℕ → ℂ)
    (h : Summable (fun n => a n / (weight x (n + 1) : ℂ)) (conditional ℕ)) (m : ℕ) :
    tail x a m = a m / (weight x (m + 1) : ℂ) + tail x a (m + 1) := by
  obtain ⟨L, hL⟩ := h
  have hm := (conditional_tail_hasSum hL m).tsum_eq
  have hn := (conditional_tail_hasSum hL (m + 1)).tsum_eq
  simp only [tail, hm, hn, Finset.sum_range_succ]
  ring

private theorem contour_succ (x : ℝ) (a : ℕ → ℂ) (m : ℕ) :
    contour x a (m + 1) = contour x a m + (residue x m : ℂ) * tail x a m :=
  sum_range_succ _ _

private theorem contour_eq (x : ℝ) (a : ℕ → ℂ)
    (h : Summable (fun n => a n / (weight x (n + 1) : ℂ)) (conditional ℕ)) (m : ℕ) :
    contour x a m = (∑ j ∈ range m, a j) + (weight x m : ℂ) * tail x a m := by
  induction m with
  | zero => simp [contour, weight]
  | succ m ih =>
    rw [contour_succ, ih, sum_range_succ]
    have hw : (weight x (m + 1) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos x m).ne'
    push_cast [weight_succ]
    rw [add_assoc, ← add_mul, tail_step x a h m]
    rw [mul_add]
    have hm : ((weight x m : ℂ) + residue x m) *
        (a m / (weight x (m + 1) : ℂ)) = a m := by
      rw [← Complex.ofReal_add, ← weight_succ]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hw]
    rw [hm]
    ring

private theorem geometric_ratio_lt_one (x : ℝ) : |(1 + Real.exp x)⁻¹| < 1 := by
  rw [abs_of_pos (by positivity : 0 < (1 + Real.exp x)⁻¹)]
  exact (inv_lt_one₀ (by positivity : 0 < 1 + Real.exp x)).2 (by linarith [Real.exp_pos x])

private theorem normalized_norm_bound (x : ℝ) (a : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ j, ‖a j‖ ≤ K) (n : ℕ) :
    ‖a n / (weight x (n + 1) : ℂ)‖ ≤
      (K / weight x 1) * ((1 + Real.exp x)⁻¹) ^ n := by
  have hp := weight_pos x n
  have hp1 := weight_pos x 0
  have h := weight_ratio x 1 n
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
  calc
    ‖a n‖ / weight x (n + 1) ≤ K / weight x (n + 1) := div_le_div_of_nonneg_right (hbound n) hp.le
    _ = (K / weight x 1) * (weight x 1 / weight x (1 + n)) := by
      rw [Nat.add_comm 1 n]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem summable_normalized (x : ℝ) (a : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ j, ‖a j‖ ≤ K) :
    Summable (fun n => a n / (weight x (n + 1) : ℂ)) :=
  ((summable_geometric_of_abs_lt_one (geometric_ratio_lt_one x)).mul_left
    (K / weight x 1)).of_norm_bounded (normalized_norm_bound x a hK hbound)

private theorem summable_weighted_norm_of_bounded (x : ℝ) (a : ℕ → ℂ)
    (hbound : ∃ K : ℝ, ∀ j, ‖a j‖ ≤ K) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖a n / (weight x (n + 1) : ℂ)‖) := by
  obtain ⟨K, hK⟩ := hbound
  let r := (1 + Real.exp x)⁻¹
  have hr : ‖r‖ < 1 := geometric_ratio_lt_one x
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
    simpa only [add_mul, one_mul, pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
        (summable_geometric_of_abs_lt_one (geometric_ratio_lt_one x))
  refine (hs.mul_left (K / weight x 1)).of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (normalized_norm_bound x a ((norm_nonneg (a 0)).trans (hK 0)) hK n) (by positivity)

private theorem tendsto_from_contour (x : ℝ) (a : ℕ → ℂ) (L : ℂ)
    (hs : Summable (fun n => a n / (weight x (n + 1) : ℂ)) (conditional ℕ))
    (h : Tendsto (contour x a) atTop (𝓝 L)) :
    Tendsto (fun m => ∑ j ∈ range m, a j) atTop (𝓝 L) := by
  have hd : Tendsto (fun m => contour x a (m + 1) - contour x a m) atTop (𝓝 0) := by
    simpa using (h.comp (tendsto_add_atTop_nat 1)).sub h
  have hb (m : ℕ) : ‖(weight x m : ℂ) * tail x a m‖ ≤
      (Real.exp x)⁻¹ * ‖contour x a (m + 1) - contour x a m‖ := by
    rw [contour_succ, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _),
      Real.norm_of_nonneg (residue_pos _ _).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_bound _ _) (norm_nonneg _)
  have ht : Tendsto (fun m => (weight x m : ℂ) * tail x a m) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun m => hb m)
    simpa using (tendsto_const_nhds (x := (Real.exp x)⁻¹)).mul hd.norm
  have hp := h.sub ht
  simp only [sub_zero] at hp
  apply hp.congr
  intro m
  rw [contour_eq x a hs m, add_sub_cancel_right]

private theorem tendsto_terms {a : ℕ → ℂ} {L : ℂ}
    (h : Tendsto (fun m => ∑ j ∈ range m, a j) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 0) := by
  simpa [sum_range_succ, Function.comp_def] using (h.comp (tendsto_add_atTop_nat 1)).sub h

private theorem tendsto_to_contour (x : ℝ) (a : ℕ → ℂ) (L : ℂ)
    (h : Tendsto (fun m => ∑ j ∈ range m, a j) atTop (𝓝 L)) :
    Summable (fun n => a n / (weight x (n + 1) : ℂ)) (conditional ℕ) ∧
      Tendsto (contour x a) atTop (𝓝 L) := by
  have ht := tendsto_terms h
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ n, ‖a n‖ ≤ K := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 ht 1 zero_lt_one
    refine ⟨1 + ∑ i ∈ range M, ‖a i‖, fun n => ?_⟩
    by_cases hn : n < M
    · have hsum := Finset.single_le_sum (f := fun i => ‖a i‖)
        (fun i _ => norm_nonneg _) (mem_range.mpr hn)
      linarith
    · have hn' : ‖a n‖ ≤ 1 := by simpa using (hM n (by omega)).le
      have hsum : 0 ≤ ∑ i ∈ range M, ‖a i‖ := sum_nonneg fun _ _ => norm_nonneg _
      linarith
  have hs := summable_normalized x a ((norm_nonneg (a 0)).trans (hK 0)) hK
  have hcond := (conditionalSum_iff.2 hs.hasSum.tendsto_sum_nat).summable
  refine ⟨hcond, ?_⟩
  have htail : Tendsto (fun m => (weight x m : ℂ) * tail x a m) atTop (𝓝 0) := by
    let r := (1 + Real.exp x)⁻¹
    have hr0 : 0 < r := by positivity
    have hr : |r| < 1 := by
      rw [abs_of_pos hr0]
      exact (inv_lt_one₀ (by positivity : 0 < 1 + Real.exp x)).2 (by linarith [Real.exp_pos x])
    have hden : 0 < 1 - r := sub_pos.mpr (by simpa [abs_of_pos hr0] using hr)
    apply Metric.tendsto_atTop.2
    intro ε hε
    have hsmall : 0 < ε * (1 - r) / 2 := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 ht _ hsmall
    refine ⟨M, fun m hm => ?_⟩
    have hs' := (summable_nat_add_iff m).2 hs
    have hs'' := (conditionalSum_iff.2 hs'.hasSum.tendsto_sum_nat).tsum_eq
    rw [dist_zero_right, tail, hs'', ← tsum_mul_left]
    have hg := (hasSum_geometric_of_abs_lt_one hr).mul_left (ε * (1 - r) / 2 * r)
    have hvalue : ε * (1 - r) / 2 * r * (1 - r)⁻¹ < ε := by
      calc
        ε * (1 - r) / 2 * r * (1 - r)⁻¹ = ε / 2 * r := by field_simp
        _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ < ε := by linarith
    refine (tsum_of_norm_bounded hg ?_).trans_lt hvalue
    intro i
    have hle : ‖a (i + m)‖ ≤ ε * (1 - r) / 2 := by
      simpa using (hM (i + m) (by omega)).le
    have hratio : weight x m / weight x (i + m + 1) ≤ r ^ (i + 1) := by
      simpa [r, Nat.add_left_comm, Nat.add_comm i m, Nat.add_assoc] using weight_ratio x m (i + 1)
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (weight_nonneg _ _), Real.norm_of_nonneg (weight_pos _ _).le]
    calc
      weight x m * (‖a (i + m)‖ / weight x (i + m + 1)) =
          ‖a (i + m)‖ * (weight x m / weight x (i + m + 1)) := by ring
      _ ≤ (ε * (1 - r) / 2) * r ^ (i + 1) := by
        exact mul_le_mul hle hratio (div_nonneg (weight_nonneg _ _) (weight_pos _ _).le) hsmall.le
      _ = _ := by rw [pow_succ]; ring
  have hb := h.add htail
  simp only [add_zero] at hb
  exact hb.congr fun m => (contour_eq x a hcond m).symm

private theorem on_sphere_ne (m j : ℕ) {z : ℂ}
    (hz : z ∈ Metric.sphere 0 ((m : ℝ) + 1 / 2)) : z - (j : ℂ) ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  rw [he, Metric.mem_sphere, dist_zero_right, Complex.norm_natCast] at hz
  obtain hj | hj := le_or_gt j m
  · have hl : (j : ℝ) ≤ m := by exact_mod_cast hj
    linarith
  · have hl : (m : ℝ) + 1 ≤ j := by exact_mod_cast hj
    linarith

private theorem pole_continuous {F : ℂ → ℂ} (hF : Differentiable ℂ F) (m j : ℕ) :
    ContinuousOn (fun z : ℂ => (z - (j : ℂ))⁻¹ * F z)
      (Metric.sphere 0 ((m : ℝ) + 1 / 2)) :=
  ((continuous_id.sub continuous_const).continuousOn.inv₀
    fun _ hz => on_sphere_ne m j hz).mul hF.continuous.continuousOn

private theorem exterior_pole_integral {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {j : ℕ}
    (hj : (j : ℂ) ∉ Metric.closedBall c R) :
    (∮ z in C(c, R), (z - (j : ℂ))⁻¹ * F z) = 0 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => (z - (j : ℂ))⁻¹ * F z)
      (Metric.closedBall c R) := by
    apply DifferentiableOn.mul _ hF.differentiableOn
    apply DifferentiableOn.inv _ ?_
    · exact (differentiable_id.sub (differentiable_const _)).differentiableOn
    · intro z hz h
      exact hj (sub_eq_zero.mp h ▸ hz)
  exact (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR

private theorem pole_integral {F : ℂ → ℂ} (hF : Differentiable ℂ F) (m j : ℕ) :
    (∮ z in C(0, (m : ℝ) + 1 / 2), (z - (j : ℂ))⁻¹ * F z) =
      if j ≤ m then (2 * (Real.pi : ℂ) * Complex.I) * F j else 0 := by
  split_ifs with hj
  · have hm : (j : ℂ) ∈ Metric.ball 0 ((m : ℝ) + 1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_natCast]
      have hl : (j : ℝ) ≤ m := by exact_mod_cast hj
      linarith
    simpa [smul_eq_mul] using hF.differentiableOn.circleIntegral_sub_inv_smul hm
  · apply exterior_pole_integral hF (by positivity)
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_natCast]
    have hl : (m : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.lt_of_not_ge hj)
    linarith

private theorem integrand_reorder (x : ℝ) (a : ℕ → ℂ) (F : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    integrand x a F N z = ∑ j ∈ range N,
      (∑ n ∈ range N, if j ≤ n then a n / (weight x (n + 1) : ℂ) else 0) *
        ((z - (j : ℂ))⁻¹ * F z) := by
  classical
  unfold integrand
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum]
  have htri (n : ℕ) (hn : n ∈ range N) :
      (∑ j ∈ range (n + 1), F z * (a n / (weight x (n + 1) : ℂ) * (z - (j : ℂ))⁻¹)) =
      ∑ j ∈ range N, (if j ≤ n then a n / (weight x (n + 1) : ℂ) else 0) *
        ((z - (j : ℂ))⁻¹ * F z) := by
    rw [← Finset.sum_subset (Finset.range_mono (by simpa using hn : n + 1 ≤ N))
      (fun j _ hj => by
        have hj' : ¬ j ≤ n := by simpa [Nat.lt_succ_iff] using hj
        simp [hj'])]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    simp only [if_pos hj']
    ring
  rw [Finset.sum_congr rfl htri, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]

private theorem mask_limit (f : ℕ → ℂ) (hs : Summable f (conditional ℕ)) (j : ℕ) :
    Tendsto (fun N => ∑ n ∈ range N, if j ≤ n then f n else 0) atTop
      (𝓝 (∑'[conditional ℕ] i : ℕ, f (i + j))) := by
  classical
  obtain ⟨L, hL⟩ := hs
  have hh := conditional_tail_hasSum hL j
  rw [hh.tsum_eq]
  have ht := conditionalSum_iff.1 hh
  have hu := ht.comp (tendsto_sub_atTop_nat j)
  apply hu.congr'
  filter_upwards [eventually_ge_atTop j] with N hN
  change (∑ i ∈ range (N - j), f (i + j)) = ∑ n ∈ range N, if j ≤ n then f n else 0
  rw [← Finset.sum_filter]
  have hset : (range N).filter (fun n => j ≤ n) = Finset.Ico j N := by
    ext n
    simp [and_comm]
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_comm j]

private def polePartial (x : ℝ) (a : ℕ → ℂ) (N j : ℕ) : ℂ :=
  ∑ n ∈ range N, if j ≤ n then a n / (weight x (n + 1) : ℂ) else 0

private theorem two_pi_I_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private theorem kernelIntegral_eq_sum {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (n : ℕ)
    (haway : ∀ j : ℕ, (j : ℂ) ∉ Metric.sphere c R) :
    kernelIntegral F c R n = ∑ j ∈ range n, (∮ z in C(c, R), (z - (j : ℂ))⁻¹ * F z) := by
  let g := fun (j : ℕ) (z : ℂ) => (z - (j : ℂ))⁻¹ * F z
  have hg : (fun z => F z * ∑ j ∈ range n, (z - (j : ℂ))⁻¹) =
      (fun z => ∑ j ∈ range n, g j z) := by
    funext z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hcont (j : ℕ) : ContinuousOn (g j) (Metric.sphere c R) :=
    ((continuous_id.sub (continuous_const (y := (j : ℂ)))).continuousOn.inv₀ fun z hz h => by
      change z - (j : ℂ) = 0 at h
      exact haway j (sub_eq_zero.mp h ▸ hz)).mul hF.continuous.continuousOn
  unfold kernelIntegral
  rw [hg, circleIntegral.integral_fun_sum (f := g) (fun j _ => (hcont j).circleIntegrable hR)]

private theorem stable_integral_mismatch (x : ℝ) (J : ℕ → ℂ) (N : ℕ)
    (hstable : ∀ n ≥ N, J n = J N) :
    ∃ n ≥ N, J n ≠ (2 * (Real.pi : ℂ) * Complex.I) * (weight x n : ℂ) := by
  by_cases h : J N = (2 * (Real.pi : ℂ) * Complex.I) * (weight x N : ℂ)
  · refine ⟨N + 1, Nat.le_succ N, fun he => ?_⟩
    rw [hstable (N + 1) (Nat.le_succ N), h] at he
    have hw := Complex.ofReal_injective (mul_left_cancel₀ two_pi_I_ne he)
    exact (weight_strictMono x (Nat.lt_succ_self N)).ne hw
  · exact ⟨N, le_rfl, h⟩

private theorem fixed_circle_obstruction (x : ℝ) (F : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hF : Differentiable ℂ F) (haway : ∀ j : ℕ, (j : ℂ) ∉ Metric.sphere c R) :
    ∃ N : ℕ, (∀ n ≥ N, kernelIntegral F c R n = kernelIntegral F c R N) ∧
      (∃ n ≥ N, kernelIntegral F c R n ≠
        (2 * (Real.pi : ℂ) * Complex.I) * (weight x n : ℂ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖c‖ + R)
  have hstable (n : ℕ) (hn : N ≤ n) : kernelIntegral F c R n = kernelIntegral F c R N := by
    rw [kernelIntegral_eq_sum hF hR.le n haway, kernelIntegral_eq_sum hF hR.le N haway]
    symm
    refine Finset.sum_subset (Finset.range_mono hn) (fun j _ hj => ?_)
    apply exterior_pole_integral hF hR.le
    rw [Finset.mem_range, not_lt] at hj
    intro h
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    have hd := norm_sub_norm_le (j : ℂ) c
    rw [Complex.norm_natCast] at hd
    have hcast : (N : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  exact ⟨N, hstable, stable_integral_mismatch x _ N hstable⟩

private theorem fixed_path_obstruction (x : ℝ) (F : ℂ → ℂ) (γ : ℝ → ℂ)
    (hF : Differentiable ℂ F) (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ 1)
    (haway : ∀ t ∈ uIcc (0 : ℝ) 1, ∀ j : ℕ, γ t ≠ (j : ℂ)) :
    ∃ N : ℕ, (∀ n ≥ N, pathKernelIntegral F γ n = pathKernelIntegral F γ N) ∧
      (∃ n ≥ N, pathKernelIntegral F γ n ≠
        (2 * (Real.pi : ℂ) * Complex.I) * (weight x n : ℂ)) := by
  obtain ⟨K, hK⟩ := ((isCompact_uIcc : IsCompact (uIcc (0 : ℝ) 1)).image
    hγ.continuous).isBounded.exists_norm_le
  let R := K + 1
  have hball (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : γ t ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (hK (γ t) ⟨t, ht, rfl⟩).trans_lt (lt_add_of_pos_right K zero_lt_one)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let g (j : ℕ) (z : ℂ) := (z - (j : ℂ))⁻¹ * F z
  let p (j : ℕ) (t : ℝ) := deriv γ t * g j (γ t)
  have hint (j : ℕ) : IntervalIntegrable (p j) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact hγ.continuous_deriv_one.continuousOn.mul
      (((hγ.continuous.sub (continuous_const (y := (j : ℂ)))).continuousOn.inv₀
        (fun t ht => sub_ne_zero.mpr (haway t ht j))).mul
        (hF.continuous.comp hγ.continuous).continuousOn)
  have hsum (n : ℕ) : pathKernelIntegral F γ n =
      ∑ j ∈ range n, (∫ t in (0 : ℝ)..1, p j t) := by
    unfold pathKernelIntegral
    simp only [Finset.mul_sum]
    have hp (t : ℝ) : (∑ j ∈ range n, deriv γ t * (F (γ t) * (γ t - (j : ℂ))⁻¹)) =
        ∑ j ∈ range n, p j t := by
      exact Finset.sum_congr rfl fun j _ => congrArg (deriv γ t * ·) (mul_comm _ _)
    simp_rw [hp]
    exact intervalIntegral.integral_finsetSum (fun j _ => hint j)
  have hzero (j : ℕ) (hj : N ≤ j) : (∫ t in (0 : ℝ)..1, p j t) = 0 := by
    have hjout : (j : ℂ) ∉ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_natCast]
      exact not_lt.mpr (hN.le.trans (by exact_mod_cast hj))
    have hg : DifferentiableOn ℂ (g j) (Metric.ball 0 R) := by
      apply DifferentiableOn.mul _ hF.differentiableOn
      apply DifferentiableOn.inv (differentiable_id.sub (differentiable_const _)).differentiableOn
      intro z hz h
      exact hjout (sub_eq_zero.mp h ▸ hz)
    obtain ⟨P, hP⟩ := hg.isExactOn_ball
    have hderiv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s => P (γ s)) (p j t) t := by
      have hγt : HasDerivAt γ (deriv γ t) t :=
        (hγ.differentiable (by norm_num) t).hasDerivAt
      simpa [p, smul_eq_mul, Function.comp_def] using (hP (γ t) (hball t ht)).scomp t hγt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint j), hclosed, sub_self]
  have hstable (n : ℕ) (hn : N ≤ n) : pathKernelIntegral F γ n = pathKernelIntegral F γ N := by
    rw [hsum n, hsum N]
    symm
    exact Finset.sum_subset (Finset.range_mono hn) fun j _ hj =>
      hzero j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))
  exact ⟨N, hstable, stable_integral_mismatch x _ N hstable⟩

private theorem integrand_continuous (x : ℝ) (a : ℕ → ℂ) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (m N : ℕ) :
    ContinuousOn (integrand x a F N) (Metric.sphere 0 ((m : ℝ) + 1 / 2)) := by
  rw [show integrand x a F N = _ from funext (integrand_reorder x a F N)]
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (pole_continuous hF m j)

private theorem integral_partial (x : ℝ) (a : ℕ → ℂ) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (m N : ℕ) :
    (∮ z in C(0, (m : ℝ) + 1 / 2), integrand x a F N z) =
      (2 * (Real.pi : ℂ) * Complex.I) * ∑ j ∈ range (min N (m + 1)),
        polePartial x a N j * F j := by
  classical
  have hR : 0 ≤ (m : ℝ) + 1 / 2 := by positivity
  let g := fun (j : ℕ) (z : ℂ) => polePartial x a N j * ((z - (j : ℂ))⁻¹ * F z)
  have hreorder : integrand x a F N = (fun z => ∑ j ∈ range N, g j z) :=
    funext (integrand_reorder x a F N)
  have hg (j : ℕ) : ContinuousOn (g j) (Metric.sphere 0 ((m : ℝ) + 1 / 2)) :=
    continuousOn_const.mul (pole_continuous hF m j)
  rw [hreorder, circleIntegral.integral_fun_sum (f := g) (fun j _ =>
    (hg j).circleIntegrable hR)]
  simp only [g, circleIntegral.integral_const_mul, pole_integral hF]
  rw [← Finset.sum_subset (Finset.range_mono (min_le_left N (m + 1))) (fun j hN hj => by
    simp only [Finset.mem_range] at hN hj
    have hj' : ¬ j ≤ m := by omega
    simp [hj']), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m := by rw [Finset.mem_range] at hj; omega
  simp only [if_pos hj']
  ring

private theorem nested_integrals_independent (x : ℝ) (a : ℕ → ℂ) (F G : ℂ → ℂ)
    (m k : ℕ) (hmk : m ≤ k) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hmatchF : ∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ))
    (hmatchG : ∀ j : ℕ, j ≤ k → G j = (residue x j : ℂ)) (N : ℕ) :
    (∮ z in C(0, (m : ℝ) + 1 / 2), integrand x a F N z) =
      (∮ z in C(0, (m : ℝ) + 1 / 2), integrand x a G N z) := by
  rw [integral_partial x a hF m N, integral_partial x a hG m N]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by rw [Finset.mem_range] at hj; omega
  rw [hmatchF j hjm, hmatchG j (hjm.trans hmk)]

private theorem integral_limit_of_tendsto (x : ℝ) (a : ℕ → ℂ) (F G : ℂ → ℂ) (m : ℕ)
    (hF : Differentiable ℂ F) (hmatch : ∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ))
    (hs : Summable (fun n => a n / (weight x (n + 1) : ℂ)) (conditional ℕ))
    (ht : Tendsto (fun N => ∮ z in C(0, (m : ℝ) + 1 / 2), integrand x a F N z)
      atTop (𝓝 (∮ z in C(0, (m : ℝ) + 1 / 2), G z))) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, (m : ℝ) + 1 / 2), G z) = contour x a (m + 1) := by
  classical
  let f := fun n => a n / (weight x (n + 1) : ℂ)
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let Cj := fun N j => ∑ n ∈ range N, if j ≤ n then f n else 0
  have hc : c ≠ 0 := two_pi_I_ne
  have hb (j : ℕ) : Tendsto (fun N => Cj N j * F j) atTop (𝓝 (tail x a j * F j)) :=
    (mask_limit f hs j).mul_const _
  have hl : Tendsto (fun N => c * ∑ j ∈ range (m + 1), Cj N j * F j) atTop
      (𝓝 (c * ∑ j ∈ range (m + 1), tail x a j * F j)) :=
    (tendsto_finsetSum _ fun j _ => hb j).const_mul _
  have heq := tendsto_nhds_unique ht (hl.congr' (by
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    rw [integral_partial x a hF m N, min_eq_right hN]
    rfl))
  rw [heq]
  change c⁻¹ * (c * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hmatch j (by simpa [Nat.lt_succ_iff] using hj)]
  exact mul_comm _ _

private theorem integral_limit (x : ℝ) (a : ℕ → ℂ) (F G : ℂ → ℂ) (m : ℕ)
    (hF : Differentiable ℂ F) (hmatch : ∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ))
    (hs : Summable (fun n => a n / (weight x (n + 1) : ℂ)) (conditional ℕ))
    (hu : TendstoUniformlyOn (integrand x a F) G atTop (Metric.sphere 0 ((m : ℝ) + 1 / 2))) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, (m : ℝ) + 1 / 2), G z) = contour x a (m + 1) :=
  integral_limit_of_tendsto x a F G m hF hmatch hs
    (hu.tendsto_circleIntegral_of_continuousOn (by positivity)
      (Eventually.of_forall (integrand_continuous x a hF m)))

private theorem integrals_converge_iff (x : ℝ) (a : ℕ → ℂ) (F G : ℕ → ℂ → ℂ) (L : ℂ)
    (hF : ∀ m, Differentiable ℂ (F m))
    (hmatch : ∀ m j : ℕ, j ≤ m → F m j = (residue x j : ℂ))
    (hu : ∀ m : ℕ, Tendsto (fun N => ∮ z in C(0, (m : ℝ) + 1 / 2), integrand x a (F m) N z)
      atTop (𝓝 (∮ z in C(0, (m : ℝ) + 1 / 2), G m z))) :
    Tendsto (fun m : ℕ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ z in C(0, (m : ℝ) + 1 / 2), G m z)) atTop (𝓝 L) ↔
    Tendsto (fun m => ∑ j ∈ range m, a j) atTop (𝓝 L) := by
  have hs : Summable (fun n => a n / (weight x (n + 1) : ℂ)) (conditional ℕ) := by
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    have hc : c ≠ 0 := two_pi_I_ne
    refine ⟨_, conditionalSum_iff.2 (((hu 0).const_mul c⁻¹).congr' ?_)⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : 0 + 1 ≤ N := hN
    have he := integral_partial x a (hF 0) 0 N
    have hval : F 0 (0 : ℂ) = 1 := by simpa [residue] using hmatch 0 0 le_rfl
    change c⁻¹ * (∮ z in C(0, ((0 : ℕ) : ℝ) + 1 / 2), integrand x a (F 0) N z) = _
    rw [he, min_eq_right hN', ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    simp [polePartial, hval]
  have he m := integral_limit_of_tendsto x a (F m) (G m) m (hF m) (hmatch m) hs (hu m)
  constructor
  · intro h
    have hc := (h.congr he).comp (tendsto_sub_atTop_nat 1)
    apply tendsto_from_contour x a L hs
    apply hc.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    change contour x a (m - 1 + 1) = contour x a m
    rw [Nat.sub_add_cancel hm]
  · intro h
    have hc := (tendsto_to_contour x a L h).2.comp (tendsto_add_atTop_nat 1)
    exact hc.congr fun m => (he m).symm

private theorem gamma_product_identity (n : ℕ) (z : ℂ)
    (h : ∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) :
    fallingProduct n z * Complex.Gamma (z + 1 - (n : ℂ)) = Complex.Gamma (z + 1) := by
  induction n with
  | zero => simp [fallingProduct]
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    calc
      _ = fallingProduct n z * ((z - n) * Complex.Gamma (z - n)) := by
        simp only [fallingProduct, Finset.prod_range_succ, Nat.cast_succ, mul_assoc]
        ring_nf
      _ = fallingProduct n z * Complex.Gamma (z + 1 - n) := by
        rw [← Complex.Gamma_add_one _ hn, sub_add_eq_add_sub]
      _ = _ := ih fun j hj => h j (by omega)

private theorem gamma_quotient (n : ℕ) (z : ℂ) (hΓ : Complex.Gamma (z + 1 - (n : ℂ)) ≠ 0)
    (h : ∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) :
    Complex.Gamma (z + 1) / Complex.Gamma (z + 1 - (n : ℂ)) = fallingProduct n z :=
  (div_eq_iff hΓ).2 (gamma_product_identity n z h).symm

private theorem falling_derivative (n : ℕ) (z : ℂ)
    (h : ∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) :
    HasDerivAt (fallingProduct n) (fallingProduct n z * ∑ j ∈ range n, (z - (j : ℂ))⁻¹) z := by
  induction n with
  | zero =>
    have hz : fallingProduct 0 = (fun _ => 1) := by
      funext w
      simp [fallingProduct]
    rw [hz, sum_range_zero, mul_zero]
    exact hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    have hp : fallingProduct (n + 1) = (fun w => fallingProduct n w * (w - (n : ℂ))) :=
      funext fun w => Finset.prod_range_succ _ _
    let q : ℂ := z - (n : ℂ)
    let P : ℂ := fallingProduct n z
    let T : ℂ := ∑ j ∈ range n, (z - (j : ℂ))⁻¹
    have hc : P * q * (T + q⁻¹) = P * T * q + P * 1 := by
      rw [mul_add, mul_assoc P q q⁻¹, mul_inv_cancel₀ hn] <;> ring
    rw [hp, Finset.sum_range_succ, show P * q * (T + q⁻¹) = _ from hc]
    have hlinear : HasDerivAt (fun w : ℂ => w - (n : ℂ)) 1 z :=
      (hasDerivAt_id z).sub_const _
    exact (ih (fun j hj => h j (by omega))).mul hlinear

private theorem log_derivative (n : ℕ) (z : ℂ)
    (h : ∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) :
    deriv (fallingProduct n) z / fallingProduct n z = ∑ j ∈ range n, (z - (j : ℂ))⁻¹ := by
  rw [(falling_derivative n z h).deriv, mul_div_cancel_left₀]
  exact Finset.prod_ne_zero_iff.mpr (fun j hj => h j (mem_range.mp hj))

private theorem tower_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => tower y n) (residue x n) x := by
  induction n with
  | zero =>
    have h : residue x 0 = 1 := by simp [residue]
    rw [h]
    exact hasDerivAt_id x
  | succ n ih =>
    rw [residue_succ, mul_comm]
    exact (Real.hasDerivAt_exp (tower x n)).comp x ih

private theorem weight_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∑ j ∈ range n, tower y j) (weight x n) x :=
  HasDerivAt.fun_sum fun j _ => tower_derivative j x

private theorem finite_interpolation (x : ℝ) (m : ℕ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      ∀ j : ℕ, j ≤ m → Complex.exp (E j) = (residue x j : ℂ) := by
  classical
  let nodes := range (m + 1)
  let card := fun (i : ℕ) (z : ℂ) =>
    ∏ k ∈ nodes.erase i, (z - (k : ℂ)) / ((i : ℂ) - (k : ℂ))
  let S := fun i => ((∑ j ∈ range i, tower x j : ℝ) : ℂ)
  refine ⟨fun z => ∑ i ∈ nodes, S i * card i z, ?_, ?_⟩
  · dsimp only [card]
    fun_prop
  · intro j hj
    have hjm : j ∈ nodes := by simp [nodes, hj]
    have hcard (i : ℕ) : card i (j : ℂ) = if i = j then 1 else 0 := by
      split_ifs with hij
      · subst i
        refine Finset.prod_eq_one fun k hk => div_self ?_
        have hne := (Finset.mem_erase.mp hk).1.symm
        exact sub_ne_zero.mpr (by exact_mod_cast hne)
      · apply Finset.prod_eq_zero (i := j)
        · exact Finset.mem_erase.mpr ⟨Ne.symm hij, hjm⟩
        · simp
    simp only [hcard, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hjm, if_true]
    exact Complex.ofReal_exp _ |>.symm

private theorem finite_formula (x : ℝ) (F : ℂ → ℂ) (m n : ℕ)
    (hF : Differentiable ℂ F) (hmatch : ∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ)) :
    kernelIntegral F 0 ((m : ℝ) + 1 / 2) n =
      (2 * (Real.pi : ℂ) * Complex.I) * (weight x (min n (m + 1)) : ℂ) := by
  have haway (j : ℕ) : (j : ℂ) ∉ Metric.sphere 0 ((m : ℝ) + 1 / 2) :=
    fun h => on_sphere_ne m j h (sub_self _)
  rw [kernelIntegral_eq_sum hF (by positivity) n haway]
  simp only [pole_integral hF, weight, Complex.ofReal_sum, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_mono (min_le_left n (m + 1))) (fun j hn hj => by
    simp only [Finset.mem_range] at hn hj
    have hj' : ¬ j ≤ m := by omega
    simp [hj'])]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [if_pos (by omega), hmatch j (by omega)]

private theorem kernel_bound (m j : ℕ) {z : ℂ}
    (hz : z ∈ Metric.sphere 0 ((m : ℝ) + 1 / 2)) : ‖(z - (j : ℂ))⁻¹‖ ≤ 2 := by
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have h := norm_sub_norm_le z (j : ℂ)
  have h' := norm_sub_norm_le (j : ℂ) z
  rw [norm_sub_rev] at h'
  rw [hz, Complex.norm_natCast] at h h'
  have hdist : (1 / 2 : ℝ) ≤ ‖z - (j : ℂ)‖ := by
    obtain hj | hj := le_or_gt j m
    · have hl : (j : ℝ) ≤ m := by exact_mod_cast hj
      linarith
    · have hl : (m : ℝ) + 1 ≤ j := by exact_mod_cast hj
      linarith
  rw [norm_inv]
  calc
    _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hdist
    _ = _ := by norm_num

private theorem uniform_condition (x : ℝ) (a : ℕ → ℂ) (F : ℂ → ℂ) (m : ℕ)
    (hF : Differentiable ℂ F)
    (h : (∃ K : ℝ, ∀ n, ‖a n‖ ≤ K) ∨
      Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖a n / (weight x (n + 1) : ℂ)‖)) :
    TendstoUniformlyOn (integrand x a F)
      (fun z => ∑' n : ℕ, F z * ((a n / (weight x (n + 1) : ℂ)) *
        ∑ j ∈ range (n + 1), (z - (j : ℂ))⁻¹))
      atTop (Metric.sphere 0 ((m : ℝ) + 1 / 2)) := by
  have hs := h.elim (summable_weighted_norm_of_bounded x a) id
  obtain ⟨K, hK⟩ := ((isCompact_sphere (0 : ℂ) ((m : ℝ) + 1 / 2)).image
    hF.continuous).isBounded.exists_norm_le
  have hbound (z : ℂ) (hz : z ∈ Metric.sphere 0 ((m : ℝ) + 1 / 2)) : ‖F z‖ ≤ max K 0 :=
    (hK (F z) ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  let term := fun n (z : ℂ) => F z * ((a n / (weight x (n + 1) : ℂ)) *
    ∑ j ∈ range (n + 1), (z - (j : ℂ))⁻¹)
  have hg := tendstoUniformlyOn_tsum_nat (f := term) (hs.mul_left (2 * max K 0))
    (s := Metric.sphere 0 ((m : ℝ) + 1 / 2)) ?_
  · have he : integrand x a F = fun N z => ∑ n ∈ range N, term n z := by
      funext N z
      exact Finset.mul_sum _ _ _
    rw [he]
    exact hg
  · intro n z hz
    have hb : ‖∑ j ∈ range (n + 1), (z - (j : ℂ))⁻¹‖ ≤ (n + 1 : ℝ) * 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ range (n + 1), (2 : ℝ) :=
          Finset.sum_le_sum fun j _ => kernel_bound m j hz
        _ = _ := by simp
    simp only [term, norm_mul]
    calc
      _ ≤ max K 0 * (‖a n / (weight x (n + 1) : ℂ)‖ * ((n + 1 : ℝ) * 2)) := by
        exact mul_le_mul (hbound z hz) (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
          (by positivity) (le_max_right _ _)
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_304040.main := by
  refine ⟨gamma_quotient, log_derivative, weight_derivative, weight_strictMono, finite_interpolation,
    finite_formula, fixed_circle_obstruction, fixed_path_obstruction, nested_integrals_independent,
    uniform_condition, ?_, integral_limit, integrals_converge_iff,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x a L
    exact ⟨tendsto_to_contour x a L, fun h => tendsto_from_contour x a L h.1 h.2⟩
  · intro z hz
    simpa [sub_neg_eq_add] using hasSum_geometric_of_norm_lt_one (ξ := -z) (by simpa using hz)
  · constructor
    · exact ((analyticAt_const.add analyticAt_id).inv (by norm_num))
    · norm_num
  · intro t
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-t)
  · simp only [← Real.exp_add]
    have he (t : ℝ) : -t + -t = -2 * t := by ring
    simp only [he]
    rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
    norm_num
  · intro x h
    obtain ⟨L, hL⟩ := h
    let a : ℕ → ℂ := fun n => (-1) ^ n
    have hb : ∀ n, ‖a n‖ = 1 := by intro n; simp [a, norm_pow]
    have hs := summable_normalized x a zero_le_one (fun n => (hb n).le)
    have hcond := (conditionalSum_iff.2 hs.hasSum.tendsto_sum_nat).summable
    have ht := tendsto_terms (tendsto_from_contour x a L hcond hL)
    have hnorm := ht.norm
    simp only [hb, norm_zero] at hnorm
    exact one_ne_zero (tendsto_nhds_unique hnorm tendsto_const_nhds).symm
