import OMAStatements.S_arxiv_2501_05437

section
open Filter Topology
theorem oma_rpow_cancel (t ν : ℝ) (ht : 0 < t) : t ^ (ν - 1) * t ^ (1 - ν) = 1 := by
  rw [← Real.rpow_add ht, show ν - 1 + (1 - ν) = 0 by ring, Real.rpow_zero]
end

open Filter Topology

theorem tailComparison {f g df dg : ℝ → ℝ} {N C : ℝ}
    (hf : ∀ z ≥ N, HasDerivAt f (df z) z) (hg : ∀ z ≥ N, HasDerivAt g (dg z) z)
    (hb : ∀ z ≥ N, |df z| ≤ C * |dg z|) (hn : ∀ z ≥ N, dg z ≠ 0)
    {x y : ℝ} (hx : N ≤ x) (hy : N ≤ y) : |f x - f y| ≤ C * |g x - g y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm (f y) (f x), abs_sub_comm (g y) (g x)] using this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have F : ∀ z ∈ Set.Icc x y, HasDerivAt f (df z) z := fun z hz => hf _ (hx.trans hz.1)
  have G : ∀ z ∈ Set.Icc x y, HasDerivAt g (dg z) z := fun z hz => hg _ (hx.trans hz.1)
  obtain ⟨z,hz,he⟩ := exists_ratio_deriv_eq_ratio_slope f hxy (fun z hz => (F z hz).continuousAt.continuousWithinAt) (fun z hz => (F z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt) g (fun z hz => (G z hz).continuousAt.continuousWithinAt) (fun z hz => (G z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  have hzN := hx.trans hz.1.le
  rw [(hf z hzN).deriv, (hg z hzN).deriv] at he
  have ha := congrArg abs he
  simp only [abs_mul, abs_sub_comm (g y) (g x), abs_sub_comm (f y) (f x)] at ha
  apply le_of_mul_le_mul_right (a := |dg z|) _ (abs_pos.mpr (hn z hzN))
  nlinarith [mul_le_mul_of_nonneg_left (hb z hzN) (abs_nonneg (g x - g y))]

section
open Filter Topology
end

section
open Filter Topology
end

section
open Filter Topology
theorem oma_eventually_forall_ge {p : ℝ → Prop} (h : ∀ᶠ t in atTop, p t) : ∃ N : ℝ, ∀ t ≥ N, p t := by
  simpa only [Filter.eventually_atTop] using h
end

section
open Filter Topology
end

section
open Filter Topology
end

open Filter Topology

theorem eventual_deriv_bound {f f' : ℝ → ℝ} {ν a : ℝ}
    (hlim : Tendsto (fun t : ℝ => t ^ ν * f' t) atTop (𝓝 a)) :
    ∀ᶠ t in atTop, 0 < t ∧ |f' t| ≤ (|a| + 1) * t ^ (-ν) := by
  have h : ∀ᶠ t in atTop, |t ^ ν * f' t - a| < 1 := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds a (by norm_num : (0:ℝ) < 1))] with z hz
    simpa [Real.dist_eq] using hz
  filter_upwards [h, (eventually_gt_atTop (0 : ℝ))] with t ht htp
  have hu : |t ^ ν * f' t| ≤ |a| + 1 := by
    calc
      |t ^ ν * f' t| = |(t ^ ν * f' t - a) + a| := by ring_nf
      _ ≤ |t ^ ν * f' t - a| + |a| := abs_add_le _ _
      _ ≤ 1 + |a| := by linarith
      _ = |a| + 1 := by ring
  have hp : 0 < t ^ ν := Real.rpow_pos_of_pos htp ν
  have hi : 0 < t ^ (-ν) := Real.rpow_pos_of_pos htp (-ν)
  rw [abs_mul] at hu
  have hb : |f' t| ≤ (|a| + 1) / t ^ ν := (le_div_iff₀ hp).2 (by simpa only [abs_of_pos hp, mul_comm (t ^ ν)] using hu)
  constructor
  · exact htp
  · calc
      |f' t| ≤ (|a| + 1) / t ^ ν := hb
      _ = (|a| + 1) * t ^ (-ν) := by rw [Real.rpow_neg (le_of_lt htp)]; ring

open Filter Topology

open Filter Topology

theorem tailComparisonLimit {f g df dg : ℝ → ℝ} {N C : ℝ} (hC : 0 < C)
    (hf : ∀ z ≥ N, HasDerivAt f (df z) z) (hg : ∀ z ≥ N, HasDerivAt g (dg z) z)
    (hb : ∀ z ≥ N, |df z| ≤ C * |dg z|) (hn : ∀ z ≥ N, dg z ≠ 0)
    (hl : Tendsto g atTop (𝓝 0)) : ∃ L, Tendsto f atTop (𝓝 L) := by
  apply cauchy_map_iff_exists_tendsto.mp
  change CauchySeq f
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / C) (div_pos he hC)
  refine ⟨max N K, fun x hx y hy => ?_⟩
  have h1 := tailComparison hf hg hb hn ((le_max_left _ _).trans hx) ((le_max_left _ _).trans hy)
  have h2 := hK x ((le_max_right _ _).trans hx) y ((le_max_right _ _).trans hy)
  rw [Real.dist_eq] at h2 ⊢
  rw [lt_div_iff₀ hC] at h2
  linarith

open Filter Topology

theorem finiteLimit22 (f f' : ℝ → ℝ) (ν a : ℝ) (hν : 1 < ν)
    (hf : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hlim : Tendsto (fun t : ℝ => t ^ ν * f' t) atTop (𝓝 a)) : ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨N,hN⟩ := oma_eventually_forall_ge (hf.and (eventual_deriv_bound (f := f) hlim))
  let C := (|a| + 1) / (ν - 1)
  have hv : 0 < ν - 1 := sub_pos.mpr hν
  have hc : 0 < C := div_pos (by positivity) hv
  apply tailComparisonLimit (N := N) (C := C) (g := fun t : ℝ => t ^ (1 - ν)) (df := f') (dg := fun t : ℝ => (1-ν)*t^(-ν)) hc (fun z hz => (hN z hz).1)
  · intro z hz
    convert Real.hasDerivAt_rpow_const (p := 1-ν) (Or.inl (hN z hz).2.1.ne') using 1 <;> ring_nf
  · intro z hz
    have hp := Real.rpow_pos_of_pos (hN z hz).2.1 (-ν)
    rw [abs_mul, abs_of_neg (sub_neg.mpr hν), abs_of_pos hp]
    apply (hN z hz).2.2.trans
    dsimp [C]
    apply le_of_eq
    field_simp
    ring
  · intro z hz
    exact mul_ne_zero (sub_ne_zero.mpr hν.ne) (Real.rpow_pos_of_pos (hN z hz).2.1 (-ν)).ne'
  · convert tendsto_rpow_neg_atTop hv using 1 <;> ring_nf

open Filter Topology

section
open Filter Topology
end

section
open Filter Topology
theorem oma_second {f f' : ℝ → ℝ} {ν a L : ℝ} (hν : 1 < ν) (hf : ∀ᶠ t in atTop, HasDerivAt f (f' t) t) (hlim : Tendsto (fun t => t ^ ν * f' t) atTop (𝓝 a)) (hL : Tendsto f atTop (𝓝 L)) : Tendsto (fun t => t ^ (ν-1) * (f t-L)) atTop (𝓝 (a/(1-ν))) := by
  have hd : ∀ᶠ t : ℝ in atTop, HasDerivAt (fun x : ℝ => x^(1-ν)) ((1-ν)*t^(-ν)) t := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    convert Real.hasDerivAt_rpow_const (p := 1-ν) (Or.inl ht.ne') using 1 <;> ring_nf
  have hq : Tendsto (fun t => f' t / ((1-ν)*t^(-ν))) atTop (𝓝 (a/(1-ν))) := by
    apply (hlim.div_const (1-ν)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [Real.rpow_neg ht.le]
    field_simp
  have hz : Tendsto (fun x : ℝ => x^(1-ν)) atTop (𝓝 0) := by
    convert tendsto_rpow_neg_atTop (sub_pos.mpr hν) using 1 <;> ring_nf
  have hh := HasDerivAt.lhopital_zero_atTop (f := fun x => f x-L) (f' := f') (by filter_upwards [hf] with t ht; exact ht.sub_const L) hd (by filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht; exact mul_ne_zero (sub_ne_zero.mpr hν.ne) (Real.rpow_pos_of_pos ht _).ne') (by simpa using hL.sub_const L) hz hq
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  apply (div_eq_iff (Real.rpow_pos_of_pos ht _).ne').2
  rw [mul_right_comm, oma_rpow_cancel t ν ht, one_mul]
end

open OMA.S_arxiv_2501_05437

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := by
  intro f f' ν a hν hf hlim
  obtain ⟨L, hL⟩ := finiteLimit22 f f' ν a hν hf hlim
  exact ⟨L, hL, oma_second hν hf hlim hL⟩
