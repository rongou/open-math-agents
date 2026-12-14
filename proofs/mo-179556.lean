import OMAStatements.S_mo_179556

/- Crux: For every s : ℝ, n : ℕ and p : ℝ with 1 < p < 2, there exists
C : ℝ≥0∞ with C ≠ ⊤ such that for every finite J ⊆ ℤ and every family
u : ℤ → ℝ → ℂ whose slices u j for j ∈ J are measurable and belong to
L¹(ℝ) ∩ L²(ℝ),
  ∫⁻ x, ‖∑ j ∈ J, (u j ⋆ K_j)(x)‖ₑ ^ p
    ≤ C * ∑ j ∈ J, ∫⁻ x, ‖u j x‖ₑ ^ p,
where K_j(x) = 2^j K(2^j x) and the Schwartz kernel K is the inverse
Fourier transform of |2πξ|^s times the annular cutoff divided by
(exp(2πiξ) − 1)^n. The constant is independent of the number of scales. -/

open MeasureTheory Set Filter
open scoped ENNReal FourierTransform SchwartzMap BigOperators ContDiff BoundedContinuousFunction Topology
  RealInnerProductSpace

namespace MO179556

private theorem weight_tail (q : ℝ≥0∞) (hq : q ≠ 0) (hqt : q ≠ ⊤) (m : ℤ) :
    (∑' j : ℤ, if m ≤ j then q ^ j else 0) =
      q ^ m * ∑' n : ℕ, q ^ n := by
  let e : ℕ ≃ {j : ℤ // m ≤ j} :=
    { toFun := fun n => ⟨m + n, by omega⟩
      invFun := fun j => (j.val - m).toNat
      left_inv := by intro n; simp
      right_inv := by
        intro j
        apply Subtype.ext
        change m + (((j.val - m).toNat : ℕ) : ℤ) = j.val
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr j.property)]
        omega }
  simp_rw [← show ∀ j : ℤ, ({k : ℤ | m ≤ k} : Set ℤ).indicator
    (fun k => q ^ k) j = (if m ≤ j then q ^ j else 0) from
      fun j => Set.indicator_apply _ _ _]
  rw [← tsum_subtype]
  change (∑' j : {k : ℤ // m ≤ k}, q ^ j.val) = _
  rw [← e.tsum_eq (fun j : {k : ℤ // m ≤ k} => q ^ j.val)]
  change (∑' n : ℕ, q ^ (m + (n : ℤ))) = _
  simp only [ENNReal.zpow_add hq hqt, zpow_natCast, ENNReal.tsum_mul_left]

private theorem weight_sublevel (q t a : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) :
    (∑' j : ℤ, if t * q ^ j < a then t * q ^ j else 0) ≤
      a * ∑' n : ℕ, q ^ n := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let u := s.filter fun j => t * q ^ j < a
  by_cases hu : u.Nonempty
  · let m := u.min' hu
    have hm : t * q ^ m < a := (Finset.mem_filter.mp (u.min'_mem hu)).2
    have hmin (j : ℤ) (hjs : j ∈ s) (hj : t * q ^ j < a) : m ≤ j :=
      Finset.min'_le u j (Finset.mem_filter.mpr ⟨hjs, hj⟩)
    calc
      _ ≤ ∑ j ∈ s, t * (if m ≤ j then q ^ j else 0) := by
        apply Finset.sum_le_sum
        intro j hjs
        by_cases hj : t * q ^ j < a
        · simp [hj, hmin j hjs hj]
        · simp [hj]
      _ ≤ ∑' j : ℤ, t * (if m ≤ j then q ^ j else 0) := ENNReal.sum_le_tsum s
      _ = (t * q ^ m) * ∑' n : ℕ, q ^ n := by
        rw [ENNReal.tsum_mul_left, weight_tail q hq.ne' (hq1.trans ENNReal.one_lt_top).ne,
          mul_assoc]
      _ ≤ _ := mul_le_mul_left hm.le _
  · have hz (j : ℤ) (hj : j ∈ s) : ¬ t * q ^ j < a :=
      fun h => hu ⟨j, Finset.mem_filter.mpr ⟨hj, h⟩⟩
    rw [Finset.sum_eq_zero fun j hj => if_neg (hz j hj)]
    exact zero_le

private theorem weighted_level_bound (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (q t : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) :
    t * (∑' j : ℤ, q ^ j * volume {x : ℝ | t * q ^ j < F x}) ≤
      (∑' n : ℕ, q ^ n) * ∫⁻ x, F x := by
  let A (j : ℤ) := {x : ℝ | t * q ^ j < F x}
  have hA (j : ℤ) : MeasurableSet (A j) := measurableSet_lt measurable_const hF
  calc
    _ = ∫⁻ x : ℝ, ∑' j : ℤ, (A j).indicator (fun _ => t * q ^ j) x := by
      rw [lintegral_tsum fun j => (measurable_const.indicator (hA j)).aemeasurable,
        ← ENNReal.tsum_mul_left]
      simp only [lintegral_indicator_const (hA _), A, mul_assoc]
    _ ≤ ∫⁻ x : ℝ, (∑' n : ℕ, q ^ n) * F x := by
      apply lintegral_mono
      intro x
      simpa only [A, indicator_apply, mem_ofPred_eq, mul_comm (F x)] using
        weight_sublevel q t (F x) hq hq1
    _ = _ := lintegral_const_mul _ hF

private def difference (h : ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | n + 1, f => fun x => difference h n f (x + h) - difference h n f x

private theorem measurable_difference (h : ℝ) (n : ℕ) {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (difference h n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact (ih.comp (measurable_id.add measurable_const)).sub ih

private theorem weighted_difference_weak (h : ℤ → ℝ) (n : ℕ) (f : ℝ → ℂ)
    (hf : Measurable f) (q t : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) :
    t * (∑' j : ℤ, q ^ j *
        volume {x : ℝ | t * q ^ j < ‖difference (h j) n f x‖ₑ}) ≤
      4 ^ n * (∑' k : ℕ, q ^ k) * ∫⁻ x : ℝ, ‖f x‖ₑ := by
  induction n generalizing t with
  | zero =>
    simpa [difference] using weighted_level_bound _ hf.enorm q t hq hq1
  | succ n ih =>
    let u := t / 2
    let A (j : ℤ) := {x : ℝ | u * q ^ j < ‖difference (h j) n f x‖ₑ}
    let B (j : ℤ) := {x : ℝ | t * q ^ j < ‖difference (h j) (n + 1) f x‖ₑ}
    have ht : t = 2 * u := by
      simp [u, ENNReal.div_eq_inv_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
    have hA (j : ℤ) : MeasurableSet (A j) :=
      measurableSet_lt measurable_const (measurable_difference (h j) n hf).enorm
    have hvol (j : ℤ) : volume (B j) ≤ 2 * volume (A j) := by
      let T (x : ℝ) := x + h j
      have hT : MeasurePreserving T volume volume :=
        measurePreserving_add_right volume (h j)
      have hs : B j ⊆ T ⁻¹' A j ∪ A j := by
        intro x hx
        by_contra hx'
        have h1 : ‖difference (h j) n f (x + h j)‖ₑ ≤ u * q ^ j :=
          le_of_not_gt (fun hlt => hx' (Or.inl hlt))
        have h2 : ‖difference (h j) n f x‖ₑ ≤ u * q ^ j :=
          le_of_not_gt (fun hlt => hx' (Or.inr hlt))
        have hle : ‖difference (h j) (n + 1) f x‖ₑ ≤ t * q ^ j := by
          calc
            _ ≤ ‖difference (h j) n f (x + h j)‖ₑ + ‖difference (h j) n f x‖ₑ :=
              enorm_sub_le
            _ ≤ u * q ^ j + u * q ^ j := add_le_add h1 h2
            _ = _ := by rw [← two_mul, ht, mul_assoc]
        exact (not_lt_of_ge hle) hx
      calc
        _ ≤ volume (T ⁻¹' A j ∪ A j) := measure_mono hs
        _ ≤ volume (T ⁻¹' A j) + volume (A j) := measure_union_le _ _
        _ = _ := by rw [hT.measure_preimage (hA j).nullMeasurableSet, two_mul]
    calc
      _ ≤ t * ∑' j : ℤ, q ^ j * (2 * volume (A j)) := by
        gcongr with j
        exact hvol j
      _ = 4 * (u * ∑' j : ℤ, q ^ j * volume (A j)) := by
        simp_rw [mul_left_comm (q ^ (_ : ℤ)), ENNReal.tsum_mul_left]
        rw [ht, show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
        ac_rfl
      _ ≤ _ := by
        rw [pow_succ']
        simpa only [mul_assoc] using mul_le_mul_right (ih u) (4 : ℝ≥0∞)

private noncomputable def symbol (s ξ : ℝ) : ℂ := ((2 * Real.pi * |ξ|) ^ s : ℝ)

private theorem fourier_pair_l2 (g : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 g) x * φ x) = ∫ x, g x * (𝓕 φ) x := by
  have h := congrArg (fun u : 𝓢'(ℝ, ℂ) => u φ) (Lp.fourier_toTemperedDistribution_eq g)
  simpa only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul, mul_comm] using h.symm

private theorem ae_eq_of_schwartz_pairing {u v : ℝ → ℂ} (hu : LocallyIntegrable u volume)
    (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, u x * φ x) = ∫ x, v x * φ x) : u =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro ψ hd hs
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hs.comp_left rfl
  have hcd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := Complex.ofRealCLM.contDiff.comp hd
  have hp := h (hc.toSchwartzMap hcd)
  change (∫ x, u x * (ψ x : ℂ)) = ∫ x, v x * (ψ x : ℂ) at hp
  simpa only [Complex.real_smul, mul_comm] using hp

private theorem ae_fourier_eq_symbol_mul (s : ℝ) (hs : 0 ≤ s)
    (f : Lp ℂ 1 (volume : Measure ℝ)) (g : Lp ℂ 2 (volume : Measure ℝ))
    (hg : OMA.S_mo_179556.IsFractionalDerivative s f g) :
    ((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => symbol s ξ * (𝓕 (f : ℝ → ℂ)) ξ := by
  apply ae_eq_of_schwartz_pairing
  · exact (Lp.memLp (𝓕 g : Lp ℂ 2 (volume : Measure ℝ))).locallyIntegrable (by norm_num)
  · have hc : Continuous (symbol s) := Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const hs).comp (continuous_const.mul continuous_abs))
    exact (hc.mul (Real.Lp.fourierTransform f).continuous).locallyIntegrable
  · intro φ
    exact (fourier_pair_l2 g φ).trans (hg φ)

private theorem fourier_pair_l1 (u : ℝ → ℂ) (hu : Integrable u) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 u) x * φ x) = ∫ x, u x * (𝓕 φ) x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    (ν := (volume : Measure ℝ)) (g := (φ : ℝ → ℂ))
    Real.continuous_fourierChar continuous_inner hu φ.integrable
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact real_inner_comm a b
  rw [hflip, show ∀ (u : ℝ → ℂ),
    VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) u = 𝓕 u from
      fun _ => rfl] at h
  exact h

private theorem ae_eq_fourier_l1_l2 {u : ℝ → ℂ} (hu : Integrable u)
    (h₂ : MemLp u 2 volume) :
    ((𝓕 (h₂.toLp u) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 u := by
  apply ae_eq_of_schwartz_pairing
  · exact (Lp.memLp (𝓕 (h₂.toLp u) : Lp ℂ 2 (volume : Measure ℝ))).locallyIntegrable (by norm_num)
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hu).locallyIntegrable
  · intro φ
    rw [fourier_pair_l2, fourier_pair_l1 _ hu]
    exact integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => congrArg (· * (𝓕 φ) x) hx)

private theorem memLp_two_of_fourier {u : ℝ → ℂ} (hu : Integrable u)
    (h₂ : MemLp (𝓕 u) 2 volume) : MemLp u 2 volume := by
  let v : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (h₂.toLp (𝓕 u))
  have hv : 𝓕 v = h₂.toLp (𝓕 u) := FourierTransform.fourier_fourierInv_eq _
  refine (Lp.memLp v).ae_eq ?_
  apply ae_eq_of_schwartz_pairing ((Lp.memLp v).locallyIntegrable (by norm_num)) hu.locallyIntegrable
  intro ψ
  let φ : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
  have hφ : 𝓕 φ = ψ := FourierTransform.fourier_fourierInv_eq _
  rw [← hφ, ← fourier_pair_l2, ← fourier_pair_l1 _ hu, hv]
  exact integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => congrArg (· * φ x) hx)

private theorem memLp_two_of_derivative (s : ℝ) (hs : 0 ≤ s)
    (f : Lp ℂ 1 (volume : Measure ℝ)) (g : Lp ℂ 2 (volume : Measure ℝ))
    (hg : OMA.S_mo_179556.IsFractionalDerivative s f g) : MemLp (f : ℝ → ℂ) 2 volume := by
  apply memLp_two_of_fourier (L1.integrable_coeFn f)
  let F := Real.Lp.fourierTransform f
  let A := Icc (-1 : ℝ) 1
  have hA : MemLp (A.indicator (fun _ => ‖F‖)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc _ (Or.inr isCompact_Icc.measure_ne_top)
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 g
  refine (hA.add (Lp.memLp G).norm).mono' F.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_fourier_eq_symbol_mul s hs f g hg] with x hx
  change ‖F x‖ ≤ A.indicator (fun _ => ‖F‖) x + ‖G x‖
  by_cases h : x ∈ A
  · rw [indicator_of_mem h]
    exact (BoundedContinuousFunction.norm_coe_le_norm F x).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [indicator_of_notMem h, zero_add]
    have hX : 1 ≤ |x| := le_of_not_gt fun hh => h ⟨(abs_lt.mp hh).1.le, (abs_lt.mp hh).2.le⟩
    have hbase : 1 ≤ 2 * Real.pi * |x| := by
      have hpi := Real.pi_gt_three
      nlinarith [mul_nonneg (show 0 ≤ Real.pi - 3 by linarith) (show 0 ≤ |x| - 1 by linarith)]
    change G x = symbol s x * F x at hx
    have hpow : 0 ≤ (2 * Real.pi * |x|) ^ s := Real.rpow_nonneg (by positivity) _
    rw [hx, norm_mul, symbol, Complex.norm_real, Real.norm_of_nonneg hpow]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hbase hs)

private theorem memLp_difference {p : ℝ≥0∞} {f : ℝ → ℂ} (hf : MemLp f p volume)
    (h : ℝ) (n : ℕ) : MemLp (difference h n f) p volume := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (ih.comp_measurePreserving (measurePreserving_add_right volume h)).sub ih

private noncomputable def phase (x : ℝ) : ℂ := (Real.fourierChar x : ℂ) - 1

private theorem fourier_translate (f : ℝ → ℂ) (h x : ℝ) :
    (𝓕 (fun y => f (y + h))) x = (Real.fourierChar (h * x) : ℂ) * (𝓕 f) x := by
  have hf := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume f h) x
  simp only [Fourier.fourierIntegral_def, Function.comp_apply] at hf
  simpa only [Real.fourier_real_eq, Circle.smul_def, smul_eq_mul] using hf

private theorem fourier_sub_fun {u v : ℝ → ℂ} (hu : Integrable u) (hv : Integrable v) (x : ℝ) :
    (𝓕 (fun y => u y - v y)) x = (𝓕 u) x - (𝓕 v) x := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff x).2 hu)
    ((Real.fourierIntegral_convergent_iff x).2 hv)

private theorem fourier_difference {f : ℝ → ℂ} (hf : Integrable f) (h : ℝ) (n : ℕ) (ξ : ℝ) :
    (𝓕 (difference h n f)) ξ = phase (h * ξ) ^ n * (𝓕 f) ξ := by
  induction n with
  | zero => simp [difference]
  | succ n ih =>
    have hM := memLp_difference (memLp_one_iff_integrable.mpr hf) h n
    have hI : Integrable (difference h n f) := memLp_one_iff_integrable.mp hM
    have hT : Integrable (fun y => difference h n f (y + h)) :=
      memLp_one_iff_integrable.mp (hM.comp_measurePreserving (measurePreserving_add_right volume h))
    simp only [difference]
    rw [fourier_sub_fun hT hI,
      fourier_translate, ← sub_one_mul, ih, pow_succ', mul_assoc, phase]

private theorem norm_phase_le_two (x : ℝ) : ‖phase x‖ ≤ 2 := by
  calc
    _ ≤ ‖(Real.fourierChar x : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = _ := by
      rw [Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I, norm_one]
      norm_num

private theorem norm_phase_le_linear (x : ℝ) : ‖phase x‖ ≤ 2 * Real.pi * |x| := by
  rw [phase, Real.fourierChar_apply, mul_comm _ Complex.I]
  calc
    _ ≤ ‖2 * Real.pi * x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]

private noncomputable def weightedMeasure (w : ℤ → ℝ≥0∞) : Measure (ℤ × ℝ) :=
  Measure.sum fun j => w j • Measure.map (fun x : ℝ => (j, x)) volume

private theorem weightedMeasure_apply (w : ℤ → ℝ≥0∞) {A : Set (ℤ × ℝ)} (hA : MeasurableSet A) :
    weightedMeasure w A = ∑' j : ℤ, w j * volume {x : ℝ | (j, x) ∈ A} := by
  rw [weightedMeasure, Measure.sum_apply _ hA]
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  funext j
  have hj : Measurable (fun x : ℝ => (j, x)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hj hA]
  rfl

private theorem lintegral_weightedMeasure (w : ℤ → ℝ≥0∞) (F : ℤ × ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ z, F z ∂weightedMeasure w = ∑' j : ℤ, w j * ∫⁻ x : ℝ, F (j, x) := by
  rw [weightedMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]
  congr 1
  funext j
  have hj : Measurable (fun x : ℝ => (j, x)) := measurable_const.prodMk measurable_id
  rw [lintegral_map hF hj]

private noncomputable def weightedDifference (q : ℝ≥0∞) (h : ℤ → ℝ)
    (n : ℕ) (f : ℝ → ℂ) (z : ℤ × ℝ) : ℝ :=
  ‖difference (h z.1) n f z.2‖ / (q ^ z.1).toReal

private theorem measurable_weightedDifference (q : ℝ≥0∞) (h : ℤ → ℝ) (n : ℕ)
    (f : ℝ → ℂ) (hf : Measurable f) : Measurable (weightedDifference q h n f) := by
  apply measurable_from_prod_countable_right
  intro j
  exact (measurable_difference (h j) n hf).norm.div_const (q ^ j).toReal

private theorem weak_weightedMeasure (q : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1)
    (h : ℤ → ℝ) (n : ℕ) (f : ℝ → ℂ) (hf : Measurable f) (t : ℝ) (ht : 0 < t) :
    ENNReal.ofReal t * weightedMeasure (fun j => q ^ j) {z | t < weightedDifference q h n f z} ≤
      4 ^ n * (∑' k : ℕ, q ^ k) * ∫⁻ x : ℝ, ‖f x‖ₑ := by
  rw [weightedMeasure_apply _ (measurableSet_lt measurable_const (measurable_weightedDifference q h n f hf))]
  have hqtop := (hq1.trans ENNReal.one_lt_top).ne
  have hset (j : ℤ) : {x : ℝ | t < weightedDifference q h n f (j, x)} =
      {x : ℝ | ENNReal.ofReal t * q ^ j < ‖difference (h j) n f x‖ₑ} := by
    ext x
    have hfin := ENNReal.zpow_ne_top hq.ne' hqtop j
    have hpos := ENNReal.toReal_pos (ENNReal.zpow_pos hq.ne' hqtop j).ne' hfin
    change t < ‖difference (h j) n f x‖ / (q ^ j).toReal ↔
      ENNReal.ofReal t * q ^ j < ‖difference (h j) n f x‖ₑ
    have hmul : ENNReal.ofReal t * q ^ j = ENNReal.ofReal (t * (q ^ j).toReal) := by
      rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_toReal hfin]
    rw [lt_div_iff₀ hpos, hmul,
      ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg ht.le hpos.le)]
  change (ENNReal.ofReal t * ∑' j : ℤ, q ^ j *
    volume {x : ℝ | t < weightedDifference q h n f (j, x)}) ≤ _
  simp_rw [hset]
  exact weighted_difference_weak h n f hf q (ENNReal.ofReal t) hq hq1

private theorem tail_integrand_le {D W : ℝ≥0∞} {t p k : ℝ} (ht : 0 < t)
    (hD : ENNReal.ofReal (t ^ k) * D ≤ W) :
    D * ENNReal.ofReal (t ^ (p - 1)) ≤ W * ENNReal.ofReal (t ^ (p - 1 - k)) := by
  have hpos := Real.rpow_pos_of_pos ht k
  have hdiv : D ≤ W / ENNReal.ofReal (t ^ k) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa only [mul_comm] using hD)
  calc
    _ ≤ W / ENNReal.ofReal (t ^ k) * ENNReal.ofReal (t ^ (p - 1)) :=
      mul_le_mul_left hdiv _
    _ = _ := by
      simp only [div_eq_mul_inv, mul_assoc, mul_comm ((ENNReal.ofReal (t ^ k))⁻¹)]
      rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hpos, ← Real.rpow_sub ht]

private theorem layercake_cutoff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : X → ℝ) (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) (p R : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hR : 0 < R) (W E : ℝ≥0∞)
    (hW : ∀ t > 0, ENNReal.ofReal t * μ {x | t < v x} ≤ W)
    (hE : ∀ t > 0, ENNReal.ofReal (t ^ (2 : ℝ)) * μ {x | t < v x} ≤ E) :
    (∫⁻ x, ENNReal.ofReal (v x ^ p) ∂μ) ≤ ENNReal.ofReal p *
      (W * ENNReal.ofReal (R ^ (p - 1) / (p - 1)) +
       E * ENNReal.ofReal (R ^ (p - 2) / (2 - p))) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hv0) hv.aemeasurable (by linarith)]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := by
    ext t
    change 0 < t ↔ (0 < t ∧ t ≤ R) ∨ R < t
    constructor
    · intro ht
      rcases le_or_gt t R with htR | htR
      · exact Or.inl ⟨ht, htR⟩
      · exact Or.inr htR
    · exact fun ht => ht.elim And.left hR.trans
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  refine mul_le_mul_right (add_le_add ?_ ?_) _
  · calc
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) R, W * ENNReal.ofReal (t ^ (p - 2)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have h := tail_integrand_le (p := p) (k := 1) ht.1 (by simpa using hW t ht.1)
        simpa only [show p - 1 - 1 = p - 2 by ring] using h
      _ = _ := by
        have hI := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R)
          (r := p - 2) (by linarith)).1
        rw [lintegral_const_mul'' W (hI.aemeasurable.ennreal_ofReal),
          ← ofReal_integral_eq_lintegral_ofReal hI]
        · rw [← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith)),
            show p - 2 + 1 = p - 1 by ring, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact Real.rpow_nonneg ht.1.le _
  · calc
      _ ≤ ∫⁻ t in Ioi R, E * ENNReal.ofReal (t ^ (p - 3)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := hR.trans ht
        have h := tail_integrand_le (p := p) (k := 2) ht0 (hE t ht0)
        simpa only [show p - 1 - 2 = p - 3 by ring] using h
      _ = _ := by
        have hI := integrableOn_Ioi_rpow_of_lt (a := p - 3) (by linarith) hR
        rw [lintegral_const_mul'' E (hI.aemeasurable.ennreal_ofReal),
          ← ofReal_integral_eq_lintegral_ofReal hI]
        · rw [integral_Ioi_rpow_of_lt (by linarith) hR, show p - 3 + 1 = p - 2 by ring,
            neg_div, ← div_neg, show -(p - 2) = 2 - p by ring]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact Real.rpow_nonneg (hR.trans ht).le _

private theorem lintegral_enorm_sq (v : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫⁻ x : ℝ, ‖v x‖ₑ ^ 2) = ‖v‖ₑ ^ 2 := by
  rw [Lp.enorm_def]
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (f := (v : ℝ → ℂ)) (p := 2) (by norm_num)).symm

private theorem lintegral_enorm_sq_fourier {u : ℝ → ℂ} (hu : Integrable u)
    (h₂ : MemLp u 2 volume) :
    (∫⁻ x : ℝ, ‖(𝓕 u) x‖ₑ ^ 2) = ∫⁻ x : ℝ, ‖u x‖ₑ ^ 2 := by
  let v := h₂.toLp u
  have H (a b : ℝ → ℂ) (hab : a =ᵐ[volume] b) :
      (∫⁻ x : ℝ, ‖a x‖ₑ ^ 2) = ∫⁻ x : ℝ, ‖b x‖ₑ ^ 2 :=
    lintegral_congr_ae (hab.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hx)
  calc
    _ = ∫⁻ x : ℝ, ‖(𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) x‖ₑ ^ 2 :=
      (H _ _ (ae_eq_fourier_l1_l2 hu h₂)).symm
    _ = ‖(𝓕 v : Lp ℂ 2 (volume : Measure ℝ))‖ₑ ^ 2 := lintegral_enorm_sq _
    _ = ‖v‖ₑ ^ 2 := by simp only [← ofReal_norm, Lp.norm_fourier_eq]
    _ = ∫⁻ x : ℝ, ‖v x‖ₑ ^ 2 := (lintegral_enorm_sq v).symm
    _ = _ := H _ _ h₂.coeFn_toLp

private theorem geom_upper (q : ℝ≥0∞) (hq : q ≠ 0) (hqt : q ≠ ⊤) (m : ℤ) :
    (∑' j : ℤ, if m ≤ j then q ^ (j - m) else 0) = ∑' k : ℕ, q ^ k := by
  let e : ℤ ≃ ℤ := Equiv.addLeft m
  rw [← e.tsum_eq (fun j : ℤ => if m ≤ j then q ^ (j - m) else 0)]
  change (∑' j : ℤ, if m ≤ m + j then q ^ (m + j - m) else 0) = _
  simp only [le_add_iff_nonneg_right, add_sub_cancel_left]
  rw [weight_tail q hq hqt 0, zpow_zero, one_mul]

private theorem geom_lower (q : ℝ≥0∞) (hq : q ≠ 0) (hqt : q ≠ ⊤) (m : ℤ) :
    (∑' j : ℤ, if j ≤ m then q ^ (m - j) else 0) = ∑' k : ℕ, q ^ k := by
  rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => if j ≤ m then q ^ (m - j) else 0)]
  change (∑' j : ℤ, if -j ≤ m then q ^ (m - -j) else 0) = _
  simpa only [neg_le, sub_neg_eq_add, sub_eq_add_neg, neg_neg, add_comm m] using
    geom_upper q hq hqt (-m)

private noncomputable def scaleWeight (b : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-b))

private theorem scaleWeight_pos (b : ℝ) : 0 < scaleWeight b :=
  ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)

private theorem scaleWeight_lt_one {b : ℝ} (hb : 0 < b) : scaleWeight b < 1 := by
  rw [scaleWeight, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hb)

private theorem scaleWeight_zpow (b : ℝ) (j : ℤ) :
    scaleWeight b ^ j = ENNReal.ofReal (((2 : ℝ) ^ (-j)) ^ b) := by
  unfold scaleWeight
  rw [← ENNReal.rpow_intCast, ENNReal.ofReal_rpow_of_pos
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-b)), ← Real.rpow_mul (by norm_num)]
  rw [← Real.rpow_intCast (2 : ℝ) (-j), ← Real.rpow_mul (by norm_num), Int.cast_neg]
  congr 2 <;> ring

private theorem scaleWeight_geometric_ne_top {b : ℝ} (hb : 0 < b) :
    (∑' k : ℕ, scaleWeight b ^ k) ≠ ⊤ := by
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (scaleWeight_lt_one hb)).ne'

private theorem phase_energy_bound (b : ℝ) (hb : 0 < b) (n : ℕ) (hn : b < (2 * n : ℕ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ξ : ℝ,
      (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ b * ‖phase (ξ / (2 : ℝ) ^ j)‖ ^ (2 * n))) ≤
        C * ENNReal.ofReal ((2 * Real.pi * |ξ|) ^ b) := by
  let d : ℝ := (2 * n : ℕ) - b
  have hd : 0 < d := sub_pos.mpr hn
  let C₁ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (2 * n))
  let C₂ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ d)
  refine ⟨C₁ * (∑' k : ℕ, scaleWeight b ^ k) + C₂ * (∑' k : ℕ, scaleWeight d ^ k), ?_, ?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (scaleWeight_geometric_ne_top hb),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (scaleWeight_geometric_ne_top hd)⟩
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hn0 : 2 * n ≠ 0 := by intro h; rw [h] at hn; simp at hn; linarith
    simp [phase, zero_pow hn0, Real.zero_rpow hb.ne']
  let R := 2 * Real.pi * |ξ|
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨m, hml, hmu⟩ := exists_mem_Ico_zpow hR (by norm_num : 1 < (2 : ℝ))
  have hmu' : R ≤ (2 : ℝ) ^ m * 2 := by
    simpa only [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] using hmu.le
  let U (j : ℤ) := if j ≤ m then scaleWeight b ^ (m - j) else 0
  let V (j : ℤ) := if m ≤ j then scaleWeight d ^ (j - m) else 0
  have hU : ∑' j, U j = ∑' k : ℕ, scaleWeight b ^ k :=
    geom_lower _ (scaleWeight_pos b).ne' ENNReal.ofReal_ne_top _
  have hV : ∑' j, V j = ∑' k : ℕ, scaleWeight d ^ k :=
    geom_upper _ (scaleWeight_pos d).ne' ENNReal.ofReal_ne_top _
  calc
    _ ≤ ∑' j : ℤ, (C₁ * U j + C₂ * V j) * ENNReal.ofReal (R ^ b) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hj : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) _
      by_cases h : j ≤ m
      · have hscale : (2 : ℝ) ^ j ≤ R * (2 : ℝ) ^ (-(m - j)) := by
          calc
            _ = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m - j)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show m + -(m - j) = j by omega]
            _ ≤ _ := by gcongr
        refine le_trans ?_ (mul_le_mul_left (le_add_right (le_refl _)) _)
        dsimp only [U, C₁]
        rw [if_pos h, scaleWeight_zpow, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (R * (2 : ℝ) ^ (-(m - j))) ^ b * (2 : ℝ) ^ (2 * n) := by
            gcongr
            exact norm_phase_le_two _
          _ = _ := by rw [Real.mul_rpow hR.le (by positivity)]; ring
      · have h' : m ≤ j := le_of_lt (not_le.mp h)
        have hphase : ‖phase (ξ / (2 : ℝ) ^ j)‖ ≤ R / (2 : ℝ) ^ j := by
          apply (norm_phase_le_linear _).trans
          rw [abs_div, abs_of_pos hj, mul_div_assoc']
        have hscale : R / (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ (-(j - m)) := by
          calc
            _ ≤ ((2 : ℝ) ^ m * 2) / (2 : ℝ) ^ j := by gcongr
            _ = _ := by
              rw [mul_comm ((2 : ℝ) ^ m), ← mul_div_assoc', ← zpow_sub₀ (by norm_num),
                show m - j = -(j - m) by omega]
        refine le_trans ?_ (mul_le_mul_left (le_add_left (le_refl _)) _)
        dsimp only [V, C₂]
        rw [if_pos h', scaleWeight_zpow, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ((2 : ℝ) ^ j) ^ b * (R / (2 : ℝ) ^ j) ^ (2 * n) := by gcongr
          _ = R ^ b * (R / (2 : ℝ) ^ j) ^ d := by
            rw [← Real.rpow_natCast, show ((2 * n : ℕ) : ℝ) = b + d by dsimp [d]; ring,
              Real.rpow_add (div_pos hR hj), Real.div_rpow hR.le hj.le b]
            field_simp [ne_of_gt (Real.rpow_pos_of_pos hj b)]
          _ ≤ R ^ b * (2 * (2 : ℝ) ^ (-(j - m))) ^ d := by gcongr <;> positivity
          _ = _ := by
            rw [Real.mul_rpow (x := (2 : ℝ)) (y := (2 : ℝ) ^ (-(j - m)))
              (by norm_num) (by positivity)]
            ring
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hU, hV]

private theorem scaleWeight_zpow_neg (b : ℝ) (j : ℤ) :
    scaleWeight b ^ j = ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-b)) := by
  rw [scaleWeight_zpow, zpow_neg, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

private theorem lintegral_weightedMoment (b : ℝ) (h : ℤ → ℝ) (n : ℕ)
    (f : ℝ → ℂ) (hf : Measurable f) (p : ℝ) (hp : 0 < p) :
    (∫⁻ z, ENNReal.ofReal (weightedDifference (scaleWeight b) h n f z ^ p)
        ∂weightedMeasure (fun j => scaleWeight b ^ j)) =
      ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (b * (p - 1))) *
        ∫⁻ x : ℝ, ‖difference (h j) n f x‖ₑ ^ p := by
  let F := weightedDifference (scaleWeight b) h n f
  have hF : Measurable F := measurable_weightedDifference _ _ _ _ hf
  rw [lintegral_weightedMeasure _ _ (hF.pow measurable_const).ennreal_ofReal]
  congr 1
  funext j
  have hD := (measurable_difference (h j) n hf)
  have hleft : Measurable (fun x : ℝ => ENNReal.ofReal (F (j, x) ^ p)) :=
    (hF.comp (measurable_const.prodMk measurable_id) |>.pow measurable_const).ennreal_ofReal
  have hright : Measurable (fun x : ℝ => ‖difference (h j) n f x‖ₑ ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hD.enorm
  rw [← lintegral_const_mul _ hleft, ← lintegral_const_mul _ hright]
  apply lintegral_congr
  intro x
  have hpos : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hw : 0 < ((2 : ℝ) ^ j) ^ (-b) := Real.rpow_pos_of_pos hpos _
  change scaleWeight b ^ j * ENNReal.ofReal
    ((‖difference (h j) n f x‖ / (scaleWeight b ^ j).toReal) ^ p) = _
  rw [scaleWeight_zpow_neg, ENNReal.toReal_ofReal hw.le, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ← ENNReal.ofReal_mul hw.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)]
  congr 1
  rw [Real.div_rpow (norm_nonneg _) hw.le, ← Real.rpow_mul hpos.le, div_eq_mul_inv,
    ← Real.rpow_neg hpos.le, mul_left_comm, ← Real.rpow_add hpos, mul_comm]
  congr 1 <;> ring

private theorem symbol_enorm_sq (b ξ : ℝ) :
    ‖symbol (b / 2) ξ‖ₑ ^ 2 = ENNReal.ofReal ((2 * Real.pi * |ξ|) ^ b) := by
  have h : 0 ≤ 2 * Real.pi * |ξ| := by positivity
  rw [← ofReal_norm, symbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h _),
    ← ENNReal.ofReal_pow (Real.rpow_nonneg h _), ← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

private theorem weighted_energy_bound (b : ℝ) (hb : 0 < b) (n : ℕ) (hn : b < (2 * n : ℕ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : ℝ → ℂ) (g : Lp ℂ 2 (volume : Measure ℝ)),
      Measurable f → Integrable f → MemLp f 2 volume →
      (((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ => symbol (b / 2) ξ * (𝓕 f) ξ) →
      (∫⁻ z, ENNReal.ofReal
        (weightedDifference (scaleWeight b) (fun j => ((2 : ℝ) ^ j)⁻¹) n f z ^ (2 : ℝ))
          ∂weightedMeasure (fun j => scaleWeight b ^ j)) ≤ C * ‖g‖ₑ ^ 2 := by
  obtain ⟨C, hC, hsum⟩ := phase_energy_bound b hb n hn
  refine ⟨C, hC, ?_⟩
  intro f g hf h₁ h₂ hg
  let Q (j : ℤ) (ξ : ℝ) :=
    ENNReal.ofReal (((2 : ℝ) ^ j) ^ b * ‖phase (ξ / (2 : ℝ) ^ j)‖ ^ (2 * n))
  let F (ξ : ℝ) := ‖(𝓕 f) ξ‖ₑ ^ (2 : ℕ)
  have hphase : Continuous phase :=
    (continuous_subtype_val.comp Real.continuous_fourierChar).sub continuous_const
  have hQ (j : ℤ) : Measurable (Q j) := by
    refine ((continuous_const.mul ((hphase.comp (continuous_id.div_const _)).norm.pow _))).measurable.ennreal_ofReal
  have hF : Measurable F :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h₁).measurable.enorm.pow_const _
  have hterm (j : ℤ) :
      ENNReal.ofReal (((2 : ℝ) ^ j) ^ b) *
        (∫⁻ x : ℝ, ‖difference (((2 : ℝ) ^ j)⁻¹) n f x‖ₑ ^ (2 : ℕ)) =
        ∫⁻ ξ : ℝ, Q j ξ * F ξ := by
    have hI : Integrable (difference (((2 : ℝ) ^ j)⁻¹) n f) :=
      memLp_one_iff_integrable.mp (memLp_difference (memLp_one_iff_integrable.mpr h₁) _ _)
    rw [← lintegral_enorm_sq_fourier hI (memLp_difference h₂ _ _)]
    have hM : Measurable (fun ξ : ℝ => ‖(𝓕 (difference (((2 : ℝ) ^ j)⁻¹) n f)) ξ‖ₑ ^ (2 : ℕ)) :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hI).measurable.enorm.pow_const _
    rw [← lintegral_const_mul _ hM]
    apply lintegral_congr
    intro ξ
    rw [fourier_difference h₁, enorm_mul, mul_pow, enorm_pow, ← pow_mul, Nat.mul_comm n 2]
    dsimp only [Q, F]
    rw [div_eq_mul_inv, mul_comm ξ, ENNReal.ofReal_mul
      (Real.rpow_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j) b),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_assoc]
  rw [lintegral_weightedMoment b _ n f hf 2 (by norm_num)]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, ENNReal.rpow_two]
  simp_rw [hterm]
  have hTonelli : (∫⁻ ξ : ℝ, ∑' j : ℤ, Q j ξ * F ξ) = ∑' j : ℤ, ∫⁻ ξ : ℝ, Q j ξ * F ξ :=
    lintegral_tsum (fun j => ((hQ j).mul hF).aemeasurable)
  rw [← hTonelli]
  calc
    _ ≤ ∫⁻ ξ : ℝ, (C * ‖symbol (b / 2) ξ‖ₑ ^ 2) * F ξ := by
      apply lintegral_mono
      intro ξ
      change (∑' j : ℤ, Q j ξ * F ξ) ≤ (C * ‖symbol (b / 2) ξ‖ₑ ^ 2) * F ξ
      rw [ENNReal.tsum_mul_right, symbol_enorm_sq]
      exact mul_le_mul_left (hsum ξ) _
    _ = ∫⁻ ξ : ℝ, C * ‖(𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ₑ ^ 2 := by
      apply lintegral_congr_ae
      filter_upwards [hg] with ξ hξ
      simp [hξ, F, enorm_mul, mul_pow, mul_assoc]
    _ = _ := by
      rw [lintegral_const_mul'' _ ((Lp.aestronglyMeasurable
        (𝓕 g : Lp ℂ 2 (volume : Measure ℝ))).aemeasurable.enorm.pow_const 2),
        lintegral_enorm_sq]
      simp only [← ofReal_norm, Lp.norm_fourier_eq]

private theorem layercake_interpolate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : X → ℝ) (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x)
    (p : ℝ) (hp : 1 < p) (hp2 : p < 2) (W E : ℝ) (hW0 : 0 ≤ W) (hE0 : 0 ≤ E)
    (hW : ∀ t > 0, ENNReal.ofReal t * μ {x | t < v x} ≤ ENNReal.ofReal W)
    (hE : (∫⁻ x, ENNReal.ofReal (v x ^ (2 : ℝ)) ∂μ) ≤ ENNReal.ofReal E) :
    (∫⁻ x, ENNReal.ofReal (v x ^ p) ∂μ) ≤
      ENNReal.ofReal (p * (1 / (p - 1) + 1 / (2 - p)) * W ^ (2 - p) * E ^ (p - 1)) := by
  have hTail (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal (t ^ (2 : ℝ)) * μ {x | t < v x} ≤ ENNReal.ofReal E := by
    refine le_trans ?_ ((mul_meas_ge_le_lintegral
      (hv.pow measurable_const).ennreal_ofReal (ENNReal.ofReal (t ^ (2 : ℝ)))).trans hE)
    apply mul_le_mul_right
    apply measure_mono
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le (le_of_lt hx) (by norm_num))
  have hz (h : W = 0 ∨ E = 0) (t : ℝ) (ht : 0 < t) : μ {x | t < v x} = 0 := by
    rcases h with h | h
    · have hh := hW t ht
      rw [h, ENNReal.ofReal_zero, le_zero_iff, mul_eq_zero] at hh
      exact hh.resolve_left (ENNReal.ofReal_pos.mpr ht).ne'
    · have hh := hTail t ht
      rw [h, ENNReal.ofReal_zero, le_zero_iff, mul_eq_zero] at hh
      exact hh.resolve_left (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht _)).ne'
  by_cases hzero : W = 0 ∨ E = 0
  · have h := layercake_cutoff μ v hv hv0 p 1 hp hp2 zero_lt_one 0 0
      (fun t ht => by simp [hz hzero t ht]) (fun t ht => by simp [hz hzero t ht])
    exact (by simpa using h : (∫⁻ x, ENNReal.ofReal (v x ^ p) ∂μ) ≤ 0).trans zero_le
  have hWp := lt_of_le_of_ne hW0 (Ne.symm (fun h => hzero (Or.inl h)))
  have hEp := lt_of_le_of_ne hE0 (Ne.symm (fun h => hzero (Or.inr h)))
  let R := E / W
  have hR : 0 < R := div_pos hEp hWp
  refine (layercake_cutoff μ v hv hv0 p R hp hp2 hR _ _ hW hTail).trans_eq ?_
  have h₁ : W * R ^ (p - 1) = W ^ (2 - p) * E ^ (p - 1) := by
    have hw : W / W ^ (p - 1) = W ^ (2 - p) := by
      simpa only [Real.rpow_one, show 1 - (p - 1) = 2 - p by ring] using
        (Real.rpow_sub hWp 1 (p - 1)).symm
    calc
      _ = (W / W ^ (p - 1)) * E ^ (p - 1) := by
        dsimp [R]
        rw [Real.div_rpow hE0 hW0]
        ring
      _ = _ := by rw [hw]
  have h₂ : E * R ^ (p - 2) = W ^ (2 - p) * E ^ (p - 1) := by
    rw [← h₁, show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hR, Real.rpow_one,
      ← mul_assoc, show W * R = E by dsimp [R]; field_simp]
  rw [← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_mul hE0, ← ENNReal.ofReal_add
    (by positivity) (by positivity), ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  rw [← mul_div_assoc, ← mul_div_assoc, h₁, h₂]
  ring

private noncomputable def synthesisBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def annulusCutoff (x : ℝ) : ℝ :=
  synthesisBump x - synthesisBump (2 * x)

private theorem annulusCutoff_small {x : ℝ} (hx : |x| ≤ 1 / 16) : annulusCutoff x = 0 := by
  have h₁ : synthesisBump x = 1 := synthesisBump.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, synthesisBump]
    linarith)
  have h₂ : synthesisBump (2 * x) = 1 := synthesisBump.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, synthesisBump, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith)
  simp [annulusCutoff, h₁, h₂]

private theorem annulusCutoff_large {x : ℝ} (hx : 1 / 4 ≤ |x|) : annulusCutoff x = 0 := by
  have h₁ : synthesisBump x = 0 := synthesisBump.zero_of_le_dist (by
    simpa [synthesisBump, Real.dist_eq] using hx)
  have h₂ : synthesisBump (2 * x) = 0 := synthesisBump.zero_of_le_dist (by
    simp only [Real.dist_eq, sub_zero, synthesisBump, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith)
  simp [annulusCutoff, h₁, h₂]

private theorem phase_ne_zero {x : ℝ} (hx : x ≠ 0) (hx' : |x| < 1) : phase x ≠ 0 := by
  intro h
  rw [phase, sub_eq_zero, Real.fourierChar_apply, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num] at hk
  have hkim := congrArg Complex.im hk
  norm_num [Complex.mul_im, Complex.mul_re] at hkim
  have hxk : x = (k : ℝ) := by
    have hzero : (2 * Real.pi) * (x - (k : ℝ)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by positivity))
  have hk' : -1 < k ∧ k < 1 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hx'
    rw [hxk] at hl hu
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  exact hx (by rw [hxk, show k = 0 by omega]; norm_num)

private noncomputable def synthesisMultiplier (s : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  symbol s x * (annulusCutoff x : ℂ) / phase x ^ n

private theorem synthesisMultiplier_identity (s : ℝ) (n : ℕ) (x : ℝ) :
    synthesisMultiplier s n x * phase x ^ n = symbol s x * (annulusCutoff x : ℂ) := by
  by_cases hsmall : |x| ≤ 1 / 16
  · simp [synthesisMultiplier, annulusCutoff_small hsmall]
  by_cases hlarge : 1 / 4 ≤ |x|
  · simp [synthesisMultiplier, annulusCutoff_large hlarge]
  have hx : x ≠ 0 := by intro h; norm_num [h] at hsmall
  exact div_mul_cancel₀ _ (pow_ne_zero n (phase_ne_zero hx (by linarith)))

private theorem contDiff_phase : ContDiff ℝ ∞ phase := by
  change ContDiff ℝ ∞ (fun x : ℝ => (Real.fourierChar x : ℂ) - 1)
  simp only [Real.fourierChar_apply]
  have h : ContDiff ℝ ∞ (fun x : ℝ => ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
  exact h.cexp.sub contDiff_const

private theorem contDiff_synthesisMultiplier (s : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (synthesisMultiplier s n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hsmall : |x| < 1 / 16
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const hsmall] with y hy
    simp [synthesisMultiplier, annulusCutoff_small hy.le]
  by_cases hlarge : 1 / 4 < |x|
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually_const_lt hlarge] with y hy
    simp [synthesisMultiplier, annulusCutoff_large hy.le]
  have hx : x ≠ 0 := by intro h; norm_num [h] at hsmall
  have hbase : ContDiffAt ℝ ∞ (fun y : ℝ => 2 * Real.pi * |y|) x :=
    contDiffAt_const.mul (contDiffAt_abs hx)
  have hpow : ContDiffAt ℝ ∞ (fun y : ℝ => y ^ s) (2 * Real.pi * |x|) :=
    Real.contDiffAt_rpow_const_of_ne (by positivity)
  have hsymbol : ContDiffAt ℝ ∞ (symbol s) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.fun_comp x (hpow.fun_comp x hbase)
  have hcut : ContDiff ℝ ∞ annulusCutoff :=
    synthesisBump.contDiff.sub (synthesisBump.contDiff.comp (contDiff_const.mul contDiff_id))
  have hnum := hsymbol.mul (Complex.ofRealCLM.contDiff.comp hcut).contDiffAt
  have hden := (contDiff_phase.contDiffAt (x := x)).pow n
  have hne := pow_ne_zero n (phase_ne_zero hx (by linarith))
  have heq : synthesisMultiplier s n =
      fun y : ℝ => symbol s y * (annulusCutoff y : ℂ) * (phase y ^ n)⁻¹ := by
    funext y
    exact div_eq_mul_inv _ _
  rw [heq]
  simpa only [Pi.inv_apply, Function.comp_apply, Complex.ofRealCLM_apply] using hnum.mul (hden.inv hne)

private noncomputable def synthesisKernel (s : ℝ) (n : ℕ) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ ((HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-(1 / 4) : ℝ)) (b := 1 / 4))
    (by
      intro x hx
      by_contra h
      have h' : 1 / 4 ≤ |x| := le_of_not_gt fun hh =>
        h ⟨(abs_lt.mp hh).1.le, (abs_lt.mp hh).2.le⟩
      exact hx (by simp [synthesisMultiplier, annulusCutoff_large h']))) |>.toSchwartzMap
        (contDiff_synthesisMultiplier s n))

private theorem fourier_synthesisKernel (s : ℝ) (n : ℕ) (x : ℝ) :
    (𝓕 (synthesisKernel s n)) x = synthesisMultiplier s n x := by
  unfold synthesisKernel
  rw [FourierTransform.fourier_fourierInv_eq]
  rfl

private theorem annulusCutoff_sum (a : ℤ) (N : ℕ) (ξ : ℝ) :
    (∑ k ∈ Finset.range N, annulusCutoff (ξ / (2 : ℝ) ^ (a + (k : ℤ)))) =
      synthesisBump (ξ / (2 : ℝ) ^ (a + (N : ℤ) - 1)) -
        synthesisBump (ξ / (2 : ℝ) ^ (a - 1)) := by
  have hz (j : ℤ) : 2 * (ξ / (2 : ℝ) ^ j) = ξ / (2 : ℝ) ^ (j - 1) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, div_div_eq_mul_div]
    ring
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, annulusCutoff, hz, Nat.cast_succ,
      show a + ((N : ℤ) + 1) - 1 = a + (N : ℤ) by omega]
    ring

private theorem annulusCutoff_overlap (ξ : ℝ) {j k : ℤ}
    (hj : annulusCutoff (ξ / (2 : ℝ) ^ j) ≠ 0)
    (hk : annulusCutoff (ξ / (2 : ℝ) ^ k) ≠ 0) : k ≤ j + 1 := by
  have hj' : |ξ / (2 : ℝ) ^ j| < 1 / 4 :=
    lt_of_not_ge fun h => hj (annulusCutoff_large h)
  have hk' : 1 / 16 < |ξ / (2 : ℝ) ^ k| :=
    lt_of_not_ge fun h => hk (annulusCutoff_small h)
  have hjpos : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hkpos : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  rw [abs_div, abs_of_pos hjpos, div_lt_iff₀ hjpos] at hj'
  rw [abs_div, abs_of_pos hkpos, lt_div_iff₀ hkpos] at hk'
  by_contra! hc
  have hh : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ k :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hh
  norm_num at hh
  linarith

private theorem dyadic_pos (j : ℤ) : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) _

private noncomputable def scaledKernel (s : ℝ) (n : ℕ) (j : ℤ) (x : ℝ) : ℂ :=
  ((2 : ℝ) ^ j) • synthesisKernel s n (((2 : ℝ) ^ j) * x)

private theorem integrable_scaledKernel (s : ℝ) (n : ℕ) (j : ℤ) :
    Integrable (scaledKernel s n j) :=
  ((synthesisKernel s n).integrable.comp_mul_left' (dyadic_pos j).ne').smul ((2 : ℝ) ^ j)

private theorem integral_norm_scaledKernel (s : ℝ) (n : ℕ) (j : ℤ) :
    (∫ x, ‖scaledKernel s n j x‖) = ∫ x, ‖synthesisKernel s n x‖ := by
  have ha := dyadic_pos j
  simp_rw [scaledKernel, norm_smul, Real.norm_of_nonneg ha.le, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun x => ‖synthesisKernel s n x‖),
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

private theorem fourier_scaledKernel (s : ℝ) (n : ℕ) (j : ℤ) (ξ : ℝ) :
    𝓕 (scaledKernel s n j) ξ = synthesisMultiplier s n (ξ / (2 : ℝ) ^ j) := by
  let a : ℝ := (2 : ℝ) ^ j
  have ha : 0 < a := dyadic_pos j
  let F (x : ℝ) : ℂ := (Real.fourierChar (-(x * (ξ / a))) : ℂ) • synthesisKernel s n x
  have hF (x : ℝ) : F (a * x) =
      (Real.fourierChar (-(x * ξ)) : ℂ) • synthesisKernel s n (a * x) := by
    dsimp [F]
    rw [show a * x * (ξ / a) = x * ξ by field_simp]
  calc
    _ = a • ∫ x : ℝ, F (a * x) := by
      rw [Real.fourier_real_eq, ← integral_smul]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        change (Real.fourierChar (-(x * ξ)) : ℂ) •
          (a • synthesisKernel s n (a * x)) = a • F (a * x)
        rw [hF]
        exact smul_comm _ _ _)
    _ = ∫ x : ℝ, F x := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), smul_smul,
        mul_inv_cancel₀ ha.ne', one_smul]
    _ = _ := by
      rw [← fourier_synthesisKernel, SchwartzMap.fourier_coe, Real.fourier_real_eq]
      rfl

open scoped Convolution
open ContinuousLinearMap

private noncomputable def finiteSynthesis (s : ℝ) (n : ℕ) (J : Finset ℤ)
    (u : ℤ → ℝ → ℂ) : ℝ → ℂ :=
  fun x => ∑ j ∈ J, (u j ⋆[mul ℂ ℂ] scaledKernel s n j) x

private theorem integrable_finiteSynthesis (s : ℝ) (n : ℕ) (J : Finset ℤ)
    {u : ℤ → ℝ → ℂ} (hu : ∀ j ∈ J, Integrable (u j)) :
    Integrable (finiteSynthesis s n J u) :=
  integrable_finsetSum J (fun j hj => (hu j hj).integrable_convolution _ (integrable_scaledKernel s n j))

private theorem fourier_finiteSynthesis (s : ℝ) (n : ℕ) (J : Finset ℤ)
    {u : ℤ → ℝ → ℂ} (hu : ∀ j ∈ J, Integrable (u j)) (ξ : ℝ) :
    𝓕 (finiteSynthesis s n J u) ξ =
      ∑ j ∈ J, 𝓕 (u j) ξ * synthesisMultiplier s n (ξ / (2 : ℝ) ^ j) := by
  rw [Real.fourier_real_eq]
  simp only [finiteSynthesis, Circle.smul_def, Finset.smul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    have h : (∫ x : ℝ, (Real.fourierChar (-(x * ξ)) : ℂ) •
        (u j ⋆[mul ℂ ℂ] scaledKernel s n j) x) =
        𝓕 (u j ⋆[mul ℂ ℂ] scaledKernel s n j) ξ := (Real.fourier_real_eq _ _).symm
    rw [h, Real.fourier_mul_convolution_eq (hu j hj)
      (integrable_scaledKernel s n j), fourier_scaledKernel]
  · intro j hj
    simpa only [Real.inner_apply, Circle.smul_def] using (Real.fourierIntegral_convergent_iff ξ).2
      ((hu j hj).integrable_convolution (mul ℂ ℂ) (integrable_scaledKernel s n j))

private theorem convolutionExistsAt_scaledKernel (s : ℝ) (n : ℕ) (j : ℤ)
    {u : ℝ → ℂ} (hu : Integrable u) (x : ℝ) :
    ConvolutionExistsAt u (scaledKernel s n j) x (mul ℂ ℂ) volume := by
  have hK : Continuous (scaledKernel s n j) := by
    unfold scaledKernel
    exact (continuous_const (y := (2 : ℝ) ^ j)).smul ((synthesisKernel s n).continuous.comp
      (continuous_const.mul continuous_id))
  have hB (t : ℝ) : ‖scaledKernel s n j t‖ ≤ (2 : ℝ) ^ j *
      SchwartzMap.seminorm ℝ 0 0 (synthesisKernel s n) := by
    rw [scaledKernel, norm_smul, Real.norm_of_nonneg (dyadic_pos j).le]
    exact mul_le_mul_of_nonneg_left (by simpa using
      SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (synthesisKernel s n) 0 (((2 : ℝ) ^ j) * t))
      (dyadic_pos j).le
  refine (hu.norm.mul_const ((2 : ℝ) ^ j * SchwartzMap.seminorm ℝ 0 0
    (synthesisKernel s n))).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact hu.aestronglyMeasurable.convolution_integrand_snd _
      hK.aestronglyMeasurable x
  · rw [ContinuousLinearMap.mul_apply', norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private theorem finiteSynthesis_add (s : ℝ) (n : ℕ) (J : Finset ℤ)
    {u v : ℤ → ℝ → ℂ} (hu : ∀ j ∈ J, Integrable (u j))
    (hv : ∀ j ∈ J, Integrable (v j)) (x : ℝ) :
    finiteSynthesis s n J (u + v) x =
      finiteSynthesis s n J u x + finiteSynthesis s n J v x := by
  unfold finiteSynthesis
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact (convolutionExistsAt_scaledKernel s n j (hu j hj) x).add_distrib
    (convolutionExistsAt_scaledKernel s n j (hv j hj) x)

private theorem finiteSynthesis_one (s : ℝ) (n : ℕ) (J : Finset ℤ)
    {u : ℤ → ℝ → ℂ} (hu : ∀ j ∈ J, Integrable (u j)) :
    (∫⁻ x, ‖finiteSynthesis s n J u x‖ₑ) ≤
      ENNReal.ofReal (∫ x, ‖synthesisKernel s n x‖) *
        ∑ j ∈ J, ∫⁻ x, ‖u j x‖ₑ := by
  let K j := scaledKernel s n j
  let Q j := (fun x => ‖u j x‖) ⋆[mul ℝ ℝ] (fun x => ‖K j x‖)
  have hQ j (hj : j ∈ J) : Integrable (Q j) :=
    (hu j hj).norm.integrable_convolution _ (integrable_scaledKernel s n j).norm
  have hQ0 j x : 0 ≤ Q j x := integral_nonneg fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound j x : ‖(u j ⋆[mul ℂ ℂ] K j) x‖ ≤ Q j x := by
    simpa only [Q, convolution_def, ContinuousLinearMap.mul_apply', norm_mul] using
      (norm_integral_le_integral_norm (f := fun t : ℝ => u j t * K j (x - t)))
  calc
    _ ≤ ∫⁻ x : ℝ, ∑ j ∈ J, ENNReal.ofReal (Q j x) := by
      apply lintegral_mono
      intro x
      change ‖finiteSynthesis s n J u x‖ₑ ≤ ∑ j ∈ J, ENNReal.ofReal (Q j x)
      rw [← ofReal_norm, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hQ0 j x)]
      exact ENNReal.ofReal_le_ofReal
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hbound j x))
    _ = _ := by
      rw [lintegral_finsetSum' J (fun j hj => (hQ j hj).aemeasurable.ennreal_ofReal),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← ofReal_integral_eq_lintegral_ofReal (hQ j hj) (ae_of_all _ (hQ0 j)),
        ← ofReal_integral_norm_eq_lintegral_enorm (hu j hj)]
      change ENNReal.ofReal (∫ x, Q j x) = _
      rw [integral_convolution _ (hu j hj).norm (integrable_scaledKernel s n j).norm,
        ContinuousLinearMap.mul_apply', integral_norm_scaledKernel, mul_comm,
        ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _)]

private theorem synthesisMultiplier_norm_le (s : ℝ) (n : ℕ) (ξ : ℝ) :
    ‖synthesisMultiplier s n ξ‖ ≤ ∫ x, ‖synthesisKernel s n x‖ := by
  rw [← fourier_synthesisKernel, SchwartzMap.fourier_coe]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) _ _

private theorem finiteSynthesis_fourier_sq_bound (s : ℝ) (n : ℕ) (J : Finset ℤ)
    {u : ℤ → ℝ → ℂ} (hu : ∀ j ∈ J, Integrable (u j)) (ξ : ℝ) :
    ‖𝓕 (finiteSynthesis s n J u) ξ‖ ^ 2 ≤
      (2 * (∫ x, ‖synthesisKernel s n x‖) ^ 2) * ∑ j ∈ J, ‖𝓕 (u j) ξ‖ ^ 2 := by
  classical
  let M := ∫ x, ‖synthesisKernel s n x‖
  let A := J.filter (fun j => annulusCutoff (ξ / (2 : ℝ) ^ j) ≠ 0)
  let m (j : ℤ) := synthesisMultiplier s n (ξ / (2 : ℝ) ^ j)
  have hA : A.card ≤ 2 := by
    by_cases hnA : A.Nonempty
    · let a := A.min' hnA
      have ha := (Finset.mem_filter.mp (A.min'_mem hnA)).2
      refine (Finset.card_le_card (t := {a, a + 1}) ?_).trans Finset.card_le_two
      intro j hj
      have hlow : a ≤ j := A.min'_le j hj
      have hupp : j ≤ a + 1 := annulusCutoff_overlap ξ ha (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hnA]
  have hsum : (∑ j ∈ A, 𝓕 (u j) ξ * m j) =
      ∑ j ∈ J, 𝓕 (u j) ξ * m j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · rfl
    · simp [m, synthesisMultiplier, not_ne_iff.mp h]
  rw [fourier_finiteSynthesis s n J hu, ← hsum]
  change _ ≤ (2 * M ^ 2) * _
  calc
    _ ≤ (∑ j ∈ A, ‖𝓕 (u j) ξ‖ * ‖m j‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul] using norm_sum_le A (fun j => 𝓕 (u j) ξ * m j)
    _ ≤ (∑ j ∈ A, ‖𝓕 (u j) ξ‖ ^ 2) * ∑ j ∈ A, ‖m j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq A _ _
    _ ≤ _ := by
      rw [mul_comm (2 * M ^ 2)]
      apply mul_le_mul
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)
      · calc
          _ ≤ ∑ _j ∈ A, M ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (synthesisMultiplier_norm_le _ _ _) 2
          _ = (A.card : ℝ) * M ^ 2 := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (sq_nonneg _)
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem finiteSynthesis_two (s : ℝ) (n : ℕ) (J : Finset ℤ)
    {u : ℤ → ℝ → ℂ} (hu : ∀ j ∈ J, Integrable (u j))
    (hu₂ : ∀ j ∈ J, MemLp (u j) 2 volume) :
    MemLp (finiteSynthesis s n J u) 2 volume ∧
    (∫⁻ x, ‖finiteSynthesis s n J u x‖ₑ ^ (2 : ℕ)) ≤
      (2 * (ENNReal.ofReal (∫ x, ‖synthesisKernel s n x‖)) ^ (2 : ℕ)) *
        ∑ j ∈ J, ∫⁻ x, ‖u j x‖ₑ ^ (2 : ℕ) := by
  let M := ∫ x, ‖synthesisKernel s n x‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let F := 𝓕 (finiteSynthesis s n J u)
  let U j := 𝓕 (u j)
  have hcont {v : ℝ → ℂ} (hv : Integrable v) : Continuous (𝓕 v) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hv
  have hI := integrable_finiteSynthesis s n J hu
  have hF : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (hcont hI).aestronglyMeasurable).2
    have hQ : Integrable (fun x => (2 * M ^ 2) * ∑ j ∈ J, ‖U j x‖ ^ 2) := by
      apply Integrable.const_mul
      apply integrable_finsetSum J
      intro j hj
      have ha : MemLp (U j) 2 volume :=
        (Lp.memLp (𝓕 ((hu₂ j hj).toLp (u j)) : Lp ℂ 2 volume)).ae_eq
          (ae_eq_fourier_l1_l2 (hu j hj) (hu₂ j hj))
      exact (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha
    refine hQ.mono' ((hcont hI).norm.pow _).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact finiteSynthesis_fourier_sq_bound s n J hu ξ
  have h₂ := memLp_two_of_fourier hI hF
  refine ⟨h₂, ?_⟩
  rw [← lintegral_enorm_sq_fourier hI h₂]
  calc
    _ ≤ ∫⁻ ξ : ℝ, (2 * ENNReal.ofReal M ^ (2 : ℕ)) *
        ∑ j ∈ J, ‖U j ξ‖ₑ ^ (2 : ℕ) := by
      apply lintegral_mono
      intro ξ
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow hM,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg ‖U j ξ‖)]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (finiteSynthesis_fourier_sq_bound s n J hu ξ)
    _ = _ := by
      have hmeas j (hj : j ∈ J) : Measurable (fun ξ => ‖U j ξ‖ₑ ^ (2 : ℕ)) :=
        (hcont (hu j hj)).measurable.enorm.pow_const _
      rw [lintegral_const_mul _ (Finset.measurable_sum _ hmeas),
        lintegral_finsetSum J hmeas]
      congr 1
      exact Finset.sum_congr rfl fun j hj => lintegral_enorm_sq_fourier (hu j hj) (hu₂ j hj)

private noncomputable def heightMoment (R : Set (ℝ × ℝ)) (w : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, R.indicator (fun z => w z.2) (t, x)

private theorem measurable_heightMoment {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) : Measurable (heightMoment R w) :=
  ((hw.comp measurable_snd).indicator hR).lintegral_prod_right'

private theorem heightMoment_swap {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {a : ℝ → ℝ≥0∞} (ha : Measurable a) :
    (∫⁻ t in Ioi (0 : ℝ), heightMoment R w t * a t) =
      ∫⁻ x : ℝ, w x * ∫⁻ t in {t | (t, x) ∈ R}, a t
        ∂(volume.restrict (Ioi (0 : ℝ))) := by
  let H : ℝ × ℝ → ℝ≥0∞ := fun z => R.indicator (fun y => w y.2) z * a z.1
  have hH : Measurable H := ((hw.comp measurable_snd).indicator hR).mul (ha.comp measurable_fst)
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : ℝ, H (t, x) := by
      apply lintegral_congr
      intro t
      exact (lintegral_mul_const _ (((hw.comp measurable_snd).indicator hR).comp
        (measurable_const.prodMk measurable_id))).symm
    _ = ∫⁻ x : ℝ, ∫⁻ t in Ioi (0 : ℝ), H (t, x) :=
      lintegral_lintegral_swap hH.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      have hset : MeasurableSet {t : ℝ | (t, x) ∈ R} :=
        (measurable_id.prodMk measurable_const) hR
      rw [← lintegral_indicator hset, ← lintegral_const_mul _ (ha.indicator hset)]
      apply lintegral_congr
      intro t
      by_cases ht : (t, x) ∈ R
      · simp [H, ht]
      · simp [H, ht]

private theorem height_integral_high {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    (∫⁻ t in Iio r, ENNReal.ofReal (t ^ (p - 2)) ∂(volume.restrict (Ioi (0 : ℝ)))) =
      ENNReal.ofReal (r ^ (p - 1) / (p - 1)) := by
  rw [Measure.restrict_restrict measurableSet_Iio,
    show Iio r ∩ Ioi (0 : ℝ) = Ioo 0 r by ext x; simp [and_comm],
    restrict_Ioo_eq_restrict_Ioc]
  have hI := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
    (r := p - 2) (by linarith)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hI]
  · rw [← intervalIntegral.integral_of_le hr, integral_rpow (Or.inl (by linarith)),
      show p - 2 + 1 = p - 1 by ring, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _

private theorem height_integral_low {p r : ℝ} (hp : p < 2) (hr : 0 < r) :
    (∫⁻ t in Ici r, ENNReal.ofReal (t ^ (p - 3)) ∂(volume.restrict (Ioi (0 : ℝ)))) =
      ENNReal.ofReal (r ^ (p - 2) / (2 - p)) := by
  have hi : Ici r ∩ Ioi (0 : ℝ) = Ici r :=
    inter_eq_left.mpr (show Ici r ⊆ Ioi (0 : ℝ) from fun _ ht => hr.trans_le ht)
  rw [Measure.restrict_restrict measurableSet_Ici, hi, ← restrict_Ioi_eq_restrict_Ici]
  have hI := integrableOn_Ioi_rpow_of_lt (a := p - 3) (by linarith) hr
  rw [← ofReal_integral_eq_lintegral_ofReal hI]
  · rw [integral_Ioi_rpow_of_lt (by linarith) hr, show p - 3 + 1 = p - 2 by ring,
      neg_div, ← div_neg, show -(p - 2) = 2 - p by ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hr.trans ht).le _

private theorem heightMoment_high {u : ℝ → ℂ} (hu : Measurable u) {p : ℝ} (hp : 1 < p) :
    (∫⁻ t in Ioi (0 : ℝ), heightMoment {z | z.1 < ‖u z.2‖} (fun x => ‖u x‖ₑ) t *
      ENNReal.ofReal (t ^ (p - 2))) =
      ENNReal.ofReal (1 / (p - 1)) * ∫⁻ x : ℝ, ‖u x‖ₑ ^ p := by
  rw [heightMoment_swap (R := {z : ℝ × ℝ | z.1 < ‖u z.2‖})
    (w := fun x => ‖u x‖ₑ) (a := fun t => ENNReal.ofReal (t ^ (p - 2)))
    (measurableSet_lt measurable_fst (hu.norm.comp measurable_snd))
    hu.enorm (measurable_id.pow_const _).ennreal_ofReal]
  have hm : Measurable (fun x => ‖u x‖ₑ ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hu.enorm
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro x
  change ‖u x‖ₑ * (∫⁻ t in Iio ‖u x‖, _ ∂(volume.restrict (Ioi (0 : ℝ)))) = _
  have hpow := ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (u x)) (by linarith : 0 ≤ p)
  rw [height_integral_high hp (norm_nonneg _), ← ofReal_norm,
    hpow,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  by_cases hx : ‖u x‖ = 0
  · simp [hx, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hpos : 0 < ‖u x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have he : ‖u x‖ * ‖u x‖ ^ (p - 1) = ‖u x‖ ^ p := by
      simpa only [Real.rpow_one, show 1 + (p - 1) = p by ring] using
        (Real.rpow_add hpos 1 (p - 1)).symm
    rw [← mul_div_assoc, he]
    ring

private theorem heightMoment_low {u : ℝ → ℂ} (hu : Measurable u) {p : ℝ}
    (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ t in Ioi (0 : ℝ), heightMoment {z | ‖u z.2‖ ≤ z.1} (fun x => ‖u x‖ₑ ^ (2 : ℕ)) t *
      ENNReal.ofReal (t ^ (p - 3))) =
      ENNReal.ofReal (1 / (2 - p)) * ∫⁻ x : ℝ, ‖u x‖ₑ ^ p := by
  rw [heightMoment_swap (R := {z : ℝ × ℝ | ‖u z.2‖ ≤ z.1})
    (w := fun x => ‖u x‖ₑ ^ (2 : ℕ)) (a := fun t => ENNReal.ofReal (t ^ (p - 3)))
    (measurableSet_le (hu.norm.comp measurable_snd) measurable_fst)
    (hu.enorm.pow_const _) (measurable_id.pow_const _).ennreal_ofReal]
  have hm : Measurable (fun x => ‖u x‖ₑ ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hu.enorm
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro x
  change ‖u x‖ₑ ^ (2 : ℕ) * (∫⁻ t in Ici ‖u x‖, _ ∂(volume.restrict (Ioi (0 : ℝ)))) = _
  rw [← ofReal_norm]
  by_cases hx : ‖u x‖ = 0
  · simp [hx, ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
  have hpos : 0 < ‖u x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have hpow := ENNReal.ofReal_rpow_of_nonneg hpos.le (by linarith : 0 ≤ p)
  rw [height_integral_low hp2 hpos, ← ENNReal.ofReal_pow hpos.le,
    hpow,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← mul_div_assoc, ← Real.rpow_add hpos,
    show 2 + (p - 2) = p by ring]
  ring

private theorem measure_norm_tail {v : ℝ → ℂ} (hv : AEStronglyMeasurable v volume)
    (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    ENNReal.ofReal (t ^ k) * volume {x | t < ‖v x‖} ≤ ∫⁻ x : ℝ, ‖v x‖ₑ ^ k := by
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (hv.aemeasurable.enorm.pow_const k)
    (ENNReal.ofReal (t ^ k)))
  apply mul_le_mul_right
  apply measure_mono
  intro x hx
  change ENNReal.ofReal (t ^ k) ≤ ‖v x‖ₑ ^ k
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht hx.le k)

private theorem finiteSynthesis_strong (s : ℝ) (n : ℕ) (p : ℝ) (hp : 1 < p) (hp2 : p < 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (J : Finset ℤ) (u : ℤ → ℝ → ℂ),
      (∀ j ∈ J, Measurable (u j)) → (∀ j ∈ J, Integrable (u j)) →
      (∀ j ∈ J, MemLp (u j) 2 volume) →
      (∫⁻ x, ‖finiteSynthesis s n J u x‖ₑ ^ p) ≤ C * ∑ j ∈ J, ∫⁻ x, ‖u j x‖ₑ ^ p := by
  let A := ENNReal.ofReal (∫ x, ‖synthesisKernel s n x‖)
  let B : ℝ≥0∞ := 2 * A ^ (2 : ℕ)
  let a := ENNReal.ofReal (1 / (p - 1))
  let b := ENNReal.ofReal (1 / (2 - p))
  refine ⟨ENNReal.ofReal p * ((2 * A) * a + (4 * B) * b), by
    dsimp [a, b, B, A]
    finiteness, ?_⟩
  intro J u hu h₁ h₂
  let T := finiteSynthesis s n J
  let R j : Set (ℝ × ℝ) := {z | z.1 < ‖u j z.2‖}
  let Q j : Set (ℝ × ℝ) := {z | ‖u j z.2‖ ≤ z.1}
  let H j := heightMoment (R j) (fun x => ‖u j x‖ₑ)
  let L j := heightMoment (Q j) (fun x => ‖u j x‖ₑ ^ (2 : ℕ))
  let P (t : ℝ) := ENNReal.ofReal (t ^ (p - 2))
  let S (t : ℝ) := ENNReal.ofReal (t ^ (p - 3))
  have hH j (hj : j ∈ J) : Measurable (H j) :=
    measurable_heightMoment (measurableSet_lt measurable_fst ((hu j hj).norm.comp measurable_snd))
      (hu j hj).enorm
  have hL j (hj : j ∈ J) : Measurable (L j) :=
    measurable_heightMoment (measurableSet_le ((hu j hj).norm.comp measurable_snd) measurable_fst)
      ((hu j hj).enorm.pow_const _)
  have hP : Measurable P := (measurable_id.pow_const _).ennreal_ofReal
  have hS : Measurable S := (measurable_id.pow_const _).ennreal_ofReal
  have htail (t : ℝ) (ht : 0 < t) :
      volume {x | t < ‖T u x‖} * ENNReal.ofReal (t ^ (p - 1)) ≤
        (2 * A) * (∑ j ∈ J, H j t * P t) + (4 * B) * (∑ j ∈ J, L j t * S t) := by
    let U j := {x : ℝ | t < ‖u j x‖}
    let V j := {x : ℝ | ‖u j x‖ ≤ t}
    let high j := (U j).indicator (u j)
    let low j := (V j).indicator (u j)
    have hU j (hj : j ∈ J) : MeasurableSet (U j) :=
      measurableSet_lt measurable_const (hu j hj).norm
    have hV j (hj : j ∈ J) : MeasurableSet (V j) :=
      measurableSet_le (hu j hj).norm measurable_const
    have hhi j (hj : j ∈ J) : Integrable (high j) := (h₁ j hj).indicator (hU j hj)
    have hlo j (hj : j ∈ J) : Integrable (low j) := (h₁ j hj).indicator (hV j hj)
    have hlo₂ j (hj : j ∈ J) : MemLp (low j) 2 volume := (h₂ j hj).indicator (hV j hj)
    have hadd : high + low = u := by
      funext j x
      change high j x + low j x = u j x
      by_cases hx : t < ‖u j x‖
      · simp [high, low, U, V, hx, not_le.mpr hx]
      · simp [high, low, U, V, hx, le_of_not_gt hx]
    have hsplit : volume {x | t < ‖T u x‖} ≤
        volume {x | t / 2 < ‖T high x‖} + volume {x | t / 2 < ‖T low x‖} := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro x hx
      change t < ‖T u x‖ at hx
      change t / 2 < ‖T high x‖ ∨ t / 2 < ‖T low x‖
      by_contra! hh
      rw [← hadd, show T (high + low) x = T high x + T low x from
        finiteSynthesis_add s n J hhi hlo x] at hx
      linarith [norm_add_le (T high x) (T low x)]
    have hHigh j : (∫⁻ x, ‖high j x‖ₑ) = H j t := by
      apply lintegral_congr
      intro x
      by_cases hx : t < ‖u j x‖ <;> simp [high, U, H, heightMoment, R, hx]
    have hLow j : (∫⁻ x, ‖low j x‖ₑ ^ (2 : ℕ)) = L j t := by
      apply lintegral_congr
      intro x
      by_cases hx : ‖u j x‖ ≤ t <;> simp [low, V, L, heightMoment, Q, hx]
    have hhigh : ENNReal.ofReal (t ^ (1 : ℝ)) * volume {x | t / 2 < ‖T high x‖} ≤
        (2 * A) * ∑ j ∈ J, H j t := by
      have hm := measure_norm_tail (integrable_finiteSynthesis s n J hhi).aestronglyMeasurable
        (t / 2) (by positivity) 1
      simp only [pow_one] at hm
      have h := hm.trans (finiteSynthesis_one s n J hhi)
      simp_rw [hHigh] at h
      rw [Real.rpow_one, show ENNReal.ofReal t = 2 * ENNReal.ofReal (t / 2) by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring, mul_assoc, mul_assoc]
      exact mul_le_mul_right h _
    have hlow : ENNReal.ofReal (t ^ (2 : ℝ)) * volume {x | t / 2 < ‖T low x‖} ≤
        (4 * B) * ∑ j ∈ J, L j t := by
      have hm := measure_norm_tail (integrable_finiteSynthesis s n J hlo).aestronglyMeasurable
        (t / 2) (by positivity) 2
      have h := hm.trans (finiteSynthesis_two s n J hlo hlo₂).2
      simp_rw [hLow] at h
      rw [Real.rpow_two, show ENNReal.ofReal (t ^ 2) = 4 * ENNReal.ofReal ((t / 2) ^ 2) by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        ring, mul_assoc, mul_assoc]
      exact mul_le_mul_right h _
    have hhi' := tail_integrand_le (p := p) (k := 1) ht hhigh
    have hlo' := tail_integrand_le (p := p) (k := 2) ht hlow
    calc
      _ ≤ (volume {x | t / 2 < ‖T high x‖} + volume {x | t / 2 < ‖T low x‖}) *
          ENNReal.ofReal (t ^ (p - 1)) := mul_le_mul_left hsplit _
      _ ≤ _ := by
        rw [add_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc, ← mul_assoc]
        exact add_le_add
          (by simpa only [P, show p - 1 - 1 = p - 2 by ring] using hhi')
          (by simpa only [S, show p - 1 - 2 = p - 3 by ring] using hlo')
  have hTm := (integrable_finiteSynthesis s n J h₁).aemeasurable.norm
  have hnorm_eq : (fun x => ‖T u x‖ₑ ^ p) = fun x => ENNReal.ofReal (‖T u x‖ ^ p) := by
    funext x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p)]
  rw [hnorm_eq]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul volume (ae_of_all _ fun _ => norm_nonneg _)
    hTm (by linarith)]
  have hI : (∫⁻ t in Ioi (0 : ℝ), (2 * A) * (∑ j ∈ J, H j t * P t) +
      (4 * B) * (∑ j ∈ J, L j t * S t)) =
      ((2 * A) * a + (4 * B) * b) * ∑ j ∈ J, ∫⁻ x, ‖u j x‖ₑ ^ p := by
    have hmh j (hj : j ∈ J) : Measurable (fun t => H j t * P t) := (hH j hj).mul hP
    have hml j (hj : j ∈ J) : Measurable (fun t => L j t * S t) := (hL j hj).mul hS
    have hmH : Measurable (fun t => ∑ j ∈ J, H j t * P t) := Finset.measurable_sum _ hmh
    have hmL : Measurable (fun t => ∑ j ∈ J, L j t * S t) := Finset.measurable_sum _ hml
    have hmA : Measurable (fun t => (2 * A) * ∑ j ∈ J, H j t * P t) :=
      measurable_const.mul hmH
    rw [lintegral_add_left hmA, lintegral_const_mul _ hmH,
      lintegral_const_mul _ hmL, lintegral_finsetSum J hmh,
      lintegral_finsetSum J hml]
    have hhi j (hj : j ∈ J) : (∫⁻ t in Ioi (0 : ℝ), H j t * P t) =
        a * ∫⁻ x, ‖u j x‖ₑ ^ p := heightMoment_high (hu j hj) hp
    have hlo j (hj : j ∈ J) : (∫⁻ t in Ioi (0 : ℝ), L j t * S t) =
        b * ∫⁻ x, ‖u j x‖ₑ ^ p := heightMoment_low (hu j hj) hp hp2
    rw [Finset.sum_congr rfl hhi, Finset.sum_congr rfl hlo,
      ← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc, ← add_mul]
  rw [mul_assoc]
  apply mul_le_mul_right
  refine (lintegral_mono_ae ?_).trans_eq hI
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact htail t ht

private noncomputable def coefficients (s : ℝ) (n : ℕ) (f : ℝ → ℂ) (j : ℤ) : ℝ → ℂ :=
  (((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ)) • difference (((2 : ℝ) ^ j)⁻¹) n f

private theorem memLp_coefficients {f : ℝ → ℂ} {p : ℝ≥0∞} (hf : MemLp f p volume)
    (s : ℝ) (n : ℕ) (j : ℤ) : MemLp (coefficients s n f j) p volume :=
  (memLp_difference hf _ _).const_smul _

private theorem measurable_coefficients {f : ℝ → ℂ} (hf : Measurable f)
    (s : ℝ) (n : ℕ) (j : ℤ) : Measurable (coefficients s n f j) :=
  (measurable_difference _ n hf).const_smul _

private theorem fourier_coefficient_mul (s : ℝ) (n : ℕ) {f : ℝ → ℂ} (hf : Integrable f)
    (j : ℤ) (ξ : ℝ) :
    𝓕 (coefficients s n f j) ξ * synthesisMultiplier s n (ξ / (2 : ℝ) ^ j) =
      (annulusCutoff (ξ / (2 : ℝ) ^ j) : ℂ) * (symbol s ξ * 𝓕 f ξ) := by
  let a : ℝ := (2 : ℝ) ^ j
  have ha : 0 < a := dyadic_pos j
  have hs : ((a ^ s : ℝ) : ℂ) * symbol s (ξ / a) = symbol s ξ := by
    rw [symbol, symbol, ← Complex.ofReal_mul, ← Real.mul_rpow ha.le (by positivity),
      abs_div, abs_of_pos ha, show a * (2 * Real.pi * (|ξ| / a)) = 2 * Real.pi * |ξ| by
        field_simp]
  have hF : 𝓕 (coefficients s n f j) ξ =
      ((a ^ s : ℝ) : ℂ) * (phase (ξ / a) ^ n * 𝓕 f ξ) := by
    unfold coefficients
    have h := congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
      (innerₗ ℝ) (difference a⁻¹ n f) (((a ^ s : ℝ) : ℂ))) ξ
    change 𝓕 (coefficients s n f j) ξ = ((a ^ s : ℝ) : ℂ) * _
    rw [show 𝓕 (coefficients s n f j) ξ = ((a ^ s : ℝ) : ℂ) *
        𝓕 (difference a⁻¹ n f) ξ from h, fourier_difference hf,
      show a⁻¹ * ξ = ξ / a by rw [div_eq_mul_inv, mul_comm]]
  change _ * synthesisMultiplier s n (ξ / a) = (annulusCutoff (ξ / a) : ℂ) * _
  rw [hF]
  calc
    _ = (↑(a ^ s) : ℂ) * (synthesisMultiplier s n (ξ / a) * phase (ξ / a) ^ n) * 𝓕 f ξ := by ring
    _ = _ := by
      rw [synthesisMultiplier_identity, ← mul_assoc, hs]
      ring

private def scaleInterval (N : ℕ) : Finset ℤ :=
  (Finset.range (2 * N + 1)).map ⟨fun k : ℕ => -(N : ℤ) + (k : ℤ), by
    intro a b h
    change -(N : ℤ) + (a : ℤ) = -(N : ℤ) + (b : ℤ) at h
    omega⟩

private noncomputable def scaleCutoff (N : ℕ) (ξ : ℝ) : ℝ :=
  synthesisBump (ξ / (2 : ℝ) ^ (N : ℤ)) -
    synthesisBump (ξ / (2 : ℝ) ^ (-(N : ℤ) - 1))

private theorem scaleCutoff_sum (N : ℕ) (ξ : ℝ) :
    (∑ j ∈ scaleInterval N, annulusCutoff (ξ / (2 : ℝ) ^ j)) = scaleCutoff N ξ := by
  rw [scaleInterval, Finset.sum_map]
  change (∑ k ∈ Finset.range (2 * N + 1),
    annulusCutoff (ξ / (2 : ℝ) ^ (-(N : ℤ) + (k : ℤ)))) = _
  rw [annulusCutoff_sum]
  unfold scaleCutoff
  rw [show -(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) - 1 = N by omega]

private theorem scaleCutoff_abs_le (N : ℕ) (ξ : ℝ) : |scaleCutoff N ξ| ≤ 1 := by
  dsimp [scaleCutoff]
  exact abs_le.mpr ⟨by linarith [synthesisBump.nonneg' (ξ / (2 : ℝ) ^ (N : ℤ)),
      synthesisBump.le_one (x := ξ / (2 : ℝ) ^ (-(N : ℤ) - 1))],
    by linarith [synthesisBump.nonneg' (ξ / (2 : ℝ) ^ (-(N : ℤ) - 1)),
      synthesisBump.le_one (x := ξ / (2 : ℝ) ^ (N : ℤ))]⟩

private theorem scaleCutoff_eventually_one {ξ : ℝ} (hξ : ξ ≠ 0) :
    (fun N : ℕ => scaleCutoff N ξ) =ᶠ[atTop] fun _ => 1 := by
  have hx := abs_pos.mpr hξ
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt
    (max (8 * |ξ|) (1 / (4 * |ξ|))) (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop M] with N hN
  have hp : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  have h₁ : synthesisBump (ξ / (2 : ℝ) ^ (N : ℤ)) = 1 := by
    apply synthesisBump.one_of_mem_closedBall
    simp only [synthesisBump, Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_div, abs_of_pos (dyadic_pos _)]
    rw [div_le_iff₀ (dyadic_pos _), zpow_natCast]
    linarith [(le_max_left (8 * |ξ|) (1 / (4 * |ξ|))).trans (hM.le.trans hp)]
  have h₂ : synthesisBump (ξ / (2 : ℝ) ^ (-(N : ℤ) - 1)) = 0 := by
    apply synthesisBump.zero_of_le_dist
    simp only [synthesisBump, Real.dist_eq, sub_zero, abs_div, abs_of_pos (dyadic_pos _)]
    rw [show -(N : ℤ) - 1 = -((N : ℤ) + 1) by ring, zpow_neg, div_inv_eq_mul,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    have hh : 1 / (4 * |ξ|) ≤ (2 : ℝ) ^ N := (le_max_right _ _).trans (hM.le.trans hp)
    rw [div_le_iff₀ (by positivity : 0 < 4 * |ξ|)] at hh
    nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N) hx.le]
  unfold scaleCutoff
  rw [h₁, h₂, sub_zero]

private theorem fourier_synthesis_coefficients (s : ℝ) (n N : ℕ) {f : ℝ → ℂ}
    (hf : Integrable f) (ξ : ℝ) :
    𝓕 (finiteSynthesis s n (scaleInterval N) (coefficients s n f)) ξ =
      (scaleCutoff N ξ : ℂ) * (symbol s ξ * 𝓕 f ξ) := by
  rw [fourier_finiteSynthesis s n (scaleInterval N)
    (fun j _ => memLp_one_iff_integrable.mp (memLp_coefficients
      (memLp_one_iff_integrable.mpr hf) s n j))]
  simp_rw [fourier_coefficient_mul s n hf]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, scaleCutoff_sum]

private theorem memLp_intermediate_symbol {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (g : Lp ℂ 2 (volume : Measure ℝ))
    (hg : ((𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => symbol β ξ * 𝓕 f ξ) :
    MemLp (fun ξ => symbol α ξ * 𝓕 f ξ) 2 volume := by
  have hF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hs : Continuous (symbol α) := Complex.continuous_ofReal.comp
    ((Real.continuous_rpow_const hα).comp (continuous_const.mul continuous_abs))
  have hF₂ : MemLp (𝓕 f) 2 volume :=
    (Lp.memLp (𝓕 (hf₂.toLp f) : Lp ℂ 2 volume)).ae_eq (ae_eq_fourier_l1_l2 hf hf₂)
  refine (hF₂.norm.add (Lp.memLp (𝓕 g : Lp ℂ 2 volume)).norm).mono'
    (hs.mul hF).aestronglyMeasurable ?_
  filter_upwards [hg] with ξ hξ
  change ‖symbol α ξ * 𝓕 f ξ‖ ≤ ‖𝓕 f ξ‖ + ‖(𝓕 g : Lp ℂ 2 volume) ξ‖
  rw [hξ]
  let a := 2 * Real.pi * |ξ|
  have ha : 0 ≤ a := by dsimp [a]; positivity
  simp only [symbol, norm_mul, Complex.norm_real]
  change ‖a ^ α‖ * ‖𝓕 f ξ‖ ≤ ‖𝓕 f ξ‖ + ‖a ^ β‖ * ‖𝓕 f ξ‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ha α), Real.norm_of_nonneg (Real.rpow_nonneg ha β)]
  rcases le_total a 1 with h | h
  · have hh := mul_le_mul_of_nonneg_right (Real.rpow_le_one ha h hα) (norm_nonneg (𝓕 f ξ))
    rw [one_mul] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h hαβ)
      (norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg _))

private theorem tendstoInMeasure_of_fourier_cutoffs {v : ℕ → ℝ → ℂ}
    (hv₁ : ∀ N, Integrable (v N)) (hv₂ : ∀ N, MemLp (v N) 2 volume)
    {F : ℝ → ℂ} (hF : MemLp F 2 volume)
    (hfour : ∀ N ξ, 𝓕 (v N) ξ = (scaleCutoff N ξ : ℂ) * F ξ) :
    TendstoInMeasure volume v atTop
      (⇑(𝓕⁻ (hF.toLp F) : Lp ℂ 2 (volume : Measure ℝ))) := by
  let V (N : ℕ) : Lp ℂ 2 (volume : Measure ℝ) := (hv₂ N).toLp (v N)
  let G : Lp ℂ 2 (volume : Measure ℝ) := hF.toLp F
  have hV N : ((𝓕 (V N) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => (scaleCutoff N ξ : ℂ) * F ξ :=
    (ae_eq_fourier_l1_l2 (hv₁ N) (hv₂ N)).trans (ae_of_all _ (hfour N))
  have hdiff N : (⇑(𝓕 (V N) : Lp ℂ 2 volume) - F) =ᵐ[volume]
      fun ξ => ((scaleCutoff N ξ : ℂ) - 1) * F ξ := by
    filter_upwards [hV N] with ξ hξ
    change (𝓕 (V N) : Lp ℂ 2 volume) ξ - F ξ = _
    rw [hξ, sub_mul, one_mul]
  let D (N : ℕ) (ξ : ℝ) : ℝ≥0∞ := ‖((scaleCutoff N ξ : ℂ) - 1) * F ξ‖ₑ ^ (2 : ℕ)
  have hDmeas N : AEMeasurable (D N) volume := by
    have hc : Continuous (fun ξ => (scaleCutoff N ξ : ℂ) - 1) := by
      unfold scaleCutoff
      have hb : Continuous (synthesisBump : ℝ → ℝ) :=
        (synthesisBump.contDiff (n := 0)).continuous
      exact (Complex.continuous_ofReal.comp
        ((hb.comp (continuous_id.div_const _)).sub
          (hb.comp (continuous_id.div_const _)))).sub continuous_const
    exact ((hc.aemeasurable.mul hF.aemeasurable).enorm.pow_const _)
  have hDom N : D N ≤ᵐ[volume] fun ξ => 4 * ‖F ξ‖ₑ ^ (2 : ℕ) := by
    refine ae_of_all _ fun ξ => ?_
    have hnorm : ‖(scaleCutoff N ξ : ℂ) - 1‖ ≤ 2 := by
      have hh := norm_sub_le (scaleCutoff N ξ : ℂ) 1
      rw [Complex.norm_real, Real.norm_eq_abs, norm_one] at hh
      linarith [scaleCutoff_abs_le N ξ]
    dsimp [D]
    rw [enorm_mul, mul_pow, show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℕ) by norm_num]
    have hh : ‖(scaleCutoff N ξ : ℂ) - 1‖ₑ ≤ (2 : ℝ≥0∞) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal hnorm
    exact mul_le_mul_left (pow_le_pow_left' hh _) _
  have hFin : (∫⁻ ξ : ℝ, 4 * ‖F ξ‖ₑ ^ (2 : ℕ)) ≠ ⊤ := by
    rw [lintegral_const_mul'' _ (hF.aemeasurable.enorm.pow_const _)]
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := F) (p := 2) (by norm_num) (μ := volume)
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
    rw [← h]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hF.eLpNorm_ne_top)
  have hD : Tendsto (fun N => ∫⁻ ξ : ℝ, D N ξ) atTop (𝓝 0) := by
    have hnz : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    have hlim : ∀ᵐ ξ : ℝ ∂volume, Tendsto (fun N => D N ξ) atTop (𝓝 0) := by
      filter_upwards [hnz] with ξ hξ
      apply EventuallyEq.tendsto
      filter_upwards [scaleCutoff_eventually_one hξ] with N hN
      simp [D, hN]
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' _ hDmeas hDom hFin hlim
  have hT : Tendsto (fun N => (𝓕 (V N) : Lp ℂ 2 volume)) atTop (𝓝 G) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ F hF).2
    have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) := ENNReal.continuous_rpow_const
    have ht := (hc.tendsto 0).comp hD
    rw [show (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 from ENNReal.zero_rpow_of_pos (by norm_num)] at ht
    refine ht.congr fun N => ?_
    change (∫⁻ ξ : ℝ, D N ξ) ^ (1 / 2 : ℝ) = eLpNorm (⇑(𝓕 (V N) : Lp ℂ 2 volume) - F) 2 volume
    rw [eLpNorm_congr_ae (hdiff N), eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    simp [D, ENNReal.rpow_two]
  have hTV : Tendsto V atTop (𝓝 (𝓕⁻ G : Lp ℂ 2 volume)) := by
    let e := Lp.fourierTransformₗᵢ ℝ ℂ
    have ht : Tendsto (fun N => e.symm (e (V N))) atTop (𝓝 (e.symm G)) :=
      (e.symm.continuous.tendsto G).comp hT
    change Tendsto V atTop (𝓝 (e.symm G))
    simpa only [LinearIsometryEquiv.symm_apply_apply] using ht
  exact TendstoInMeasure.congr (fun N => (hv₂ N).coeFn_toLp) EventuallyEq.rfl
    (tendstoInMeasure_of_tendsto_Lp hTV)

private theorem coefficient_moment (b s p : ℝ) (n : ℕ) (hp : 0 < p)
    (hb : b * (p - 1) = s * p) {f : ℝ → ℂ} (hf : Measurable f) :
    (∑' j : ℤ, ∫⁻ x, ‖coefficients s n f j x‖ₑ ^ p) =
      ∫⁻ z, ENNReal.ofReal
        (weightedDifference (scaleWeight b) (fun j => ((2 : ℝ) ^ j)⁻¹) n f z ^ p)
          ∂weightedMeasure (fun j => scaleWeight b ^ j) := by
  rw [lintegral_weightedMoment b _ n f hf p hp, hb]
  congr 1
  funext j
  rw [← lintegral_const_mul _
    (show Measurable (fun x => ‖difference (((2 : ℝ) ^ j)⁻¹) n f x‖ₑ ^ p) from
      ENNReal.continuous_rpow_const.measurable.comp (measurable_difference _ _ hf).enorm)]
  apply lintegral_congr
  intro x
  change ‖(((2 : ℝ) ^ j) ^ s : ℝ) • difference (((2 : ℝ) ^ j)⁻¹) n f x‖ₑ ^ p = _
  rw [Complex.real_smul, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (dyadic_pos j).le s),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (dyadic_pos j).le s) hp.le,
    ← Real.rpow_mul (dyadic_pos j).le]

end MO179556

open MO179556

theorem OMA.solution : type_of% @OMA.S_mo_179556.main := by
  intro α β hα hαβ
  rcases eq_or_lt_of_le hαβ with h | h
  · subst β
    have he : 2 * α / (2 * α - α) = 2 := by
      field_simp
      <;> linarith
    rw [he, show ENNReal.ofReal 2 = 2 by norm_num]
    refine ⟨1, by norm_num, ?_⟩
    intro f g hd
    exact ⟨g, hd, by simp [hα.ne']⟩
  · have hβ : 0 < β := hα.trans h
    let b := 2 * β
    let p := 2 * β / (2 * β - α)
    change ∃ C : ℝ, 0 < C ∧ ∀ (f : Lp ℂ 1 volume) (g : Lp ℂ 2 volume),
      OMA.S_mo_179556.IsFractionalDerivative β f g →
      ∃ w : Lp ℂ (ENNReal.ofReal p) volume, OMA.S_mo_179556.IsFractionalDerivative α f w ∧
        ‖w‖ ≤ C * ‖f‖ ^ (1 - α / β) * ‖g‖ ^ (α / β)
    have hd : 0 < 2 * β - α := by linarith
    have hp : 1 < p := (lt_div_iff₀ hd).2 (by linarith)
    have hp2 : p < 2 := (div_lt_iff₀ hd).2 (by linarith)
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hb : 0 < b := by dsimp [b]; positivity
    have hbp : b * (p - 1) = α * p := by dsimp [b, p]; field_simp [hd.ne']; ring
    have hpow₁ : (2 - p) * (1 / p) = 1 - α / β := by
      dsimp [p]
      field_simp [hd.ne', hβ.ne']
      <;> ring
    have hpow₂ : 2 * (p - 1) * (1 / p) = α / β := by
      dsimp [p]
      field_simp [hd.ne', hβ.ne']
      <;> ring
    obtain ⟨n, hn⟩ := exists_nat_gt β
    have hbn : b < (2 * n : ℕ) := by push_cast; dsimp [b]; linarith
    obtain ⟨E, hE, henergy⟩ := weighted_energy_bound b hb n hbn
    obtain ⟨S, hS, hsynth⟩ := finiteSynthesis_strong α n p hp hp2
    let W : ℝ≥0∞ := 4 ^ n * (∑' k : ℕ, scaleWeight b ^ k)
    have hW : W ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) (scaleWeight_geometric_ne_top hb)
    let W₀ := W.toReal + 1
    let E₀ := E.toReal + 1
    let S₀ := S.toReal + 1
    have hW₀ : 0 < W₀ := by dsimp [W₀]; positivity
    have hE₀ : 0 < E₀ := by dsimp [E₀]; positivity
    have hS₀ : 0 < S₀ := by dsimp [S₀]; positivity
    have hleW : W ≤ ENNReal.ofReal W₀ := by rw [← ENNReal.ofReal_toReal hW]; gcongr; linarith
    have hleE : E ≤ ENNReal.ofReal E₀ := by rw [← ENNReal.ofReal_toReal hE]; gcongr; linarith
    have hleS : S ≤ ENNReal.ofReal S₀ := by rw [← ENNReal.ofReal_toReal hS]; gcongr; linarith
    let A := p * (1 / (p - 1) + 1 / (2 - p))
    have hA : 0 < A := by
      have ha : 0 < p - 1 := by linarith
      have hb : 0 < 2 - p := by linarith
      dsimp [A]
      positivity
    let C₀ := S₀ * A * W₀ ^ (2 - p) * E₀ ^ (p - 1)
    have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
    let C := C₀ ^ (1 / p)
    refine ⟨C, Real.rpow_pos_of_pos hC₀ _, ?_⟩
    intro f g hg
    let f₀ := (Lp.aestronglyMeasurable f).mk (f : ℝ → ℂ)
    have hff : (f : ℝ → ℂ) =ᵐ[volume] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
    have hf₀ : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have hf₁ : Integrable f₀ := (L1.integrable_coeFn f).congr hff
    have hf₂ : MemLp f₀ 2 volume := (memLp_two_of_derivative β hβ.le f g hg).ae_eq hff
    have hF₀ : 𝓕 (f : ℝ → ℂ) = 𝓕 f₀ :=
      VectorFourier.fourierIntegral_congr_ae Real.fourierChar volume (innerₗ ℝ) hff
    have hg₀ := ae_fourier_eq_symbol_mul β hβ.le f g hg
    rw [hF₀] at hg₀
    let u := coefficients α n f₀
    have huM j : Measurable (u j) := measurable_coefficients hf₀ α n j
    have hu₁ j : Integrable (u j) := memLp_one_iff_integrable.mp
      (memLp_coefficients (memLp_one_iff_integrable.mpr hf₁) α n j)
    have hu₂ j : MemLp (u j) 2 volume := memLp_coefficients hf₂ α n j
    let μ := weightedMeasure (fun j => scaleWeight b ^ j)
    let v := weightedDifference (scaleWeight b) (fun j => ((2 : ℝ) ^ j)⁻¹) n f₀
    have hv : Measurable v := measurable_weightedDifference _ _ _ _ hf₀
    have hv₀ z : 0 ≤ v z := div_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
    have hWf t (ht : 0 < t) : ENNReal.ofReal t * μ {z | t < v z} ≤
        ENNReal.ofReal (W₀ * ‖f‖) := by
      have hL : (∫⁻ x, ‖f₀ x‖ₑ) = ‖f‖ₑ := by
        rw [← eLpNorm_one_eq_lintegral_enorm, ← eLpNorm_congr_ae hff, Lp.enorm_def]
      have hw := weak_weightedMeasure _ (scaleWeight_pos b) (scaleWeight_lt_one hb)
        (fun j => ((2 : ℝ) ^ j)⁻¹) n f₀ hf₀ t ht
      rw [hL] at hw
      refine hw.trans ?_
      rw [ENNReal.ofReal_mul hW₀.le, ofReal_norm]
      exact mul_le_mul_left hleW _
    have hEg : (∫⁻ z, ENNReal.ofReal (v z ^ (2 : ℝ)) ∂μ) ≤
        ENNReal.ofReal (E₀ * ‖g‖ ^ (2 : ℕ)) := by
      have he := henergy f₀ g hf₀ hf₁ hf₂ (by simpa [b] using hg₀)
      refine he.trans ?_
      rw [ENNReal.ofReal_mul hE₀.le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      exact mul_le_mul_left hleE _
    have hMoment := layercake_interpolate μ v hv hv₀ p hp hp2 _ _
      (by positivity) (by positivity) hWf hEg
    have hCoeffs : (∑' j, ∫⁻ x, ‖u j x‖ₑ ^ p) ≤
        ENNReal.ofReal (A * (W₀ * ‖f‖) ^ (2 - p) * (E₀ * ‖g‖ ^ (2 : ℕ)) ^ (p - 1)) := by
      exact (coefficient_moment b α p n hp0 hbp hf₀).le.trans hMoment
    let V (N : ℕ) := finiteSynthesis α n (scaleInterval N) u
    have hV₁ N : Integrable (V N) := integrable_finiteSynthesis _ _ _ (fun j _ => hu₁ j)
    have hV₂ N : MemLp (V N) 2 volume := (finiteSynthesis_two _ _ _
      (fun j _ => hu₁ j) (fun j _ => hu₂ j)).1
    have hVM N : (∫⁻ x, ‖V N x‖ₑ ^ p) ≤
        ENNReal.ofReal (C₀ * ‖f‖ ^ (2 - p) * ‖g‖ ^ (2 * (p - 1))) := by
      have hh := hsynth (scaleInterval N) u (fun j _ => huM j) (fun j _ => hu₁ j) (fun j _ => hu₂ j)
      refine hh.trans ?_
      have hbnd := (ENNReal.sum_le_tsum (scaleInterval N)).trans hCoeffs
      refine (mul_le_mul' hleS hbnd).trans_eq ?_
      rw [← ENNReal.ofReal_mul hS₀.le, Real.mul_rpow hW₀.le (norm_nonneg _),
        Real.mul_rpow hE₀.le (by positivity), ← Real.rpow_natCast, Nat.cast_ofNat,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      dsimp [C₀]
      ring
    let R := C * ‖f‖ ^ (1 - α / β) * ‖g‖ ^ (α / β)
    have hR : 0 ≤ R := by dsimp [R, C]; positivity
    have hVB N : eLpNorm (V N) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal R := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
      refine (ENNReal.rpow_le_rpow (hVM N) (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (x := C₀ * ‖f‖ ^ (2 - p) * ‖g‖ ^ (2 * (p - 1)))
        (p := 1 / p) (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₀.le (by positivity),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _), hpow₁, hpow₂]
    let F := fun ξ => symbol α ξ * 𝓕 f₀ ξ
    have hF : MemLp F 2 volume := memLp_intermediate_symbol hα.le h.le hf₁ hf₂ g hg₀
    let w : Lp ℂ 2 volume := 𝓕⁻ (hF.toLp F)
    have hlim : TendstoInMeasure volume V atTop (w : ℝ → ℂ) :=
      tendstoInMeasure_of_fourier_cutoffs hV₁ hV₂ hF (fourier_synthesis_coefficients α n · hf₁)
    have hw := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hVB) hlim
      (fun N => (hV₁ N).aestronglyMeasurable)
    have hm : MemLp (w : ℝ → ℂ) (ENNReal.ofReal p) volume :=
      ⟨Lp.aestronglyMeasurable w, hw.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hm.toLp w, ?_, ?_⟩
    · intro φ
      calc
        _ = ∫ x, w x * (𝓕 φ) x := integral_congr_ae
          (hm.coeFn_toLp.mono fun x hx => congrArg (· * (𝓕 φ) x) hx)
        _ = ∫ ξ, (𝓕 w : Lp ℂ 2 volume) ξ * φ ξ := (fourier_pair_l2 w φ).symm
        _ = _ := by
          dsimp only [w]
          rw [FourierTransform.fourier_fourierInv_eq]
          apply integral_congr_ae
          filter_upwards [hF.coeFn_toLp] with ξ hξ
          rw [hξ, hF₀]
          rfl
    · change ‖hm.toLp w‖ ≤ R
      rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal hR]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
