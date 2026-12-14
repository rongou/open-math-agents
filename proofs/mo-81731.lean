import OMAStatements.S_mo_81731

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal unitInterval BigOperators
namespace OMA.S_mo_81731

theorem jump_at {T b : ℝ} {x : ℝ → ℝ} {j : Ioc (0 : ℝ) T → ℝ}
    (h : finitePath T x b j) (v : Ioc (0 : ℝ) T) :
    x v - Function.leftLim x v = j v := by
  classical
  let before := fun u : Ioc (0 : ℝ) T => if (u:ℝ) < v then j u else 0
  have hb : ∀ u, ‖before u‖ ≤ |j u| := by
    intro u
    simp only [before]
    split <;> simp
  have hs : Summable before := h.1.of_norm_bounded hb
  have hj : Tendsto (fun t : ℝ => ∑' u : Ioc (0 : ℝ) T, if (u:ℝ) ≤ t then j u else 0)
      (𝓝[<] (v:ℝ)) (𝓝 (∑' u, before u)) := by
    apply tendsto_tsum_of_dominated_convergence h.1
    · intro u
      by_cases huv : (u:ℝ) < v
      · apply tendsto_const_nhds.congr'
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds huv)] with t ht
        simp [before, (show u < v from huv), ht.le]
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t < (v:ℝ) := ht
        simp [before, (show ¬ u < v from huv), not_le.mpr (ht'.trans_le (le_of_not_gt huv))]
    · exact Eventually.of_forall (fun t u => by split <;> simp)
  have hl : Function.leftLim x v = x 0 + b*(v:ℝ) + ∑' u, before u := by
    apply leftLim_eq_of_tendsto
    have base : Tendsto (fun t : ℝ => x 0 + b*t) (𝓝[<] (v:ℝ)) (𝓝 (x 0+b*(v:ℝ))) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply (base.add hj).congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds v.property.1),
      self_mem_nhdsWithin] with t ht ht'
    exact (h.2 t ⟨ht.le,(show t < (v:ℝ) from ht').le.trans v.property.2⟩).symm
  rw [hl, h.2 v ⟨v.property.1.le,v.property.2⟩]
  have term (u : Ioc (0 : ℝ) T) :
      (if (u:ℝ) ≤ v then j u else 0) = before u + if u = v then j u else 0 := by
    rcases lt_trichotomy (u:ℝ) (v:ℝ) with hlt | heq | hgt
    · simp [before, (show u < v from hlt), hlt.le, show u ≠ v from fun e => hlt.ne (congrArg Subtype.val e)]
    · have e := Subtype.ext heq
      simp [e,before]
    · simp [before, hgt.not_ge, (show ¬ u < v from hgt.not_gt), show u ≠ v from fun e => hgt.ne (congrArg Subtype.val e.symm)]
  simp_rw [term]
  rw [hs.tsum_add (summable_of_ne_finset_zero (s := {v}) (fun u hu => by simp [show u ≠ v by simpa using hu]))]
  simp
  <;> ring

theorem slope_eq {T b : ℝ} (hT : 0 < T) {x : ℝ → ℝ} {j : Ioc (0 : ℝ) T → ℝ}
    (h : finitePath T x b j) : slope T x = b := by
  unfold slope
  simp_rw [jump_at h]
  have he := h.2 T ⟨hT.le, le_rfl⟩
  simp only [Subtype.coe_prop, if_true, show ∀ u : Ioc (0:ℝ) T, (u:ℝ) ≤ T from
    fun u => u.property.2] at he
  apply (div_eq_iff hT.ne').2
  linarith

theorem measurable_marked (a : ℝ) (n : ℕ) : Measurable (marked a n) := by
  apply measurable_pi_lambda
  intro t
  have h (i : Fin n) : Measurable fun z : Path × (Fin n → unitInterval) =>
      if z.2 i ≤ t then a else 0 :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
      measurable_const) measurable_const measurable_const
  exact ((measurable_pi_apply t).comp measurable_fst).add (Finset.measurable_sum _ (fun i _ => h i))

instance instConditioned (P : Measure Path) [IsProbabilityMeasure P] (a : ℝ) (n : ℕ) :
    IsProbabilityMeasure (conditioned P a n) :=
  Measure.isProbabilityMeasure_map (measurable_marked a n).aemeasurable

instance instObserved (P : Measure Path) [IsProbabilityMeasure P] (a : ℝ) (r : ℝ≥0) :
    IsProbabilityMeasure (observed P a r) := by
  constructor
  simp only [observed, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  simpa using (Measure.tsum_indicator_apply_singleton (poissonMeasure r) Set.univ MeasurableSet.univ)

theorem equiv_rate (P : Measure Path) (a : ℝ) {r s : ℝ≥0} (hs : 0 < s) :
    observed P a r ≪ observed P a s := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  simp only [observed, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul,
    ENNReal.tsum_eq_zero] at *
  intro n
  have hn : poissonMeasure s {n} ≠ 0 := by rw [poissonMeasure_singleton]; positivity
  simp [(mul_eq_zero.mp (hzero n)).resolve_left hn]

/-- No single rule, even a rule of the entire observed path, can recover two
distinct compensated drifts almost surely under equivalent observation laws. -/
theorem no_estimator (P : Measure Path) [IsProbabilityMeasure P] {a g r s T : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) (hT : 0 < T) :
    ¬ ∃ F : Path → ℝ,
      (∀ᵐ x ∂observed P a ⟨r*T, (mul_pos hr hT).le⟩, F x = g + r*a) ∧
      (∀ᵐ x ∂observed P a ⟨s*T, (mul_pos hs hT).le⟩, F x = g + s*a) := by
  rintro ⟨F,h1,h2⟩
  have h := (equiv_rate P a (r := ⟨r*T,(mul_pos hr hT).le⟩)
    (s := ⟨s*T,(mul_pos hs hT).le⟩) (mul_pos hs hT)).ae_le h2
  haveI : (ae (observed P a ⟨r*T,(mul_pos hr hT).le⟩)).NeBot :=
    ae_neBot.2 (@IsProbabilityMeasure.ne_zero _ _ _ (instObserved P a _))
  obtain ⟨x,hx,hy⟩ := (h1.and h).exists
  exact hne ((mul_left_inj' ha.ne').mp (add_left_cancel (hx.symm.trans hy)))

theorem conditional_transform (P : Measure Path) [IsProbabilityMeasure P]
    (a : ℝ) (n : ℕ) (χ : Path → ℂ) (hm : Measurable χ)
    (h0 : χ 0 = 1) (hadd : ∀ x y, χ (x+y) = χ x * χ y) :
    ∫ x, χ x ∂conditioned P a n =
      (∫ x, χ x ∂P) * (∫ u, χ (jumpPath a u)) ^ n := by
  classical
  have hsum (s : Finset (Fin n)) (f : Fin n → Path) :
      χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s h ih => simp [h,hadd,ih]
  unfold conditioned
  rw [integral_map (measurable_marked a n).aemeasurable hm.aestronglyMeasurable]
  have eq (z : Path × (Fin n → unitInterval)) :
      χ (marked a n z) = χ z.1 * ∏ i, χ (jumpPath a (z.2 i)) := by
    have hz : marked a n z = z.1 + ∑ i, jumpPath a (z.2 i) := by
      ext t
      simp [marked, jumpPath, Finset.sum_apply]
    rw [hz,hadd,hsum Finset.univ (fun i => jumpPath a (z.2 i))]
  simp_rw [eq]
  rw [integral_prod_mul χ (fun v : Fin n → unitInterval => ∏ i, χ (jumpPath a (v i)))]
  congr 1
  simpa using (integral_fintype_prod_eq_pow (ι := Fin n) (μ := (volume : Measure unitInterval))
    (fun u => χ (jumpPath a u)))

theorem poisson_series (r : ℝ≥0) (A B : ℂ) :
    HasSum (fun n : ℕ => (poissonMeasure r {n}).toReal • (A * B^n))
      (A * Complex.exp ((r:ℂ)*(B-1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r:ℂ)*B)).mul_left
    (A * Complex.exp (-(r:ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, mul_assoc, ← Complex.exp_add] at h
  have e : -(r:ℂ) + (r:ℂ)*B = (r:ℂ)*(B-1) := by ring
  rw [e] at h
  have eq (n : ℕ) : (poissonMeasure r {n}).toReal • (A*B^n) =
      A * Complex.exp (-(r:ℂ)) * (((r:ℂ)*B)^n / n.factorial) := by
    rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    push_cast
    rw [mul_pow]
    ring
  simpa only [eq] using h

theorem poisson_transform (P : Measure Path) [IsProbabilityMeasure P]
    (a : ℝ) (r : ℝ≥0) (χ : Path → ℂ) (hm : Measurable χ) (hb : ∀ x, ‖χ x‖ ≤ 1)
    (h0 : χ 0 = 1) (hadd : ∀ x y, χ (x+y) = χ x * χ y) :
    (∫ x, χ x ∂observed P a r) =
      (∫ x, χ x ∂P) * Complex.exp ((r:ℂ)*((∫ u, χ (jumpPath a u))-1)) := by
  have hi : Integrable χ (observed P a r) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  unfold observed at hi ⊢
  rw [integral_sum_measure hi]
  rw [← (poisson_series r (∫ x, χ x ∂P) (∫ u, χ (jumpPath a u))).tsum_eq]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, conditional_transform P a n χ hm h0 hadd]

theorem osc_zero : osc 0 = 1 := by simp [osc]

theorem osc_add (x y : ℝ) : osc (x+y) = osc x * osc y := by
  simp [osc, add_mul, Complex.exp_add]

theorem test_add {n : ℕ} (s t : Fin n → unitInterval) (w : Fin n → ℝ) (x y : Path) :
    test s t w (x+y) = test s t w x * test s t w y := by
  unfold test
  rw [← osc_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  ring

theorem test_jump {n : ℕ} (s t : Fin n → unitInterval) (w : Fin n → ℝ) (a : ℝ)
    (hst : ∀ i, s i ≤ t i) (hd : Pairwise fun i j => Disjoint (Ioc (s i) (t i)) (Ioc (s j) (t j)))
    (u : unitInterval) :
    test s t w (jumpPath a u) = 1 + ∑ i,
      (Ioc (s i) (t i)).indicator (fun _ => osc (w i*a) - 1) u := by
  classical
  have hj (i : Fin n) : jumpPath a u (t i) - jumpPath a u (s i) =
      if u ∈ Ioc (s i) (t i) then a else 0 := by
    by_cases h : u ≤ s i
    · simp [jumpPath, h, h.trans (hst i), Set.mem_Ioc, not_lt.mpr h]
    · simp [jumpPath, h, lt_of_not_ge h, Set.mem_Ioc]
  unfold test
  simp_rw [hj]
  by_cases h : ∃ i, u ∈ Ioc (s i) (t i)
  · obtain ⟨i,hi⟩ := h
    have hn (j : Fin n) (hne : j ≠ i) : u ∉ Ioc (s j) (t j) :=
      fun hj' => Set.disjoint_left.mp (hd hne) hj' hi
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hn j hji]) (by simp),
      Finset.sum_eq_single i (fun j _ hji => by simp [Set.indicator_of_notMem (hn j hji)]) (by simp)]
    simp [hi]
  · push Not at h
    simp [h,osc_zero, Set.indicator_of_notMem]

theorem mean_jump {n : ℕ} (s t : Fin n → unitInterval) (w : Fin n → ℝ) (a : ℝ)
    (hst : ∀ i, s i ≤ t i) (hd : Pairwise fun i j => Disjoint (Ioc (s i) (t i)) (Ioc (s j) (t j))) :
    (∫ u, test s t w (jumpPath a u)) =
      1 + ∑ i, (((t i : ℝ) - (s i : ℝ) : ℝ) : ℂ) * (osc (w i*a) - 1) := by
  simp_rw [test_jump s t w a hst hd]
  have hi (i : Fin n) : Integrable ((Ioc (s i) (t i)).indicator
      (fun _ : unitInterval => osc (w i*a)-1)) volume :=
    (integrable_const _).indicator measurableSet_Ioc
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const, probReal_univ, one_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ measurableSet_Ioc, measureReal_def, unitInterval.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hst i)), Complex.real_smul]

theorem perturbed_exp (P : Measure Path) [IsProbabilityMeasure P] {T r : ℝ} (hT : 0 < T)
    (hr : 0 < r) (a : ℝ) {ψ : ℝ → ℂ} (hP : hasExponent P T ψ) :
    hasExponent (observed P a ⟨r*T,(mul_pos hr hT).le⟩) T
      (fun u => ψ u + (r:ℂ)*(osc (u*a)-1)) := by
  intro n s t w hst hd
  have hm : Measurable (test s t w) := by unfold test osc; fun_prop
  have hb (x : Path) : ‖test s t w x‖ ≤ 1 := by simp [test,osc,Complex.norm_exp]
  rw [poisson_transform P a (⟨r*T,(mul_pos hr hT).le⟩ : ℝ≥0) (test s t w) hm hb (by simp [test,osc_zero]) (test_add s t w),
    mean_jump _ _ _ _ hst hd, hP _ _ _ _ hst hd, ← Complex.exp_add]
  congr 1
  simp only [add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (T:ℂ) * (((t i : ℝ) - (s i : ℝ) : ℝ) : ℂ) * ψ (w i) +
    ((r*T : ℝ):ℂ) * ((((t i : ℝ) - (s i : ℝ) : ℝ) : ℂ) * (osc (w i*a)-1)) =
    (T:ℂ) * (((t i : ℝ) - (s i : ℝ) : ℝ) : ℂ) * (ψ (w i) + (r:ℂ)*(osc (w i*a)-1))
  push_cast
  ring

theorem kernel_meas (u : ℝ) : Measurable (kernel u) := by
  have sm : Measurable small := Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
    measurable_id measurable_const
  unfold kernel osc
  fun_prop

theorem shift_exp {g a : ℝ} {r : ℝ≥0} {ν : Measure ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hi : ∀ u, Integrable (kernel u) ν) (u : ℝ) :
    triplet (g+(r:ℝ)*a) (withAtom ν r a) u =
      triplet g ν u + (r:ℂ)*(osc (u*a)-1) := by
  have hac : small a = a := by simp [small,abs_of_pos ha,ha1]
  have hd : Integrable (kernel u) (Measure.dirac a) := integrable_dirac (by simp)
  unfold triplet withAtom
  rw [integral_add_measure (hi u) (hd.smul_measure (by simp)), integral_smul_measure,
    integral_dirac, ENNReal.coe_toReal, Complex.real_smul]
  simp only [kernel, hac, Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem null_zero {ν : Measure ℝ} {r : ℝ≥0} {a : ℝ} (ha : 0 < a) :
    withAtom ν r a {0} = ν {0} := by
  simp [withAtom,Measure.add_apply,Measure.smul_apply,ha.ne']

theorem classes (ν : Measure ℝ) (r : ℝ≥0) (a : ℝ) :
    (withAtom ν r a univ = ⊤ ↔ ν univ = ⊤) ∧
    (smallMass (withAtom ν r a) = ⊤ ↔ smallMass ν = ⊤) ∧
    (levyMass (withAtom ν r a) < ⊤ ↔ levyMass ν < ⊤) := by
  have sm : Measurable small := Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
    measurable_id measurable_const
  simp [smallMass,levyMass,withAtom,Measure.add_apply,Measure.smul_apply,
    lintegral_add_measure,lintegral_smul_measure,lintegral_dirac, ENNReal.add_eq_top,
    ENNReal.add_lt_top]
  constructor
  · intro hh
    change (r:ℝ≥0∞) * ENNReal.ofReal |small a| = ⊤ at hh
    exact False.elim ((ENNReal.mul_ne_top (by simp) (by simp)) hh)
  · intro _
    change (r:ℝ≥0∞) * min 1 (ENNReal.ofReal (a^2)) < ⊤
    exact ENNReal.mul_lt_top (by simp) (lt_of_le_of_lt (min_le_left _ _) (by simp))

theorem zero_exponent (T : ℝ) : hasExponent (Measure.dirac (0 : Path)) T (triplet 0 0) := by
  intro n s t w _ _
  have hm : Measurable (test s t w) := by unfold test osc; fun_prop
  rw [integral_dirac' (test s t w) (0 : Path) hm.stronglyMeasurable]
  simp [test,osc,triplet]

theorem full :
    (∀ {T b : ℝ}, 0 < T → ∀ {x : ℝ → ℝ} {j : Ioc (0 : ℝ) T → ℝ},
      finitePath T x b j → slope T x = b) ∧
    (∀ T : ℝ, hasExponent (Measure.dirac (0 : Path)) T (triplet 0 0)) ∧
    (∀ (P : Measure Path) [IsProbabilityMeasure P] (ν : Measure ℝ) (g T a : ℝ),
      ∀ hT : 0 < T, 0 < a → a ≤ 1 → ν {0} = 0 → levyMass ν < ⊤ →
      (∀ u, Integrable (kernel u) ν) → hasExponent P T (triplet g ν) →
      (∀ (r : ℝ≥0) (hr : 0 < r),
        hasExponent (observed P a (⟨(r:ℝ)*T, mul_nonneg r.property hT.le⟩ : ℝ≥0)) T
          (triplet (g+(r:ℝ)*a) (withAtom ν r a)) ∧
        withAtom ν r a {0} = 0 ∧ levyMass (withAtom ν r a) < ⊤ ∧
        (withAtom ν r a univ = ⊤ ↔ ν univ = ⊤) ∧
        (smallMass (withAtom ν r a) = ⊤ ↔ smallMass ν = ⊤)) ∧
      (∀ (r s : ℝ≥0) (hr : 0 < r) (hs : 0 < s), r ≠ s →
        ¬ ∃ F : Path → ℝ,
        (∀ᵐ x ∂observed P a (⟨(r:ℝ)*T, mul_nonneg r.property hT.le⟩ : ℝ≥0), F x = g+(r:ℝ)*a) ∧
        (∀ᵐ x ∂observed P a (⟨(s:ℝ)*T, mul_nonneg s.property hT.le⟩ : ℝ≥0), F x = g+(s:ℝ)*a))) := by
  refine ⟨?_, zero_exponent, ?_⟩
  · intro T b hT x j h
    exact slope_eq hT h
  intro P hprob ν g T a hT ha ha1 hν hmass hi hP
  constructor
  · intro r hr
    have he := perturbed_exp P hT (show 0 < (r:ℝ) from hr) a hP
    have eq : triplet (g+(r:ℝ)*a) (withAtom ν r a) =
        fun u => triplet g ν u + (r:ℂ)*(osc (u*a)-1) := funext (shift_exp ha ha1 hi)
    rw [eq]
    have hc := classes ν r a
    exact ⟨he, (null_zero ha).trans hν, hc.2.2.mpr hmass, hc.1, hc.2.1⟩
  · intro r s hr hs hne
    exact no_estimator P ha hr hs (fun hh => hne (NNReal.eq hh)) hT

end OMA.S_mo_81731

theorem OMA.solution : type_of% @OMA.S_mo_81731.main := OMA.S_mo_81731.full
