import OMAStatements.S_mo_269849

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology
open OMA.S_mo_269849

namespace GaussianWalk

variable {Ω : Type} {X : ℕ → Ω → ℝ}

@[simp] lemma walk_zero (ω : Ω) : walk X 0 ω = 0 := by simp [walk]

lemma walk_add (k n : ℕ) (ω : Ω) :
    walk X (k+n) ω = walk X k ω + walk (fun i => X (k+i)) n ω := by
  simp [walk, Finset.sum_range_add]

lemma unique_time {ω : Ω} {n m : ℕ}
    (hn : IsUniqueMinimizer X (fun _ => n) ω)
    (hm : IsUniqueMinimizer X (fun _ => m) ω) : n = m := by
  by_contra h
  exact (lt_asymm (hn m (Ne.symm h))) (hm n h)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ≥0}

lemma measurable_walk (hm : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (walk X n) := by
  exact Finset.measurable_sum _ (fun i _ => hm i)

lemma law_walk
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, P.map (X i) = gaussianReal d d) (n : ℕ) : P.map (walk X n) = gaussianReal ((n : ℝ) * d) (n • d) := by
  induction n with
  | zero =>
    rw [show walk X 0 = fun _ => 0 by ext ω; simp]
    simp [gaussianReal_zero_var, Measure.map_const]
  | succ n ih =>
    have h := hi.indepFun_finsetSum_of_notMem hm (by simp : n ∉ Finset.range n)
    have hw : walk X n = ∑ j ∈ Finset.range n, X j := by
      ext ω
      simp [walk, Finset.sum_apply]
    rw [hw] at ih
    have hh := gaussianReal_add_gaussianReal_of_indepFun h ih (hl n)
    rw [← hw] at hh
    rw [show walk X (n+1) = walk X n + X n by ext ω; simp [walk, Finset.sum_range_succ]]
    push_cast
    rw [succ_nsmul, add_mul, one_mul, hh]

lemma walk_tail
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, P.map (X i) = gaussianReal d d) (n : ℕ) (c : ℝ) :
    P {ω | walk X n ω ≤ c} ≤ ENNReal.ofReal (Real.exp (c - (n : ℝ) * d / 2)) := by
  have hw := law_walk hm hi hl n
  have hm' := measurable_walk hm n
  have h_int : Integrable (fun ω => Real.exp ((-1 : ℝ) * walk X n ω)) P := by
    change Integrable ((fun x : ℝ => Real.exp (-1*x)) ∘ walk X n) P
    rw [← integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (-1*x)) (P.map (walk X n))) hm'.aemeasurable, hw]
    exact integrable_exp_mul_gaussianReal (-1)
  have h := measure_le_le_exp_mul_mgf c (by norm_num : (-1 : ℝ) ≤ 0) h_int
  rw [mgf_gaussianReal hw] at h
  have e : Real.exp (- -1 * c) *
      Real.exp ((n : ℝ) * (d : ℝ) * -1 + ↑(n • d) * (-1 : ℝ)^2 / 2) =
      Real.exp (c - (n : ℝ) * d / 2) := by
    rw [← Real.exp_add]
    congr 1
    simp [nsmul_eq_mul]
    ring
  rw [e] at h
  exact by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (Real.exp_pos _).le).mpr
    exact h

lemma geom_bound (x : ℝ) {d : ℝ≥0} (hd : 1 ≤ d) (n : ℕ) :
    Real.exp (x - (n : ℝ) * d / 2) ≤ Real.exp x * (2/3 : ℝ)^n := by
  rw [sub_eq_add_neg, Real.exp_add, show -((n : ℝ) * d / 2) = (n : ℝ) * (-(d : ℝ)/2) by ring,
    Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  calc
    _ ≤ Real.exp (-(1/2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      linarith [Real.add_one_le_exp (1/2 : ℝ)]

lemma tsum_ofReal_bound {f : ℕ → ℝ} {c : ℝ} (hs : HasSum f c) (hp : ∀ n, 0 ≤ f n) :
    (∑' n, ENNReal.ofReal (f n)) = ENNReal.ofReal c := by
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hp hs.summable]

-- A summable lower-tail bound ensures the walk eventually stays above its starting point.
lemma eventually_pos
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, P.map (X i) = gaussianReal d d) (hd : 1 ≤ d) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 < walk X n ω := by
  have hgeo : HasSum (fun n : ℕ => (2/3 : ℝ)^n) 3 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) using 1
    norm_num
  have hb (n : ℕ) : P {ω | walk X n ω ≤ 0} ≤ ENNReal.ofReal ((2/3 : ℝ)^n) := by
    refine (walk_tail hm hi hl n 0).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa using geom_bound 0 hd n
  have hsum := ENNReal.tsum_le_tsum hb
  rw [tsum_ofReal_bound hgeo (fun _ => by positivity)] at hsum
  exact (ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)).mono
    (fun ω h => h.mono fun n hn => lt_of_not_ge hn)

lemma pairwise_walk
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, P.map (X i) = gaussianReal d d) (hd : 0 < d) : ∀ᵐ ω ∂P, Function.Injective (fun n => walk X n ω) := by
  have hpair (k n : ℕ) (hn : 0 < n) : ∀ᵐ ω ∂P, walk X k ω ≠ walk X (k+n) ω := by
    have hh := law_walk (X := fun i => X (k+i)) (fun i => hm _) (hi.precomp (fun a b h => by omega))
      (fun i => hl _) n
    have hv : n • d ≠ 0 := by
      rw [nsmul_eq_mul]
      exact mul_ne_zero (by exact_mod_cast hn.ne') hd.ne'
    have := nullSingletonClass_gaussianReal (μ := (n : ℝ) * d) hv
    have hz : (gaussianReal ((n : ℝ) * d) (n • d)) {0} = 0 := measure_singleton _
    rw [← hh, Measure.map_apply (measurable_walk (X := fun i => X (k+i)) (fun i => hm _) n)
      (measurableSet_singleton 0)] at hz
    apply ae_iff.mpr
    have he : {ω | ¬ walk X k ω ≠ walk X (k+n) ω} =
        (walk (fun i => X (k+i)) n) ⁻¹' {0} := by
      ext ω
      simp [walk_add]
    rwa [he]
  have hne (p q : ℕ) : ∀ᵐ ω ∂P, p ≠ q → walk X p ω ≠ walk X q ω := by
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have he : p + (q-p) = q := by omega
      simpa [he, hpq.ne] using hpair p (q-p) (by omega)
    · exact ae_of_all _ (fun _ h => (h rfl).elim)
    · have he : q + (p-q) = p := by omega
      filter_upwards [hpair q (p-q) (by omega)] with ω h _
      exact Ne.symm (he ▸ h)
  filter_upwards [ae_all_iff.mpr (fun p => ae_all_iff.mpr (hne p))] with ω h p q hpq
  by_contra hn
  exact h p q hn hpq

-- The minimizer is measurable because each possible strict minimum has a measurable event.
lemma measurable_minimizer
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, P.map (X i) = gaussianReal d d) (hd : 1 ≤ d) :
    ∃ t : Ω → ℕ, Measurable t ∧ ∀ᵐ ω ∂P, IsUniqueMinimizer X t ω := by
  classical
  let s (n : ℕ) : Set Ω := {ω | IsUniqueMinimizer X (fun _ => n) ω}
  have hs (n : ℕ) : MeasurableSet (s n) := by
    have he : s n = ⋂ m : {m : ℕ // m ≠ n}, {ω | walk X n ω < walk X m ω} := by
      ext ω
      simp [s, IsUniqueMinimizer]
    rw [he]
    exact MeasurableSet.iInter (fun m => measurableSet_lt (measurable_walk hm n) (measurable_walk hm m))
  let t (ω : Ω) : ℕ := if h : ∃ n, ω ∈ s n then h.choose else 0
  have ht {ω : Ω} (h : ∃ n, ω ∈ s n) : ω ∈ s (t ω) := by
    simpa [t, dif_pos h] using h.choose_spec
  refine ⟨t, ?_, ?_⟩
  · apply measurable_to_countable'
    intro n
    by_cases hn : n = 0
    · subst n
      have he : t ⁻¹' {0} = s 0 ∪ (⋃ m, s m)ᶜ := by
        ext ω
        by_cases he : ∃ m, ω ∈ s m
        · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, mem_compl_iff, mem_iUnion,
            he, not_true_eq_false, or_false]
          exact ⟨fun hh => hh ▸ ht he, fun hh => unique_time (ht he) hh⟩
        · have hall : ∀ m, ω ∉ s m := fun m hh => he ⟨m,hh⟩
          simp [t, hall]
      rw [he]
      exact (hs _).union (MeasurableSet.iUnion hs).compl
    · have he : t ⁻¹' {n} = s n := by
        ext ω
        by_cases he : ∃ m, ω ∈ s m
        · exact ⟨fun hh => (show t ω = n from hh) ▸ ht he,
            fun hh => unique_time (ht he) hh⟩
        · simp [t, he, Ne.symm hn, show ω ∉ s n from fun hh => he ⟨n,hh⟩]
      rw [he]
      exact hs _
  · filter_upwards [eventually_pos hm hi hl hd,
      pairwise_walk hm hi hl (lt_of_lt_of_le zero_lt_one hd)] with ω hpos hinj
    obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
    obtain ⟨n, hn, hmin⟩ := (range (N+1)).exists_min_image
      (fun k => walk X k ω) ⟨0, by simp⟩
    apply ht
    refine ⟨n, fun m hmn => ?_⟩
    by_cases hmem : m ∈ range (N+1)
    · exact lt_of_le_of_ne (hmin _ hmem) (fun he => hmn (hinj he).symm)
    · have hzero : walk X n ω ≤ 0 := by simpa using hmin 0 (by simp)
      exact hzero.trans_lt (hN m (by simp at hmem; omega))

end GaussianWalk

open Real

namespace GaussianWalk

noncomputable def scale : ℝ := 1 / Real.sqrt (2 * Real.pi)
noncomputable def densityOne : ℝ := scale * Real.exp (-(1/2 : ℝ))

lemma scale_pos : 0 < scale := by unfold scale; positivity

lemma densityOne_pos : 0 < densityOne := mul_pos scale_pos (Real.exp_pos _)

lemma exp_neg_two_bound : Real.exp (-2) < (17/125 : ℝ) := by
  rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply inv_lt_of_inv_lt₀ (by norm_num)
  have h : (2718/1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h' := pow_lt_pow_left₀ h (by norm_num) (by decide : 2 ≠ 0)
  norm_num at h' ⊢
  linarith

lemma exp_neg_three_half_bound : Real.exp (-(3/2 : ℝ)) < 224/1000 := by
  have h : (2718/1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h' := pow_lt_pow_left₀ h (by norm_num) (by decide : 3 ≠ 0)
  have h'' : (Real.exp (-(3/2 : ℝ)))^2 = ((Real.exp 1)^3)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    norm_num
  have hsq : (Real.exp (-(3/2 : ℝ)))^2 < (224/1000 : ℝ)^2 := by
    rw [h'']
    apply inv_lt_of_inv_lt₀ (by norm_num)
    norm_num at h' ⊢
    linarith
  nlinarith [Real.exp_pos (-(3/2 : ℝ))]

-- Dropping the nonpositive quadratic term leaves an exponential density bound.
lemma upper_density (n : ℕ) (hn : 0 < n) (x : ℝ) :
    gaussianPDFReal (4 * n) (4 * (n : ℝ≥0)) x ≤
      (densityOne * (112/1000) * (17/125 : ℝ)^(n-1)) * Real.exp x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : Real.sqrt (2 * Real.pi) * 2 ≤ Real.sqrt (2 * Real.pi * (4 * (n : ℝ))) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [← (show Real.sqrt 4 = 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hexp : -(x - 4 * (n : ℝ))^2 / (2 * (4 * n)) ≤ x - 2 * n := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg x]
  have hfactor : Real.exp (-(2 * (n : ℝ))) ≤
      Real.exp (-(1/2 : ℝ)) * (224/1000) * (17/125 : ℝ) ^ (n-1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [show -(2 * ((k+1 : ℕ) : ℝ)) = -(1/2 : ℝ) + -(3/2 : ℝ) + k * (-2) by push_cast; ring,
      Real.exp_add, Real.exp_add, Real.exp_nat_mul]
    gcongr
    · exact exp_neg_three_half_bound.le
    · exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_two_bound.le _
  simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
  calc
    _ ≤ (scale / 2) * Real.exp (x - 2 * n) := by
          apply mul_le_mul
          · unfold scale
            rw [← one_div, div_div]
            exact one_div_le_one_div_of_le (by positivity) hden
          · exact Real.exp_le_exp.mpr hexp
          · positivity
          · exact (div_pos scale_pos (by norm_num)).le
    _ ≤ _ := by
      rw [show x - 2 * (n : ℝ) = -(2 * (n : ℝ)) + x by ring, Real.exp_add, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      unfold densityOne
      calc
        scale / 2 * rexp (-(2 * (n : ℝ))) ≤
            scale / 2 * (Real.exp (-(1/2 : ℝ)) * (224/1000) * (17/125 : ℝ) ^ (n-1)) :=
          mul_le_mul_of_nonneg_left hfactor (div_pos scale_pos (by norm_num)).le
        _ = _ := by ring

lemma upper_gauss (n : ℕ) (hn : 0 < n) :
    (gaussianReal (4 * n) (4 * (n : ℝ≥0))).real (Iic 0) ≤
      densityOne * (112/1000) * (17/125 : ℝ)^(n-1) := by
  have hn' : (0 : ℝ≥0) < n := by exact_mod_cast hn
  rw [measureReal_def, gaussianReal_apply_eq_integral _ (by positivity : 4 * (n : ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg ..)]
  have hi := (integrableOn_exp_Iic 0).const_mul
    (densityOne * (112/1000) * (17/125 : ℝ)^(n-1))
  calc
    _ ≤ ∫ x in Iic (0 : ℝ), (densityOne * (112/1000) * (17/125 : ℝ)^(n-1)) * rexp x :=
      setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn hi measurableSet_Iic
        (fun x _ => upper_density n hn x)
    _ = _ := by rw [integral_const_mul, integral_exp_Iic_zero, mul_one]

lemma lower_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => rexp y * (y^4/16 - y^3/4 + y^2/4 - y/2 + 3/2))
      (rexp x * (1 - x^2/4)^2) x := by
  convert ((Real.hasDerivAt_exp x).mul
    (((((((hasDerivAt_id x).pow 4).div_const 16).sub
      (((hasDerivAt_id x).pow 3).div_const 4)).add
      (((hasDerivAt_id x).pow 2).div_const 4)).sub
      ((hasDerivAt_id x).div_const 2)).add_const (3/2))) using 1
  all_goals first | rfl | (try simp; ring)

-- Integrate a polynomial lower bound for the Gaussian factor over a fixed interval.
lemma lower_gauss :
    (61/100 : ℝ) * densityOne ≤ (gaussianReal 1 1).real (Iio 0) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg ..)]
  let f : ℝ → ℝ := fun x => rexp x * (1 - x^2/4)^2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have h_int : ∫ x in Ioc (-2 : ℝ) 0, f x = 3/2 - 13/2 * Real.exp (-2) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 0)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => lower_deriv x)
      (hf.intervalIntegrable _ _)]
    norm_num
    ring
  have h_cmp : ∀ x ∈ Ioc (-2 : ℝ) 0, densityOne * f x ≤ gaussianPDFReal 1 1 x := by
    intro x hx
    have hx' : -2 < x ∧ x ≤ 0 := hx
    have hsq : 0 ≤ 1 - x^2/4 := by nlinarith [mul_nonneg (show 0 ≤ x+2 by linarith) (show 0 ≤ -x by linarith)]
    have hb : (1 - x^2/4)^2 ≤ Real.exp (-(x^2/2)) := by
      rw [show -(x^2/2) = ((2 : ℕ) : ℝ) * (-(x^2/4)) by ring, Real.exp_nat_mul]
      apply pow_le_pow_left₀ hsq
      linarith [Real.add_one_le_exp (-(x^2/4))]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, densityOne, scale]
    change 1 / √(2 * Real.pi) * rexp (-(1/2 : ℝ)) * (rexp x * (1-x^2/4)^2) ≤ _
    rw [show -(x-1)^2 / 2 = -(1/2 : ℝ) + x + -(x^2/2) by ring,
      Real.exp_add, Real.exp_add]
    calc
      _ ≤ 1 / √(2 * Real.pi) * rexp (-(1/2 : ℝ)) *
            (rexp x * rexp (-(x^2/2))) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ densityOne * (3/2 - 13/2 * Real.exp (-2)) := by
      rw [mul_comm _ densityOne]
      exact mul_le_mul_of_nonneg_left (by linarith [exp_neg_two_bound]) densityOne_pos.le
    _ = ∫ x in Ioc (-2 : ℝ) 0, densityOne * f x := by rw [integral_const_mul, h_int]
    _ ≤ ∫ x in Ioc (-2 : ℝ) 0, gaussianPDFReal 1 1 x :=
      setIntegral_mono_on (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.const_mul _)
        (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioc h_cmp
    _ = ∫ x in Icc (-2 : ℝ) 0, gaussianPDFReal 1 1 x := integral_Icc_eq_integral_Ioc.symm
    _ ≤ ∫ x in Iic (0 : ℝ), gaussianPDFReal 1 1 x :=
      setIntegral_mono_set (integrable_gaussianPDFReal _ _).integrableOn
        (ae_of_all _ (gaussianPDFReal_nonneg _ _)) (Eventually.of_forall fun x hx => hx.2)
    _ = _ := integral_Iic_eq_integral_Iio

end GaussianWalk

namespace GaussianWalk

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → ℝ} {d : ℝ≥0}

lemma gaussian_pos_open {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) :
    0 < gaussianReal μ v s := by
  rw [gaussianReal_apply_eq_integral _ hv, ENNReal.ofReal_pos]
  exact (integral_pos_iff_support_of_nonneg (gaussianPDFReal_nonneg μ v)
    (integrable_gaussianPDFReal μ v).restrict).mpr (by
      have he : Function.support (gaussianPDFReal μ v) = univ :=
        eq_univ_iff_forall.mpr (fun x => (gaussianPDFReal_pos μ v x hv).ne')
      rw [he, Measure.restrict_apply_univ]
      exact hs.measure_pos _ hne)

-- A descending prefix and a jump of size greater than two can place the minimum at any time.
lemma positive_atom (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, P.map (X i) = gaussianReal d d) (hd : 1 ≤ d)
    {t : Ω → ℕ} (ht : ∀ᵐ ω ∂P, IsUniqueMinimizer X t ω) (n : ℕ) :
    0 < P {ω | t ω = n} := by
  let m (i : ℕ) : MeasurableSpace Ω := MeasurableSpace.comap (X i) inferInstance
  let l : Set ℕ := Set.Iic n
  let r : Set ℕ := Set.Ioi n
  let J (i : ℕ) : Set ℝ := if i < n then Iio 0 else Ioi 2
  let A : Set Ω := ⋂ i ∈ Finset.range (n+1), X i ⁻¹' J i
  let W := fun i => X (n+1+i)
  let B : Set Ω := ⋂ k : ℕ, {ω | -2 < walk W k ω}
  have hA : MeasurableSet[⨆ i ∈ l, m i] A := by
    refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun h => ?_))
    have hil : i ∈ l := by exact Nat.le_of_lt_succ (Finset.mem_range.mp h)
    apply (le_iSup_of_le i (le_iSup (fun _ : i ∈ l => m i) hil) :
      m i ≤ (⨆ i ∈ l, m i)) _
    exact ⟨J i, by unfold J; split <;> simp, rfl⟩
  have hW : ∀ i, @Measurable Ω ℝ (⨆ i ∈ r, m i) _ (W i) := by
    intro i
    apply Measurable.of_comap_le
    change m (n+1+i) ≤ _
    exact le_iSup_of_le (n+1+i) (le_iSup (fun _ : n+1+i ∈ r => m (n+1+i)) (show n+1+i ∈ r from by
      change n < n+1+i; omega))
  have hB : MeasurableSet[⨆ i ∈ r, m i] B :=
    MeasurableSet.iInter (fun k => measurableSet_lt measurable_const (@measurable_walk Ω W (⨆ i ∈ r, m i) hW k))
  have m_le : ∀ i, m i ≤ ‹MeasurableSpace Ω› := fun i => (hm i).comap_le
  have hBmeas : MeasurableSet B := (iSup_le (fun i => iSup_le (fun _ => m_le i))) _ hB
  have hInd : Indep (⨆ i ∈ l, m i) (⨆ i ∈ r, m i) P :=
    indep_iSup_of_disjoint m_le hi.iIndep (Set.disjoint_left.mpr (fun i h₁ h₂ =>
      (not_lt_of_ge (show i ≤ n from h₁)) (show n < i from h₂)))
  have hApos : 0 < P A := by
    change 0 < P (⋂ i ∈ Finset.range (n+1), X i ⁻¹' J i)
    rw [hi.meas_biInter (fun i _ => ⟨J i, by unfold J; split <;> simp, rfl⟩)]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hJ : IsOpen (J i) := by unfold J; split; exact isOpen_Iio; exact isOpen_Ioi
    have hJn : (J i).Nonempty := by
      unfold J
      split
      · exact ⟨-1, by norm_num⟩
      · exact ⟨3, by norm_num⟩
    rw [← Measure.map_apply (hm i) hJ.measurableSet, hl]
    exact (gaussian_pos_open (μ := (d : ℝ)) (ne_of_gt (zero_lt_one.trans_le hd)) hJ hJn).ne'
  have hBpos : 0 < P B := by
    have hBcompl : Bᶜ = ⋃ k : ℕ, {ω | walk W k ω ≤ -2} := by
      ext ω
      simp [B]
    have hgeo : HasSum (fun k : ℕ => Real.exp (-2) * (2/3 : ℝ)^k) (Real.exp (-2) * 3) := by
      have hh := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3) (by norm_num)
      convert! hh.mul_left (Real.exp (-2)) using 1
      norm_num
    have htail (k : ℕ) : P {ω | walk W k ω ≤ -2} ≤
        ENNReal.ofReal (Real.exp (-2) * (2/3 : ℝ)^k) :=
      (walk_tail (X := W) (fun _ => hm _) (hi.precomp (fun a b e => by omega))
        (fun _ => hl _) k (-2)).trans (ENNReal.ofReal_le_ofReal (geom_bound (-2) hd k))
    have hlt : P Bᶜ < 1 := calc
      _ ≤ ∑' k, P {ω | walk W k ω ≤ -2} := by rw [hBcompl]; exact measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-2) * (2/3 : ℝ)^k) := ENNReal.tsum_le_tsum htail
      _ = _ := tsum_ofReal_bound hgeo (fun _ => by positivity)
      _ < 1 := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
        linarith [exp_neg_two_bound]
    exact bot_lt_iff_ne_bot.mpr (fun h => hlt.ne ((prob_compl_eq_one_iff hBmeas).mpr h))
  calc
    0 < P (A ∩ B) := by
      rw [(hInd.indepSet_of_measurableSet hA hB).measure_inter_eq_mul]
      exact ENNReal.mul_pos hApos.ne' hBpos.ne'
    _ ≤ P {ω | t ω = n} := by
      apply measure_mono_ae
      filter_upwards [ht] with ω ht' hω
      obtain ⟨ha, hb⟩ := hω
      have hfirst (i : ℕ) (hi : i < n) : X i ω < 0 := by
        have hh := mem_iInter₂.mp ha i (by simp; omega)
        simpa [J, hi] using hh
      have hnlarge : 2 < X n ω := by
        have hh := mem_iInter₂.mp ha n (by simp)
        simpa [J] using hh
      have hnmin : IsUniqueMinimizer X (fun _ => n) ω := by
        intro k hk
        change k ≠ n at hk
        change walk X n ω < walk X k ω
        rcases lt_or_gt_of_ne hk with hkn | hnk
        · rw [show walk X n ω = walk X k ω + walk (fun i => X (k+i)) (n-k) ω by
            rw [← walk_add, show k + (n-k) = n by omega]]
          have hneg : (∑ i ∈ Finset.range (n-k), X (k+i) ω) < 0 := by
            apply sum_neg
            · intro i hi
              exact hfirst _ (by have := Finset.mem_range.mp hi; omega)
            · exact nonempty_range_iff.mpr (by omega)
          exact add_lt_of_neg_right _ hneg
        · have he : k = (n+1) + (k-(n+1)) := by omega
          have htail : -2 < walk W (k-(n+1)) ω := mem_iInter.mp hb _
          rw [he, walk_add, show walk X (n+1) ω = walk X n ω + X n ω by
            simp [walk, sum_range_succ]]
          change -2 < walk (fun i => X (n+1+i)) (k-(n+1)) ω at htail
          linarith
      exact unique_time ht' hnmin

end GaussianWalk

namespace GaussianWalk

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : ℕ → Ω → ℝ} {t : Ω → ℕ}

lemma atom_le_tail (ht : ∀ᵐ ω ∂P, IsUniqueMinimizer X t ω) {n : ℕ} (hn : 0 < n) :
    P {ω | t ω = n} ≤ P {ω | walk X n ω ≤ 0} := by
  apply measure_mono_ae
  filter_upwards [ht] with ω h h'
  change t ω = n at h'
  have hh := h 0 (by omega)
  change walk X n ω ≤ 0
  simpa [h'] using hh.le

-- Integrate on the countable law of the minimizer and use a summable majorant.
lemma moment_bound (hm : Measurable t) {f : ℕ → ℝ} {c : ℝ}
    (hf : HasSum f c) (hn : ∀ n, 0 ≤ f n)
    (hb : ∀ n : ℕ, (n : ℝ≥0∞) * P {ω | t ω = n} ≤ ENNReal.ofReal (f n)) :
    Integrable (fun ω => (t ω : ℝ)) P ∧ (∫ ω, (t ω : ℝ) ∂P) ≤ c := by
  have hmeas : Measurable (fun ω => (t ω : ℝ)) := (measurable_of_countable _).comp hm
  have hsum : (∫⁻ ω, ENNReal.ofReal (t ω : ℝ) ∂P) ≤ ENNReal.ofReal c := by
    rw [← lintegral_map (f := fun n : ℕ => ENNReal.ofReal (n : ℝ)) (measurable_of_countable _) hm,
      lintegral_countable', ← tsum_ofReal_bound hf hn]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [Measure.map_apply hm (measurableSet_singleton n), ENNReal.ofReal_natCast]
    exact hb n
  have hI : Integrable (fun ω => (t ω : ℝ)) P :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)).mpr
      (lt_of_le_of_lt hsum ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, (ENNReal.ofReal_le_ofReal_iff (by rw [← hf.tsum_eq]; exact tsum_nonneg hn)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => by positivity)]
  exact hsum

lemma affine_identity {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {u : Ω' → ℕ} (hm : Measurable t) (hu : Measurable u)
    (hp : ∀ n, 0 < P {ω | t ω = n}) (hq : ∀ n, 0 < Q {ω | u ω = n})
    {a b : ℝ} (he : P.map (fun ω => a * (t ω : ℝ) + b) = Q.map (fun ω => (u ω : ℝ))) :
    a = 1 ∧ b = 0 := by
  have ht' : Measurable (fun ω => a * (t ω : ℝ) + b) :=
    (measurable_const.mul ((measurable_of_countable _).comp hm)).add_const b
  have hu' : Measurable (fun ω => (u ω : ℝ)) := (measurable_of_countable _).comp hu
  have hpq (x : ℝ) :
      (∃ n : ℕ, a * (n : ℝ) + b = x) ↔ ∃ n : ℕ, (n : ℝ) = x := by
    have h := congrArg (fun M : Measure ℝ => M {x}) he
    rw [Measure.map_apply ht' (measurableSet_singleton _),
      Measure.map_apply hu' (measurableSet_singleton _)] at h
    constructor
    · rintro ⟨n, hn⟩
      have hh := (hp n).trans_le (measure_mono (t := (fun ω => a * (t ω : ℝ) + b) ⁻¹' {x})
        (fun ω hw => by simpa [show t ω = n from hw] using hn))
      rw [h] at hh
      obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hh.ne'
      exact ⟨u ω, hω⟩
    · rintro ⟨n, hn⟩
      have hh := (hq n).trans_le (measure_mono (t := (fun ω => (u ω : ℝ)) ⁻¹' {x})
        (fun ω hw => by simpa [show u ω = n from hw] using hn))
      rw [← h] at hh
      obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hh.ne'
      exact ⟨t ω, hω⟩
  have hge (n : ℕ) : 0 ≤ a * (n : ℝ) + b := by
    obtain ⟨m, hm⟩ := (hpq _).mp ⟨n, rfl⟩
    rw [← hm]; positivity
  obtain ⟨n0, hn0⟩ := (hpq 0).mpr ⟨0, by norm_num⟩
  obtain ⟨n1, hn1⟩ := (hpq 1).mpr ⟨1, by norm_num⟩
  have ha : 0 < a := by
    by_contra han
    have hne : a ≠ 0 := by
      rintro rfl
      simp at hn0 hn1
      linarith
    have haneg : 0 < -a := by
      have := lt_of_le_of_ne (le_of_not_gt han) hne
      linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (b/(-a))
    have hh := (div_lt_iff₀ haneg).mp hn
    linarith [hge n]
  have hb : b = 0 := by
    have hb0 : 0 ≤ b := by simpa using hge 0
    nlinarith [mul_nonneg ha.le (Nat.cast_nonneg n0 : (0 : ℝ) ≤ n0)]
  subst b
  obtain ⟨m, hh⟩ := (hpq (a * 1 + 0)).mp ⟨1, by simp⟩
  simp at hh hn1
  have hm' : m ≠ 0 := by rintro rfl; simp at hh; linarith
  have hn' : n1 ≠ 0 := by rintro h; simp [h] at hn1
  have hml : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm'
  have hnl : (1 : ℝ) ≤ n1 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn'
  exact ⟨le_antisymm (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hnl)]) (hh ▸ hml), rfl⟩

variable [IsProbabilityMeasure P]

lemma integrable_time (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    {d : ℝ≥0} (hl : ∀ i, P.map (X i) = gaussianReal d d) (hd : 1 ≤ d)
    (hmt : Measurable t) (ht : ∀ᵐ ω ∂P, IsUniqueMinimizer X t ω) :
    Integrable (fun ω => (t ω : ℝ)) P := by
  refine (moment_bound hmt (hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (2/3 : ℝ)) (by norm_num)) (fun _ => by positivity) ?_).1
  intro n
  cases n with
  | zero => simp
  | succ k =>
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    apply mul_le_mul_right
    exact (atom_le_tail ht (Nat.succ_pos _)).trans
      ((walk_tail hm hi hl _ 0).trans (ENNReal.ofReal_le_ofReal (by
        simpa using geom_bound 0 hd (k+1))))

lemma upper_time (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, P.map (X i) = gaussianReal 4 4)
    (hmt : Measurable t) (ht : ∀ᵐ ω ∂P, IsUniqueMinimizer X t ω) :
    Integrable (fun ω => (t ω : ℝ)) P ∧ (∫ ω, (t ω : ℝ) ∂P) ≤ (151/1000 : ℝ) * densityOne := by
  let g (n : ℕ) := (n : ℝ) * (densityOne * (112/1000) * (17/125 : ℝ)^(n-1))
  have hg : HasSum g (densityOne * (112/1000) * (1 / (1-(17/125 : ℝ))^(1+1))) := by
    apply (hasSum_nat_add_iff' 1).mp
    have he : (fun n : ℕ => g (n+1)) =
        (fun n : ℕ => (densityOne * (112/1000)) *
          ((↑((n+1).choose 1) : ℝ) * (17/125 : ℝ)^n)) := by
      funext n
      simp [g, Nat.choose_one_right]
      ring
    rw [he]
    simpa [g] using (hasSum_choose_mul_geometric_of_norm_lt_one 1
      (r := (17/125 : ℝ)) (by norm_num)).mul_left (densityOne * (112/1000))
  have hb (n : ℕ) : (n : ℝ≥0∞) * P {ω | t ω = n} ≤ ENNReal.ofReal (g n) := by
    cases n with
    | zero => simp [g]
    | succ k =>
      dsimp [g]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      apply mul_le_mul_right
      apply (atom_le_tail ht (Nat.succ_pos k)).trans
      apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by
        exact mul_nonneg (mul_nonneg densityOne_pos.le (by norm_num)) (by positivity))).mpr
      change P.real {ω | walk X (k+1) ω ≤ 0} ≤ _
      have hw := law_walk (d := 4) hm hi hl (k+1)
      have hh := upper_gauss (k+1) (Nat.succ_pos k)
      have he : (gaussianReal (4 * ((k+1 : ℕ) : ℝ)) (4 * ((k+1 : ℕ) : ℝ≥0))) =
          gaussianReal (((k+1 : ℕ) : ℝ) * ↑(4 : ℝ≥0)) ((k+1) • (4 : ℝ≥0)) := by
        norm_num [nsmul_eq_mul, mul_comm]
      rw [he, ← hw, measureReal_def, Measure.map_apply (measurable_walk hm _) measurableSet_Iic] at hh
      exact hh
  obtain ⟨hI, hE⟩ := moment_bound hmt hg (fun n => by
    dsimp [g]
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg densityOne_pos.le (by norm_num)) (by positivity))) hb
  exact ⟨hI, hE.trans (by nlinarith [densityOne_pos])⟩

lemma lower_prob (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = gaussianReal 1 1)
    (ht : ∀ᵐ ω ∂P, IsUniqueMinimizer X t ω) :
    (61/100 : ℝ) * densityOne ≤ P.real {ω | t ω ≠ 0} := by
  have hh := lower_gauss
  rw [← hl 0, measureReal_def, Measure.map_apply (hm 0) measurableSet_Iio] at hh
  refine hh.trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_))
  filter_upwards [ht] with ω h hx
  change X 0 ω < 0 at hx
  change t ω ≠ 0
  intro he
  have hw := h 1 (by omega)
  simp [he, walk] at hw
  exact (not_lt_of_ge hw.le) hx

lemma prob_le_integral (hm : Measurable t) (hI : Integrable (fun ω => (t ω : ℝ)) P) :
    P.real {ω | t ω ≠ 0} ≤ ∫ ω, (t ω : ℝ) ∂P := by
  have hs : MeasurableSet {ω | t ω ≠ 0} := (hm (measurableSet_singleton 0)).compl
  rw [← integral_indicator_one hs]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hs) hI
  intro ω
  by_cases he : t ω = 0
  · simp [he]
  · simpa [he] using (show (1 : ℝ) ≤ t ω by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he)


end GaussianWalk

theorem OMA.solution : type_of% @OMA.S_mo_269849.main := by
  open GaussianWalk in
  · intro Ω₁ Ω₂ m₁ m₂ P Q p q X Y hX iX lX hY iY lY
    have one : (1 : ℝ≥0) ≤ 1 := le_rfl
    have four : (1 : ℝ≥0) ≤ 4 := by norm_num
    refine ⟨measurable_minimizer hX iX lX one, measurable_minimizer hY iY lY four, ?_⟩
    intro t u hm ht hmu hu
    have hI := integrable_time hX iX lX one hm ht
    obtain ⟨hJ, hUpper⟩ := upper_time hY iY lY hmu hu
    have hLower := lower_prob hX lX ht
    have hP := prob_le_integral hm hI
    have hQ := prob_le_integral hmu hJ
    have hs : P {ω | t ω = 0} < Q {ω | u ω = 0} := by
      have hp := probReal_add_probReal_compl (μ := P) (hm (measurableSet_singleton 0))
      have hq := probReal_add_probReal_compl (μ := Q) (hmu (measurableSet_singleton 0))
      apply (ENNReal.toReal_lt_toReal (measure_ne_top P _) (measure_ne_top Q _)).mp
      change P.real (t ⁻¹' {0}) < Q.real (u ⁻¹' {0})
      change P.real (t ⁻¹' {0}) + P.real {ω | t ω ≠ 0} = 1 at hp
      change Q.real (u ⁻¹' {0}) + Q.real {ω | u ω ≠ 0} = 1 at hq
      linarith [densityOne_pos]
    refine ⟨hs, ?_, hI, hJ, by linarith [densityOne_pos]⟩
    rintro ⟨a, b, hab⟩
    obtain ⟨rfl, rfl⟩ := affine_identity hm hmu (positive_atom hX iX lX one ht)
      (positive_atom hY iY lY four hu) hab
    simp only [one_mul, add_zero] at hab
    have hh := congrArg (fun M : Measure ℝ => M {0}) hab
    have htm : Measurable (fun ω => (t ω : ℝ)) := (measurable_of_countable _).comp hm
    have hum : Measurable (fun ω => (u ω : ℝ)) := (measurable_of_countable _).comp hmu
    rw [Measure.map_apply htm (measurableSet_singleton _),
      Measure.map_apply hum (measurableSet_singleton _)] at hh
    exact hs.ne (by simpa [Set.preimage, Nat.cast_eq_zero] using hh)
