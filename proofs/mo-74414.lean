import OMAStatements.S_mo_74414

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace OMA.S_mo_74414

def hinge (s : ℝ) := max s 0

def loss (m : ℕ) (P Q : ℕ → ℝ) (t : ℝ) :=
  -(m:ℝ)*t + (∑' j, hinge (t-P j)) + ∑' j, hinge (-t-Q j)

theorem hinge_nonneg (s : ℝ) : 0 ≤ hinge s := le_max_right _ _

theorem hinge_flip (s : ℝ) : hinge s = s + hinge (-s) := by
  unfold hinge; rcases le_total 0 s with h|h <;> simp [h,neg_nonpos.mpr,neg_nonneg.mpr]

theorem hinge_sum {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) (t : ℝ) :
    Summable (fun j => hinge (t-P j)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hP.eventually_ge_atTop t)
  apply summable_of_ne_finset_zero (s:=Finset.range N)
  intro i hi; exact max_eq_right (sub_nonpos.mpr (hN _ (by simpa using hi)))

theorem loss_split (m : ℕ) (P Q : ℕ → ℝ) (hP : Tendsto P atTop atTop) (t : ℝ) :
    loss m P Q t = -(∑ i ∈ Finset.range m, P i) +
      (∑ i ∈ Finset.range m, hinge (P i-t)) +
      (∑' j, hinge (t-P (j+m))) + ∑' j, hinge (-t-Q j) := by
  unfold loss
  rw [← (hinge_sum hP t).sum_add_tsum_nat_add m]
  have hs : ∑ i ∈ Finset.range m, hinge (t-P i) =
      ∑ i ∈ Finset.range m, ((t-P i) + hinge (P i-t)) := by
    apply Finset.sum_congr rfl
    intro i _; simpa only [neg_sub] using hinge_flip (t-P i)
  rw [hs,Finset.sum_add_distrib,Finset.sum_sub_distrib]; simp; ring

theorem gap_zero_iff (m : ℕ) (P Q : ℕ → ℝ) (h0 : 0 ≤ P 0) (hmono : StrictMono P)
    (hQ : ∀ j, 0 ≤ Q j) (hP : Tendsto P atTop atTop) (t : ℝ) :
    loss (m+1) P Q t = -(∑ i ∈ Finset.range (m+1), P i) ↔ t ∈ Icc (P m) (P (m+1)) := by
  rw [loss_split _ _ _ hP]
  have h1 := Finset.sum_nonneg (s:=Finset.range (m+1)) (fun i _ => hinge_nonneg (P i-t))
  have h2 := tsum_nonneg (L:=.unconditional ℕ) (fun j => hinge_nonneg (t-P (j+(m+1))))
  have h3 := tsum_nonneg (L:=.unconditional ℕ) (fun j => hinge_nonneg (-t-Q j))
  constructor
  · intro h
    have a := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (m+1)) => hinge_nonneg (P i-t))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have b := ((summable_nat_add_iff (m+1)).2 (hinge_sum hP t)).le_tsum
      (i:=0) (fun j _ => hinge_nonneg (t-P (j+(m+1))))
    simp only [zero_add] at b
    have ha : P m - t ≤ hinge (P m-t) := le_max_left _ _
    have hb : t-P (m+1) ≤ hinge (t-P (m+1)) := le_max_left _ _
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hl,hr⟩
    have t0 := h0.trans ((hmono.monotone (Nat.zero_le m)).trans hl)
    have a : ∑ i ∈ Finset.range (m+1), hinge (P i-t)=0 := by
      apply Finset.sum_eq_zero; intro i hi
      exact max_eq_right (sub_nonpos.mpr ((hmono.monotone (by simpa using hi)).trans hl))
    have b (j : ℕ) : hinge (t-P (j+(m+1)))=0 :=
      max_eq_right (sub_nonpos.mpr (hr.trans (hmono.monotone (by omega))))
    have c (j : ℕ) : hinge (-t-Q j)=0 := max_eq_right (by linarith [hQ j])
    simp [a,b,c]

theorem argmin_interval (m : ℕ) (P Q : ℕ → ℝ) (h0 : 0 ≤ P 0) (hmono : StrictMono P)
    (hQ : ∀ j, 0 ≤ Q j) (hP : Tendsto P atTop atTop) (t : ℝ) :
    minimumAt (loss (m+1) P Q) t ↔ t ∈ Icc (P m) (P (m+1)) := by
  have he := gap_zero_iff m P Q h0 hmono hQ hP
  have hmin (s : ℝ) : -(∑ i ∈ Finset.range (m+1), P i) ≤ loss (m+1) P Q s := by
    rw [loss_split _ _ _ hP]
    linarith [Finset.sum_nonneg (s:=Finset.range (m+1)) (fun i _ => hinge_nonneg (P i-s)),
      tsum_nonneg (L:=.unconditional ℕ) (fun j => hinge_nonneg (s-P (j+(m+1)))),tsum_nonneg (L:=.unconditional ℕ) (fun j => hinge_nonneg (-s-Q j))]
  constructor
  · intro h
    apply (he _).1
    apply le_antisymm _ (hmin _)
    have hm := (he (P m)).2 ⟨le_rfl,(hmono (Nat.lt_succ_self m)).le⟩
    exact (h (P m)).trans_eq hm
  · intro h s; rw [(he t).2 h]; exact hmin s

theorem ordered_step (l r a : ℝ) (hlr : l≤r) :
    (∫ s in l..r, stepAt a s) = hinge (r-a) - hinge (l-a) := by
  have he : stepAt a =ᵐ[volume] (Ioi a).indicator (fun _ => (1:ℝ)) := by
    filter_upwards [(volume : Measure ℝ).ae_ne a] with s hs
    by_cases h : a ≤ s
    · simp [stepAt,h,lt_of_le_of_ne h hs.symm]
    · simp [stepAt,h,not_lt.mpr (le_of_not_ge h)]
  rw [intervalIntegral.integral_of_le hlr,integral_congr_ae (ae_restrict_of_ae he),
    setIntegral_indicator measurableSet_Ioi]
  have hset : Ioc l r ∩ Ioi a = Ioc (max l a) r := by ext s; simp
  rw [hset,setIntegral_const,Real.volume_real_Ioc]
  simp only [smul_eq_mul,mul_one,hinge]
  grind [max_def]

theorem step_integral (l r a : ℝ) : (∫ s in l..r, stepAt a s) = hinge (r-a) - hinge (l-a) := by
  rcases le_total l r with h|h
  · exact ordered_step _ _ _ h
  · rw [intervalIntegral.integral_symm,ordered_step _ _ _ h]; ring

theorem contribution_forms (a t : ℝ) (ha : 0<a) :
    contribution a t = hinge (t-a) ∧ contribution (-a) t = hinge (-t-a) := by
  have hi (b : ℝ) : IntervalIntegrable (stepAt b) volume 0 t := by
    change IntervalIntegrable ((Ici b).indicator (fun _ : ℝ => (1:ℝ))) volume 0 t
    rw [intervalIntegrable_iff]
    exact (integrableOn_const ((measure_mono (Ioc_subset_Icc_self (a:=(0:ℝ) ⊓ t) (b:=(0:ℝ) ⊔ t))).trans_lt isCompact_Icc.measure_lt_top |>.ne)).indicator measurableSet_Ici
  have h (b : ℝ) : contribution b t = hinge (t-b) - hinge (-b) - t * (if b<0 then 1 else 0) := by
    unfold contribution
    rw [intervalIntegral.integral_sub (hi _) intervalIntegrable_const,step_integral,intervalIntegral.integral_const]
    simp [smul_eq_mul]
  constructor
  · rw [h]; simp [ha.le,not_lt.mpr ha.le,show hinge (-a)=0 from max_eq_right (by linarith)]
  · rw [h]; simp only [neg_lt_zero.mpr ha,if_true,mul_one,neg_neg,sub_neg_eq_add]
    rw [show hinge a = a from max_eq_left ha.le,hinge_flip (t+a)]
    rw [show -(t+a) = -t-a by ring]; ring

def mass (k : ℕ) (t : ℝ) := Real.exp (-t) * t^k / (k.factorial:ℝ)

def survival (m : ℕ) (t : ℝ) := ∑ k ∈ Finset.range m, mass k t

theorem mass_nonneg (k : ℕ) {t : ℝ} (h : 0≤t) : 0 ≤ mass k t := by unfold mass; positivity

theorem mass_integral (k : ℕ) :
    IntegrableOn (mass k) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), mass k t) = 1 := by
  have hi := Real.GammaIntegral_convergent (s:=(k:ℝ)+1) (by positivity)
  have he := (Real.Gamma_eq_integral (s:=(k:ℝ)+1) (by positivity)).symm
  simp only [add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] at hi he
  refine ⟨hi.div_const _,?_⟩
  unfold mass
  rw [integral_div,he,div_self (by positivity)]

theorem t_mass (k : ℕ) (t : ℝ) : t * mass k t = (k+1:ℕ)*mass (k+1) t := by
  unfold mass; rw [Nat.factorial_succ,pow_succ]; push_cast; field_simp <;> ring

theorem tail_integrals (m : ℕ) :
    IntegrableOn (survival m) (Ioi 0) ∧
    IntegrableOn (fun t => 2*t*survival m t) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), survival m t) = m ∧
    (∫ t in Ioi (0:ℝ), 2*t*survival m t) = m*(m+1:ℝ) := by
  induction m with
  | zero =>
    have h : survival 0 = fun _ => 0 := by funext t; simp [survival]
    simp [h,IntegrableOn]
  | succ k ih =>
    have he (t : ℝ) : survival (k+1) t = survival k t + mass k t := by simp [survival,Finset.sum_range_succ]
    have ht (t : ℝ) : 2*t*survival (k+1) t = 2*t*survival k t + (2*((k:ℝ)+1))*mass (k+1) t := by
      rw [he]; have h := t_mass k t; push_cast at h; linear_combination 2*h
    have hi := (mass_integral k).1
    have hi' := (mass_integral (k+1)).1.const_mul (2*((k:ℝ)+1))
    refine ⟨?_,?_,?_,?_⟩
    · simp_rw [show survival (k+1) = fun t => survival k t + mass k t from funext he]
      exact ih.1.add hi
    · simp_rw [ht]; exact ih.2.1.add hi'
    · simp_rw [he]; rw [integral_add ih.1 hi,ih.2.2.1,(mass_integral k).2]; norm_num
    · simp_rw [ht]; rw [integral_add ih.2.1 hi',integral_const_mul,ih.2.2.2,(mass_integral _).2]; push_cast; ring

theorem count_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℝ → Ω → ℕ) (τ : Ω → ℝ) (m : ℕ)
    (dist : ∀ t : ℝ, ∀ ht : 0≤t, HasLaw (N t) (poissonMeasure ⟨t,ht⟩) μ)
    (hit : ∀ t : ℝ, 0≤t → ∀ᵐ ω ∂μ, t < τ ω ↔ N t ω < m) (t : ℝ) (ht : 0≤t) :
    μ {ω | t < τ ω} = ENNReal.ofReal (survival m t) := by
  have h := dist t ht
  have he : {ω | t < τ ω} =ᵐ[μ] (N t ⁻¹' (↑(Finset.range m) : Set ℕ)) := by
    filter_upwards [hit t ht] with ω hω
    apply propext
    change (t < τ ω) ↔ N t ω ∈ Finset.range m
    simpa using hω
  rw [measure_congr he,← Measure.map_apply_of_aemeasurable h.aemeasurable MeasurableSet.of_discrete,h.map_eq,
    ←sum_measure_singleton (s:=Finset.range m)]
  unfold survival
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mass_nonneg k ht)]
  apply Finset.sum_congr rfl; intro k _
  exact poissonMeasure_singleton _ _

theorem positive_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    (hm : AEMeasurable f μ) (hn : 0 ≤ᵐ[μ] f) (v : ℝ) (hv : 0≤v)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ENNReal.ofReal v) : Integrable f μ ∧ (∫ ω, f ω ∂μ) = v := by
  have hi : Integrable f μ := ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,h,ENNReal.toReal_ofReal hv]

theorem arrival_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℝ → Ω → ℕ) (τ : Ω → ℝ) (m : ℕ)
    (hm : AEMeasurable τ μ) (hn : 0 ≤ᵐ[μ] τ)
    (dist : ∀ t : ℝ, ∀ ht : 0≤t, HasLaw (N t) (poissonMeasure ⟨t,ht⟩) μ)
    (hit : ∀ t : ℝ, 0≤t → ∀ᵐ ω ∂μ, t < τ ω ↔ N t ω < m) :
    MemLp τ 2 μ ∧ (∫ ω, τ ω ∂μ)=m ∧ (∫ ω, τ ω^2 ∂μ)=m*(m+1:ℝ) ∧ variance τ μ=m := by
  have tail := count_tail μ N τ m dist hit
  obtain ⟨hi,hi2,he,he2⟩ := tail_integrals m
  have hs : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), 0 ≤ survival m t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Finset.sum_nonneg fun k _ => mass_nonneg k ht.le
  have law1 : (∫⁻ ω, ENNReal.ofReal (τ ω) ∂μ) = ENNReal.ofReal m := by
    rw [lintegral_eq_lintegral_meas_lt μ hn hm,←he,ofReal_integral_eq_lintegral_ofReal hi hs]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using tail t ht.le
  have h2 : ∀ t : ℝ, ∫ s in (0:ℝ)..t, 2*s = t^2 := by
    intro t
    rw [intervalIntegral.integral_const_mul,integral_id]; ring
  have htw : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), 0 ≤ 2*t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact mul_nonneg (by norm_num) ht.le
  have law2 := lintegral_comp_eq_lintegral_meas_lt_mul (g:=fun t : ℝ => 2*t) μ hn hm
    (fun t _ => (continuous_const.mul continuous_id).intervalIntegrable 0 t) htw
  simp_rw [h2] at law2
  have law2' : (∫⁻ ω, ENNReal.ofReal (τ ω^2) ∂μ) = ENNReal.ofReal (m*(m+1:ℝ)) := by
    rw [law2,←he2,ofReal_integral_eq_lintegral_ofReal hi2 (htw.mp (hs.mono fun t a b => mul_nonneg b a))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hs] with t ht hst
    rw [tail t ht.le,ENNReal.ofReal_mul (mul_nonneg (by norm_num) ht.le : 0 ≤ 2*t),mul_comm]
  obtain ⟨_,mean⟩ := positive_moment μ τ hm hn m (by positivity) law1
  obtain ⟨i2,second⟩ := positive_moment μ (fun ω => τ ω^2) (hm.pow_const 2)
    (ae_of_all _ fun x => sq_nonneg _) (m*(m+1:ℝ)) (by positivity) law2'
  have hl2 := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 i2
  refine ⟨hl2,mean,second,?_⟩
  rw [variance_eq_sub hl2,mean]
  change (∫ ω, τ ω^2 ∂μ) - (m:ℝ)^2 = _
  rw [second]; ring

theorem pointLoss_hinge {P Q : ℕ → ℝ} (hP : goodTimes P) (hQ : ∀ j, 0<Q j) (t : ℝ) :
    pointLoss P Q t = (∑' j, hinge (t-P j)) + ∑' j, hinge (-t-Q j) := by
  have hp (j : ℕ) : 0 < P j := hP.1.trans_le (hP.2.1.monotone (Nat.zero_le _))
  unfold pointLoss
  simp_rw [(contribution_forms _ t (hp _)).1,(contribution_forms _ t (hQ _)).2]

theorem scalar_argmin (m : ℕ) {P Q : ℕ → ℝ} (hP : goodTimes P) (hQ : ∀ j, 0<Q j) (t : ℝ) :
    minimumAt (scalarLoss (m+1) P Q) t ↔ t ∈ Icc (P m) (P (m+1)) := by
  have he : scalarLoss (m+1) P Q = loss (m+1) P Q := by
    funext s; rw [scalarLoss,pointLoss_hinge hP hQ]; unfold loss; ring
  rw [he]; exact argmin_interval m P Q hP.1.le hP.2.1 (fun j => (hQ j).le) hP.2.2 t

def halfLoss (P Q : ℕ → ℝ) (t : ℝ) := -t/2 + pointLoss P Q t

theorem half_min {P Q : ℕ → ℝ} (hP : goodTimes P) (hQ : ∀ j, 0<Q j) (t : ℝ) :
    -(P 0)/2 + |t-P 0|/2 ≤ halfLoss P Q t := by
  have h1 := (hinge_sum hP.2.2 t).le_tsum (i:=0) (fun i _ => hinge_nonneg (t-P i))
  have h2 := tsum_nonneg (L:=.unconditional ℕ) (fun i => hinge_nonneg (-t-Q i))
  unfold halfLoss; rw [pointLoss_hinge hP hQ]
  rcases le_total t (P 0) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith [hinge_nonneg (t-P 0)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith [show t-P 0 ≤ hinge (t-P 0) from le_max_left _ _]

theorem half_at_first {P Q : ℕ → ℝ} (hP : goodTimes P) (hQ : ∀ j, 0<Q j) :
    halfLoss P Q (P 0) = -P 0/2 := by
  have a (j : ℕ) : hinge (P 0-P j)=0 := max_eq_right (sub_nonpos.mpr (hP.2.1.monotone (Nat.zero_le _)))
  have b (j : ℕ) : hinge (-P 0-Q j)=0 := max_eq_right (by linarith [hP.1,hQ j])
  simp [halfLoss,pointLoss_hinge hP hQ,a,b]

theorem binary_argmin {c : ℝ} (hc : 0<c) {P Q R S : ℕ → ℝ}
    (hP : goodTimes P) (hR : goodTimes R) (hQ : ∀ j, 0<Q j) (hS : ∀ j, 0<S j) (u : ℝ × ℝ) :
    (∀ v, designLoss c P Q R S u ≤ designLoss c P Q R S v) ↔
      u = ((P 0+R 0)/2,(P 0-R 0)/(2*c)) := by
  let v : ℝ × ℝ := ((P 0+R 0)/2,(P 0-R 0)/(2*c))
  have hv1 : v.1+c*v.2=P 0 := by dsimp [v]; field_simp; ring
  have hv2 : v.1-c*v.2=R 0 := by dsimp [v]; field_simp; ring
  have he (z : ℝ × ℝ) : designLoss c P Q R S z = halfLoss P Q (z.1+c*z.2)+halfLoss R S (z.1-c*z.2) := by
    unfold designLoss halfLoss; ring
  have hv : designLoss c P Q R S v = -(P 0)/2-(R 0)/2 := by
    rw [he,hv1,hv2,half_at_first hP hQ,half_at_first hR hS]; ring
  constructor
  · intro h
    have hb := h v
    rw [hv,he] at hb
    have a := half_min hP hQ (u.1+c*u.2)
    have b := half_min hR hS (u.1-c*u.2)
    have h1 : |u.1+c*u.2-P 0|=0 := by linarith [abs_nonneg (u.1+c*u.2-P 0),abs_nonneg (u.1-c*u.2-R 0)]
    have h2 : |u.1-c*u.2-R 0|=0 := by linarith [abs_nonneg (u.1+c*u.2-P 0),abs_nonneg (u.1-c*u.2-R 0)]
    rw [abs_eq_zero] at h1 h2
    apply Prod.ext
    · dsimp; linarith
    · dsimp; apply (eq_div_iff (by positivity)).2; linarith
  · intro h z
    change u=v at h; rw [h,hv,he]
    linarith [half_min hP hQ (z.1+c*z.2),half_min hR hS (z.1-c*z.2),
      abs_nonneg (z.1+c*z.2-P 0),abs_nonneg (z.1-c*z.2-R 0)]

theorem before_hit {N : ℝ → ℕ} {m : ℕ} {a t : ℝ} (hm : MonotoneOn N (Ici 0))
    (h : firstHit N m a) (ht : 0 ≤ t) : t < a ↔ N t < m := by
  constructor
  · intro H; by_contra! H'; exact H.not_ge (h.2 ⟨ht,H'⟩)
  · intro H; by_contra! H'
    exact H.not_ge (h.1.2.trans (hm h.1.1 ht H'))

theorem half_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → ℝ} (hT : halfFirst μ T) :
    MemLp (fun ω => T ω/2) 2 μ ∧ (∫ ω, T ω/2 ∂μ)=1 ∧ variance (fun ω => T ω/2) μ=1 := by
  obtain ⟨hmeas,N,hd,hpath⟩ := hT
  have hn : 0 ≤ᵐ[μ] (fun ω => T ω/2) := by
    filter_upwards [hpath] with ω h using div_nonneg h.2.1.1 (by norm_num)
  have law (t : ℝ) (ht : 0≤t) : HasLaw (N (2*t)) (poissonMeasure ⟨t,ht⟩) μ := by
    simpa using hd (2*t) (mul_nonneg (by norm_num) ht)
  have hit (t : ℝ) (ht : 0≤t) : ∀ᵐ ω ∂μ, t < T ω/2 ↔ N (2*t) ω < 1 := by
    filter_upwards [hpath] with ω h
    rw [←before_hit h.1 h.2 (mul_nonneg (by norm_num) ht)]; constructor <;> intro H <;> linarith
  have h := arrival_moments μ (fun t => N (2*t)) (fun ω => T ω/2) 1 (hmeas.div_const 2) hn law hit
  exact ⟨h.1,by simpa using h.2.1,by simpa using h.2.2.2⟩

theorem binary_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T V : Ω → ℝ} (hT : halfFirst μ T) (hV : halfFirst μ V) (ind : IndepFun T V μ) (c : ℝ) :
    binaryStats μ c (fun ω => pairAt c (T ω) (V ω)) := by
  let X := fun ω => T ω/2
  let Y := fun ω => V ω/2
  obtain ⟨hx,mx,vx⟩ := half_moments μ hT
  obtain ⟨hy,my,vy⟩ := half_moments μ hV
  change MemLp X 2 μ at hx; change MemLp Y 2 μ at hy
  change (∫ ω, X ω ∂μ)=1 at mx; change (∫ ω, Y ω ∂μ)=1 at my
  change variance X μ=1 at vx; change variance Y μ=1 at vy
  have indep : IndepFun X Y μ := ind.comp (measurable_id.div_const 2) (measurable_id.div_const 2)
  have co := indep.covariance_eq_zero hx hy
  have co' := indep.symm.covariance_eq_zero hy hx
  have a (ω) : (pairAt c (T ω) (V ω)).1 = X ω + Y ω := by dsimp [pairAt,X,Y]; ring
  have b (ω) : (pairAt c (T ω) (V ω)).2 = (X ω-Y ω)/c := by dsimp [pairAt,X,Y]; ring
  unfold binaryStats; simp_rw [a,b]
  have ix := hx.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have iy := hy.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [integral_add ix iy,mx,my]; norm_num
  · rw [integral_div,integral_sub ix iy,mx,my]; simp
  · rw [indep.variance_fun_add hx hy,vx,vy]; norm_num
  · simp_rw [div_eq_mul_inv]; rw [variance_mul_const,variance_fun_sub hx hy,co,vx,vy]; ring
  · rw [covariance_fun_div_right]
    change covariance (X+Y) (X-Y) μ/c=0
    rw [covariance_add_left hx hy (hx.sub hy),covariance_sub_right hx hx hy,covariance_sub_right hy hx hy,
      covariance_self,covariance_self,co,co',vx,vy] <;> first | exact hx.aemeasurable | exact hy.aemeasurable | simp

theorem from_counts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℝ → Ω → ℕ} (hd : unitCounts μ N) {T : Ω → ℝ} (hm : AEMeasurable T μ) (m : ℕ)
    (h : ∀ᵐ ω ∂μ, firstHit (fun t => N t ω) m (T ω)) :
    MemLp T 2 μ ∧ (∫ ω, T ω ∂μ)=m ∧ (∫ ω, T ω^2 ∂μ)=m*(m+1:ℝ) ∧ variance T μ=m := by
  refine arrival_moments μ N T m hm (h.mono fun ω hw => hw.1.1) hd.1 ?_
  intro t ht; filter_upwards [hd.2,h] with ω h1 h2 using before_hit h1 h2 ht

theorem no_least_for_constant_regressor (m : ℕ) {P Q : ℕ → ℝ} (hP : goodTimes P)
    (hQ : ∀ j, 0<Q j) :
    ¬∃ u : ℝ × ℝ, IsLeast {v : ℝ × ℝ | minimumAt (scalarLoss (m+1) P Q) v.1} u := by
  rintro ⟨u,hu⟩
  have hm : minimumAt (scalarLoss (m+1) P Q) (P m) :=
    (scalar_argmin m hP hQ _).2 ⟨le_rfl,(hP.2.1 (Nat.lt_succ_self m)).le⟩
  have lower := hu.2 (show (P m,u.2-1) ∈ {v : ℝ × ℝ | minimumAt (scalarLoss (m+1) P Q) v.1} from hm)
  have : u.2 ≤ u.2-1 := lower.2
  linarith

theorem repeated_no_least (L : ℝ × ℝ → ℝ) : ¬ ∃ u, IsLeast (repeatedRegressorMin L) u := by
  rintro ⟨u,hu⟩
  let v : ℝ × ℝ × ℝ := (u.1,u.2.1-1,u.2.2+1)
  have hv : v ∈ repeatedRegressorMin L := by
    intro w; change L (u.1,(u.2.1-1)+(u.2.2+1)) ≤ _
    rw [show (u.2.1-1)+(u.2.2+1)=u.2.1+u.2.2 by ring]
    exact hu.1 w
  have h : u.2.1 ≤ u.2.1-1 := (hu.2 hv).2.1; linarith

theorem full : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    (∀ (N : ℝ → Ω → ℕ) (T : Ω → ℝ) (m : ℕ), unitCounts μ N → AEMeasurable T μ →
      (∀ᵐ ω ∂μ, firstHit (fun t => N t ω) m (T ω)) →
      MemLp T 2 μ ∧ (∫ ω, T ω ∂μ)=m ∧ (∫ ω, T ω^2 ∂μ)=m*(m+1:ℝ) ∧ variance T μ=m) ∧
    (∀ (m : ℕ) (P Q : ℕ → ℝ), goodTimes P → (∀ j, 0<Q j) →
      (∀ t, minimumAt (scalarLoss (m+1) P Q) t ↔ t ∈ Icc (P m) (P (m+1))) ∧
      ¬∃ u : ℝ × ℝ, IsLeast {v : ℝ × ℝ | minimumAt (scalarLoss (m+1) P Q) v.1} u) ∧
    (∀ (m : ℕ) (N : ℝ → Ω → ℕ) (P : Ω → ℕ → ℝ), unitCounts μ N →
      (∀ j, AEMeasurable (fun ω => P ω j) μ) →
      (∀ j, ∀ᵐ ω ∂μ, firstHit (fun t => N t ω) (j+1) (P ω j)) →
      selectors μ m (fun ω => P ω m) (fun ω => P ω (m+1))) ∧
    (∀ (c : ℝ) (P Q R S : ℕ → ℝ), 0<c → goodTimes P → goodTimes R →
      (∀ j, 0<Q j) → (∀ j, 0<S j) → ∀ u,
      (∀ v, designLoss c P Q R S u ≤ designLoss c P Q R S v) ↔ u=pairAt c (P 0) (R 0)) ∧
    (∀ L : ℝ × ℝ → ℝ, ¬ ∃ u, IsLeast (repeatedRegressorMin L) u) ∧
    (∀ (c : ℝ) (T V : Ω → ℝ), 0<c → halfFirst μ T → halfFirst μ V → IndepFun T V μ →
      binaryStats μ c (fun ω => pairAt c (T ω) (V ω))) := by
  intro Ω _ μ _
  refine ⟨fun _ _ m hd hm h => from_counts μ hd hm m h,?_,?_,?_,repeated_no_least,?_⟩
  · intro m P Q hp hq
    exact ⟨scalar_argmin m hp hq,no_least_for_constant_regressor m hp hq⟩
  · intro m N P hd hm hh
    have a := from_counts μ hd (hm m) _ (hh m)
    have b := from_counts μ hd (hm (m+1)) _ (hh (m+1))
    unfold selectors
    exact ⟨by simpa using a.2.1,by simpa using a.2.2.2,
      by push_cast at b; linarith [b.2.1],by push_cast at b; linarith [b.2.2.2]⟩
  · intro c P Q R S hc hp hr hq hs u; exact binary_argmin hc hp hr hq hs u
  · intro c T V _ ht hv ind; exact binary_moments μ ht hv ind c

end OMA.S_mo_74414

theorem OMA.solution : type_of% @OMA.S_mo_74414.main := by
  exact OMA.S_mo_74414.full
