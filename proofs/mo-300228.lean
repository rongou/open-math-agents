import OMAStatements.S_mo_300228

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace OMA.S_mo_300228

section
theorem observation_measurable (t : Index) : Measurable (observation t) :=
  (Lp.stronglyMeasurable t).measurable

theorem exact_increment (s t : Index) :
    (∫ ω, |observation s ω - observation t ω| ^ 2 ∂law) = dist s t ^ 2 := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub s t] with ω h
  rw [h]
  simp [observation,pow_two]

def cell (q : ℚ) (n : ℕ) : Set ℝ := Ioo (q:ℝ) (q+1/((n:ℝ)+1))

def mark (q : ℚ) (n : ℕ) : Index :=
  indicatorConstLp 2 (measurableSet_Ioo (a := (q:ℝ)) (b := q+1/((n:ℝ)+1))) (measure_ne_top law _) (1:ℝ)

theorem mark_mem (q : ℚ) (n : ℕ) :
    ∀ᵐ ω ∂law, ω ∈ cell q n → observation (mark q n) ω = 1 :=
  indicatorConstLp_coeFn_mem

theorem mark_small (q : ℚ) (n : ℕ) : ‖mark q n‖ ≤ Real.sqrt (1/((n:ℝ)+1)) := by
  rw [mark,norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [norm_one,one_mul,ENNReal.toReal_ofNat]
  rw [← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  unfold law
  rw [measureReal_def,Measure.restrict_apply measurableSet_Ioo]
  have h := measure_mono (μ := volume) (inter_subset_left : (Ioo (q:ℝ) (q+1/((n:ℝ)+1)) ∩ Ioc 0 1) ⊆ _)
  apply le_trans (ENNReal.toReal_mono (by simp) h) ?_
  rw [Real.volume_Ioo]; rw [show (q:ℝ)+1/((n:ℝ)+1)-q = 1/((n:ℝ)+1) by ring, ENNReal.toReal_ofReal (by positivity)]

theorem covers (ω : ℝ) (n : ℕ) : ∃ q : ℚ, ω ∈ cell q n := by
  have hr : 0 < 1/((n:ℝ)+1) := by positivity
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show ω-1/((n:ℝ)+1) < ω by linarith)
  exact ⟨q,hq',by linarith⟩

theorem no_modification (Y : Index → ℝ → ℝ) (hY : ∀ t, Y t =ᵐ[law] observation t) :
    ∀ᵐ ω ∂law, ¬ ContinuousAt (fun t => Y t ω) 0 := by
  have hs : ∀ᵐ ω ∂law, ∀ (q : ℚ) (n : ℕ), ω ∈ cell q n → Y (mark q n) ω = 1 := by
    apply ae_all_iff.mpr; intro q
    apply ae_all_iff.mpr; intro n
    filter_upwards [hY (mark q n),mark_mem q n] with ω he hm
    exact fun h => he.trans (hm h)
  have hz : Y 0 =ᵐ[law] (fun _ => 0) := (hY 0).trans (Lp.coeFn_zero ℝ 2 law)
  filter_upwards [hs,hz] with ω hw h0
  intro hc
  choose q hq using covers ω
  have hlim : Tendsto (fun n => mark (q n) n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => mark_small (q n) n)
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := hc.tendsto.comp hlim
  have hones : (fun n : ℕ => Y (mark (q n) n) ω) = fun _ => 1 := funext (fun n => hw _ n (hq n))
  change Tendsto (fun n : ℕ => Y (mark (q n) n) ω) atTop (𝓝 (Y 0 ω)) at h
  rw [hones,h0] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
end

section
def rightEnd (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def strip (n : ℕ) := Ioc (rightEnd (n+1)) (rightEnd n)
def column (n : ℕ) : Index :=
  indicatorConstLp 2 (measurableSet_Ioc (a := rightEnd (n+1)) (b := rightEnd n)) (measure_ne_top law _) (1:ℝ)

theorem right_strict : StrictAnti rightEnd := by
  intro a b hab
  unfold rightEnd
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast Nat.add_lt_add_right hab 1

theorem strip_disjoint (i j : ℕ) (h : i < j) : Disjoint (strip i) (strip j) := by
  refine Set.disjoint_left.mpr (fun x hx hy => ?_)
  exact (not_le_of_gt hx.1) (hy.2.trans (right_strict.antitone (Nat.succ_le_of_lt h)))

theorem positive_strip (n : ℕ) : 0 < law.real (strip n) := by
  have sub : strip n ⊆ Ioc (0:ℝ) 1 := by
    intro x hx
    refine ⟨lt_trans ?_ hx.1,hx.2.trans ?_⟩
    · dsimp [rightEnd]; positivity
    · simpa [rightEnd] using (right_strict.antitone (Nat.zero_le n))
  have hmeas : MeasurableSet (strip n) := measurableSet_Ioc
  rw [measureReal_def,law,Measure.restrict_apply hmeas,inter_eq_left.mpr sub,
    strip,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (right_strict (Nat.lt_succ_self n)).le)]
  exact sub_pos.mpr (right_strict (Nat.lt_succ_self n))

theorem cols_inner (i j : ℕ) : inner ℝ (column i) (column j) = law.real (strip i ∩ strip j) :=
  MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _

theorem infinite_hilbert : ¬ FiniteDimensional ℝ Index := by
  intro h
  let _ := h
  have hi : LinearIndependent ℝ column := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i he
      have hp := positive_strip i
      rw [← inter_self (strip i),← cols_inner,he,inner_zero_left] at hp
      exact lt_irrefl _ hp
    · intro i j hij
      have hd : Disjoint (strip i) (strip j) := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact strip_disjoint i j h
        · exact (strip_disjoint j i h).symm
      simp [cols_inner,Set.disjoint_iff_inter_eq_empty.mp hd]
  let _ : Finite ℕ := hi.finite
  exact _root_.not_finite ℕ
end

section
variable {T Ω : Type*} [MetricSpace T] [MeasurableSpace Ω] {μ : Measure Ω}
theorem good_meas {D : Set T} [Countable D] (r : ℝ≥0) {X : T → Ω → ℝ}
    (hm : ∀ t, Measurable (X t)) : MeasurableSet (good D r X) := by
  simp only [good,HolderWith,ofPred_exists,ofPred_forall]
  exact MeasurableSet.iUnion (fun _ => MeasurableSet.iInter (fun a =>
    MeasurableSet.iInter (fun b => measurableSet_le ((hm a).edist (hm b)) measurable_const)))

theorem extend_holder {D : Set T} (hD : Dense D) {r C : ℝ≥0} (hr : 0 < r)
    {f : D → ℝ} (hf : HolderWith C r f) : HolderWith C r (hD.extend f) := by
  have hu := hf.uniformContinuous hr
  have hc := (hD.uniformContinuous_extend hu).continuous
  intro x y
  refine hD.denseRange_val.induction_on₂ (p := fun a b => edist (hD.extend f a) (hD.extend f b) ≤ (C:ℝ≥0∞)*edist a b^(r:ℝ)) ?_ ?_ x y
  · apply isClosed_le ((hc.comp continuous_fst).edist (hc.comp continuous_snd))
    exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (ENNReal.continuous_rpow_const.comp (continuous_fst.edist continuous_snd))
  · intro a b
    rw [hD.extend_of_ind hu,hD.extend_of_ind hu]
    exact hf a b

theorem holder_criterion {D : Set T} [Countable D] (hD : Dense D) {r : ℝ≥0} (hr : 0 < r)
    {X : T → Ω → ℝ} (hm : ∀ t, Measurable (X t))
    (hp : ∀ (t : T) (u : ℕ → T), Tendsto u atTop (𝓝 t) →
      TendstoInMeasure μ (fun n => X (u n)) atTop (X t)) :
    (∀ᵐ ω ∂μ, ω ∈ good D r X) ↔
    ∃ Y : T → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[μ] X t) ∧
      ∀ ω, ∃ C : ℝ≥0, HolderWith C r (fun t => Y t ω) := by
  classical
  constructor
  · intro hgood
    let S := good D r X
    have hS : MeasurableSet S := good_meas r hm
    let Y (t : T) (ω : Ω) : ℝ := if ω ∈ S then (hD.extend (fun a : D => X a ω)) t else 0
    have hdiag (t : D) (ω : Ω) : Y t ω = S.indicator (X t) ω := by
      by_cases h : ω ∈ S
      · obtain ⟨K,hK⟩ := h
        rw [indicator_of_mem (show ω ∈ S from ⟨K,hK⟩)]
        exact (if_pos (show ω ∈ S from ⟨K,hK⟩)).trans (hD.extend_of_ind (hK.uniformContinuous hr) t)
      · simp [Y,h]
    have hpath (ω : Ω) : ∃ C : ℝ≥0, HolderWith C r (fun t => Y t ω) := by
      by_cases h : ω ∈ S
      · obtain ⟨K,hK⟩ := h
        exact ⟨K,by simpa only [Y,if_pos (show ω ∈ S from ⟨K,hK⟩)] using extend_holder hD hr hK⟩
      · exact ⟨0,by simp [Y,h,HolderWith]⟩
    have hcont (ω : Ω) : Continuous (fun t => Y t ω) := (hpath ω).choose_spec.continuous hr
    have hseq (t : T) : ∃ u : ℕ → D, Tendsto (fun n => (u n : T)) atTop (𝓝 t) := by
      obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hD t)
      exact ⟨fun n => ⟨u n,hu n⟩,ht⟩
    refine ⟨Y,?_,?_,hpath⟩
    · intro t
      obtain ⟨u,hu⟩ := hseq t
      apply measurable_of_tendsto_metrizable (f := fun n => S.indicator (X (u n)))
        (fun n => (hm _).indicator hS)
      apply tendsto_pi_nhds.mpr; intro ω
      simpa only [← hdiag,Function.comp_def] using ((hcont ω).tendsto t).comp hu
    · intro t
      obtain ⟨u,hu⟩ := hseq t
      obtain ⟨ns,hns,ha⟩ := (hp t _ hu).exists_seq_tendsto_ae
      filter_upwards [hgood,ha] with ω hω hw
      apply tendsto_nhds_unique _ hw
      have hlim := ((hcont ω).tendsto t).comp (hu.comp hns.tendsto_atTop)
      change Tendsto (fun n => Y (u (ns n)) ω) atTop (𝓝 (Y t ω)) at hlim
      have hmem : ω ∈ S := hω
      simpa only [hdiag,indicator_of_mem hmem] using hlim
  · rintro ⟨Y,_,heq,hpath⟩
    have hall : ∀ᵐ ω ∂μ, ∀ t : D, Y t ω = X t ω := ae_all_iff.mpr (fun t => heq t)
    filter_upwards [hall] with ω hw
    obtain ⟨C,hC⟩ := hpath ω
    obtain ⟨K,hK⟩ := exists_nat_ge C
    refine ⟨K,fun a b => ?_⟩
    change edist (X a ω) (X b ω) ≤ _
    rw [← hw a,← hw b]
    exact (hC.mono hK) a b
end

section
variable {T Ω : Type*} [MetricSpace T] [MeasurableSpace Ω] {μ : Measure Ω}
omit [MeasurableSpace Ω] in
theorem from_ratios {D : Set T} {X : T → Ω → ℝ} {ω : Ω} {r : ℝ≥0} {K : ℕ}
    (h : ∀ a b : D, quotientIncrement X r a b ω ≤ K) : ω ∈ good D r X := by
  refine ⟨K,fun a b => ?_⟩
  by_cases hab : a = b
  · subst b; simp
  have hd : 0 < dist (a:T) (b:T) := dist_pos.mpr (fun e => hab (Subtype.ext e))
  have hv : dist (X a ω) (X b ω) ≤ (K:ℝ)*dist (a:T) (b:T)^(r:ℝ) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp (h a b)
  have he := ENNReal.ofReal_le_ofReal hv
  simpa only [edist_dist,ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) K),
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,ENNReal.ofReal_natCast,
    ENNReal.coe_natCast,Subtype.dist_eq] using he

theorem summable_good {D : Set T} [Countable D] {X : T → Ω → ℝ} {r : ℝ≥0} (L : ℝ)
    (hs : (∑' i : D × D, μ {ω | L < quotientIncrement X r i.1 i.2 ω}) ≠ ∞) :
    ∀ᵐ ω ∂μ, ω ∈ good D r X := by
  filter_upwards [ae_finite_setOfPred_mem hs] with ω hw
  let b (i : D × D) := quotientIncrement X r i.1 i.2 ω
  let s : Set (D × D) := {i | L < b i}
  have hfin : s.Finite := hw
  obtain ⟨B,hB⟩ := (hfin.image b).bddAbove
  obtain ⟨K,hK⟩ := exists_nat_ge (max B L)
  apply from_ratios (K := K)
  intro a c
  change b (a,c) ≤ (K:ℝ)
  by_cases hi : (a,c) ∈ s
  · exact (hB (mem_image_of_mem _ hi)).trans ((le_max_left _ _).trans hK)
  · exact (not_lt.mp hi).trans ((le_max_right _ _).trans hK)
end

section
theorem full :
    (¬ FiniteDimensional ℝ Index) ∧ (∀ t, Measurable (observation t)) ∧
    StochContinuous law observation ∧
    (∀ s t, (∫ ω, |observation s ω - observation t ω| ^ 2 ∂law) = dist s t ^ 2) ∧
    (∀ Y : Index → ℝ → ℝ, (∀ t, Y t =ᵐ[law] observation t) →
       ∀ᵐ ω ∂law, ¬ ContinuousAt (fun t => Y t ω) 0) ∧
    (∀ (T Ω : Type) [MetricSpace T] [MeasurableSpace Ω] (μ : Measure Ω)
      (D : Set T) [Countable D], Dense D → ∀ (r : ℝ≥0), 0 < r →
      ∀ (X : T → Ω → ℝ), (∀ t, Measurable (X t)) → StochContinuous μ X →
        ((∀ᵐ ω ∂μ, ω ∈ good D r X) ↔ HasVersion μ X r) ∧
        (∀ L : ℝ, (∑' i : D × D, μ {ω | L < quotientIncrement X r i.1 i.2 ω}) ≠ ∞ →
          HasVersion μ X r)) := by
  refine ⟨infinite_hilbert,observation_measurable,fun t u hu => tendstoInMeasure_of_tendsto_Lp hu,
    exact_increment,no_modification,?_⟩
  intro T Ω _ _ μ D _ hd r hr X hm hp
  have hc := holder_criterion hd hr hm hp
  exact ⟨hc,fun L h => hc.mp (summable_good L h)⟩
end

end OMA.S_mo_300228

theorem OMA.solution : type_of% @OMA.S_mo_300228.main := by
  exact OMA.S_mo_300228.full
