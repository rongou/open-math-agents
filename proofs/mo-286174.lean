import OMAStatements.S_mo_286174

noncomputable section
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal ProbabilityTheory BigOperators
namespace OMA.S_mo_286174

def weight (k : ℕ) : ℝ := (1/2 : ℝ)^(k+1)

def bit (x : ℝ) : ℝ := if x < 1/2 then 0 else 1

def rest (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => x
  | k+1 => 2 * rest k x - bit (rest k x)

def digit (n : ℕ) (x : ℝ) : ℝ := bit (rest n x)

theorem bit_measurable : Measurable bit :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

theorem rest_measurable (k : ℕ) : Measurable (rest k) := by
  induction k with
  | zero => exact measurable_id
  | succ k h => exact (measurable_const.mul h).sub (bit_measurable.comp h)

theorem rest_bound (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) : rest n x ∈ Icc 0 1 := by
  induction n with
  | zero => exact hx
  | succ k ih =>
    rcases ih with ⟨hl,hu⟩
    change 0 ≤ 2 * rest k x - bit (rest k x) ∧ 2 * rest k x - bit (rest k x) ≤ 1
    unfold bit
    split <;> constructor <;> linarith

theorem expansion (x : ℝ) (hx : x ∈ Icc 0 1) :
    HasSum (fun k => weight k * digit k x) x := by
  have spread (n : ℕ) : (∑ k ∈ Finset.range n, weight k * digit k x) +
      (1/2 : ℝ)^n * rest n x = x := by
    induction n with
    | zero => simp [rest]
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      change _ + _ * (2 * rest k x - bit (rest k x)) = x
      apply Eq.trans _ ih
      change _ + (1/2 : ℝ)^(k+1) * bit (rest k x) +
        ((1/2 : ℝ)^k * (1/2)) * (2 * rest k x - bit (rest k x)) =
        _ + (1/2 : ℝ)^k * rest k x
      rw [pow_succ]
      ring
  have hsmall : Tendsto (fun n => (1/2 : ℝ)^n * rest n x) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (by positivity) (rest_bound n hx).1)
      (fun n => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (rest_bound n hx).2 (by positivity : 0 ≤ (1/2 : ℝ)^n))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hlim := (tendsto_const_nhds (x:=x)).sub hsmall
  have he (n : ℕ) : ∑ k ∈ Finset.range n, weight k * digit k x = x - (1/2 : ℝ)^n * rest n x :=
    eq_sub_of_add_eq (spread n)
  apply (hasSum_iff_tendsto_nat_of_nonneg (f := fun k => weight k * digit k x) (fun k => by
    unfold weight digit bit
    split <;> positivity) x).mpr
  simpa only [he,sub_zero] using hlim

theorem measurable_support_graph {H : Type*} [MeasurableSpace H] (K : Kernel H PathSpace) :
    MeasurableSet {z : H × PathSpace | z.2 ∈ (K z.1).support} := by
  have e : {z : H × PathSpace | z.2 ∈ (K z.1).support} =
      ⋂ U : countableBasis PathSpace, {z | z.2 ∉ (U : Set PathSpace) ∨ 0 < K z.1 U} := by
    ext z
    rw [Set.mem_setOf_eq, (isBasis_countableBasis PathSpace).nhds_hasBasis.mem_measureSupport]
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h U
      by_cases hy : z.2 ∈ (U : Set PathSpace)
      · exact Or.inr (h U ⟨U.property,hy⟩)
      · exact Or.inl hy
    · rintro h U ⟨hB,hU⟩
      exact (h ⟨U,hB⟩).resolve_left (not_not_intro hU)
  rw [e]
  apply MeasurableSet.iInter
  intro U
  have hU := (isOpen_of_mem_countableBasis U.property).measurableSet
  exact (measurable_snd hU).compl.union
    (measurableSet_lt measurable_const ((Kernel.measurable_coe K hU).comp measurable_fst))

theorem observed_support {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h : Ω → H} {t : Ω → PathSpace}
    (hh : Measurable h) (ht : Measurable t) (K : Kernel H PathSpace) [IsMarkovKernel K]
    (hk : μ.map (fun w => (h w,t w)) = (μ.map h) ⊗ₘ K) :
    ∀ᵐ w ∂μ, t w ∈ (K (h w)).support := by
  have a : ∀ᵐ z ∂((μ.map h) ⊗ₘ K), z.2 ∈ (K z.1).support :=
    Measure.ae_compProd_of_ae_ae (measurable_support_graph K)
      (ae_of_all _ fun x => (K x).support_mem_ae)
  rw [← hk] at a
  exact ae_of_ae_map (hh.prod ht).aemeasurable a

theorem bounds_iff_values (ν : Measure PathSpace) (a b : ℝ) :
    (∀ i : ℕ, ∀ᵐ t ∂ν, t i ∈ Icc a b) ↔ values ν ⊆ Icc a b := by
  constructor
  · rintro h x ⟨t,ht,i,rfl⟩
    exact (ν.support_subset_of_isClosed (isClosed_Icc.preimage (continuous_apply i)) (h i)) ht
  · intro h i
    filter_upwards [ν.support_mem_ae] with t ht
    exact h ⟨t,ht,i,rfl⟩

theorem least_interval (ν : Measure PathSpace) (a b : ℝ)
    (h₁ : BddBelow (values ν)) (h₂ : BddAbove (values ν)) (hne : (values ν).Nonempty) :
    (∀ i : ℕ, ∀ᵐ t ∂ν, t i ∈ Icc a b) ↔
      a ≤ sInf (values ν) ∧ sSup (values ν) ≤ b := by
  rw [bounds_iff_values]
  constructor
  · intro hs
    exact ⟨le_csInf hne (fun _ hx => (hs hx).1),csSup_le hne (fun _ hx => (hs hx).2)⟩
  · rintro ⟨ha,hb⟩ x hx
    exact ⟨ha.trans (csInf_le h₁ hx),(le_csSup h₂ hx).trans hb⟩

theorem future_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) {a b : ℝ}
    (hb : ∀ i ω, X i ω ∈ Icc a b) (n : ℕ) :
    ∀ᵐ ω ∂μ, let ν := futureLaw μ X n (past X n ω)
            a ≤ lower ν ∧ lower ν ≤ X (n+1) ω ∧ X (n+1) ω ≤ upper ν ∧ upper ν ≤ b := by
  have hh : Measurable (past X n) := measurable_pi_lambda _ fun i => hm i
  have ht : Measurable (future X n) := measurable_pi_lambda _ fun i => hm _
  let K := futureLaw μ X n
  letI : IsMarkovKernel K := by unfold K futureLaw; infer_instance
  have e : μ.map (fun ω => (past X n ω, future X n ω)) = (μ.map (past X n)) ⊗ₘ K :=
    (compProd_map_condDistrib ht.aemeasurable).symm
  have obs := observed_support hh ht K e
  have hcond (i : ℕ) : ∀ᵐ h ∂(μ.map (past X n)), ∀ᵐ t ∂K h, t i ∈ Icc a b := by
    apply Measure.ae_ae_of_ae_compProd (p := fun z : History n × PathSpace => z.2 i ∈ Icc a b)
    rw [← e]
    apply (ae_map_iff (hh.prod ht).aemeasurable (((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc)).mpr
    exact ae_of_all _ fun ω => hb _ ω
  have hall := ae_of_ae_map hh.aemeasurable (ae_all_iff.mpr hcond)
  filter_upwards [obs,hall] with ω hω hallω
  have hmem : X (n+1) ω ∈ values (K (past X n ω)) :=
    ⟨future X n ω,hω,0,rfl⟩
  have hs := (bounds_iff_values _ a b).mp hallω
  exact ⟨le_csInf ⟨_,hmem⟩ (fun _ hx => (hs hx).1),
    csInf_le ⟨a,fun _ hx => (hs hx).1⟩ hmem,
    le_csSup ⟨b,fun _ hx => (hs hx).2⟩ hmem,
    csSup_le ⟨_,hmem⟩ (fun _ hx => (hs hx).2)⟩

theorem extreme_of_endpoints {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) {a b : ℝ}
    (hb : ∀ i ω, X i ω ∈ Icc a b)
    (hend : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 a) ∨
       Tendsto (fun n => X n ω) atTop (𝓝 b)) : Extreme μ X := by
  have h := ae_all_iff.mpr (future_bounds (μ:=μ) hm hb)
  filter_upwards [h,hend] with ω hω hendω
  rcases hendω with ha | hb'
  · left
    have ha' := (tendsto_add_atTop_iff_nat 1).mpr ha
    refine squeeze_zero (fun n => sub_nonneg.mpr (hω n).2.1)
      (fun n => sub_le_sub_left (hω n).1 _) ?_
    simpa using ha'.sub_const a
  · right
    have hb'' := (tendsto_add_atTop_iff_nat 1).mpr hb'
    refine squeeze_zero (fun n => sub_nonneg.mpr (hω n).2.2.1)
      (fun n => sub_le_sub_right (hω n).2.2.2 _) ?_
    simpa using (tendsto_const_nhds (x:=b)).sub hb''

def clip (C x : ℝ) : ℝ := max (-C) (min C x)
theorem clip_mem {C : ℝ} (h : 0 ≤ C) (x : ℝ) : clip C x ∈ Icc (-C) C :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left ..)⟩
theorem clip_eq {C x : ℝ} (h : x ∈ Icc (-C) C) : clip C x = x := by
  simp [clip,min_eq_right h.2,max_eq_right h.1]

section
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (ℱ : Filtration ℕ m)

def boundedCond (C : ℝ) (B : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  clip C (μ[B | ℱ n] ω)

theorem boundedCond_strong (C : ℝ) (B : Ω → ℝ) :
    StronglyAdapted ℱ (boundedCond μ ℱ C B) := by
  intro n
  exact (measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)).stronglyMeasurable

theorem boundedCond_ae {C : ℝ} {B : Ω → ℝ} (hi : Integrable B μ)
    (hB : ∀ ω, B ω ∈ Icc (-C) C) (n : ℕ) :
    boundedCond μ ℱ C B n =ᵐ[μ] μ[B | ℱ n] := by
  have l := condExp_mono (m:=ℱ n) (integrable_const (-C)) hi (ae_of_all μ (fun ω => (hB ω).1))
  have u := condExp_mono (m:=ℱ n) hi (integrable_const C) (ae_of_all μ (fun ω => (hB ω).2))
  rw [condExp_const (ℱ.le n)] at l u
  filter_upwards [l,u] with ω hl hu
  exact clip_eq ⟨hl,hu⟩

theorem binary_component {C : ℝ} (hC : 0 ≤ C) {B : Ω → ℝ}
    (hm : StronglyMeasurable[⨆ n, ℱ n] B) (hB : ∀ ω, B ω = -C ∨ B ω = C) :
    Martingale (boundedCond μ ℱ C B) ℱ μ ∧ Extreme μ (boundedCond μ ℱ C B) := by
  have hle : ⨆ n, ℱ n ≤ m := iSup_le ℱ.le
  have hr (ω : Ω) : B ω ∈ Icc (-C) C := by
    rcases hB ω with h | h <;> rw [h] <;> constructor <;> linarith
  have hi : Integrable B μ :=
    (integrable_const C).mono' (hm.mono hle).aestronglyMeasurable
      (ae_of_all μ fun ω => by simpa [Real.norm_eq_abs,abs_le] using hr ω)
  have he := boundedCond_ae μ ℱ hi hr
  have hs := boundedCond_strong μ ℱ C B
  refine ⟨(martingale_condExp B ℱ μ).congr hs (fun n => (he n).symm),?_⟩
  apply extreme_of_endpoints (fun n => ((hs n).mono (ℱ.le n)).measurable)
    (fun n ω => clip_mem hC _)
  filter_upwards [hi.tendsto_ae_condExp hm,ae_all_iff.mpr he] with ω ht heω
  have ht' : Tendsto (fun n => boundedCond μ ℱ C B n ω) atTop (𝓝 (B ω)) :=
    ht.congr (fun n => (heω n).symm)
  rcases hB ω with h | h
  · left; rwa [h] at ht'
  · right; rwa [h] at ht'

end

def halfProb : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
theorem half_ne : halfProb ≠ 0 := by
  intro h
  have := congrArg (fun x : unitInterval => (x : ℝ)) h
  norm_num [halfProb] at this

theorem weight_nonneg (k : ℕ) : 0 ≤ weight k := by unfold weight; positivity

theorem geometric_weight (k : ℕ) : (1 - (halfProb : ℝ))^k * (halfProb : ℝ) = weight k := by
  change (1 - (1/2 : ℝ))^k * (1/2) = (1/2 : ℝ)^(k+1)
  rw [show (1 - (1/2 : ℝ)) = 1/2 by norm_num,pow_succ]

theorem weight_sum : HasSum weight 1 := by
  simpa only [geometric_weight] using hasSum_one_geometricMeasure half_ne

theorem mix_integral (f : ℕ → ℝ) : ∫ k, f k ∂geometricMeasure halfProb = ∑' k, weight k * f k := by
  simpa only [geometric_weight,smul_eq_mul] using integral_geometricMeasure half_ne f

def signedDigit (C : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  2*C * digit k ((x+C)/(2*C)) - C

theorem sign_values (C : ℝ) (k : ℕ) (x : ℝ) :
    signedDigit C k x = -C ∨ signedDigit C k x = C := by
  unfold signedDigit digit bit
  split
  · left; ring
  · right; ring

theorem sign_measurable (C : ℝ) (k : ℕ) : Measurable (signedDigit C k) :=
  (measurable_const.mul ((bit_measurable.comp (rest_measurable k)).comp
    ((measurable_id.add measurable_const).div_const _))).sub measurable_const

theorem signed_sum {C : ℝ} (hC : 0 < C) (x : ℝ) (hx : x ∈ Icc (-C) C) :
    HasSum (fun k => weight k * signedDigit C k x) x := by
  have h2 : 0 < 2*C := by positivity
  have hp : (x+C)/(2*C) ∈ Icc 0 1 :=
    ⟨div_nonneg (by linarith [hx.1]) h2.le, (div_le_iff₀ h2).mpr (by linarith [hx.2])⟩
  have h := ((expansion _ hp).mul_left (2*C)).sub (weight_sum.mul_right C)
  convert! h using 1
  · ext k
    dsimp [signedDigit]
    ring
  · field_simp
    ring

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℝ}

theorem bounded_terminal (hX : Martingale X ℱ μ) {C : ℝ} (hC : 0 < C)
    (hb : ∀ n, ∀ᵐ ω ∂μ, X n ω ∈ Icc (-C) C) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[⨆ n, ℱ n] Z ∧ (∀ ω, Z ω ∈ Icc (-C) C) ∧
      ∀ n, X n =ᵐ[μ] μ[Z | ℱ n] := by
  have hUI : UniformIntegrable X 1 μ := by
    apply uniformIntegrable_of le_rfl (by simp) (fun n => (hX.integrable n).aestronglyMeasurable)
    intro ε hε
    let D : ℝ≥0 := ⟨C+1,by linarith⟩
    refine ⟨D,fun n => ?_⟩
    have hz : {ω | D ≤ ‖X n ω‖₊}.indicator (X n) =ᵐ[μ] 0 := by
      filter_upwards [hb n] with ω hω
      apply Set.indicator_of_notMem
      intro h
      change (⟨C+1,_⟩ : ℝ≥0) ≤ ‖X n ω‖₊ at h
      have h' : C+1 ≤ |X n ω| := h
      have h'' := abs_le.mpr hω
      linarith
    exact (eLpNorm_congr_ae (p:=1) hz).le.trans (by simp)
  let Z := ℱ.limitProcess X μ
  have hlim := hX.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hUI
  have hZ : ∀ᵐ ω ∂μ, Z ω ∈ Icc (-C) C := by
    filter_upwards [hlim,ae_all_iff.mpr hb] with ω hω hbound
    exact isClosed_Icc.mem_of_tendsto hω (Eventually.of_forall hbound)
  have he : (fun ω => clip C (Z ω)) =ᵐ[μ] Z := hZ.mono fun _ h => clip_eq h
  have hm : StronglyMeasurable[⨆ n, ℱ n] Z := Filtration.stronglyMeasurable_limitProcess
  refine ⟨fun ω => clip C (Z ω), (measurable_const.max (measurable_const.min hm.measurable)).stronglyMeasurable,
    fun _ => clip_mem hC.le _, fun n => ?_⟩
  exact (hX.ae_eq_condExp_limitProcess hUI n).trans (condExp_congr_ae he.symm)
end

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m} {C : ℝ} (hC : 0 < C)
    {Z : Ω → ℝ} (hm : StronglyMeasurable[⨆ n, ℱ n] Z) (hb : ∀ ω, Z ω ∈ Icc (-C) C)

include hC hm hb in
theorem reconstruct (n : ℕ) :
    μ[Z | ℱ n] =ᵐ[μ] fun ω => ∫ k, boundedCond μ ℱ C (signedDigit C k ∘ Z) n ω
      ∂geometricMeasure halfProb := by
  let B := fun k => signedDigit C k ∘ Z
  have meas (k : ℕ) : Measurable (B k) :=
    (sign_measurable C k).comp (hm.mono (iSup_le ℱ.le)).measurable
  have rangeB (k : ℕ) (ω : Ω) : B k ω ∈ Icc (-C) C := by
    rcases sign_values C k (Z ω) with h|h <;> change signedDigit C k (Z ω) ∈ Icc (-C) C <;>
      rw [h] <;> constructor <;> linarith
  have integ (k : ℕ) : Integrable (B k) μ := (integrable_const C).mono'
    (meas k).aestronglyMeasurable (ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs,abs_le] using rangeB k ω)
  let F := fun k ω => weight k * B k ω
  have hF (k : ℕ) : AEStronglyMeasurable (F k) μ :=
    (measurable_const.mul (meas k)).aestronglyMeasurable
  have hsmall : ∑' k, ∫⁻ ω, ‖F k ω‖ₑ ∂μ ≠ ∞ := by
    have e (k : ℕ) (ω : Ω) : ‖F k ω‖ₑ = ENNReal.ofReal (weight k*C) := by
      rcases sign_values C k (Z ω) with h|h <;>
        change ‖weight k * signedDigit C k (Z ω)‖ₑ = _ <;>
        simp only [h,mul_neg,enorm_neg, Real.enorm_eq_ofReal (mul_nonneg (weight_nonneg k) hC.le)]
    simpa only [e,lintegral_const,measure_univ,mul_one] using
      ((weight_sum.summable.mul_right C).tsum_ofReal_lt_top).ne
  have ez : Z = fun ω => ∑' k, F k ω := funext fun ω => (signed_sum hC (Z ω) (hb ω)).tsum_eq.symm
  calc
    μ[Z | ℱ n] =ᵐ[μ] μ[fun ω => ∑' k, F k ω | ℱ n] := by conv_lhs => rw [ez]
    _ =ᵐ[μ] fun ω => ∑' k, μ[F k | ℱ n] ω := condExp_tsum hF hsmall
    _ =ᵐ[μ] _ := by
      have eqn (k : ℕ) : μ[F k | ℱ n] =ᵐ[μ] fun ω =>
          weight k * boundedCond μ ℱ C (B k) n ω := by
        have hsm := condExp_smul (μ:=μ) (weight k) (B k) (ℱ n)
        filter_upwards [hsm,boundedCond_ae μ ℱ (integ k) (rangeB k) n] with ω he hc
        exact he.trans (congrArg (weight k * ·) hc.symm)
      filter_upwards [ae_all_iff.mpr eqn] with ω h
      rw [mix_integral]
      exact tsum_congr h
end

theorem full {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (hX : Martingale X ℱ μ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ n, ∀ᵐ ω ∂μ, X n ω ∈ Icc (-C) C) :
    ∃ (ξ : Measure ℕ) (Y : ℕ → ℕ → Ω → ℝ), IsProbabilityMeasure ξ ∧
      (∀ k n ω, Y k n ω ∈ Icc (-C) C) ∧
      (∀ n, Measurable[(inferInstance : MeasurableSpace ℕ).prod (ℱ n)] (fun z : ℕ × Ω => Y z.1 n z.2)) ∧
      (∀ k, Martingale (Y k) ℱ μ ∧ Extreme μ (Y k)) ∧
      ∀ n, X n =ᵐ[μ] fun ω => ∫ k, Y k n ω ∂ξ := by
  obtain ⟨Z,hm,hr,he⟩ := bounded_terminal hX hC hb
  let B := fun k => signedDigit C k ∘ Z
  let Y := fun k => boundedCond μ ℱ C (B k)
  refine ⟨geometricMeasure halfProb,Y,inferInstance,fun k n ω => clip_mem hC.le _,
    fun n => ?_,fun k => ?_, fun n => (he n).trans (reconstruct hC hm hr n)⟩
  · exact @measurable_from_prod_countable_right ℕ Ω ℝ _ (ℱ n) _ _ _
      (fun z => Y z.1 n z.2) fun k => (boundedCond_strong μ ℱ C (B k) n).measurable
  · exact binary_component μ ℱ hC.le ((sign_measurable C k).comp hm.measurable).stronglyMeasurable
      (fun ω => sign_values C k (Z ω))

end OMA.S_mo_286174

theorem OMA.solution : type_of% @OMA.S_mo_286174.main := by
  exact @OMA.S_mo_286174.full
