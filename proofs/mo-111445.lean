import OMAStatements.S_mo_111445

noncomputable section
namespace OMA.S_mo_111445

section
open Set MeasureTheory Filter FourierTransform
open scoped Topology FourierTransform ENNReal

theorem cut_ae (R : ℝ) (v : Signal) :
    ⇑(timeCut R v) =ᵐ[volume] (Icc (-R) R).indicator (⇑v) := MemLp.coeFn_toLp _

theorem optimal (R : ℝ) (f : Signal) :
    let h : Signal := 𝓕⁻ f
    let g := timeCut R h
    (∀ᵐ x ∂(volume : Measure ℝ), x ∉ Icc (-R) R → g x = 0) ∧
    ‖f - 𝓕 g‖ = ‖h-g‖ ∧
    (∀ v : Signal, (∀ᵐ x ∂volume, x ∉ Icc (-R) R → v x = 0) →
      ‖f - 𝓕 g‖ ≤ ‖f - 𝓕 v‖) := by
  dsimp only
  let h : Signal := 𝓕⁻ f
  have iso (v : Signal) : ‖f-𝓕 v‖ = ‖h-v‖ := by
    calc
      ‖f - 𝓕 v‖ = ‖(Lp.fourierTransformₗᵢ ℝ ℂ) (h-v)‖ := by
        rw [map_sub]
        change ‖f - 𝓕 v‖ = ‖𝓕 (𝓕⁻ f) - 𝓕 v‖
        rw [fourier_fourierInv_eq]
      _ = ‖h-v‖ := (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map _
  refine ⟨?_,iso _,?_⟩
  · filter_upwards [cut_ae R h] with x hx hxs
    exact hx.trans (indicator_of_notMem hxs _)
  · intro v hv
    rw [iso,iso]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub h (timeCut R h),Lp.coeFn_sub h v,cut_ae R h,hv]
      with x hc he ht hz
    simp only [Pi.sub_apply] at hc he
    rw [hc,he,ht]
    by_cases hx : x ∈ Icc (-R) R
    · simp [hx]
    · simp [hx,hz hx]

end

section
open Set Filter MeasureTheory Complex
open scoped Topology

/-- Holomorphy on any disk on which an exponential envelope controls the density
and its first moment. The same estimate covers compact support and exponentially
weighted input. -/
theorem laplace_diff_at {μ : Measure ℝ} {g : ℝ → ℂ} (hg : AEStronglyMeasurable g μ)
    (z : ℂ) (r : ℝ) (hr : 0 < r) (M : ℝ → ℝ) (hM : Integrable M μ)
    (hdom : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z r,
      Real.exp (w.re*t) * (1+|t|) * ‖g t‖ ≤ M t) :
    DifferentiableAt ℂ (laplace (μ:=μ) g) z := by
  let F (w : ℂ) (t : ℝ) := Complex.exp (w*(t:ℂ)) * g t
  let D (w : ℂ) (t : ℝ) := Complex.exp (w*(t:ℂ)) * (t:ℂ) * g t
  have hm (w : ℂ) : AEStronglyMeasurable (F w) μ :=
    (show Continuous (fun t : ℝ => Complex.exp (w*(t:ℂ))) by fun_prop).aestronglyMeasurable.mul hg
  have normF (w : ℂ) (t : ℝ) : ‖F w t‖ = Real.exp (w.re*t) * ‖g t‖ := by
    simp [F,norm_mul,Complex.norm_exp]
  have normD (w : ℂ) (t : ℝ) : ‖D w t‖ = Real.exp (w.re*t) * |t| * ‖g t‖ := by
    simp [D,norm_mul,Complex.norm_exp,Real.norm_eq_abs]
  have hint : Integrable (F z) μ := by
    apply hM.mono' (hm z)
    filter_upwards [hdom] with t ht
    rw [normF]
    apply le_trans _ (ht z (Metric.mem_ball_self hr))
    nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos (z.re*t)).le (abs_nonneg t)) (norm_nonneg (g t))]
  have hmD : AEStronglyMeasurable (D z) μ :=
    (show Continuous (fun t : ℝ => Complex.exp (z*(t:ℂ))*(t:ℂ)) by fun_prop).aestronglyMeasurable.mul hg
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=M)
    (Metric.ball_mem_nhds z hr) (Eventually.of_forall hm) hint hmD ?_ hM ?_).2.differentiableAt
  · filter_upwards [hdom] with t ht w hw
    rw [normD]
    apply le_trans _ (ht w hw)
    nlinarith [mul_nonneg (Real.exp_pos (w.re*t)).le (norm_nonneg (g t))]
  · exact Eventually.of_forall fun t w _ => by
      simpa [F,D] using (((hasDerivAt_id w).mul_const (t:ℂ)).cexp.mul_const (g t))

end

section
open MeasureTheory Set Filter Complex
open scoped Topology ENNReal

theorem weight_positive : ∀ᵐ t ∂exponentialWeight, 0 < t :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem exp_in_two (a : ℝ) (ha : a < 1/2) :
    MemLp (fun t : ℝ => Real.exp (a*t)) 2 exponentialWeight := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  rw [exponentialWeight,integrable_withDensity_iff (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, sq, ← Real.exp_add]
  simp_rw [show ∀ x : ℝ, a*x + a*x + -x = (2*a-1)*x by intro x; ring]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

theorem transform_holomorphic (g : Lp ℂ 2 exponentialWeight) :
    AnalyticOnNhd ℂ (laplace (μ:=exponentialWeight) (⇑g)) {z : ℂ | z.re < 1/4} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_re continuous_const)
  intro z hz
  change z.re < 1/4 at hz
  let a : ℝ := 3/8
  let M (t : ℝ) := 8 * (Real.exp (a*t) * ‖g t‖)
  have hm : Integrable M exponentialWeight :=
    ((exp_in_two a (by norm_num [a])).integrable_mul (Lp.memLp g).norm).const_mul 8
  apply (laplace_diff_at (Lp.aestronglyMeasurable g) z (1/4-z.re) (sub_pos.mpr hz) M hm ?_).differentiableWithinAt
  filter_upwards [weight_positive] with t ht w hw
  have hwd : ‖w-z‖ < 1/4-z.re := by simpa only [Metric.mem_ball,dist_eq_norm] using hw
  have hre : w.re ≤ 1/4 := by
    have hh := (le_abs_self (w-z).re).trans (Complex.abs_re_le_norm (w-z))
    rw [Complex.sub_re] at hh
    linarith
  have ht' : 1+t ≤ 8*Real.exp (t/8) := by linarith [Real.add_one_le_exp (t/8)]
  rw [abs_of_pos ht]
  dsimp [M,a]
  calc
    _ ≤ (Real.exp ((1/4)*t) * (8*Real.exp (t/8))) * ‖g t‖ := by
      gcongr
    _ = _ := by
      rw [show Real.exp ((1/4)*t) * (8*Real.exp (t/8)) = 8*(Real.exp ((1/4)*t)*Real.exp (t/8)) by ring,
        ← Real.exp_add,show (1/4)*t+t/8=(3/8)*t by ring]; ring

end

section
open Set Filter MeasureTheory Complex
open scoped Topology

theorem compact_entire {μ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g μ)
    (R : ℝ) (hR : 0 ≤ R) (hs : ∀ᵐ t ∂μ, |t| > R → g t = 0) :
    Differentiable ℂ (laplace (μ:=μ) g) := by
  intro z
  let C := Real.exp ((‖z‖+1)*R) * (1+R)
  apply laplace_diff_at hg.1 z 1 zero_lt_one (fun t => C * ‖g t‖) (hg.norm.const_mul C)
  filter_upwards [hs] with t ht w hw
  by_cases out : R < |t|
  · simp [ht out]
  have hin : |t| ≤ R := le_of_not_gt out
  have hw' : ‖w‖ ≤ ‖z‖+1 := by
    have h := norm_le_insert' w z
    rw [Metric.mem_ball,dist_eq_norm] at hw
    linarith
  have hreal : w.re * t ≤ (‖z‖+1)*R := by
    calc
      _ ≤ |w.re*t| := le_abs_self _
      _ = |w.re| * |t| := abs_mul _ _
      _ ≤ (‖z‖+1)*R := mul_le_mul ((Complex.abs_re_le_norm w).trans hw') hin (abs_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr hreal)
    (by linarith : 1+|t| ≤ 1+R) (by positivity) (Real.exp_pos _).le) (norm_nonneg _)

end

section
open Set Filter MeasureTheory FourierTransform Complex
open scoped FourierTransform ComplexConjugate Topology InnerProductSpace SchwartzMap ENNReal

instance finiteWeight : IsFiniteMeasure exponentialWeight := by
  have h := (memLp_two_iff_integrable_sq (by fun_prop)).mp (exp_in_two 0 (by norm_num))
  exact (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).mp (by simpa using h)



theorem dual_pair {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g μ) :
    (∫ t, conj (𝓕 f t) * g t ∂μ) =
      ∫ s, conj (f s) * laplace (μ:=μ) g (freq s) := by
  let D (t s : ℝ) := conj (f s) * Complex.exp (freq s*(t:ℂ)) * g t
  have hab (s t : ℝ) : ‖Complex.exp (freq s*(t:ℂ))‖ = 1 := by simp [freq,Complex.norm_exp]
  have hd : Integrable (Function.uncurry D) (μ.prod volume) := by
    apply (hg.norm.mul_prod hf.norm).mono'
    · have c : Continuous (fun p : ℝ × ℝ => Complex.exp (freq p.2*(p.1:ℂ))) := by unfold freq; fun_prop
      exact ((Complex.continuous_conj.comp_aestronglyMeasurable hf.1.comp_snd).mul
        c.aestronglyMeasurable).mul hg.1.comp_fst
    · apply Eventually.of_forall
      intro p
      change ‖conj (f p.2) * Complex.exp (freq p.2*(p.1:ℂ)) * g p.1‖ ≤ ‖g p.1‖ * ‖f p.2‖
      rw [norm_mul,norm_mul,hab,Complex.norm_conj,mul_one,mul_comm]
  calc
    _ = ∫ t, ∫ s, D t s ∂volume ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj, ← integral_mul_const]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      have htwo : conj (2:ℂ) = 2 := map_ofNat _ 2
      simp [htwo,D,smul_eq_mul,map_mul,← Complex.exp_conj,freq, mul_comm,mul_left_comm,mul_assoc]
    _ = ∫ s, ∫ t, D t s ∂μ ∂volume := integral_integral_swap hd
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by simp only [D,laplace,mul_assoc,integral_const_mul]

theorem dual_unique {μ : Measure ℝ} [IsFiniteMeasure μ] (g : Lp ℂ 2 μ)
    (h : ∀ s : ℝ, laplace (μ:=μ) (⇑g) (freq s) = 0) : g = 0 := by
  have h0 (φ : 𝓢(ℝ,ℂ)) : inner ℂ (φ.toLp 2 μ) g = 0 := by
    let ψ : 𝓢(ℝ,ℂ) := 𝓕⁻ φ
    have he : ∀ t : ℝ, 𝓕 (ψ : ℝ → ℂ) t = φ t := by
      intro t
      change (𝓕 (𝓕⁻ φ) : 𝓢(ℝ,ℂ)) t = φ t
      rw [fourier_fourierInv_eq]
    rw [L2.inner_def]
    calc
      _ = ∫ t, conj (𝓕 (ψ : ℝ → ℂ) t) * g t ∂μ := by
        apply integral_congr_ae
        filter_upwards [φ.coeFn_toLp 2 μ] with t ht
        simp [RCLike.inner_apply,he,ht,mul_comm]
      _ = _ := by rw [dual_pair ψ.integrable ((Lp.memLp g).integrable (by norm_num))]; simp [h]
  have all (v : Lp ℂ 2 μ) : inner ℂ v g = 0 :=
    (SchwartzMap.denseRange_toLpCLM (F:=ℂ) (μ:=μ) (p:=2) ENNReal.ofNat_ne_top).induction_on v
      (isClosed_eq (by fun_prop) continuous_const) h0
  exact inner_self_eq_zero.mp (all g)

end

section
open Filter MeasureTheory FourierTransform Complex Set ContinuousLinearMap
open scoped Topology FourierTransform ComplexConjugate InnerProductSpace ENNReal

def weightedFourier : Input →L[ℂ] Weighted :=
  (BoundedContinuousFunction.toLp 2 exponentialWeight ℂ).comp (Real.Lp.fourierTransformCLM ℝ ℂ)

theorem weightedFourier_ae (f : Input) : ⇑(weightedFourier f) =ᵐ[exponentialWeight] 𝓕 (⇑f) :=
  BoundedContinuousFunction.coeFn_toLp 2 exponentialWeight ℂ (Real.Lp.fourierTransform f)

def dualTransform (g : Weighted) (s : ℝ) : ℂ := laplace (μ:=exponentialWeight) (⇑g) (freq s)

theorem freq_analytic (s : ℝ) : AnalyticAt ℝ freq s := by
    change AnalyticAt ℝ (fun y : ℝ => ((2*Real.pi*y:ℝ):ℂ)*Complex.I) s
    apply AnalyticAt.mul _ analyticAt_const
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)

theorem dual_analytic (g : Weighted) (s : ℝ) : AnalyticAt ℝ (dualTransform g) s := by
  have h := transform_holomorphic g (freq s) (by simp [freq])
  exact (h.restrictScalars (𝕜:=ℝ)).comp (freq_analytic s)

theorem dual_inner (g : Weighted) (f : Input) :
    inner ℂ (weightedFourier f) g = ∫ s, conj (f s) * dualTransform g s := by
  unfold dualTransform
  rw [L2.inner_def,← dual_pair (L1.integrable_coeFn f) ((Lp.memLp g).integrable (by norm_num))]
  apply integral_congr_ae
  filter_upwards [weightedFourier_ae f] with t he
  simp [RCLike.inner_apply,he,mul_comm]

end

section
open Filter Set MeasureTheory Complex FourierTransform
open scoped Topology FourierTransform ComplexConjugate InnerProductSpace ENNReal

theorem band_zero {G : ℝ → ℂ} (hc : Continuous G) (R : ℝ)
    (hg : ∀ f ∈ band R, (∫ s, conj (f s)*G s) = 0) :
    G =ᵐ[volume.restrict (Icc (-R) R)] (fun _ => 0) := by
  let B := Icc (-R) R
  let m : Integrable (B.indicator G) := (hc.integrableOn_Icc (a:=-R) (b:=R)).integrable_indicator measurableSet_Icc
  let f : Input := m.toL1 _
  have he : ⇑f =ᵐ[volume] B.indicator G := m.coeFn_toL1
  have hmem : f ∈ band R := he.mono fun t ht h => ht.trans (indicator_of_notMem h _)
  have zero := hg f hmem
  have sq : (∫ t in B, (‖G t‖^2:ℝ)) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← integral_complex_ofReal]
    refine Eq.trans ?_ zero
    rw [← integral_indicator (μ:=volume) (show MeasurableSet B from measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    by_cases h : t ∈ B
    · simp only [indicator_of_mem h] at ht ⊢
      rw [ht,Complex.sq_norm,← Complex.mul_conj]; exact mul_comm _ _
    · simp [indicator_of_notMem h,ht]
  have hsq := (integral_eq_zero_iff_of_nonneg (fun t : ℝ => sq_nonneg ‖G t‖)
    ((hc.norm.pow 2).integrableOn_Icc (a:=-R) (b:=R))).mp sq
  have hae : G =ᵐ[volume.restrict B] (fun _ => 0) := hsq.mono fun t ht => by
    change ‖G t‖^2 = 0 at ht
    exact norm_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ht)
  exact hae

theorem annihilate (R : ℝ) (hR : 0 < R) (g : Weighted)
    (hg : ∀ f ∈ band R, inner ℂ (weightedFourier f) g = 0) : g = 0 := by
  let G := dualTransform g
  have hc : Continuous G := continuous_iff_continuousAt.mpr (fun s => (dual_analytic g s).continuousAt)
  have hae := band_zero hc R (fun f hf => (dual_inner g f).symm.trans (hg f hf))
  have hI : EqOn G (fun _ => 0) (Ioo (-R) R) :=
    Measure.eqOn_open_of_ae_eq ((ae_mono (Measure.restrict_mono_set _ Ioo_subset_Icc_self)) hae)
      isOpen_Ioo hc.continuousOn continuousOn_const
  have hnear : G =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hR) hR] with t ht using hI ht
  have hall : G = (fun _ => 0) := AnalyticOnNhd.eq_of_eventuallyEq
    (fun t _ => dual_analytic g t) analyticOnNhd_const hnear
  exact dual_unique g (congrFun hall)

theorem dense_band (R : ℝ) (hr : 0 < R) :
    DenseRange (weightedFourier.comp (band R).subtypeL) := by
  let T := weightedFourier.comp (band R).subtypeL
  change Dense (T.range : Set Weighted)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.orthogonal_closure]
  apply (Submodule.eq_bot_iff _).mpr
  intro g hg
  apply annihilate R hr g
  intro f hf
  exact Submodule.inner_right_of_mem_orthogonal
    (show weightedFourier f ∈ T.range from ⟨⟨f,hf⟩,rfl⟩) hg

end

section
open Set MeasureTheory Filter Complex FourierTransform
open scoped Topology FourierTransform

theorem half_ae {P : ℝ → Prop} :
    (∀ᵐ t ∂exponentialWeight, P t) ↔ ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), P t := by
  rw [exponentialWeight,ae_withDensity_iff (by fun_prop)]
  constructor
  · intro h; exact h.mono fun t ht => ht (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
  · intro h; exact h.mono fun t ht _ => ht

theorem nonattainment (f : ℝ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    {μ : Measure ℝ} (g : ℝ → ℂ) (hg : Integrable g μ) (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ᵐ t ∂μ, |t| > R → g t = 0)
    (eq : f =ᵐ[exponentialWeight] fun t => laplace (μ:=μ) g (-freq t)) :
    ∀ t : ℝ, 0 < t → f t = 0 := by
  let F (s : ℝ) := laplace (μ:=μ) g (-freq s)
  have ha (s : ℝ) : AnalyticAt ℝ F s := by
    have h := (compact_entire hg R hR hs).analyticAt (-freq s)
    exact (h.restrictScalars (𝕜:=ℝ)).comp (f:= fun s : ℝ => -freq s) (freq_analytic s).neg
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun s => (ha s).continuousAt
  have matchOn : EqOn f F (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq (half_ae.mp eq) isOpen_Ioi hf.continuousOn hF.continuousOn
  obtain ⟨b,hb⟩ := hc.bddAbove
  let a := max b 0 + 1
  have near : F =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds (show max b 0 < a by dsimp [a]; linarith)] with s hs'
    have hs0 := (le_max_right b 0).trans_lt hs'
    rw [← matchOn hs0]
    by_contra hn
    exact (not_lt_of_ge (hb (subset_tsupport f (show s ∈ Function.support f from hn))))
      ((le_max_left b 0).trans_lt hs')
  have all : F = (fun _ => 0) := AnalyticOnNhd.eq_of_eventuallyEq (fun s _ => ha s) analyticOnNhd_const near
  exact fun t ht => (matchOn ht).trans (congrFun all t)

theorem laplace_fourier {g : ℝ → ℂ} (t : ℝ) :
    laplace (μ:=volume) g (-freq t) = 𝓕 g t := by
  rw [Real.fourier_real_eq_integral_exp_smul,laplace]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    change Complex.exp (-freq t * (s:ℂ)) * _ = Complex.exp _ * _
    congr 2
    unfold freq; push_cast; ring

end

section
open MeasureTheory Complex Filter FourierTransform Set
open scoped SchwartzMap FourierTransform ComplexConjugate InnerProductSpace Topology ENNReal

theorem inverse_ae {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ⇑(𝓕⁻ (h2.toLp f) : Signal) =ᵐ[volume] fun t => 𝓕 f (-t) := by
  let h := h2.toLp f
  let u : Signal := 𝓕⁻ h
  have hc : Continuous (𝓕 f) := by
    let v := h1.toL1 f
    have he : ⇑(Real.Lp.fourierTransform v) = 𝓕 f := Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h1)
    rw [← he]; exact (Real.Lp.fourierTransform v).continuous
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable (by norm_num))
    ((hc.comp continuous_neg).locallyIntegrable)
  intro q hq hs
  let ψ : 𝓢(ℝ,ℂ) := (hs.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hq)
  have evo (s : ℝ) : laplace (μ:=volume) f (freq s) = 𝓕 f (-s) := by
    rw [← laplace_fourier]
    simp [freq]
  have pair := dual_pair ψ.integrable h1
  have hψ : inner ℂ (ψ.toLp 2) u = inner ℂ ((𝓕 ψ).toLp 2) h := by
    have hp := Lp.inner_fourier_eq (ψ.toLp 2) u
    rw [SchwartzMap.toLp_fourier_eq,show 𝓕 u = h from fourier_fourierInv_eq h] at hp
    exact hp.symm
  calc
    _ = inner ℂ (ψ.toLp 2) u := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [ψ.coeFn_toLp 2] with t ht
      rw [ht]; change (q t) • u t = inner ℂ (q t:ℂ) (u t)
      simp [RCLike.inner_apply,Complex.real_smul,mul_comm]
    _ = inner ℂ ((𝓕 ψ).toLp 2) h := hψ
    _ = ∫ t, conj (𝓕 (ψ:ℝ → ℂ) t) * f t := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [(𝓕 ψ).coeFn_toLp 2,h2.coeFn_toLp] with t ht hf
      change inner ℂ (((𝓕 ψ).toLp 2 volume) t) (h2.toLp f t) = _
      rw [ht,hf]
      exact mul_comm _ _
    _ = _ := by
      rw [pair]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change conj (q t:ℂ) * laplace (μ:=volume) f (freq t) = (q t) • 𝓕 f (-t)
        rw [evo]; simp [Complex.real_smul]

end

section
open MeasureTheory FourierTransform Filter Complex Set
open scoped FourierTransform ENNReal

theorem rate (f : ℝ → ℂ) (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (R : ℝ) (hr : 0 < R) :
    let h : Signal := 𝓕⁻ (signalOf f hc.continuous hs)
    ‖h - timeCut R h‖ ≤ (1/(2*Real.pi*R)) *
      ‖signalOf (deriv f) (hc.continuous_deriv le_rfl) hs.deriv‖ := by
  let h : Signal := 𝓕⁻ (signalOf f hc.continuous hs)
  let d := signalOf (deriv f) (hc.continuous_deriv le_rfl) hs.deriv
  let v : Signal := 𝓕⁻ d
  let c := 1/(2*Real.pi*R)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hf := hc.continuous.integrable_of_hasCompactSupport hs (μ:=volume)
  have hd := (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv (μ:=volume)
  have hp := Real.fourier_deriv hf (hc.differentiable (by norm_num)) hd
  have hA := inverse_ae hf (hc.continuous.memLp_of_hasCompactSupport (p:=2) hs (μ:=volume))
  have hB := inverse_ae hd ((hc.continuous_deriv le_rfl).memLp_of_hasCompactSupport (p:=2) hs.deriv (μ:=volume))
  have est : ‖h-timeCut R h‖ ≤ ‖c • v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub h (timeCut R h),cut_ae R h,Lp.coeFn_smul c v,hA,hB]
      with t e1 e2 e3 e4 e5
    change h t = 𝓕 f (-t) at e4
    change v t = 𝓕 (deriv f) (-t) at e5
    simp only [Pi.sub_apply] at e1
    rw [e1,e2,e3]
    change ‖h t - (Icc (-R) R).indicator (⇑h) t‖ ≤ ‖c • v t‖
    by_cases hin : t ∈ Icc (-R) R
    · rw [indicator_of_mem hin,sub_self,norm_zero]; exact norm_nonneg _
    rw [indicator_of_notMem hin,sub_zero,norm_smul,Real.norm_of_nonneg hc0,e4,e5,hp]
    have ht : R ≤ |t| := le_of_not_ge fun he => hin (abs_le.mp he)
    have pn : 0 < 2*Real.pi*R := by positivity
    simp only [norm_smul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Complex.norm_I,mul_one,ofReal_neg,norm_neg]
    change _ ≤ (1/(2*Real.pi*R))*_
    rw [one_div_mul_eq_div,le_div_iff₀ pn]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg Real.pi_pos.le (norm_nonneg (𝓕 f (-t))))]
  calc
    _ ≤ ‖c • v‖ := est
    _ = _ := by
      rw [norm_smul,Real.norm_of_nonneg hc0]
      exact congrArg (c*·) ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map d)

end

section
open MeasureTheory Set Filter Complex FourierTransform
open scoped FourierTransform ComplexConjugate SchwartzMap ENNReal InnerProductSpace Topology

theorem measure_test {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ} (hg : Integrable g μ)
    (ψ : 𝓢(ℝ,ℂ)) :
    (∫ t, conj (ψ t)*g t ∂μ) = ∫ s, conj ((𝓕 ψ) s)*laplace (μ:=μ) g (-freq s) := by
  let v : ℝ → ℂ := ⇑(𝓕 ψ : 𝓢(ℝ,ℂ))
  have hv : Integrable v := (𝓕 ψ).integrable
  have he (t : ℝ) : 𝓕 (fun s => v (-s)) t = ψ t := by
    rw [← Real.fourierInv_eq_fourier_comp_neg]
    rw [show v = ⇑(𝓕 ψ : 𝓢(ℝ,ℂ)) from rfl, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  have hb := dual_pair hv.comp_neg hg
  simp only [he] at hb
  refine hb.trans ?_
  rw [← integral_neg_eq_self (fun s => conj (v (-s)) * laplace (μ:=μ) g (freq s))]
  simp [freq,v]

theorem measure_support (R : ℝ) {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ} (hg : Integrable g μ)
    (hs : ∀ᵐ t ∂μ, t ∉ Icc (-R) R → g t = 0) (v : Signal)
    (hv : ⇑v =ᵐ[volume] fun t => laplace (μ:=μ) g (-freq t)) :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∉ Icc (-R) R → (𝓕⁻ v : Signal) s = 0 := by
  let u : Signal := 𝓕⁻ v
  apply isClosed_Icc.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
  intro q hq hsupp hsub
  let ψ : 𝓢(ℝ,ℂ) := (hsupp.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hq)
  have hψ := Lp.inner_fourier_eq (ψ.toLp 2) u
  rw [SchwartzMap.toLp_fourier_eq,show 𝓕 u = v from fourier_fourierInv_eq v] at hψ
  calc
    _ = inner ℂ (ψ.toLp 2) u := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [ψ.coeFn_toLp 2] with t he
      rw [he]; change (q t) • u t = inner ℂ (q t:ℂ) (u t)
      simp [Complex.real_smul,RCLike.inner_apply,mul_comm]
    _ = inner ℂ ((𝓕 ψ).toLp 2) v := hψ.symm
    _ = ∫ s, conj ((𝓕 ψ) s)*laplace (μ:=μ) g (-freq s) := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [(𝓕 ψ).coeFn_toLp 2,hv] with t ht he
      change inner ℂ (((𝓕 ψ).toLp 2 volume) t) (v t) = _
      rw [ht,he]; exact mul_comm _ _
    _ = 0 := by
      rw [← measure_test hg]
      apply integral_eq_zero_of_ae
      filter_upwards [hs] with t ht
      change conj (q t:ℂ)*g t = 0
      by_cases hq0 : q t = 0
      · simp [hq0]
      · simp [ht (hsub (subset_tsupport q (show t ∈ Function.support q from hq0)))]

end

section
open MeasureTheory Complex Set Filter FourierTransform
open scoped ENNReal Topology FourierTransform SchwartzMap InnerProductSpace ComplexConjugate

theorem forward_ae {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ⇑(𝓕 (h2.toLp f) : Signal) =ᵐ[volume] 𝓕 f := by
  let h := h2.toLp f
  let u : Signal := 𝓕 h
  have hc : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h1)]
    exact (Real.Lp.fourierTransform (h1.toL1 f)).continuous
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro q hq hs
  let ψ : 𝓢(ℝ,ℂ) := (hs.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hq)
  let χ : 𝓢(ℝ,ℂ) := 𝓕⁻ ψ
  have inv : 𝓕 χ = ψ := fourier_fourierInv_eq ψ
  have e := Lp.inner_fourier_eq (χ.toLp 2) h
  rw [SchwartzMap.toLp_fourier_eq,inv] at e
  calc
    _ = inner ℂ (ψ.toLp 2) u := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [ψ.coeFn_toLp 2] with t ht
      rw [ht]; change (q t) • u t = inner ℂ (q t:ℂ) (u t)
      simp [RCLike.inner_apply,Complex.real_smul,mul_comm]
    _ = inner ℂ (χ.toLp 2) h := e
    _ = ∫ t, conj (χ t)*f t := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [χ.coeFn_toLp 2,h2.coeFn_toLp] with t ht hf
      change inner ℂ ((χ.toLp 2 volume) t) (h2.toLp f t) = _
      rw [ht,hf]; exact mul_comm _ _
    _ = _ := by
      rw [measure_test h1 χ,inv]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change conj (q t:ℂ) * laplace (μ:=volume) f (-freq t) = (q t) • 𝓕 f t
        simp [laplace_fourier,Complex.real_smul]

theorem lebesgue_measure (R : ℝ) (f : Signal) :
    let h : Signal := 𝓕⁻ f
    let w : ℝ → ℂ := (Icc (-R) R).indicator (⇑h)
    let g := timeCut R h
    Integrable w ∧ Function.support w ⊆ Icc (-R) R ∧
      (⇑(𝓕 g : Signal) =ᵐ[volume] 𝓕 w) ∧ ‖f-𝓕 g‖ = ‖h-g‖ ∧
      ∀ (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℂ), Integrable a μ →
        (∀ᵐ s ∂μ, s ∉ Icc (-R) R → a s = 0) →
        ∀ v : Signal, (⇑v =ᵐ[volume] fun t => laplace (μ:=μ) a (-freq t)) →
          ‖f-𝓕 g‖ ≤ ‖f-v‖ := by
  let h : Signal := 𝓕⁻ f
  let w : ℝ → ℂ := (Icc (-R) R).indicator (⇑h)
  have hh : MemLp w 2 (volume : Measure ℝ) := (Lp.memLp h).indicator measurableSet_Icc
  have h1 : Integrable w := memLp_one_iff_integrable.mp
    (hh.mono_exponent_of_measure_support_ne_top (s:=Icc (-R) R) (fun _ hx => indicator_of_notMem hx _)
      isCompact_Icc.measure_lt_top.ne (by norm_num))
  obtain ⟨_,err,low⟩ := optimal R f
  refine ⟨h1,support_indicator_subset ..,forward_ae h1 hh,err,?_⟩
  intro μ _ a ha hs v hv
  simpa only [fourier_fourierInv_eq] using low (𝓕⁻ v) (measure_support R ha hs v hv)

end

section
open Set Filter MeasureTheory Complex FourierTransform
open scoped Topology FourierTransform ComplexConjugate InnerProductSpace ENNReal

theorem variational (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) :
    let S := (band R).map (finiteFourier μ).toLinearMap
    let U := S.topologicalClosure
    (∀ g : Lp ℂ 2 μ, g ∈ Uᗮ ↔
      (fun s => laplace (μ:=μ) (⇑g) (freq s)) =ᵐ[volume.restrict (Icc (-R) R)] (fun _ => 0)) ∧
    (∀ y : Lp ℂ 2 μ, Metric.infDist y (S : Set (Lp ℂ 2 μ)) = ‖y-U.starProjection y‖ ∧
      ∀ v ∈ S, ‖y-v‖ = Metric.infDist y (S : Set (Lp ℂ 2 μ)) ↔ v = U.starProjection y) := by
  let S := (band R).map (finiteFourier μ).toLinearMap
  let U := S.topologicalClosure
  constructor
  · intro g
    let G (s : ℝ) := laplace (μ:=μ) (⇑g) (freq s)
    have hi : Integrable (⇑g) μ := (Lp.memLp g).integrable (by norm_num)
    have hc : Continuous G := by
      apply continuous_of_dominated (bound:=fun t => ‖g t‖)
      · intro s
        exact (show Continuous (fun t : ℝ => Complex.exp (freq s*(t:ℂ))) by fun_prop).aestronglyMeasurable.mul hi.1
      · intro s; exact Eventually.of_forall fun t => by simp [freq,Complex.norm_exp]
      · exact hi.norm
      · apply Eventually.of_forall
        intro t; unfold freq; fun_prop
    have pair (f : Input) : inner ℂ (finiteFourier μ f) g = ∫ s, conj (f s)*G s := by
      refine Eq.trans ?_ (dual_pair (L1.integrable_coeFn f) hi)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℂ (Real.Lp.fourierTransform f)] with t he
      change inner ℂ ((BoundedContinuousFunction.toLp 2 μ ℂ (Real.Lp.fourierTransform f)) t) (g t) = _
      rw [he]; exact mul_comm _ _
    rw [Submodule.orthogonal_closure]
    constructor
    · intro h
      exact band_zero hc R fun f hf => (pair f).symm.trans (Submodule.inner_right_of_mem_orthogonal
        (show finiteFourier μ f ∈ S from ⟨f,hf,rfl⟩) h)
    · intro h v hv
      obtain ⟨f,hf,rfl⟩ := hv
      change inner ℂ (finiteFourier μ f) g = 0
      rw [pair]
      apply integral_eq_zero_of_ae
      have hin := (ae_restrict_iff' measurableSet_Icc).1 h
      filter_upwards [hin,hf] with t h1 h2
      by_cases hb : t ∈ Icc (-R) R
      · exact mul_eq_zero_of_right _ (h1 hb)
      · simp [h2 hb]
  · intro y
    have distEq : Metric.infDist y (S : Set (Lp ℂ 2 μ)) = ⨅ v : U, ‖y-v‖ := by
      rw [← Metric.infDist_closure,Metric.infDist_eq_iInf]
      exact iInf_congr fun _ => dist_eq_norm ..
    have best := Submodule.starProjection_minimal (U:=U) y
    refine ⟨distEq.trans best.symm,?_⟩
    intro v hv
    rw [distEq]
    constructor
    · intro he
      have hor := (U.norm_eq_iInf_iff_inner_eq_zero (S.le_topologicalClosure hv)).mp he
      exact (Submodule.eq_starProjection_of_mem_orthogonal (S.le_topologicalClosure hv) ((U.mem_orthogonal' _).mpr hor)).symm
    · rintro rfl
      exact best

end

section
open Set Filter MeasureTheory Complex FourierTransform
open scoped Topology FourierTransform ENNReal

theorem weighted_approximation (R : ℝ) (hr : 0 < R) (y : Weighted) (ε : ℝ) (he : 0 < ε) :
    ∃ (w : ℝ → ℂ) (v : Weighted), Integrable w ∧ Function.support w ⊆ Icc (-R) R ∧
      (⇑v =ᵐ[exponentialWeight] 𝓕 w) ∧ ‖y-v‖ < ε := by
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (dense_band R hr) y ε he
  let w := (Icc (-R) R).indicator (⇑(f:Input))
  have hw : w =ᵐ[volume] ⇑(f:Input) := by
    filter_upwards [f.property] with t ht
    by_cases hin : t ∈ Icc (-R) R <;> simp [w,hin,ht]
  refine ⟨w,weightedFourier f, (L1.integrable_coeFn (f:Input)).congr hw.symm, support_indicator_subset ..,?_,?_⟩
  · exact (weightedFourier_ae f).trans (Eventually.of_forall fun t => (Real.fourier_congr_ae hw t).symm)
  · change dist y (weightedFourier (f:Input)) < ε at hf
    rwa [dist_eq_norm] at hf

theorem weighted_exact (f : ℝ → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (R : ℝ) (hR : 0 < R) :
    (∃ w : ℝ → ℂ, Integrable w ∧ Function.support w ⊆ Icc (-R) R ∧
      f =ᵐ[exponentialWeight] 𝓕 w) ↔ ∀ t : ℝ, 0 < t → f t = 0 := by
  constructor
  · rintro ⟨w,hw,hB,he⟩
    apply nonattainment f hf hs w hw R hR.le
    · exact Eventually.of_forall fun s ht => by
        by_contra hn
        exact ht.not_ge (abs_le.mpr (hB (show s ∈ Function.support w from hn)))
    · simpa only [laplace_fourier] using he
  · intro hz
    refine ⟨fun _ => 0,integrable_zero _ _ _,by simp,?_⟩
    filter_upwards [weight_positive] with t ht
    rw [hz t ht,Real.fourier_real_eq_integral_exp_smul]; simp

end

end OMA.S_mo_111445

open OMA.S_mo_111445 in
theorem OMA.solution : type_of% @OMA.S_mo_111445.main := by
  exact ⟨@variational, @lebesgue_measure, @rate, @weighted_approximation, @weighted_exact, @nonattainment⟩
