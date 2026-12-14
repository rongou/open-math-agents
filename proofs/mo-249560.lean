import OMAStatements.S_mo_249560

/-
Crux (cross energy of smooth probabilities).
For every universe u and type M : Type u with TopologicalSpace M, ChartedSpace ℂ M,
MeasurableSpace M, T2Space M, SecondCountableTopology M, ConnectedSpace M,
CompactSpace M, IsManifold 𝓘(ℂ) ω M, and BorelSpace M, for every signed measure Λ
with IsDifferentiableTwoForm Λ and Λ univ = 1, for every G : M → M → EReal
with IsGreenFunction Λ G, for every b : ℝ with 0 ≤ b and
∀ x y : M, (-b : ℝ) ≤ G x y, and for every μ ν : ProbabilityMeasure M
with SmoothProbability μ and SmoothProbability ν,
  kernelIntegral (shiftedKernel G b) μ ν + kernelIntegral (shiftedKernel G b) μ ν ≤
    kernelIntegral (shiftedKernel G b) μ μ + kernelIntegral (shiftedKernel G b) ν ν.
Here SmoothProbability requires that for every e ∈ atlas ℂ M, there exists a
real density ρ : ℂ → ℝ smooth and integrable on e.target such that for every
measurable s ⊆ e.source, the probability of s equals ∫ z in e '' s, ρ z.
-/

open Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology

namespace GreenEnergyProof

open OMA.S_mo_249560

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [MeasurableSpace M]

section ChartMollification

lemma hasFDerivAt_normSq (z : ℂ) :
    HasFDerivAt Complex.normSq ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  have h₁ := Complex.reCLM.hasFDerivAt (x := z)
  have h₂ := Complex.imCLM.hasFDerivAt (x := z)
  have hfun : (fun w : ℂ ↦ w.re * w.re + w.im * w.im) = Complex.normSq :=
    funext (fun w ↦ (Complex.normSq_apply w).symm)
  have hlin : (Complex.reCLM z • Complex.reCLM + Complex.reCLM z • Complex.reCLM) +
      (Complex.imCLM z • Complex.imCLM + Complex.imCLM z • Complex.imCLM) =
      (2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM := by
    ext w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [← hfun, ← hlin]
  exact (h₁.mul h₁).add (h₂.mul h₂)

lemma laplacian_normSq_comp {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (z : ℂ) :
    Δ (fun w : ℂ ↦ F (Complex.normSq w)) z =
      4 * (deriv F (Complex.normSq z) + Complex.normSq z * deriv (deriv F) (Complex.normSq z)) := by
  let f : ℂ → ℝ := fun w ↦ F (Complex.normSq w)
  have hq : ContDiff ℝ 2 Complex.normSq := by
    rw [show (Complex.normSq : ℂ → ℝ) =
      fun w : ℂ ↦ Complex.reCLM w * Complex.reCLM w + Complex.imCLM w * Complex.imCLM w
      from funext Complex.normSq_apply]
    fun_prop
  have hf : ContDiff ℝ 2 f := hF.comp hq
  have hF₁ : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF₂ : Differentiable ℝ (deriv F) := by
    have h : ContDiff ℝ (1 + 1) F := hF
    exact (contDiff_succ_iff_deriv.mp h).2.2.differentiable (by norm_num)
  have hf₂ : Differentiable ℝ (fderiv ℝ f) := by
    have h : ContDiff ℝ (1 + 1) f := hf
    exact (contDiff_succ_iff_fderiv.mp h).2.2.differentiable (by norm_num)
  have hfirst (w v : ℂ) :
      fderiv ℝ f w v = deriv F (Complex.normSq w) * (2 * w.re * v.re + 2 * w.im * v.im) := by
    have h := (hF₁ (Complex.normSq w)).hasDerivAt.comp_hasFDerivAt w (hasFDerivAt_normSq w)
    rw [show f = F ∘ Complex.normSq from rfl, h.fderiv]
    simp
    ring
  have hsecond (v : ℂ) :
      (fderiv ℝ (fderiv ℝ f) z v) v =
        deriv (deriv F) (Complex.normSq z) *
          (2 * z.re * v.re + 2 * z.im * v.im)^2 +
        deriv F (Complex.normSq z) * (2 * v.re * v.re + 2 * v.im * v.im) := by
    have hA := (hF₂ (Complex.normSq z)).hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_normSq z)
    have hB := (((Complex.reCLM.hasFDerivAt (x := z)).const_mul (2 : ℝ)).mul_const v.re).add
      (((Complex.imCLM.hasFDerivAt (x := z)).const_mul (2 : ℝ)).mul_const v.im)
    have heval :
        fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v = (fderiv ℝ (fderiv ℝ f) z v) v := by
      rw [fderiv_clm_apply (hf₂ z) (differentiableAt_const v)]
      simp
    rw [← heval, show (fun w ↦ fderiv ℝ f w v) =
      fun w ↦ ((deriv F) ∘ Complex.normSq) w * (2 * w.re * v.re + 2 * w.im * v.im)
      from funext (fun w ↦ hfirst w v)]
    change fderiv ℝ (((deriv F) ∘ Complex.normSq) *
      ((fun w ↦ 2 * Complex.reCLM w * v.re) + fun w ↦ 2 * Complex.imCLM w * v.im)) z v = _
    rw [(hA.mul hB).fderiv]
    simp only [Function.comp_apply, Pi.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  change Δ f z = _
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hsecond, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.normSq_apply z]
  ring

noncomputable def radialDensity (F : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℝ :=
  -2 / s^2 * deriv F (Complex.normSq z / s^2)

noncomputable def radialTest (F : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℝ :=
  F (Complex.normSq z / s^2) / s

lemma radialDensity_hasDerivAt {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {s : ℝ} (hs : s ≠ 0) (z : ℂ) :
    HasDerivAt (fun r ↦ radialDensity F r z) (Δ (radialTest F s) z) s := by
  have hF₂ : Differentiable ℝ (deriv F) := by
    have h : ContDiff ℝ (1 + 1) F := hF
    exact (contDiff_succ_iff_deriv.mp h).2.2.differentiable (by norm_num)
  have hSq := (hasDerivAt_id s).pow 2
  have hArg := (hasDerivAt_const s (Complex.normSq z)).div hSq (pow_ne_zero 2 hs)
  have hOuter := (hF₂ (Complex.normSq z / s^2)).hasDerivAt.scomp s hArg
  have hCoeff := (hasDerivAt_const s (-2 : ℝ)).div hSq (pow_ne_zero 2 hs)
  unfold radialDensity radialTest
  have hScaled : ContDiff ℝ 2 (fun w : ℝ ↦ F (w / s^2) / s) :=
    (hF.comp (contDiff_id.div_const _)).div_const _
  rw [laplacian_normSq_comp hScaled]
  have hfirst (u : ℝ) :
      deriv (fun w : ℝ ↦ F (w / s^2) / s) u = deriv F (u / s^2) / s^3 := by
    have hA := (hasDerivAt_id u).div_const (s^2)
    have hB := ((hF.differentiable (by norm_num) (u / s^2)).hasDerivAt.scomp u hA).div_const s
    refine hB.deriv.trans ?_
    simp only [id_eq, smul_eq_mul]
    field_simp
  have hsecond (u : ℝ) :
      deriv (fun w : ℝ ↦ deriv F (w / s^2) / s^3) u = deriv (deriv F) (u / s^2) / s^5 := by
    have hA := (hasDerivAt_id u).div_const (s^2)
    have hB := ((hF₂ (u / s^2)).hasDerivAt.scomp u hA).div_const (s^3)
    refine hB.deriv.trans ?_
    simp only [id_eq, smul_eq_mul]
    field_simp
  rw [funext hfirst, hsecond]
  exact (hCoeff.mul hOuter).congr_deriv (by
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, zero_mul, zero_sub, Function.comp_apply, smul_eq_mul, one_mul]
    field_simp
    ring)


lemma radialTest_laplacian {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {s : ℝ} (hs : s ≠ 0) (z : ℂ) :
    Δ (radialTest F s) z = 4 * (deriv F (Complex.normSq z / s^2) / s^3 +
      Complex.normSq z * (deriv (deriv F) (Complex.normSq z / s^2) / s^5)) := by
  have hF₂ : Differentiable ℝ (deriv F) := by
    have h : ContDiff ℝ (1 + 1) F := hF
    exact (contDiff_succ_iff_deriv.mp h).2.2.differentiable (by norm_num)
  unfold radialTest
  have hScaled : ContDiff ℝ 2 (fun w : ℝ ↦ F (w / s^2) / s) :=
    (hF.comp (contDiff_id.div_const _)).div_const _
  rw [laplacian_normSq_comp hScaled]
  have hfirst (u : ℝ) :
      deriv (fun w : ℝ ↦ F (w / s^2) / s) u = deriv F (u / s^2) / s^3 := by
    have hA := (hasDerivAt_id u).div_const (s^2)
    have hB := ((hF.differentiable (by norm_num) (u / s^2)).hasDerivAt.scomp u hA).div_const s
    refine hB.deriv.trans ?_
    simp only [id_eq, smul_eq_mul]
    field_simp
  have hsecond (u : ℝ) :
      deriv (fun w : ℝ ↦ deriv F (w / s^2) / s^3) u = deriv (deriv F) (u / s^2) / s^5 := by
    have hA := (hasDerivAt_id u).div_const (s^2)
    have hB := ((hF₂ (u / s^2)).hasDerivAt.scomp u hA).div_const (s^3)
    refine hB.deriv.trans ?_
    simp only [id_eq, smul_eq_mul]
    field_simp
  rw [funext hfirst, hsecond]

lemma laplacian_comp_sub (f : ℂ → ℝ) (a z : ℂ) :
    Δ (fun w ↦ f (w - a)) z = Δ f (z - a) := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_sub]

lemma continuousOn_radialTest_laplacian {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (w : ℂ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ Δ (radialTest F p.1) (p.2 - w)) ((Ioi 0) ×ˢ (univ : Set ℂ)) := by
  have hd : ContDiff ℝ 1 (deriv F) := by
    have h : ContDiff ℝ (1 + 1) F := hF
    exact (contDiff_succ_iff_deriv.mp h).2.2
  have hd' : Continuous (deriv (deriv F)) := hd.continuous_deriv (by norm_num)
  have hq : Continuous (fun p : ℝ × ℂ ↦ Complex.normSq (p.2 - w)) :=
    Complex.continuous_normSq.comp (continuous_snd.sub continuous_const)
  have hp (p : ℝ × ℂ) (hp : p ∈ (Ioi 0) ×ˢ (univ : Set ℂ)) (n : ℕ) : p.1 ^ n ≠ 0 :=
    pow_ne_zero n (ne_of_gt hp.1)
  have ha := hq.continuousOn.div (continuous_fst.pow 2).continuousOn (fun p h ↦ hp p h 2)
  refine (((hd.continuous.comp_continuousOn ha).div (continuous_fst.pow 3).continuousOn
      (fun p h ↦ hp p h 3)).add
      (hq.continuousOn.mul ((hd'.comp_continuousOn ha).div (continuous_fst.pow 5).continuousOn
        (fun p h ↦ hp p h 5)))).const_mul 4 |>.congr ?_
  intro p hp
  exact radialTest_laplacian hF (ne_of_gt hp.1) _

lemma radialIntegral_hasDerivAt {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {g : ℂ → ℝ}
    {K : Set ℂ} (hK : IsCompact K) (hg : IntegrableOn g K) (w : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ ∫ z in K, g z * radialDensity F r (z - w))
      (∫ z in K, g z * Δ (radialTest F s) (z - w)) s := by
  let J : Set ℝ := Icc (s / 2) (2 * s)
  have hJ : J ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hsJ : s ∈ J := mem_of_mem_nhds hJ
  have hJpos (r : ℝ) (hr : r ∈ J) : 0 < r := (half_pos hs).trans_le hr.1
  have hL := continuousOn_radialTest_laplacian hF w
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).bddAbove_image
    (f := fun p : ℝ × ℂ ↦ ‖Δ (radialTest F p.1) (p.2 - w)‖)
    (hL.norm.mono (fun p hp ↦ ⟨hJpos p.1 hp.1, mem_univ _⟩))
  have hCBound (r : ℝ) (hr : r ∈ J) (z : ℂ) (hz : z ∈ K) :
      ‖Δ (radialTest F r) (z - w)‖ ≤ C := hC ⟨(r, z), ⟨hr, hz⟩, rfl⟩
  have hF₁ : Continuous (deriv F) := by
    have h : ContDiff ℝ (1 + 1) F := hF
    exact (contDiff_succ_iff_deriv.mp h).2.2.continuous
  have hD (r : ℝ) : Continuous (fun z ↦ radialDensity F r (z - w)) := by
    unfold radialDensity
    exact continuous_const.mul (hF₁.comp ((Complex.continuous_normSq.comp
      (continuous_id.sub continuous_const)).div_const _))
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hD s).norm.continuousOn
  have hInt : IntegrableOn (fun z ↦ g z * radialDensity F s (z - w)) K :=
    hg.mul_bdd (hD s).aestronglyMeasurable
      ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ hB ⟨z, hz, rfl⟩)
  have hLs : Continuous (fun z ↦ Δ (radialTest F s) (z - w)) := by
    have h := hL.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun z : ℂ ↦ (s, z)) univ (Ioi 0 ×ˢ univ) from fun _ _ ↦ ⟨hs, mem_univ _⟩)
    exact continuousOn_univ.mp h
  have hmeas (r : ℝ) : AEStronglyMeasurable (fun z ↦ g z * radialDensity F r (z - w))
      (volume.restrict K) := hg.aestronglyMeasurable.mul (hD r).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := J) (bound := fun z ↦ ‖g z‖ * C) hJ (Eventually.of_forall hmeas) hInt
      (F' := fun r z ↦ g z * Δ (radialTest F r) (z - w))
      (hg.aestronglyMeasurable.mul hLs.aestronglyMeasurable) ?_ (hg.norm.mul_const C) ?_).2
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz r hr
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hCBound r hr z hz) (norm_nonneg _)
  · exact Eventually.of_forall fun z r hr ↦
      (radialDensity_hasDerivAt hF (hJpos r hr).ne' (z - w)).const_mul (g z)

noncomputable def mollifierProfile (v : ℝ) : ℝ := expNegInvGlue (1 - v)

lemma mollifierProfile_smooth {n : ℕ∞} : ContDiff ℝ n mollifierProfile :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

lemma mollifierProfile_antitone : Antitone mollifierProfile :=
  fun _ _ h ↦ expNegInvGlue.monotone (sub_le_sub_left h 1)

lemma mollifierProfile_nonneg (v : ℝ) : 0 ≤ mollifierProfile v :=
  expNegInvGlue.nonneg _

lemma mollifierProfile_le_one (v : ℝ) : mollifierProfile v ≤ 1 := by
  unfold mollifierProfile expNegInvGlue
  split_ifs with h
  · norm_num
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge h)))

lemma mollifierProfile_zero {v : ℝ} (hv : 1 ≤ v) : mollifierProfile v = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hv)

lemma mollifierProfile_deriv_zero : deriv mollifierProfile 0 = -Real.exp (-1) := by
  have h : HasDerivAt (fun v : ℝ ↦ Real.exp (-(1 - v)⁻¹)) (-Real.exp (-1)) 0 := by
    convert ((((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).inv (by norm_num)).neg.exp)
      using 1 <;> norm_num
  apply (h.congr_of_eventuallyEq ?_).deriv
  filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with v hv
  simp [mollifierProfile, expNegInvGlue, not_le.mpr (sub_pos.mpr hv)]

lemma radialDensity_nonneg (s : ℝ) (z : ℂ) : 0 ≤ radialDensity mollifierProfile s z := by
  apply mul_nonneg_of_nonpos_of_nonpos
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  · exact mollifierProfile_antitone.deriv_nonpos

lemma radialTest_le {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    radialTest mollifierProfile s z ≤ 1 / s :=
  div_le_div_of_nonneg_right (mollifierProfile_le_one _) hs

lemma radialTest_nonneg {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    0 ≤ radialTest mollifierProfile s z := div_nonneg (mollifierProfile_nonneg _) hs

lemma radialDensity_eq_zero_of_lt_norm {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : s < ‖z‖) :
    radialDensity mollifierProfile s z = 0 := by
  have h : 1 < Complex.normSq z / s^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hs), one_mul, Complex.normSq_eq_norm_sq]
    nlinarith
  have heq : mollifierProfile =ᶠ[𝓝 (Complex.normSq z / s^2)] (fun _ ↦ 0) :=
    (lt_mem_nhds h).mono fun _ hv ↦ mollifierProfile_zero hv.le
  rw [radialDensity, heq.deriv_eq, deriv_const, mul_zero]

lemma radialTest_eq_zero_of_lt_norm {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : s < ‖z‖) :
    radialTest mollifierProfile s z = 0 := by
  have h : 1 ≤ Complex.normSq z / s^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hs), one_mul, Complex.normSq_eq_norm_sq]
    nlinarith
  rw [radialTest, mollifierProfile_zero h, zero_div]

lemma radialDensity_tsupport {s : ℝ} (hs : 0 < s) :
    tsupport (radialDensity mollifierProfile s) ⊆ Metric.closedBall 0 s := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun h ↦ hz (radialDensity_eq_zero_of_lt_norm hs h))

lemma radialTest_tsupport {s : ℝ} (hs : 0 < s) :
    tsupport (radialTest mollifierProfile s) ⊆ Metric.closedBall 0 s := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun h ↦ hz (radialTest_eq_zero_of_lt_norm hs h))

lemma contDiff_normSq {n : ℕ∞} : ContDiff ℝ n Complex.normSq := by
  rw [show (Complex.normSq : ℂ → ℝ) =
    fun w : ℂ ↦ Complex.reCLM w * Complex.reCLM w + Complex.imCLM w * Complex.imCLM w
    from funext Complex.normSq_apply]
  fun_prop

lemma contDiff_radialDensity {F : ℝ → ℝ} {n : ℕ∞} (hF : ContDiff ℝ (n + 1) F)
    (s : ℝ) : ContDiff ℝ n (radialDensity F s) :=
  contDiff_const.mul ((contDiff_succ_iff_deriv.mp hF).2.2.comp (contDiff_normSq.div_const _))

lemma contDiff_radialTest {F : ℝ → ℝ} {n : ℕ∞} (hF : ContDiff ℝ n F)
    (s : ℝ) : ContDiff ℝ n (radialTest F s) :=
  (hF.comp (contDiff_normSq.div_const _)).div_const _

lemma radialDensity_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (radialDensity mollifierProfile s) := by
  have hsupport : HasCompactSupport (radialDensity mollifierProfile s) :=
    (isCompact_closedBall 0 s).of_isClosed_subset isClosed_closure (radialDensity_tsupport hs)
  exact (contDiff_radialDensity (n := 0) mollifierProfile_smooth _).continuous.integrable_of_hasCompactSupport hsupport

noncomputable def mollifierMass : ℝ := ∫ z : ℂ, radialDensity mollifierProfile 1 z

lemma radialDensity_pos_center {s : ℝ} (hs : 0 < s) :
    0 < radialDensity mollifierProfile s 0 := by
  rw [radialDensity, map_zero, zero_div, mollifierProfile_deriv_zero]
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hs))
    (neg_neg_of_pos (Real.exp_pos _))

lemma mollifierMass_pos : 0 < mollifierMass := by
  apply (integral_pos_iff_support_of_nonneg (radialDensity_nonneg 1) (radialDensity_integrable one_pos)).2
  have hsupport : IsOpen (Function.support (radialDensity mollifierProfile 1)) :=
    (contDiff_radialDensity (n := 0) mollifierProfile_smooth 1).continuous.isOpen_support
  exact hsupport.measure_pos _ ⟨0, (radialDensity_pos_center one_pos).ne'⟩

lemma radialDensity_integral {s : ℝ} (hs : 0 < s) :
    (∫ z : ℂ, radialDensity mollifierProfile s z) = mollifierMass := by
  have hScale' (z : ℂ) :
      radialDensity mollifierProfile s z = (s^2)⁻¹ * radialDensity mollifierProfile 1 (s⁻¹ • z) := by
    rw [radialDensity, radialDensity, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have harg : ‖z‖^2 / s^2 = (s⁻¹ * ‖z‖)^2 / 1^2 := by field_simp
    rw [harg]
    ring
  simp_rw [hScale', integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ hs.le,
    Complex.finrank_real_complex, smul_eq_mul]
  exact inv_mul_cancel_left₀ (pow_ne_zero 2 hs.ne') _


lemma radialTest_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (radialTest mollifierProfile s) := by
  exact (contDiff_radialTest (n := 0) mollifierProfile_smooth s).continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall (0 : ℂ) s).of_isClosed_subset isClosed_closure (radialTest_tsupport hs))

lemma radialTest_integral {s : ℝ} (hs : 0 < s) :
    (∫ z : ℂ, radialTest mollifierProfile s z) =
      s * ∫ z : ℂ, radialTest mollifierProfile 1 z := by
  have hscale (z : ℂ) :
      radialTest mollifierProfile s z = s⁻¹ * radialTest mollifierProfile 1 (s⁻¹ • z) := by
    rw [radialTest, radialTest, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have harg : ‖z‖^2 / s^2 = (s⁻¹ * ‖z‖)^2 / 1^2 := by field_simp
    rw [harg]
    ring
  simp_rw [hscale, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ hs.le,
    Complex.finrank_real_complex, smul_eq_mul]
  ring_nf
  field_simp

lemma measurable_radialTest_uncurry :
    Measurable (fun p : ℝ × ℂ ↦ radialTest mollifierProfile p.1 p.2) := by
  apply Measurable.div _ measurable_fst
  exact (mollifierProfile_smooth (n := 0)).continuous.measurable.comp
    ((contDiff_normSq (n := 0)).continuous.measurable.comp measurable_snd |>.div (measurable_fst.pow_const 2))

lemma integrable_radialTest_prod {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : ℝ × ℂ ↦ radialTest mollifierProfile p.1 p.2)
      ((volume.restrict (Ioc 0 R)).prod volume) := by
  apply (integrable_prod_iff measurable_radialTest_uncurry.aestronglyMeasurable).mpr
  refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ radialTest_integrable hs.1, ?_⟩
  have hi : IntegrableOn (fun s : ℝ ↦ s * ∫ z : ℂ, radialTest mollifierProfile 1 z) (Icc 0 R) :=
    (continuous_id.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  refine (hi.mono_set Ioc_subset_Icc_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (radialTest_nonneg hs.1.le _)]
  exact (radialTest_integral hs.1).symm

noncomputable def integratedRadialTest (R : ℝ) (z : ℂ) : ℝ :=
  ∫ s in Ioc 0 R, radialTest mollifierProfile s z

lemma integrable_integratedRadialTest {R : ℝ} (hR : 0 < R) :
    Integrable (integratedRadialTest R) :=
  (integrable_radialTest_prod hR).integral_prod_right

lemma contDiff_radialCorrection {R : ℝ} (hR : 0 < R)
    {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) :
    ContDiff ℝ ∞ (fun w ↦ ∫ s in Ioc 0 R, ∫ z : ℂ, ρ z *
      radialTest mollifierProfile s (z - w)) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have h : ContDiff ℝ ∞ (convolution ρ (integratedRadialTest R) L volume) :=
    hρc.contDiff_convolution_left L hρ (integrable_integratedRadialTest hR).locallyIntegrable
  convert h using 1
  funext w
  have hr (s : ℝ) (z : ℂ) : radialTest mollifierProfile s (w - z) = radialTest mollifierProfile s (z - w) := by
    rw [radialTest, radialTest, ← neg_sub w z, Complex.normSq_neg]
  let f : ℝ → ℂ → ℝ := fun s z ↦ ρ z * radialTest mollifierProfile s (z - w)
  have htrans : MeasurePreserving (fun z : ℂ ↦ z - w) volume volume := measurePreserving_sub_right volume w
  have hprodtrans := (MeasurePreserving.id (volume.restrict (Ioc 0 R))).prod htrans
  have hfI : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 R)).prod volume) := by
    have h' := hprodtrans.integrable_comp_of_integrable (integrable_radialTest_prod hR)
    obtain ⟨C₀, hC₀⟩ := hρc.isCompact.exists_bound_of_continuousOn hρ.continuous.continuousOn
    have hC (z : ℂ) : ‖ρ z‖ ≤ max 0 C₀ := by
      by_cases hz : z ∈ tsupport ρ
      · exact (hC₀ z hz).trans (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
        exact le_max_left _ _
    exact h'.bdd_mul (hρ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hC p.2)
  have hswap := integral_integral_swap hfI
  change (∫ s in Ioc 0 R, ∫ z : ℂ, f s z) =
    ∫ z : ℂ, ρ z * integratedRadialTest R (w - z)
  rw [hswap]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simp [f, integratedRadialTest, hr, integral_const_mul]

lemma chart_cutoff_density {V : Set ℂ} (hV : IsOpen V) {K : Set ℂ}
    (hK : IsClosed K) (hKV : K ⊆ V) {ρ : ℂ → ℝ} (hρ : ContDiffOn ℝ ∞ ρ V)
    (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) :
    ContDiff ℝ ∞ (fun z ↦ χ z * ρ z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ K
  · exact hχ.contDiffAt.mul (hρ.contDiffAt (hV.mem_nhds (hKV hz)))
  · refine (contDiffAt_const (c := (0 : ℝ)) (x := z)).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hz] with x hx
    have hn : x ∉ tsupport χ := fun h ↦ hx (hχK h)
    simp [image_eq_zero_of_notMem_tsupport hn]

lemma integrable_radialCorrection {R : ℝ} (hR : 0 < R)
    {ρ : ℂ → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (w : ℂ) :
    IntegrableOn (fun s ↦ ∫ z : ℂ, ρ z * radialTest mollifierProfile s (z - w)) (Ioc 0 R) := by
  have htrans : MeasurePreserving (fun z : ℂ ↦ z - w) volume volume := measurePreserving_sub_right volume w
  have hprodtrans := (MeasurePreserving.id (volume.restrict (Ioc 0 R))).prod htrans
  have h' := hprodtrans.integrable_comp_of_integrable (integrable_radialTest_prod hR)
  obtain ⟨C₀, hC₀⟩ := hρc.isCompact.exists_bound_of_continuousOn hρ.continuousOn
  have hC (z : ℂ) : ‖ρ z‖ ≤ max 0 C₀ := by
    by_cases hz : z ∈ tsupport ρ
    · exact (hC₀ z hz).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact le_max_left _ _
  have hI : Integrable (fun p : ℝ × ℂ ↦ ρ p.2 * radialTest mollifierProfile p.1 (p.2 - w))
      ((volume.restrict (Ioc 0 R)).prod volume) :=
    h'.bdd_mul (hρ.measurable.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun p ↦ hC p.2)
  exact hI.integral_prod_left

lemma contDiff_fixedRadialAverage {K : Set ℂ} (hK : MeasurableSet K) {U : ℂ → ℝ}
    (hU : IntegrableOn U K) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (fun w ↦ ∫ z in K, U z * radialDensity mollifierProfile s (z - w)) := by
  let D := radialDensity mollifierProfile s
  have hD : ContDiff ℝ ∞ D := contDiff_radialDensity mollifierProfile_smooth s
  have hDc : HasCompactSupport D := (isCompact_closedBall (0 : ℂ) s).of_isClosed_subset
    isClosed_closure (radialDensity_tsupport hs)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have h : ContDiff ℝ ∞ (convolution (K.indicator U) D L volume) :=
    hDc.contDiff_convolution_right (μ := volume) L
    ((integrable_indicator_iff hK).mpr hU).locallyIntegrable hD
  convert h using 1
  funext w
  change _ = ∫ z : ℂ, (K.indicator U z) * D (w - z)
  rw [← integral_indicator hK]
  congr 1
  funext z
  have heven : D (w - z) = D (z - w) := by
    simp only [D, radialDensity, ← neg_sub w z, Complex.normSq_neg]
  by_cases hz : z ∈ K <;> simp [hz, heven, D]

lemma radialRegularity {K : Set ℂ} (hK : IsCompact K) {U ρ : ℂ → ℝ} (hU : IntegrableOn U K)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {R : ℝ} (hR : 0 < R)
    {V : Set ℂ}
    (hlim : ∀ w ∈ V, Tendsto (fun s ↦ ∫ z in K, U z *
      radialDensity mollifierProfile s (z - w)) (𝓝[>] (0 : ℝ)) (𝓝 (U w * mollifierMass)))
    (hderiv : ∀ w ∈ V, ∀ s ∈ Ioc 0 R,
      (∫ z in K, U z * Δ (radialTest mollifierProfile s) (z - w)) =
        -(∫ z : ℂ, ρ z * radialTest mollifierProfile s (z - w))) :
    ContDiffOn ℝ ∞ U V := by
  let Ureg : ℂ → ℝ := fun w ↦ ((∫ z in K, U z * radialDensity mollifierProfile R (z - w)) +
    ∫ s in Ioc 0 R, ∫ z : ℂ, ρ z * radialTest mollifierProfile s (z - w)) / mollifierMass
  have hreg : ContDiff ℝ ∞ Ureg :=
    ((contDiff_fixedRadialAverage hK.measurableSet hU hR).add
      (contDiff_radialCorrection hR hρ hρc)).div_const _
  refine hreg.contDiffOn.congr (fun w hw ↦ ?_)
  let g : ℝ → ℝ := fun s ↦ ∫ z : ℂ, ρ z * radialTest mollifierProfile s (z - w)
  let A : ℝ → ℝ := fun s ↦ ∫ z in K, U z * radialDensity mollifierProfile s (z - w)
  have hd (s : ℝ) (hs : s ∈ Ioc 0 R) : HasDerivAt A (-g s) s :=
    (radialIntegral_hasDerivAt mollifierProfile_smooth hK hU w hs.1).congr_deriv (hderiv w hw s hs)
  have hI : IntervalIntegrable (fun s ↦ -g s) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
      (integrable_radialCorrection hR hρ.continuous hρc w).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR
    (fun s hs ↦ hd s (Ioo_subset_Ioc_self hs)) hI (hlim w hw)
    ((hd R ⟨hR, le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le hR.le, integral_neg] at hFTC
  change U w = (A R + ∫ s in Ioc 0 R, g s) / mollifierMass
  apply (eq_div_iff mollifierMass_pos.ne').mpr
  linarith

lemma radialTest_translated_tsupport {s : ℝ} (hs : 0 < s) (w : ℂ) :
    tsupport (fun z ↦ radialTest mollifierProfile s (z - w)) ⊆ Metric.closedBall w s := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  simp only [Metric.mem_closedBall, dist_eq_norm]
  exact le_of_not_gt (fun h ↦ hz (radialTest_eq_zero_of_lt_norm hs h))

lemma laplacian_eq_zero_off_tsupport (f : ℂ → ℝ) {z : ℂ} (hz : z ∉ tsupport f) :
    Δ f z = 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have hzero : iteratedFDeriv ℝ 2 f z = 0 := by
    by_contra hn
    exact hz (support_iteratedFDeriv_subset 2 hn)
  simp [hzero]

open OMA.S_mo_249560

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [MeasurableSpace M]

noncomputable def localGreenAverage (G : M → M → EReal)
    (e : OpenPartialHomeomorph M ℂ) (K : Set ℂ) (x : M) (w : ℂ) (s : ℝ) : ℝ :=
  ∫ z in K, (G x (e.symm z)).toReal * radialDensity mollifierProfile s (z - w)

lemma localGreenAverage_hasDerivAt {Λ : SignedMeasure M} {G : M → M → EReal}
    (hG : IsGreenFunction Λ G) {e : OpenPartialHomeomorph M ℂ} (he : e ∈ atlas ℂ M)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (x : M) (w : ℂ) {s : ℝ} (hs : 0 < s) (hBall : Metric.closedBall w s ⊆ K) :
    HasDerivAt (localGreenAverage G e K x w)
      (-(e.source.indicator (fun y ↦ radialTest mollifierProfile s (e y - w))) x +
        integrateForm Λ (e.source.indicator (fun y ↦ radialTest mollifierProfile s (e y - w)))) s := by
  let φ : ℂ → ℝ := fun z ↦ radialTest mollifierProfile s (z - w)
  have hφSmooth : ContDiff ℝ ∞ φ :=
    (contDiff_radialTest mollifierProfile_smooth s).comp (contDiff_id.sub contDiff_const)
  have hφK : tsupport φ ⊆ K := (radialTest_translated_tsupport hs w).trans hBall
  have hφCompact : HasCompactSupport φ := hK.of_isClosed_subset isClosed_closure hφK
  have hderiv := radialIntegral_hasDerivAt mollifierProfile_smooth hK
    (hG.locallyIntegrable x e he K hK hKt) w hs
  have hEq := hG.laplaceEquation x e he φ hφSmooth hφCompact (hφK.trans hKt)
  refine hderiv.congr_deriv ?_
  change _ = -(e.source.indicator (φ ∘ e)) x + integrateForm Λ (e.source.indicator (φ ∘ e))
  rw [← hEq]
  simp_rw [← laplacian_comp_sub (radialTest mollifierProfile s) w]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hKt
  intro z hz
  exact mul_eq_zero_of_right _ (laplacian_eq_zero_off_tsupport φ (fun h ↦ hz.2 (hφK h)))


section ChartMeasure

variable [BorelSpace M]

lemma measurable_chart_indicator (e : OpenPartialHomeomorph M ℂ) {φ : ℂ → ℝ}
    (hφ : Continuous φ) : Measurable (e.source.indicator (φ ∘ e)) := by
  classical
  exact (hφ.comp_continuousOn e.continuousOn).measurable_piecewise
    continuousOn_const e.open_source.measurableSet

lemma measurable_chart_image (e : OpenPartialHomeomorph M ℂ) {S : Set M}
    (hS : MeasurableSet S) (hsmall : S ⊆ e.source) : MeasurableSet (e '' S) := by
  classical
  let inv : ℂ → M := e.target.piecewise e.symm (fun _ ↦ e.symm 0)
  have hinv : Measurable inv :=
    e.symm.continuousOn.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have heq : e '' S = e.target ∩ inv ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have ht := e.map_source (hsmall hy)
      have hl := e.left_inv (hsmall hy)
      exact ⟨ht, by simpa only [inv, mem_preimage, piecewise_eq_of_mem _ _ _ ht, hl] using hy⟩
    · rintro ⟨hz, hy⟩
      refine ⟨e.symm z, ?_, e.right_inv hz⟩
      simpa only [inv, mem_preimage, piecewise_eq_of_mem _ _ _ hz] using hy
  rw [heq]
  exact e.open_target.measurableSet.inter (hinv hS)

lemma measurable_chart_preimage (e : OpenPartialHomeomorph M ℂ)
    {T : Set ℂ} (hT : MeasurableSet T) : MeasurableSet (e.source ∩ e ⁻¹' T) :=
  by
    classical
    let f : M → ℂ := e.source.piecewise e (fun _ ↦ 0)
    have hf : Measurable f :=
      e.continuousOn.measurable_piecewise continuousOn_const e.open_source.measurableSet
    have heq : e.source ∩ e ⁻¹' T = e.source ∩ f ⁻¹' T := by
      ext x
      by_cases hx : x ∈ e.source
      · simp [hx, f, mem_preimage]
      · simp [hx]
    rw [heq]
    exact e.open_source.measurableSet.inter (hf hT)

lemma chart_posPart_real_le {Λ : SignedMeasure M} {ρ : ℂ → ℝ}
    {e : OpenPartialHomeomorph M ℂ} {B : Set M} {K : Set ℂ} {C : ℝ}
    (hB : MeasurableSet B) (hBs : B ⊆ e.source) (hBK : e '' B ⊆ K) (hK : IsCompact K)
    (hKt : K ⊆ e.target) (hρ : IntegrableOn ρ e.target) (hC : 0 ≤ C)
    (hρC : ∀ z ∈ K, ρ z ≤ C)
    (hdensity : ∀ T : Set M, MeasurableSet T → T ⊆ e.source → Λ T = ∫ z in e '' T, ρ z) :
    Λ.toJordanDecomposition.posPart.real B ≤ C * volume.real K := by
  let j := Λ.toJordanDecomposition
  obtain ⟨S, hS, hpos, hneg⟩ := j.mutuallySingular
  let U := B ∩ Sᶜ
  have hU : MeasurableSet U := hB.inter hS.compl
  have hUB : U ⊆ B := inter_subset_left
  have hposU : j.posPart U = j.posPart B := measure_inter_conull (by simpa using hpos)
  have hnegU : j.negPart U = 0 :=
    nonpos_iff_eq_zero.mp (hneg ▸ measure_mono inter_subset_right)
  have hΛU : Λ U = j.posPart.real B := by
    rw [Λ.apply_eq_posPart_real_sub_negPart_real hU]
    change j.posPart.real U - j.negPart.real U = _
    simp [measureReal_def, hposU, hnegU]
  have hUK : e '' U ⊆ K := (image_mono hUB).trans hBK
  have hUm : MeasurableSet (e '' U) := measurable_chart_image e hU (hUB.trans hBs)
  have hCint : IntegrableOn (fun _ : ℂ ↦ C) (e '' U) :=
    integrableOn_const ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
  calc
    j.posPart.real B = ∫ z in e '' U, ρ z := hΛU.symm.trans (hdensity U hU (hUB.trans hBs))
    _ ≤ ∫ _ : ℂ in e '' U, C :=
      setIntegral_mono_on (hρ.mono_set (hUK.trans hKt)) hCint hUm (fun z hz ↦ hρC z (hUK hz))
    _ ≤ C * volume.real K := by
      rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real (e '' U))]
      exact mul_le_mul_of_nonneg_left (measureReal_mono hUK hK.measure_ne_top) hC

end ChartMeasure


lemma integrateForm_radialTest_le [BorelSpace M] {Λ : SignedMeasure M} {ρ : ℂ → ℝ}
    {e : OpenPartialHomeomorph M ℂ} {K : Set ℂ} (hKt : K ⊆ e.target)
    (hρ : IntegrableOn ρ e.target) {C : ℝ} (hC : 0 ≤ C) (hρC : ∀ z ∈ K, ρ z ≤ C)
    (hdensity : ∀ T : Set M, MeasurableSet T → T ⊆ e.source → Λ T = ∫ z in e '' T, ρ z)
    (w : ℂ) {s : ℝ} (hs : 0 < s) (hBall : Metric.closedBall w s ⊆ K) :
    integrateForm Λ (e.source.indicator (fun y ↦ radialTest mollifierProfile s (e y - w))) ≤
      C * Real.pi * s := by
  let J := Metric.closedBall w s
  let B := e.source ∩ e ⁻¹' J
  let f : M → ℝ := e.source.indicator (fun y ↦ radialTest mollifierProfile s (e y - w))
  let j := Λ.toJordanDecomposition
  have hB : MeasurableSet B := measurable_chart_preimage e Metric.isClosed_closedBall.measurableSet
  have hBs : B ⊆ e.source := inter_subset_left
  have hBJ : e '' B ⊆ J := by rintro _ ⟨y, hy, rfl⟩; exact hy.2
  have hposBound := chart_posPart_real_le hB hBs hBJ (isCompact_closedBall w s) (hBall.trans hKt)
    hρ hC (fun z hz ↦ hρC z (hBall hz)) hdensity
  have hfnonneg (y : M) : 0 ≤ f y := by
    classical
    by_cases hy : y ∈ e.source
    · simpa only [f, indicator_of_mem hy] using radialTest_nonneg hs.le (e y - w)
    · simp [f, hy]
  have hfbound (y : M) : f y ≤ B.indicator (fun _ ↦ 1 / s) y := by
    classical
    by_cases hy : y ∈ e.source
    · by_cases hy' : e y ∈ J
      · have hyB : y ∈ B := ⟨hy, hy'⟩
        simpa only [f, indicator_of_mem hy, indicator_of_mem hyB] using
          radialTest_le hs.le (e y - w)
      · have hyB : y ∉ B := fun h ↦ hy' h.2
        have hdist : s < ‖e y - w‖ := by
          simpa only [J, Metric.mem_closedBall, dist_eq_norm, not_le] using hy'
        simp [f, hy, hyB, radialTest_eq_zero_of_lt_norm hs hdist]
    · have hyB : y ∉ B := fun h ↦ hy h.1
      simp [f, hy, hyB]
  have hrad : volume.real J = Real.pi * s^2 := by
    simp [J, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hs.le, NNReal.coe_real_pi, mul_comm]
  calc
    integrateForm Λ f ≤ ∫ y, f y ∂j.posPart :=
      sub_le_self _ (integral_nonneg hfnonneg)
    _ ≤ ∫ y, B.indicator (fun _ ↦ 1 / s) y ∂j.posPart :=
      integral_mono_of_nonneg (Eventually.of_forall hfnonneg)
        ((integrable_const _).indicator hB) (Eventually.of_forall hfbound)
    _ = j.posPart.real B * (1 / s) := by rw [integral_indicator_const _ hB, smul_eq_mul]
    _ ≤ (C * volume.real J) * (1 / s) :=
      mul_le_mul_of_nonneg_right hposBound (one_div_nonneg.mpr hs.le)
    _ = C * Real.pi * s := by rw [hrad]; field_simp

lemma radialDensity_integral_on {s : ℝ} (hs : 0 < s) (w : ℂ) {K : Set ℂ}
    (hBall : Metric.closedBall w s ⊆ K) :
    (∫ z in K, radialDensity mollifierProfile s (z - w)) = mollifierMass := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_right_eq_self,
    radialDensity_integral hs]
  intro z hz
  refine radialDensity_eq_zero_of_lt_norm hs ?_
  exact lt_of_not_ge (fun h ↦ hz (hBall (by simpa only [Metric.mem_closedBall, dist_eq_norm] using h)))

lemma radialAverage_tendsto {g : ℂ → ℝ} {w : ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hg : IntegrableOn g K) (hgw : ContinuousAt g w)
    {R : ℝ} (hR : 0 < R) (hBall : Metric.closedBall w R ⊆ K) :
    Tendsto (fun s ↦ ∫ z in K, g z * radialDensity mollifierProfile s (z - w))
      (𝓝[>] (0 : ℝ)) (𝓝 (g w * mollifierMass)) := by
  change Tendsto g (𝓝 w) (𝓝 (g w)) at hgw
  rw [Metric.tendsto_nhds] at hgw ⊢
  intro ε hε
  have hm : 0 < mollifierMass := mollifierMass_pos
  have hδ : 0 < ε / (2 * mollifierMass) := by positivity
  have he : ∀ᶠ z in 𝓝 w, dist (g z) (g w) < ε / (2 * mollifierMass) := hgw _ hδ
  obtain ⟨δ, hδpos, hδbound⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR hδpos)] with s hs
  have hsmall : Metric.closedBall w s ⊆ K := (Metric.closedBall_subset_closedBall
    ((lt_min_iff.mp hs.2).1.le)).trans hBall
  let d : ℂ → ℝ := fun z ↦ radialDensity mollifierProfile s (z - w)
  have hnormal : (∫ z in K, d z) = mollifierMass := radialDensity_integral_on hs.1 w hsmall
  have hd : Continuous d := (contDiff_radialDensity (n := 0) mollifierProfile_smooth s).continuous.comp
    (continuous_id.sub continuous_const)
  have hdInt : IntegrableOn d K := hd.continuousOn.integrableOn_compact hK
  have hdnonneg (z : ℂ) : 0 ≤ d z := radialDensity_nonneg s _
  obtain ⟨B, hB⟩ := hK.bddAbove_image hd.norm.continuousOn
  have hgd : IntegrableOn (fun z ↦ g z * d z) K :=
    hg.mul_bdd hd.aestronglyMeasurable
      ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ hB ⟨z, hz, rfl⟩)
  have hconst : IntegrableOn (fun z ↦ g w * d z) K := hdInt.const_mul _
  have heq : (∫ z in K, g z * d z) - g w * mollifierMass =
      ∫ z in K, (g z - g w) * d z := by
    simp_rw [sub_mul, integral_sub hgd hconst, integral_const_mul, hnormal]
  have hpoint (z : ℂ) : |(g z - g w) * d z| ≤ (ε / (2 * mollifierMass)) * d z := by
    by_cases hz : z ∈ Metric.closedBall w s
    · have hz' : z ∈ Metric.ball w δ :=
        (Metric.closedBall_subset_ball ((lt_min_iff.mp hs.2).2)) hz
      have hg' := hδbound hz'
      rw [Set.mem_setOf_eq, Real.dist_eq] at hg'
      rw [abs_mul, abs_of_nonneg (hdnonneg z)]
      exact mul_le_mul_of_nonneg_right hg'.le (hdnonneg z)
    · have hdist : s < ‖z - w‖ := by
        simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hz
      simp [d, radialDensity_eq_zero_of_lt_norm hs.1 hdist]
  have hIneq : (∫ z in K, |(g z - g w) * d z|) ≤
      ∫ z in K, (ε / (2 * mollifierMass)) * d z :=
    integral_mono_of_nonneg (Eventually.of_forall fun z ↦ abs_nonneg _)
      (hdInt.const_mul _) (Eventually.of_forall hpoint)
  change dist (∫ z in K, g z * d z) (g w * mollifierMass) < ε
  rw [Real.dist_eq, heq]
  calc
    _ ≤ ∫ z in K, |(g z - g w) * d z| := abs_integral_le_integral_abs
    _ ≤ ∫ z in K, (ε / (2 * mollifierMass)) * d z := hIneq
    _ = ε / 2 := by rw [integral_const_mul, hnormal]; field_simp
    _ < ε := half_lt_self hε


lemma localGreenAverage_upper [BorelSpace M] {Λ : SignedMeasure M} {G : M → M → EReal}
    (hG : IsGreenFunction Λ G) {e : OpenPartialHomeomorph M ℂ} (he : e ∈ atlas ℂ M)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target) {ρ : ℂ → ℝ}
    (hρ : IntegrableOn ρ e.target) {C : ℝ} (hC : 0 ≤ C) (hρC : ∀ z ∈ K, ρ z ≤ C)
    (hdensity : ∀ T : Set M, MeasurableSet T → T ⊆ e.source → Λ T = ∫ z in e '' T, ρ z)
    (x : M) (w : ℂ) (hxw : x ≠ e.symm w) {s : ℝ} (hs : 0 < s)
    (hBall : Metric.closedBall w s ⊆ K) :
    localGreenAverage G e K x w s ≤
      (G x (e.symm w)).toReal * mollifierMass + (C * Real.pi / 2) * s^2 := by
  let H : ℝ → ℝ := fun r ↦ localGreenAverage G e K x w r - (C * Real.pi / 2) * r^2
  have hsmall (r : ℝ) (hr : r ∈ Ioc 0 s) : Metric.closedBall w r ⊆ K :=
    (Metric.closedBall_subset_closedBall hr.2).trans hBall
  have hHd (r : ℝ) (hr : r ∈ Ioc 0 s) :
      HasDerivAt H (-(e.source.indicator (fun y ↦ radialTest mollifierProfile r (e y - w))) x +
        integrateForm Λ (e.source.indicator (fun y ↦ radialTest mollifierProfile r (e y - w))) -
        C * Real.pi * r) r := by
    have hAvg := localGreenAverage_hasDerivAt hG he hK hKt x w hr.1 (hsmall r hr)
    refine (hAvg.sub ((hasDerivAt_pow 2 r).const_mul (C * Real.pi / 2))).congr_deriv ?_
    norm_num
    ring
  have hanti : AntitoneOn H (Ioc 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc ..)
      (fun r hr ↦ (hHd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hHd r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have hr' := interior_subset hr
    rw [(hHd r hr').deriv]
    have hform := integrateForm_radialTest_le hKt hρ hC hρC hdensity w hr'.1 (hsmall r hr')
    have htest : 0 ≤ (e.source.indicator (fun y ↦ radialTest mollifierProfile r (e y - w))) x := by
      classical
      by_cases hx : x ∈ e.source
      · simpa only [indicator_of_mem hx] using radialTest_nonneg hr'.1.le (e x - w)
      · simp [hx]
    linarith
  have hw : w ∈ e.target := hKt (hBall (Metric.mem_closedBall_self hs.le))
  have hGcont : Continuous (fun y ↦ G x y) :=
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  have htop : G x (e.symm w) ≠ ⊤ := (hG.finiteOffDiagonal x (e.symm w) hxw).ne
  have hbot : G x (e.symm w) ≠ ⊥ := by
    obtain ⟨c, hc⟩ := hG.boundedBelow
    exact ((EReal.bot_lt_coe c).trans_le (hc x (e.symm w))).ne'
  have hcont : ContinuousAt (fun z ↦ (G x (e.symm z)).toReal) w :=
    (EReal.tendsto_toReal htop hbot).comp (hGcont.continuousAt.comp (e.continuousAt_symm hw))
  have hlim := radialAverage_tendsto hK (hG.locallyIntegrable x e he K hK hKt) hcont hs hBall
  have hterm : Continuous (fun r : ℝ ↦ (C * Real.pi / 2) * r^2) :=
    continuous_const.mul (continuous_id.pow 2)
  have hH : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 ((G x (e.symm w)).toReal * mollifierMass)) := by
    simpa only [H, localGreenAverage, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] using
      hlim.sub ((hterm.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), H s ≤ H r := by
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    exact hanti ⟨hr.1, hr.2.le⟩ ⟨hs, le_rfl⟩ hr.2.le
  have hle : H s ≤ (G x (e.symm w)).toReal * mollifierMass := ge_of_tendsto hH hbound
  change localGreenAverage G e K x w s - (C * Real.pi / 2) * s^2 ≤ _ at hle
  linarith

section ChartMollifier

variable [BorelSpace M]

noncomputable def totalChartInverse (e : OpenPartialHomeomorph M ℂ) : ℂ → M := by
  classical
  exact e.target.piecewise e.symm (fun _ ↦ e.symm 0)

lemma measurable_totalChartInverse (e : OpenPartialHomeomorph M ℂ) :
    Measurable (totalChartInverse e) := by
  classical
  exact e.symm.continuousOn.measurable_piecewise continuousOn_const e.open_target.measurableSet

lemma totalChartInverse_eq (e : OpenPartialHomeomorph M ℂ) {z : ℂ} (hz : z ∈ e.target) :
    totalChartInverse e z = e.symm z := by
  simp [totalChartInverse, hz]

noncomputable def chartMollifier (e : OpenPartialHomeomorph M ℂ) (K : Set ℂ)
    (w : ℂ) (s : ℝ) : Measure M :=
  Measure.map (totalChartInverse e) ((volume.restrict K).withDensity
    (fun z ↦ ENNReal.ofReal (radialDensity mollifierProfile s (z - w) / mollifierMass)))

lemma continuous_radialDensity_translate (s : ℝ) (w : ℂ) :
    Continuous (fun z ↦ radialDensity mollifierProfile s (z - w)) :=
  (contDiff_radialDensity (n := 0) mollifierProfile_smooth s).continuous.comp
    (continuous_id.sub continuous_const)

lemma chartMollifier_lintegral (e : OpenPartialHomeomorph M ℂ) {K : Set ℂ}
    (hK : MeasurableSet K) (hKt : K ⊆ e.target) (w : ℂ) (s : ℝ)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂chartMollifier e K w s) =
      ∫⁻ z in K, ENNReal.ofReal (radialDensity mollifierProfile s (z - w) / mollifierMass) *
        f (e.symm z) := by
  let d : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (radialDensity mollifierProfile s (z - w) / mollifierMass)
  have hd : Measurable d := ENNReal.continuous_ofReal.measurable.comp
    ((continuous_radialDensity_translate s w).div_const _).measurable
  unfold chartMollifier
  rw [lintegral_map hf (measurable_totalChartInverse e)]
  change (∫⁻ z, (f ∘ totalChartInverse e) z ∂(volume.restrict K).withDensity d) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd (hf.comp (measurable_totalChartInverse e))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hK] with z hz
  simp [d, totalChartInverse_eq e (hKt hz)]

lemma chartMollifier_isProbability (e : OpenPartialHomeomorph M ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ e.target) (w : ℂ) {s : ℝ} (hs : 0 < s)
    (hBall : Metric.closedBall w s ⊆ K) : IsProbabilityMeasure (chartMollifier e K w s) := by
  refine ⟨?_⟩
  rw [← lintegral_one, chartMollifier_lintegral e hK.measurableSet hKt w s measurable_const]
  simp only [mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, radialDensity_integral_on hs w hBall, div_self mollifierMass_pos.ne',
      ENNReal.ofReal_one]
  · exact (((continuous_radialDensity_translate s w).div_const _).continuousOn.integrableOn_compact hK)
  · exact Eventually.of_forall fun z ↦ div_nonneg (radialDensity_nonneg s _) mollifierMass_pos.le

end ChartMollifier

end ChartMollification

noncomputable def shiftedKernel (G : M → M → EReal) (b : ℝ) (p : M × M) : ℝ≥0∞ :=
  (G p.1 p.2 + (b : EReal)).toENNReal

noncomputable def kernelIntegral (k : M × M → ℝ≥0∞) (μ ν : ProbabilityMeasure M) : ℝ≥0∞ :=
  ∫⁻ p, k p ∂((μ : Measure M).prod (ν : Measure M))

noncomputable def mix (μ ν : ProbabilityMeasure M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ProbabilityMeasure M :=
  ⟨ENNReal.ofReal t • (μ : Measure M) + ENNReal.ofReal (1 - t) • (ν : Measure M), by
    refine ⟨?_⟩
    simp [Measure.add_apply, ENNReal.smul_def, ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]⟩

lemma coe_mix (μ ν : ProbabilityMeasure M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((mix μ ν t ht : ProbabilityMeasure M) : Measure M) =
      ENNReal.ofReal t • (μ : Measure M) + ENNReal.ofReal (1 - t) • (ν : Measure M) := rfl

lemma continuous_mix [BorelSpace M] (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Continuous (fun p : ProbabilityMeasure M × ProbabilityMeasure M ↦ mix p.1 p.2 t ht) := by
  apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding M).continuous_iff.mpr
  have h : ProbabilityMeasure.toFiniteMeasure ∘
      (fun p : ProbabilityMeasure M × ProbabilityMeasure M ↦ mix p.1 p.2 t ht) =
      (fun p ↦ (Real.toNNReal t) • p.1.toFiniteMeasure +
        (Real.toNNReal (1 - t)) • p.2.toFiniteMeasure) := by
    funext p
    apply FiniteMeasure.toMeasure_injective
    simp only [Function.comp_apply, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul]
    rfl
  rw [h]
  have hc : Continuous (ProbabilityMeasure.toFiniteMeasure (Ω := M)) :=
    ProbabilityMeasure.toFiniteMeasure_continuous
  exact ((continuous_const (y := Real.toNNReal t)).smul (hc.comp continuous_fst)).add
    ((continuous_const (y := Real.toNNReal (1 - t))).smul (hc.comp continuous_snd))

lemma continuous_shiftedKernel {G : M → M → EReal} {Λ : SignedMeasure M}
    (hG : IsGreenFunction Λ G) (b : ℝ) : Continuous (shiftedKernel G b) := by
  refine EReal.continuous_toENNReal.comp (continuous_iff_continuousAt.mpr fun p ↦ ?_)
  have hpair : ContinuousAt (fun q : M × M ↦ (G q.1 q.2, (b : EReal))) p :=
    hG.continuous.continuousAt.prodMk continuousAt_const
  exact ContinuousAt.comp (f := fun q : M × M ↦ (G q.1 q.2, (b : EReal)))
    (g := fun q : EReal × EReal ↦ q.1 + q.2)
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot b)) (Or.inr (EReal.coe_ne_top b))) hpair

lemma chartMollifier_kernel_le [BorelSpace M] {Λ : SignedMeasure M} {G : M → M → EReal}
    (hG : IsGreenFunction Λ G) {e : OpenPartialHomeomorph M ℂ} (he : e ∈ atlas ℂ M)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target) {ρ : ℂ → ℝ}
    (hρ : IntegrableOn ρ e.target) {C : ℝ} (hC : 0 ≤ C) (hρC : ∀ z ∈ K, ρ z ≤ C)
    (hdensity : ∀ T : Set M, MeasurableSet T → T ⊆ e.source → Λ T = ∫ z in e '' T, ρ z)
    (b : ℝ) (hbound : ∀ x y, (-b : ℝ) ≤ G x y)
    (x : M) (w : ℂ) {s : ℝ} (hs : 0 < s) (hBall : Metric.closedBall w s ⊆ K) :
    (∫⁻ y, shiftedKernel G b (x, y) ∂chartMollifier e K w s) ≤
      shiftedKernel G b (x, e.symm w) +
        ENNReal.ofReal ((C * Real.pi / 2) * s^2 / mollifierMass) := by
  by_cases hxw : x = e.symm w
  · simp [shiftedKernel, ← hxw, hG.diagonal, EReal.top_add_coe]
  let d : ℂ → ℝ := fun z ↦ radialDensity mollifierProfile s (z - w)
  let v : ℂ → ℝ := fun z ↦ (G x (e.symm z)).toReal
  have hv : IntegrableOn v K := hG.locallyIntegrable x e he K hK hKt
  have hd : Continuous d := continuous_radialDensity_translate s w
  have hdI : IntegrableOn d K := hd.continuousOn.integrableOn_compact hK
  obtain ⟨B, hB⟩ := hK.bddAbove_image hd.norm.continuousOn
  have hId : IntegrableOn (fun z ↦ v z * d z) K :=
    hv.mul_bdd hd.aestronglyMeasurable
      ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ hB ⟨z, hz, rfl⟩)
  have hNull : ∀ᵐ z : ℂ ∂volume, z ≠ e x := by
    rw [ae_iff]
    simp
  have hFinite (y : M) (hy : x ≠ y) : ((G x y).toReal : EReal) = G x y :=
    EReal.coe_toReal (hG.finiteOffDiagonal x y hy).ne
      ((EReal.bot_lt_coe (-b)).trans_le (hbound x y)).ne'
  have hAt (y : M) (hy : x ≠ y) : 0 ≤ (G x y).toReal + b := by
    have hh := hbound x y
    rw [← hFinite y hy] at hh
    linarith [EReal.coe_le_coe_iff.mp hh]
  have hKern (y : M) (hy : x ≠ y) : shiftedKernel G b (x, y) =
      ENNReal.ofReal ((G x y).toReal + b) := by
    change (G x y + (b : EReal)).toENNReal = _
    calc
      _ = (((G x y).toReal : EReal) + (b : EReal)).toENNReal :=
        congrArg (fun a : EReal ↦ (a + (b : EReal)).toENNReal) (hFinite y hy).symm
      _ = _ := by rw [← EReal.coe_add, EReal.real_coe_toENNReal]
  have hAE : ∀ᵐ z ∂volume.restrict K, x ≠ e.symm z := by
    filter_upwards [ae_restrict_mem hK.measurableSet, ae_mono Measure.restrict_le_self hNull] with z hz h
    intro heq
    exact h (by rw [heq, e.right_inv (hKt hz)])
  have hFint : IntegrableOn (fun z ↦ ((v z + b) * d z) / mollifierMass) K := by
    change Integrable _ (volume.restrict K)
    have h : Integrable (fun z ↦ (v z * d z + b * d z) * mollifierMass⁻¹) (volume.restrict K) :=
      (hId.add (hdI.const_mul b)).mul_const mollifierMass⁻¹
    simpa only [div_eq_mul_inv, add_mul] using h
  have hFn : ∀ᵐ z ∂volume.restrict K, 0 ≤ ((v z + b) * d z) / mollifierMass :=
    hAE.mono fun z hz ↦ div_nonneg (mul_nonneg (hAt (e.symm z) hz) (radialDensity_nonneg s _))
      mollifierMass_pos.le
  have hk : Continuous (fun y ↦ shiftedKernel G b (x, y)) :=
    (continuous_shiftedKernel hG b).comp (continuous_const.prodMk continuous_id)
  rw [chartMollifier_lintegral e hK.measurableSet hKt w s hk.measurable]
  have hEq : (∫⁻ z in K, ENNReal.ofReal (d z / mollifierMass) * shiftedKernel G b (x, e.symm z)) =
      ENNReal.ofReal (∫ z in K, ((v z + b) * d z) / mollifierMass) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFint hFn]
    refine lintegral_congr_ae (hAE.mono fun z hz ↦ ?_)
    change ENNReal.ofReal (d z / mollifierMass) * shiftedKernel G b (x, e.symm z) = _
    rw [hKern (e.symm z) hz, ← ENNReal.ofReal_mul
      (div_nonneg (radialDensity_nonneg s _) mollifierMass_pos.le)]
    congr 1
    change (d z / mollifierMass) * (v z + b) = ((v z + b) * d z) / mollifierMass
    ring
  change (∫⁻ z in K, ENNReal.ofReal (d z / mollifierMass) * shiftedKernel G b (x, e.symm z)) ≤ _
  have hm : 0 < mollifierMass := mollifierMass_pos
  rw [hEq, hKern (e.symm w) hxw, ← ENNReal.ofReal_add (hAt (e.symm w) hxw) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hdMass : (∫ z in K, d z) = mollifierMass := radialDensity_integral_on hs w hBall
  simp only [integral_div, add_mul]
  rw [integral_add hId (hdI.const_mul b), integral_const_mul, hdMass, div_le_iff₀ hm]
  have hUpper := localGreenAverage_upper hG he hK hKt hρ hC hρC hdensity x w hxw hs hBall
  change (∫ z in K, v z * d z) ≤ _ at hUpper
  calc
    _ ≤ ((G x (e.symm w)).toReal * mollifierMass + (C * Real.pi / 2) * s^2) +
        b * mollifierMass := by linarith
    _ = _ := by field_simp; ring

lemma shifted_point (a : EReal) (b : ℝ) (hb : 0 ≤ b) (ha : (-b : ℝ) ≤ a) :
    (a + (b : EReal)).toENNReal + (-a).toENNReal =
      a.toENNReal + ENNReal.ofReal b := by
  induction a using EReal.rec with
  | bot => exact (not_le_of_gt (EReal.bot_lt_coe (-b)) ha).elim
  | coe a =>
    simp only [← EReal.coe_add, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    have hab : 0 ≤ a + b := by linarith [EReal.coe_le_coe_iff.mp ha]
    by_cases h : 0 ≤ a
    · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h), add_zero, ENNReal.ofReal_add h hb]
    · have h' : a ≤ 0 := le_of_not_ge h
      rw [ENNReal.ofReal_eq_zero.mpr h', zero_add,
        ← ENNReal.ofReal_add hab (neg_nonneg.mpr h')]
      congr 1
      ring
  | top => simp [EReal.top_add_coe]

lemma energy_shift [SecondCountableTopology M] [BorelSpace M]
    {G : M → M → EReal} {Λ : SignedMeasure M} (hG : IsGreenFunction Λ G)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y)
    (μ : ProbabilityMeasure M) :
    energy G (μ : Measure M) =
      (kernelIntegral (shiftedKernel G b) μ μ : EReal) - (b : EReal) := by
  let P := ∫⁻ p, (G p.1 p.2).toENNReal ∂((μ : Measure M).prod (μ : Measure M))
  let N := ∫⁻ p, (-G p.1 p.2).toENNReal ∂((μ : Measure M).prod (μ : Measure M))
  let K := kernelIntegral (shiftedKernel G b) μ μ
  have hN : N ≠ ⊤ := by
    apply ne_of_lt
    calc
      N ≤ ∫⁻ _ : M × M, ENNReal.ofReal b ∂((μ : Measure M).prod (μ : Measure M)) := by
        apply lintegral_mono
        intro p
        have h₁ : -G p.1 p.2 ≤ (b : EReal) := by
          simpa only [EReal.coe_neg, neg_neg] using (EReal.neg_le_neg_iff.mpr (hbound p.1 p.2))
        exact EReal.toENNReal_le_toENNReal h₁
      _ < ⊤ := by simp
  have hEq : K + N = P + ENNReal.ofReal b := by
    dsimp only [K, N, P, kernelIntegral]
    rw [← lintegral_add_left (continuous_shiftedKernel hG b).measurable,
      ← show (∫⁻ _ : M × M, ENNReal.ofReal b ∂((μ : Measure M).prod (μ : Measure M))) =
        ENNReal.ofReal b by simp,
      ← lintegral_add_left (f := fun p : M × M ↦ (G p.1 p.2).toENNReal)
        (EReal.continuous_toENNReal.comp hG.continuous).measurable]
    apply lintegral_congr
    intro p
    exact shifted_point _ b hb (hbound p.1 p.2)
  have hE : (K : EReal) + (N.toReal : EReal) = (P : EReal) + (b : EReal) := by
    simpa only [EReal.coe_ennreal_add, EReal.coe_ennreal_toReal hN,
      EReal.coe_ennreal_ofReal, max_eq_left hb] using congrArg (fun x : ℝ≥0∞ ↦ (x : EReal)) hEq
  change (P : EReal) - (N : EReal) = (K : EReal) - (b : EReal)
  rw [← EReal.coe_ennreal_toReal hN]
  calc
    _ = ((P : EReal) + (b : EReal)) - (b : EReal) - (N.toReal : EReal) := by
      rw [EReal.add_sub_cancel_right]
    _ = ((K : EReal) + (N.toReal : EReal)) - (b : EReal) - (N.toReal : EReal) := by rw [hE]
    _ = _ := by
      rw [show (K : EReal) + (N.toReal : EReal) - (b : EReal) =
          (K : EReal) - (b : EReal) + (N.toReal : EReal) by
            simp only [sub_eq_add_neg]; ac_rfl, EReal.add_sub_cancel_right]

lemma shifted_target {a c d : ℝ≥0∞} {t b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : d ≤ ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * c) :
    (d : EReal) - (b : EReal) ≤
      (t : EReal) * ((a : EReal) - (b : EReal)) +
        ((1 - t : ℝ) : EReal) * ((c : EReal) - (b : EReal)) := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ht.1) (EReal.coe_ne_top _),
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ht') (EReal.coe_ne_top _),
    ← EReal.add_sub_add_comm (Or.inl (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _))
      (Or.inl (by rw [← EReal.coe_mul]; exact EReal.coe_ne_top _))]
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← add_mul,
    show t + (1 - t) = 1 by ring, one_mul]
  have ha : ((ENNReal.ofReal t : ℝ≥0∞) : EReal) = (t : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left ht.1]
  have hc : ((ENNReal.ofReal (1 - t) : ℝ≥0∞) : EReal) = ((1 - t : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left ht']
  rw [← ha, ← hc, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_add]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  gcongr
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr h

lemma kernel_mix {k : M × M → ℝ≥0∞} (hk : Measurable k)
    (hs : ∀ p : M × M, k p.swap = k p)
    {μ ν : ProbabilityMeasure M} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : kernelIntegral k μ ν + kernelIntegral k μ ν ≤
      kernelIntegral k μ μ + kernelIntegral k ν ν) :
    kernelIntegral k (mix μ ν t ht) (mix μ ν t ht) ≤
      ENNReal.ofReal t * kernelIntegral k μ μ + ENNReal.ofReal (1 - t) * kernelIntegral k ν ν := by
  have hsymm : kernelIntegral k ν μ = kernelIntegral k μ ν := by
    simp only [kernelIntegral]
    rw [← Measure.prod_swap, lintegral_map hk measurable_swap]
    exact lintegral_congr hs
  let r := ENNReal.ofReal t
  let s := ENNReal.ofReal (1 - t)
  have hrs : r + s = 1 := by
    dsimp [r, s]
    rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
    simp
  let A := kernelIntegral k μ μ
  let B := kernelIntegral k ν ν
  let C := kernelIntegral k μ ν
  have hexpand :
      kernelIntegral k (mix μ ν t ht) (mix μ ν t ht) =
        r * (r * A) + s * (r * C) + (r * (s * C) + s * (s * B)) := by
    simp only [A, B, C, r, s, kernelIntegral, coe_mix, Measure.add_prod, Measure.prod_add,
      Measure.prod_smul_left, Measure.prod_smul_right, lintegral_add_measure,
      lintegral_smul_measure, smul_eq_mul, mul_add]
    change _ = _
    rw [show (∫⁻ p, k p ∂((ν : Measure M).prod (μ : Measure M))) =
        ∫⁻ p, k p ∂((μ : Measure M).prod (ν : Measure M)) from hsymm]
    ac_rfl
  calc
    _ = r * (r * A) + s * (s * B) + r * s * (C + C) := by rw [hexpand, mul_add]; ac_rfl
    _ ≤ r * (r * A) + s * (s * B) + r * s * (A + B) :=
      by gcongr
    _ = (r + s) * (r * A) + (r + s) * (s * B) := by
      simp only [add_mul, mul_add]
      ac_rfl
    _ = _ := by rw [hrs, one_mul, one_mul]


noncomputable def truncKernel [CompactSpace M] {k : M × M → ℝ≥0∞}
    (hk : Continuous k) (n : ℕ) : (M × M) →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfCompact ⟨fun p ↦ (min (k p) n).toNNReal, by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    exact (ENNReal.tendsto_toNNReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne).comp
      ((hk.min continuous_const).tendsto p)⟩

lemma truncKernel_apply [CompactSpace M] {k : M × M → ℝ≥0∞}
    (hk : Continuous k) (n : ℕ) (p : M × M) :
    (truncKernel hk n p : ℝ≥0∞) = min (k p) n :=
  ENNReal.coe_toNNReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne

lemma kernelIntegral_eq_iSup {k : M × M → ℝ≥0∞}
    (hk : Measurable k) (μ ν : ProbabilityMeasure M) :
    kernelIntegral k μ ν =
      ⨆ n : ℕ, ∫⁻ p, min (k p) n ∂((μ : Measure M).prod (ν : Measure M)) := by
  rw [← lintegral_iSup (fun n ↦ hk.min measurable_const)
    (fun i j hij p ↦ min_le_min_left _ (Nat.cast_le.mpr hij))]
  apply lintegral_congr
  intro p
  change k p = ⨆ n : ℕ, k p ⊓ (n : ℝ≥0∞)
  rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]

lemma kernelIntegral_le_limit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [BorelSpace M] {k : M × M → ℝ≥0∞} (hk : Continuous k)
    {μ : ProbabilityMeasure M} {μs : ℕ → ProbabilityMeasure M}
    {u : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (hμs : Tendsto μs atTop (𝓝 μ))
    (hu : Tendsto u atTop (𝓝 a)) (hbound : ∀ n, kernelIntegral k (μs n) (μs n) ≤ u n) :
    kernelIntegral k μ μ ≤ a := by
  rw [kernelIntegral_eq_iSup hk.measurable]
  refine iSup_le fun n ↦ ?_
  have hProd : Tendsto (fun j ↦ (μs j).prod (μs j)) atTop (𝓝 (μ.prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (μ, μ)).comp (hμs.prodMk_nhds hμs)
  have hlim := ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction
    (truncKernel hk n)).comp ProbabilityMeasure.toFiniteMeasure_continuous).tendsto (μ.prod μ)
    |>.comp hProd
  simp only [Function.comp_apply, ProbabilityMeasure.toFiniteMeasure,
    FiniteMeasure.mk_apply, ProbabilityMeasure.toMeasure_prod, truncKernel_apply] at hlim
  exact le_of_tendsto_of_tendsto' hlim hu fun j ↦
    (lintegral_mono (fun _ ↦ min_le_left _ _)).trans (hbound j)


noncomputable def regularizedProbability (μ : ProbabilityMeasure M) (κ : M → Measure M)
    (hκ : Measurable κ) (hκprob : ∀ x, IsProbabilityMeasure (κ x)) :
    ProbabilityMeasure M :=
  ⟨(μ : Measure M).bind κ, ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
    simp only [funext (fun x ↦ (hκprob x).measure_univ), lintegral_one, measure_univ]⟩⟩

lemma kernelIntegral_swap {k : M × M → ℝ≥0∞} (hk : Measurable k)
    (hsym : ∀ p : M × M, k p.swap = k p) (μ ν : ProbabilityMeasure M) :
    kernelIntegral k ν μ = kernelIntegral k μ ν := by
  simp only [kernelIntegral]
  rw [← Measure.prod_swap, lintegral_map hk measurable_swap]
  exact lintegral_congr hsym

lemma kernelIntegral_regularized_left_le {k : M × M → ℝ≥0∞} (hk : Measurable k)
    (μ ν : ProbabilityMeasure M) {κ : M → Measure M} (hκ : Measurable κ)
    (hκprob : ∀ x, IsProbabilityMeasure (κ x)) (ε : ℝ≥0∞)
    (hε : ∀ x y, (∫⁻ x', k (x', y) ∂κ x) ≤ k (x, y) + ε) :
    kernelIntegral k (regularizedProbability μ κ hκ hκprob) ν ≤ kernelIntegral k μ ν + ε := by
  letI : IsProbabilityMeasure ((μ : Measure M).bind κ) := (regularizedProbability μ κ hκ hκprob).2
  change (∫⁻ p, k p ∂(((μ : Measure M).bind κ).prod (ν : Measure M))) ≤
    (∫⁻ p, k p ∂((μ : Measure M).prod (ν : Measure M))) + ε
  rw [lintegral_prod_symm' _ hk, lintegral_prod_symm' _ hk]
  calc
    _ = ∫⁻ y, ∫⁻ x, ∫⁻ x', k (x', y) ∂κ x ∂(μ : Measure M) ∂(ν : Measure M) := by
      apply lintegral_congr
      intro y
      exact Measure.lintegral_bind hκ.aemeasurable
        (hk.comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ ≤ ∫⁻ y, ∫⁻ x, k (x, y) + ε ∂(μ : Measure M) ∂(ν : Measure M) :=
      lintegral_mono fun y ↦ lintegral_mono fun x ↦ hε x y
    _ = _ := by
      have hinner (y : M) : Measurable (fun x ↦ k (x, y)) :=
        hk.comp (measurable_id.prodMk measurable_const)
      simp_rw [lintegral_add_left (hinner _), lintegral_const, measure_univ, mul_one]
      have hout : Measurable (fun y ↦ ∫⁻ x, k (x, y) ∂(μ : Measure M)) :=
        hk.lintegral_prod_left'
      rw [lintegral_add_left hout, lintegral_const, measure_univ, mul_one]

lemma kernelIntegral_regularized_le {k : M × M → ℝ≥0∞} (hk : Measurable k)
    (hsym : ∀ p : M × M, k p.swap = k p) (μ : ProbabilityMeasure M)
    {κ : M → Measure M} (hκ : Measurable κ) (hκprob : ∀ x, IsProbabilityMeasure (κ x)) (ε : ℝ≥0∞)
    (hε : ∀ x y, (∫⁻ x', k (x', y) ∂κ x) ≤ k (x, y) + ε) :
    kernelIntegral k (regularizedProbability μ κ hκ hκprob) (regularizedProbability μ κ hκ hκprob) ≤
      kernelIntegral k μ μ + (ε + ε) := by
  let μ' := regularizedProbability μ κ hκ hκprob
  calc
    kernelIntegral k μ' μ' ≤ kernelIntegral k μ μ' + ε :=
      kernelIntegral_regularized_left_le hk μ μ' hκ hκprob ε hε
    _ = kernelIntegral k μ' μ + ε := congrArg (· + ε) (kernelIntegral_swap hk hsym μ' μ)
    _ ≤ (kernelIntegral k μ μ + ε) + ε :=
      add_le_add_left (kernelIntegral_regularized_left_le hk μ μ hκ hκprob ε hε) _
    _ = _ := add_assoc _ _ _

lemma kernelIntegral_tendsto_of_upper [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [BorelSpace M] {k : M × M → ℝ≥0∞} (hk : Continuous k)
    {μ : ProbabilityMeasure M} {μs : ℕ → ProbabilityMeasure M} {ε : ℕ → ℝ≥0∞}
    (hμs : Tendsto μs atTop (𝓝 μ)) (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ n, kernelIntegral k (μs n) (μs n) ≤ kernelIntegral k μ μ + ε n) :
    Tendsto (fun n ↦ kernelIntegral k (μs n) (μs n)) atTop (𝓝 (kernelIntegral k μ μ)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    rw [kernelIntegral_eq_iSup hk.measurable] at ha
    obtain ⟨n, han⟩ := lt_iSup_iff.mp ha
    have hProd : Tendsto (fun j ↦ (μs j).prod (μs j)) atTop (𝓝 (μ.prod μ)) :=
      (ProbabilityMeasure.continuous_prod.tendsto (μ, μ)).comp (hμs.prodMk_nhds hμs)
    have hlim := ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction
      (truncKernel hk n)).comp ProbabilityMeasure.toFiniteMeasure_continuous).tendsto (μ.prod μ)
      |>.comp hProd
    simp only [Function.comp_apply, ProbabilityMeasure.toFiniteMeasure,
      FiniteMeasure.mk_apply, ProbabilityMeasure.toMeasure_prod, truncKernel_apply] at hlim
    exact (hlim.eventually (Ioi_mem_nhds han)).mono fun j hj ↦
      (show a < ∫⁻ p, min (k p) n ∂((μs j : Measure M).prod (μs j : Measure M)) from hj).trans_le
        (lintegral_mono fun _ ↦ min_le_left _ _)
  · intro a ha
    have hlim : Tendsto (fun n ↦ kernelIntegral k μ μ + ε n) atTop (𝓝 (kernelIntegral k μ μ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := kernelIntegral k μ μ)).add hε
    exact (hlim.eventually (Iio_mem_nhds ha)).mono fun j hj ↦ (hbound j).trans_lt hj


lemma regularizedProbability_tendsto [CompactSpace M] [BorelSpace M]
    (μ : ProbabilityMeasure M) (κ : ℕ → M → Measure M) (hκ : ∀ n, Measurable (κ n))
    (hprob : ∀ n x, IsProbabilityMeasure (κ n x))
    (hlim : ∀ x : M, ∀ f : M →ᵇ ℝ≥0,
      Tendsto (fun n ↦ ∫⁻ y, (f y : ℝ≥0∞) ∂κ n x) atTop (𝓝 (f x : ℝ≥0∞))) :
    Tendsto (fun n ↦ regularizedProbability μ (κ n) (hκ n) (hprob n)) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  have hf : Measurable (fun y ↦ (f y : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hbind (n : ℕ) :
      (∫⁻ y, (f y : ℝ≥0∞) ∂(regularizedProbability μ (κ n) (hκ n) (hprob n) : Measure M)) =
        ∫⁻ x, ∫⁻ y, (f y : ℝ≥0∞) ∂κ n x ∂(μ : Measure M) :=
    Measure.lintegral_bind (hκ n).aemeasurable hf.aemeasurable
  simp_rw [hbind]
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image f.continuous.continuousOn
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (C : ℝ≥0∞))
    (fun n ↦ (Measure.measurable_lintegral hf).comp (hκ n)) ?_ (by simp) ?_
  · intro n
    apply Eventually.of_forall
    intro x
    letI := hprob n x
    calc
      _ ≤ ∫⁻ _ : M, (C : ℝ≥0∞) ∂κ n x :=
        lintegral_mono fun y ↦ ENNReal.coe_le_coe.mpr (hC ⟨y, mem_univ y, rfl⟩)
      _ = _ := by simp
  · exact Eventually.of_forall fun x ↦ hlim x f

lemma lintegral_tendsto_of_concentration [BorelSpace M]
    {κ : ℕ → Measure M} (hprob : ∀ n, IsProbabilityMeasure (κ n)) (x : M)
    (h : ∀ U : Set M, IsOpen U → x ∈ U → ∀ᶠ n in atTop, κ n Uᶜ = 0)
    (f : M →ᵇ ℝ≥0) :
    Tendsto (fun n ↦ ∫⁻ y, (f y : ℝ≥0∞) ∂κ n) atTop (𝓝 (f x : ℝ≥0∞)) := by
  have hc : Continuous (fun y ↦ (f y : ℝ≥0∞)) := ENNReal.continuous_coe.comp f.continuous
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨b, hab, hbf⟩ := exists_between ha
    let U : Set M := (fun y ↦ (f y : ℝ≥0∞)) ⁻¹' Ioi b
    filter_upwards [h U (isOpen_Ioi.preimage hc) hbf] with n hn
    letI := hprob n
    have hU : ∀ᵐ y ∂κ n, y ∈ U := by rwa [ae_iff]
    refine hab.trans_le ?_
    calc
      b = ∫⁻ _ : M, b ∂κ n := by simp
      _ ≤ _ := lintegral_mono_ae (hU.mono fun y hy ↦ (show b < (f y : ℝ≥0∞) from hy).le)
  · intro a ha
    obtain ⟨b, hfb, hba⟩ := exists_between ha
    let U : Set M := (fun y ↦ (f y : ℝ≥0∞)) ⁻¹' Iio b
    filter_upwards [h U (isOpen_Iio.preimage hc) hfb] with n hn
    letI := hprob n
    have hU : ∀ᵐ y ∂κ n, y ∈ U := by rwa [ae_iff]
    refine lt_of_le_of_lt ?_ hba
    calc
      _ ≤ ∫⁻ _ : M, b ∂κ n :=
        lintegral_mono_ae (hU.mono fun y hy ↦ (show (f y : ℝ≥0∞) < b from hy).le)
      _ = b := by simp

def SmoothProbability (μ : ProbabilityMeasure M) : Prop :=
  ∀ e ∈ atlas ℂ M, ∃ ρ : ℂ → ℝ,
    ContDiffOn ℝ ∞ ρ e.target ∧ IntegrableOn ρ e.target ∧
    ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
      (μ : Measure M).real s = ∫ z in e '' s, ρ z

lemma directional_hessian_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {g : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v : ℂ) :
    iteratedFDeriv ℝ 2 (f ∘ g) x ![v, v] =
      fderiv ℝ f (g x) (iteratedFDeriv ℝ 2 g x ![v, v]) +
      iteratedFDeriv ℝ 2 f (g x) ![fderiv ℝ g x v, fderiv ℝ g x v] := by
  have hf₁ : DifferentiableAt ℝ (fderiv ℝ f) (g x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg₁ : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg₀ := hg.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have heq : (fun z ↦ fderiv ℝ (f ∘ g) z v) =ᶠ[𝓝 x]
      (fun z ↦ fderiv ℝ f (g z) (fderiv ℝ g z v)) := by
    filter_upwards [(hg₀.continuousAt.tendsto.eventually (hf.eventually (by norm_num))),
      hg.eventually (by norm_num)] with z hzf hzg
    rw [fderiv_comp z (hzf.differentiableAt (by norm_num)) (hzg.differentiableAt (by norm_num))]
    rfl
  have h := (hf₁.hasFDerivAt.comp x hg₀.hasFDerivAt).clm_apply (hg₁.hasFDerivAt.clm_apply
    (hasFDerivAt_const v x))
  have hh := (h.congr_of_eventuallyEq heq).fderiv
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    _ = fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ g) z v) x v := by
      rw [((hf.comp x hg).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num) |>.hasFDerivAt.clm_apply (hasFDerivAt_const v x) |>.fderiv]
      simp
    _ = _ := by rw [hh]; simp

lemma complex_bilinear_trace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] F) (d : ℂ) :
    H d d + H (Complex.I * d) (Complex.I * d) =
      Complex.normSq d • (H 1 1 + H Complex.I Complex.I) := by
  have hd : d = d.re • (1 : ℂ) + d.im • Complex.I := by
    apply Complex.ext <;> simp
  have hi : Complex.I * d = (-d.im) • (1 : ℂ) + d.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  calc
    _ = H (d.re • (1 : ℂ) + d.im • Complex.I) (d.re • (1 : ℂ) + d.im • Complex.I) +
        H ((-d.im) • (1 : ℂ) + d.re • Complex.I) ((-d.im) • (1 : ℂ) + d.re • Complex.I) :=
      congrArg₂ (· + ·) (congrArg (fun z ↦ H z z) hd) (congrArg (fun z ↦ H z z) hi)
    _ = _ := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
        Complex.normSq_apply]
      module

lemma laplacian_holomorphic_comp {f : ℂ → ℝ} {g : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℂ 2 g x) :
    Δ (f ∘ g) x = Complex.normSq (deriv g x) * Δ f (g x) := by
  have hgr := hg.restrict_scalars ℝ
  have hd := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hD (v : ℂ) : fderiv ℝ g x v = v * deriv g x := by
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [mul_comm]
  simp only [laplacian_eq_iteratedFDeriv_complexPlane]
  rw [directional_hessian_comp hf hgr, directional_hessian_comp hf hgr, hD, hD, one_mul]
  rw [add_add_add_comm, ← map_add]
  have hzero := hg.harmonicAt.2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at hzero
  change _ + _ = (0 : ℂ) at hzero
  rw [hzero, map_zero, zero_add]
  simpa only [bilinearIteratedFDerivTwo_eq_iteratedFDeriv, smul_eq_mul] using
    complex_bilinear_trace (bilinearIteratedFDerivTwo ℝ f (g x)) (deriv g x)

section Surface

variable [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M]
  [IsManifold 𝓘(ℂ) ω M] [BorelSpace M]

lemma measurable_chartMollifier (e : OpenPartialHomeomorph M ℂ) {K : Set ℂ} (hK : IsCompact K)
    (s : ℝ) : Measurable (fun w ↦ chartMollifier e K w s) := by
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  unfold chartMollifier
  refine (Measure.measurable_map _ (measurable_totalChartInverse e)).comp (measurable_withDensity ?_)
  exact ENNReal.continuous_ofReal.measurable.comp
    (((contDiff_radialDensity (n := 0) mollifierProfile_smooth s).continuous.comp
      (continuous_snd.sub continuous_fst)).div_const mollifierMass).measurable

lemma chartMollifier_concentrates (e : OpenPartialHomeomorph M ℂ) {K : Set ℂ}
    (hK : MeasurableSet K) (hKt : K ⊆ e.target) (w : ℂ) {s : ℝ} (hs : 0 < s)
    {U : Set M} (hU : MeasurableSet U)
    (hBall : MapsTo e.symm (Metric.closedBall w s) U) : chartMollifier e K w s Uᶜ = 0 := by
  classical
  rw [← lintegral_indicator_one hU.compl]
  have hf : Measurable (Uᶜ.indicator (1 : M → ℝ≥0∞)) := measurable_const.indicator hU.compl
  rw [chartMollifier_lintegral e hK hKt w s hf]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Eventually.of_forall
  intro z
  by_cases hz : z ∈ Metric.closedBall w s
  · have hu : e.symm z ∈ U := hBall hz
    simp [hu]
  · have hd : s < ‖z - w‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hz
    simp [radialDensity_eq_zero_of_lt_norm hs hd]

lemma chartMollifier_concentrates_as_scale_tendsto_zero (e : OpenPartialHomeomorph M ℂ)
    {K : Set ℂ} (hK : MeasurableSet K) (hKt : K ⊆ e.target) (w : ℂ) (hw : w ∈ e.target)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0))
    (U : Set M) (hU : IsOpen U) (hx : e.symm w ∈ U) :
    ∀ᶠ n in atTop, chartMollifier e K w (s n) Uᶜ = 0 := by
  have hpre : (e.symm ⁻¹' U : Set ℂ) ∈ 𝓝 w :=
    (e.continuousAt_symm hw).preimage_mem_nhds (hU.mem_nhds hx)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hpre
  filter_upwards [hs0.eventually (Iio_mem_nhds hδ)] with n hn
  exact chartMollifier_concentrates e hK hKt w (hs n) hU.measurableSet
    ((Metric.closedBall_subset_ball hn).trans hδU)

lemma exists_finite_mollification_cover :
    ∃ (S : Finset M) (U : M → Set M) (r : M → ℝ),
      (∀ a, 0 < r a) ∧
      (∀ a, IsOpen (U a) ∧ U a ⊆ (chartAt ℂ a).source) ∧
      (∀ a, Metric.closedBall (chartAt ℂ a a) (2 * r a) ⊆ (chartAt ℂ a).target) ∧
      (∀ a x, x ∈ U a →
        Metric.closedBall (chartAt ℂ a x) (r a) ⊆
          Metric.closedBall (chartAt ℂ a a) (2 * r a)) ∧
      (∀ x : M, ∃ a ∈ S, x ∈ U a) := by
  classical
  have hr' (a : M) : ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartAt ℂ a a) (2 * r) ⊆ (chartAt ℂ a).target := by
    have hm := (chartAt ℂ a).map_source (mem_chart_source ℂ a)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((chartAt ℂ a).open_target.mem_nhds hm)
    refine ⟨ε / 4, by positivity, ?_⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  choose r hr htarget using hr'
  let U (a : M) := (chartAt ℂ a).source ∩
    (chartAt ℂ a) ⁻¹' Metric.ball (chartAt ℂ a a) (r a)
  have ho (a : M) : IsOpen (U a) :=
    (chartAt ℂ a).isOpen_inter_preimage Metric.isOpen_ball
  have hm (a : M) : a ∈ U a := ⟨mem_chart_source ℂ a, Metric.mem_ball_self (hr a)⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun a _ ↦ mem_iUnion.mpr ⟨a, hm a⟩)
  refine ⟨S, U, r, hr, fun a ↦ ⟨ho a, inter_subset_left⟩, htarget, ?_, ?_⟩
  · intro a x hx z hz
    have hxa : dist (chartAt ℂ a x) (chartAt ℂ a a) < r a := hx.2
    exact Metric.mem_closedBall.mpr <|
      (dist_triangle z (chartAt ℂ a x) (chartAt ℂ a a)).trans (by linarith [Metric.mem_closedBall.mp hz])
  · intro x
    obtain ⟨i, hi, hx⟩ := (by simpa only [mem_iUnion] using hS (mem_univ x) :
      ∃ i, ∃ (_ : i ∈ S), x ∈ U i)
    exact ⟨i, hi, hx⟩

lemma chartTransition_contDiff {e f : OpenPartialHomeomorph M ℂ}
    (he : e ∈ atlas ℂ M) (hf : f ∈ atlas ℂ M) :
    ContDiffOn ℂ ω (f.symm.trans e) (f.symm.trans e).source := by
  have h := (contDiffGroupoid (n := ω) 𝓘(ℂ)).compatible hf he
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simpa [contDiffPregroupoid] using h.1

lemma complex_det_real_fderiv {f : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt f d z) :
    (fderiv ℝ f z).det = Complex.normSq d := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  change ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).toLinearMap.det = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im]

noncomputable def chartDensityMeasure (e : OpenPartialHomeomorph M ℂ) (K : Set ℂ)
    (ρ : ℂ → ℝ) : Measure M :=
  Measure.map (totalChartInverse e) ((volume.restrict K).withDensity (ENNReal.ofReal ∘ ρ))

lemma chartDensityMeasure_apply (e : OpenPartialHomeomorph M ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ e.target) {ρ : ℂ → ℝ} (hρ : Continuous ρ)
    (hρ₀ : ∀ z, 0 ≤ ρ z) (hρK : ∀ z ∉ K, ρ z = 0) {S : Set M} (hS : MeasurableSet S) :
    (chartDensityMeasure e K ρ) S = ENNReal.ofReal (∫ z in e '' (S ∩ e.source), ρ z) := by
  let T := e '' (S ∩ e.source)
  have hT : MeasurableSet T :=
    measurable_chart_image e (hS.inter e.open_source.measurableSet) inter_subset_right
  have heq : K ∩ totalChartInverse e ⁻¹' S = K ∩ T := by
    ext z
    constructor
    · rintro ⟨hz, hzS⟩
      have ht := hKt hz
      exact ⟨hz, e.symm z, ⟨by simpa [totalChartInverse_eq e ht] using hzS, e.map_target ht⟩,
        e.right_inv ht⟩
    · rintro ⟨hz, x, ⟨hxS, hxe⟩, rfl⟩
      exact ⟨hz, by simpa [totalChartInverse_eq e (e.map_source hxe), e.left_inv hxe] using hxS⟩
  have hρI : Integrable ρ :=
    hρ.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ by
        by_contra h
        exact hz (hρK z h))
  rw [chartDensityMeasure, Measure.map_apply (measurable_totalChartInverse e) hS,
    withDensity_apply _ ((measurable_totalChartInverse e) hS), Measure.restrict_restrict
      ((measurable_totalChartInverse e) hS), inter_comm, heq, inter_comm]
  change (∫⁻ z in T ∩ K, ENNReal.ofReal (ρ z)) = ENNReal.ofReal (∫ z in T, ρ z)
  rw [← ofReal_integral_eq_lintegral_ofReal (hρI.integrableOn) (Eventually.of_forall hρ₀),
    ← setIntegral_indicator hK.measurableSet]
  congr 1
  exact setIntegral_congr_fun hT fun z _ ↦ by
    by_cases hz : z ∈ K <;> simp [hz, hρK]

lemma chartDensityMeasure_smooth (e : OpenPartialHomeomorph M ℂ)
    (he : e ∈ atlas ℂ M) {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target)
    {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ z, 0 ≤ ρ z)
    (hρK : ∀ z ∉ K, ρ z = 0) (f : OpenPartialHomeomorph M ℂ) (hf : f ∈ atlas ℂ M) :
    ∃ σ : ℂ → ℝ, ContDiffOn ℝ ∞ σ f.target ∧ IntegrableOn σ f.target ∧
      ∀ S : Set M, MeasurableSet S → S ⊆ f.source →
        (chartDensityMeasure e K ρ).real S = ∫ z in f '' S, σ z := by
  classical
  let g := f.symm.trans e
  have hg : ContDiffOn ℂ ω g g.source := chartTransition_contDiff he hf
  have hsrc : g.source = f.target ∩ f.symm ⁻¹' e.source := OpenPartialHomeomorph.trans_source _ _
  have hg' (z : ℂ) (hz : z ∈ g.source) : HasDerivAt g (deriv g z) z :=
    ((hg.differentiableOn (by simp) z hz).differentiableAt (g.open_source.mem_nhds hz)).hasDerivAt
  let d : ℂ → ℝ := fun z ↦ Complex.normSq (deriv g z) * ρ (g z)
  let σ : ℂ → ℝ := g.source.indicator d
  have hd : ContDiffOn ℝ ∞ d g.source := by
    have hh : ContDiffOn ℂ ∞ (deriv g) g.source := by
      exact hg.deriv_of_isOpen g.open_source (by simp)
    exact ((contDiff_normSq.contDiffOn.comp (hh.restrict_scalars ℝ) (mapsTo_univ _ _)).mul
      (hρ.contDiffOn.comp ((hg.of_le (by simp)).restrict_scalars ℝ)
        (mapsTo_univ _ _)))
  have hL : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.symm.continuousOn.mono hKt)).isClosed
  have hσcont : ContDiffOn ℝ ∞ σ f.target := by
    intro z hz
    by_cases hzg : z ∈ g.source
    · have hlocal : σ =ᶠ[𝓝 z] d := by
        filter_upwards [g.open_source.mem_nhds hzg] with w hw
        exact indicator_of_mem hw _
      exact (((hd z hzg).contDiffAt (g.open_source.mem_nhds hzg)).congr_of_eventuallyEq hlocal).contDiffWithinAt
    · have hzL : f.symm z ∉ e.symm '' K := by
        rintro ⟨a, ha, haeq⟩
        apply hzg
        rw [hsrc]
        refine ⟨hz, ?_⟩
        change f.symm z ∈ e.source
        rw [← haeq]
        exact e.map_target (hKt ha)
      have hlocal : σ =ᶠ[𝓝 z] (fun _ ↦ 0) := by
        filter_upwards [(f.continuousAt_symm hz).preimage_mem_nhds (hL.isOpen_compl.mem_nhds hzL)] with w hw
        by_cases hwg : w ∈ g.source
        · rw [show σ w = d w from indicator_of_mem hwg _]
          have hwg' : f.symm w ∈ e.source := (hsrc ▸ hwg).2
          have hn : g w ∉ K := by
            intro hh
            exact hw ⟨g w, hh, e.left_inv hwg'⟩
          simp [d, hρK _ hn]
        · exact indicator_of_notMem hwg _
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hlocal).contDiffWithinAt
  have hρI : Integrable ρ :=
    hρ.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ by
        by_contra h
        exact hz (hρK z h))
  have hderiv {T : Set ℂ} (hTg : T ⊆ g.source) (z : ℂ) (hz : z ∈ T) :
      HasFDerivWithinAt g (fderiv ℝ g z) T z :=
    ((hg' z (hTg hz)).hasFDerivAt.restrictScalars ℝ).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hdet (z : ℂ) (hz : z ∈ g.source) : |(fderiv ℝ g z).det| = Complex.normSq (deriv g z) := by
    rw [complex_det_real_fderiv (hg' z hz), abs_of_nonneg (Complex.normSq_nonneg _)]
  have hdI : IntegrableOn d g.source := by
    have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      g.open_source.measurableSet (hderiv Subset.rfl) g.injOn ρ).mp hρI.integrableOn
    refine h.congr ?_
    filter_upwards [ae_restrict_mem g.open_source.measurableSet] with z hz
    simp [d, hdet z hz, smul_eq_mul]
  refine ⟨σ, hσcont, ?_, ?_⟩
  · have hσI : Integrable σ := by
      change Integrable (g.source.indicator d)
      rw [integrable_indicator_iff g.open_source.measurableSet]
      exact hdI
    exact hσI.integrableOn
  intro S hS hSf
  let T := f '' S
  have hT : MeasurableSet T := measurable_chart_image f hS hSf
  have hTg : g '' (T ∩ g.source) = e '' (S ∩ e.source) := by
    ext a
    constructor
    · rintro ⟨_, ⟨⟨x, hxS, rfl⟩, hxg⟩, rfl⟩
      have hxf := hSf hxS
      have hxe : x ∈ e.source := by
        have hmem : f.symm (f x) ∈ e.source := (hsrc ▸ hxg).2
        rwa [f.left_inv hxf] at hmem
      exact ⟨x, ⟨hxS, hxe⟩, by simp [g, f.left_inv hxf]⟩
    · rintro ⟨x, ⟨hxS, hxe⟩, rfl⟩
      have hxf := hSf hxS
      refine ⟨f x, ⟨mem_image_of_mem _ hxS, ?_⟩, by simp [g, f.left_inv hxf]⟩
      rw [hsrc]
      refine ⟨f.map_source hxf, ?_⟩
      change f.symm (f x) ∈ e.source
      rwa [f.left_inv hxf]
  rw [measureReal_def, chartDensityMeasure_apply e hK hKt hρ.continuous hρ₀ hρK hS,
    ENNReal.toReal_ofReal (integral_nonneg hρ₀), ← hTg]
  change (∫ z in g '' (T ∩ g.source), ρ z) = ∫ z in T, g.source.indicator d z
  rw [setIntegral_indicator g.open_source.measurableSet]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    (hT.inter g.open_source.measurableSet) (hderiv inter_subset_right)
    (g.injOn.mono inter_subset_right)]
  exact setIntegral_congr_fun (hT.inter g.open_source.measurableSet) fun z hz ↦ by
    simp [d, hdet z hz.2, smul_eq_mul]

open scoped Convolution in
lemma chartMollifier_bind_density (e : OpenPartialHomeomorph M ℂ) {K : Set ℂ}
    (hK : IsCompact K) {s : ℝ} (hs : 0 < s) (η : Measure ℂ) [IsFiniteMeasure η]
    (hball : ∀ᵐ w ∂η, Metric.closedBall w s ⊆ K) :
    ∃ ρ : ℂ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ z, 0 ≤ ρ z) ∧ (∀ z ∉ K, ρ z = 0) ∧
      (η.bind fun w ↦ chartMollifier e K w s) = chartDensityMeasure e K ρ := by
  let d : ℂ → ℝ := fun z ↦ radialDensity mollifierProfile s z / mollifierMass
  let ρ : ℂ → ℝ := fun z ↦ ∫ w, d (z - w) ∂η
  have hd : ContDiff ℝ ∞ d := (contDiff_radialDensity mollifierProfile_smooth s).div_const _
  have hds : HasCompactSupport d := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 s)
    intro z hz
    by_contra hn
    have hn' : s < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hn
    exact hz (by simp [d, radialDensity_eq_zero_of_lt_norm hs hn'])
  have hd₀ (z : ℂ) : 0 ≤ d z := div_nonneg (radialDensity_nonneg s z) mollifierMass_pos.le
  have hρ : ContDiff ℝ ∞ ρ := by
    have h := hds.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (μ := η) (locallyIntegrable_const (1 : ℝ)) hd
    convert h using 1
    funext z
    simp [ρ, MeasureTheory.convolution_def]
  have hρ₀ (z : ℂ) : 0 ≤ ρ z := integral_nonneg fun w ↦ hd₀ (z - w)
  have hρz (z : ℂ) (hz : z ∉ K) : ρ z = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hball] with w hw
    have hn : s < ‖z - w‖ := by
      apply lt_of_not_ge
      intro h
      exact hz (hw (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using h)))
    simp [d, radialDensity_eq_zero_of_lt_norm hs hn]
  obtain ⟨C, hC⟩ := hd.continuous.norm.bddAbove_range_of_hasCompactSupport hds.norm
  have hdI (z : ℂ) : Integrable (fun w ↦ d (z - w)) η :=
    Integrable.of_bound ((hd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      C (Eventually.of_forall fun w ↦ hC ⟨z - w, rfl⟩)
  refine ⟨ρ, hρ, hρ₀, hρz, ?_⟩
  ext S hS
  let T := totalChartInverse e ⁻¹' S
  have hT : MeasurableSet T := measurable_totalChartInverse e hS
  let d' : ℂ → ℂ → ℝ≥0∞ := fun w z ↦ ENNReal.ofReal (d (z - w))
  have hmeas : Measurable (Function.uncurry d') :=
    ENNReal.continuous_ofReal.measurable.comp
      (hd.continuous.comp (continuous_snd.sub continuous_fst)).measurable
  have hm (w : ℂ) :
      chartMollifier e K w s S = ∫⁻ z in T ∩ K, d' w z := by
    rw [chartMollifier, Measure.map_apply (measurable_totalChartInverse e) hS,
      withDensity_apply _ hT, Measure.restrict_restrict hT]
  rw [Measure.bind_apply hS (measurable_chartMollifier e hK s).aemeasurable]
  simp_rw [hm, lintegral_lintegral_swap hmeas.aemeasurable]
  rw [chartDensityMeasure, Measure.map_apply (measurable_totalChartInverse e) hS,
    withDensity_apply _ hT, Measure.restrict_restrict hT]
  apply lintegral_congr
  intro z
  exact (ofReal_integral_eq_lintegral_ofReal (hdI z)
    (Eventually.of_forall fun w ↦ hd₀ (z - w))).symm

lemma bind_chartMollifier_comp (e : OpenPartialHomeomorph M ℂ) {K : Set ℂ}
    (hK : IsCompact K) (s : ℝ) (η : Measure M) {w : M → ℂ} (hw : Measurable w) :
    (η.bind fun x ↦ chartMollifier e K (w x) s) =
      ((Measure.map w η).bind fun z ↦ chartMollifier e K z s) := by
  ext S hS
  have hm := measurable_chartMollifier e hK s
  have hc : Measurable (fun x ↦ chartMollifier e K (w x) s) := hm.comp hw
  rw [Measure.bind_apply hS hc.aemeasurable, Measure.bind_apply hS hm.aemeasurable]
  exact (lintegral_map ((Measure.measurable_coe hS).comp hm) hw).symm


lemma exists_measurable_cover_choice {ι : Type*} [Countable ι] {U : ι → Set M}
    (hU : ∀ i, MeasurableSet (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ j : M → ι, (∀ x, x ∈ U (j x)) ∧ (∀ i, MeasurableSet {x | j x = i}) := by
  classical
  obtain ⟨c, hc⟩ := exists_injective_nat ι
  let p (x : M) (n : ℕ) := ∃ i, c i = n ∧ x ∈ U i
  have hp (x : M) : ∃ n, p x n := by
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨c i, i, rfl, hi⟩
  have hm (n : ℕ) : MeasurableSet {x | p x n} := by
    rw [show {x | p x n} = ⋃ i : {i // c i = n}, U i by
      ext x
      simp [p]
]
    exact MeasurableSet.iUnion fun i ↦ hU i
  choose j hj hjU using fun x ↦ Nat.find_spec (hp x)
  refine ⟨j, hjU, fun i ↦ ?_⟩
  have hfi : Measurable (fun x ↦ Nat.find (hp x)) := measurable_find hp hm
  convert hfi (measurableSet_singleton (c i)) using 1
  ext x
  change j x = i ↔ Nat.find (hp x) = c i
  rw [← hj x]
  exact hc.eq_iff.symm

lemma measurable_of_cover_choice {ι : Type*} [Countable ι] {α : Type*} [MeasurableSpace α]
    {j : M → ι} (hj : ∀ i, MeasurableSet {x | j x = i}) {f : ι → M → α}
    (hf : ∀ i, Measurable (f i)) : Measurable (fun x ↦ f (j x) x) := by
  intro S hS
  have heq : (fun x ↦ f (j x) x) ⁻¹' S =
      ⋃ i, {x | j x = i} ∩ f i ⁻¹' S := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h ↦ ⟨j x, rfl, h⟩, fun ⟨i, hi, h⟩ ↦ hi.symm ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (hj i).inter (hf i hS)

lemma bind_sum_cover_choice {ι : Type*} [Fintype ι] {j : M → ι}
    (hj : ∀ i, MeasurableSet {x | j x = i}) {κ : ι → M → Measure M}
    (hκ : ∀ i, Measurable (κ i)) (μ : Measure M) :
    (μ.bind fun x ↦ κ (j x) x) =
      ∑ i, (μ.restrict {x | j x = i}).bind (κ i) := by
  classical
  let A (i : ι) : Set M := {x | j x = i}
  have hA : ⋃ i, A i = univ := by
    ext x
    simp [A]
  have hdis : Pairwise (fun i l ↦ Disjoint (A i) (A l)) := fun i l hil ↦
    disjoint_left.mpr fun x (hi : j x = i) (hl : j x = l) ↦ hil (hi.symm.trans hl)
  have hsum : Measure.sum (fun i ↦ μ.restrict (A i)) = μ := by
    rw [← Measure.restrict_iUnion hdis hj, hA, Measure.restrict_univ]
  conv_lhs => rw [← hsum]
  rw [Measure.bind_sum _ _ (measurable_of_cover_choice hj hκ).aemeasurable, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ Measure.bind_congr_right ?_
  filter_upwards [ae_restrict_mem (hj i)] with x hx
  change j x = i at hx
  rw [hx]

set_option maxHeartbeats 1000000 in
lemma smooth_recovery (Λ : SignedMeasure M) (hΛ : IsDifferentiableTwoForm Λ)
    (hmass : Λ univ = 1) (G : M → M → EReal) (hG : IsGreenFunction Λ G)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y)
    (μ : ProbabilityMeasure M) :
    ∃ μs : ℕ → ProbabilityMeasure M, (∀ n, SmoothProbability (μs n)) ∧
      Tendsto μs atTop (𝓝 μ) ∧
      Tendsto (fun n ↦ kernelIntegral (shiftedKernel G b) (μs n) (μs n)) atTop
        (𝓝 (kernelIntegral (shiftedKernel G b) μ μ)) := by
  classical
  obtain ⟨A, U, r, hr, hU, hKt, hB, hcov⟩ := exists_finite_mollification_cover (M := M)
  let e (i : ↥A) := chartAt ℂ (i : M)
  let K (i : ↥A) := Metric.closedBall (e i (i : M)) (2 * r i)
  have he (i : ↥A) : e i ∈ atlas ℂ M := chart_mem_atlas ℂ (i : M)
  have hK (i : ↥A) : IsCompact (K i) := isCompact_closedBall _ _
  have hKtarget (i : ↥A) : K i ⊆ (e i).target := hKt i
  obtain ⟨j, hj, hjm⟩ := exists_measurable_cover_choice (U := fun i : ↥A ↦ U i)
    (fun i ↦ (hU i).1.measurableSet) (fun x ↦ by
      obtain ⟨i, hi, hx⟩ := hcov x
      exact ⟨⟨i, hi⟩, hx⟩)
  let s (n : ℕ) (i : ↥A) : ℝ := r i / ((n : ℝ) + 1)
  have hs (n : ℕ) (i : ↥A) : 0 < s n i := div_pos (hr i) (by positivity)
  have hsr (n : ℕ) (i : ↥A) : s n i ≤ r i :=
    div_le_self (hr i).le (by simp)
  have hs0 (i : ↥A) : Tendsto (fun n ↦ s n i) atTop (𝓝 0) := by
    simpa [s, Function.comp_def, Nat.cast_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (r i)).comp (tendsto_add_atTop_nat 1)
  have hball (n : ℕ) (i : ↥A) (x : M) (hx : x ∈ U i) :
      Metric.closedBall (e i x) (s n i) ⊆ K i :=
    (Metric.closedBall_subset_closedBall (hsr n i)).trans (hB i x hx)
  let w (i : ↥A) : M → ℂ := (e i).source.piecewise (e i) (fun _ ↦ 0)
  have hw (i : ↥A) : Measurable (w i) :=
    (e i).continuousOn.measurable_piecewise continuousOn_const (e i).open_source.measurableSet
  have hweq (i : ↥A) (x : M) (hx : x ∈ U i) : w i x = e i x :=
    piecewise_eq_of_mem _ _ _ ((hU i).2 hx)
  let κi (n : ℕ) (i : ↥A) (x : M) := chartMollifier (e i) (K i) (w i x) (s n i)
  have hκi (n : ℕ) (i : ↥A) : Measurable (κi n i) :=
    (measurable_chartMollifier (e i) (hK i) (s n i)).comp (hw i)
  let κ (n : ℕ) (x : M) := κi n (j x) x
  have hκ (n : ℕ) : Measurable (κ n) := measurable_of_cover_choice hjm (hκi n)
  have hκprob (n : ℕ) (x : M) : IsProbabilityMeasure (κ n x) := by
    change IsProbabilityMeasure (chartMollifier (e (j x)) (K (j x)) (w (j x) x) (s n (j x)))
    rw [hweq _ _ (hj x)]
    exact chartMollifier_isProbability _ (hK _) (hKtarget _) _ (hs _ _) (hball _ _ _ (hj x))
  let μs (n : ℕ) := regularizedProbability μ (κ n) (hκ n) (hκprob n)
  have hμs (n : ℕ) : SmoothProbability (μs n) := by
    intro f hf
    let η (i : ↥A) := (μ : Measure M).restrict {x | j x = i}
    have hηball (i : ↥A) : ∀ᵐ z ∂(η i).map (w i),
        Metric.closedBall z (s n i) ⊆ K i := by
      have hmeas : MeasurableSet (e i '' U i) :=
        measurable_chart_image (e i) (hU i).1.measurableSet (hU i).2
      have hmem : ∀ᵐ z ∂(η i).map (w i), z ∈ e i '' U i := by
        apply (ae_map_iff (hw i).aemeasurable hmeas).mpr
        filter_upwards [ae_restrict_mem (μ := (μ : Measure M)) (hjm i)] with x hx
        change j x = i at hx
        have hxi : x ∈ U i := hx ▸ hj x
        rw [hweq i x hxi]
        exact mem_image_of_mem _ hxi
      exact hmem.mono fun z ⟨x, hx, hz⟩ ↦ hz ▸ hball n i x hx
    have hρ' (i : ↥A) := chartMollifier_bind_density (e i) (hK i)
      (hs n i) ((η i).map (w i)) (hηball i)
    choose ρ hρ hρ₀ hρK hρeq using hρ'
    have hdecomp : (μs n : Measure M) = ∑ i, chartDensityMeasure (e i) (K i) (ρ i) := by
      change (μ : Measure M).bind (fun x ↦ κi n (j x) x) = _
      rw [bind_sum_cover_choice hjm (hκi n)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (bind_chartMollifier_comp (e i) (hK i) (s n i) (η i) (hw i)).trans (hρeq i)
    have hex (i : ↥A) := chartDensityMeasure_smooth (e i) (he i) (hK i) (hKtarget i)
      (hρ i) (hρ₀ i) (hρK i) f hf
    choose σ hσ hσI hσeq using hex
    refine ⟨fun z ↦ ∑ i, σ i z, ContDiffOn.sum (fun i _ ↦ hσ i),
      integrable_finsetSum _ (fun i _ ↦ hσI i), ?_⟩
    intro S hS hSf
    rw [hdecomp, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum, integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ ↦ hσeq i S hS hSf
    · exact fun i _ ↦ (hσI i).mono_set (image_subset_iff.mpr fun _ hx ↦ f.map_source (hSf hx))
    · intro i _
      rw [chartDensityMeasure_apply (e i) (hK i) (hKtarget i)
        (hρ i).continuous (hρ₀ i) (hρK i) hS]
      exact ENNReal.ofReal_ne_top
  have hl : Tendsto μs atTop (𝓝 μ) := by
    refine regularizedProbability_tendsto μ κ hκ hκprob fun x f ↦ ?_
    refine lintegral_tendsto_of_concentration (fun n ↦ hκprob n x) x (fun V hV hx ↦ ?_) f
    have hsrc := (hU (j x)).2 (hj x)
    have h := chartMollifier_concentrates_as_scale_tendsto_zero (e (j x))
      (hK _).measurableSet (hKtarget _) (e (j x) x) ((e (j x)).map_source hsrc)
      (fun n ↦ hs n (j x)) (hs0 (j x)) V hV (by rwa [(e (j x)).left_inv hsrc])
    simpa only [κ, κi, hweq _ _ (hj x)] using h
  have hΛ' (i : ↥A) := hΛ (e i) (he i)
  choose ρ hρ hρI hρeq using hΛ'
  have hC' (i : ↥A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K i, ρ i z ≤ C := by
    obtain ⟨C, hC⟩ := (hK i).bddAbove_image ((hρ i).continuousOn.mono (hKtarget i))
    exact ⟨max 0 C, le_max_left _ _, fun z hz ↦ (hC ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩
  choose C hC hρC using hC'
  let E (n : ℕ) (i : ↥A) := ENNReal.ofReal ((C i * Real.pi / 2) * (s n i)^2 / mollifierMass)
  let ε (n : ℕ) := ∑ i, E n i
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    have hE (i : ↥A) : Tendsto (fun n ↦ E n i) atTop (𝓝 0) := by
      have h := ((hs0 i).pow 2).const_mul (C i * Real.pi / 2)
      have h' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h.div_const mollifierMass)
      simpa [E, Function.comp_def] using h'
    simpa [ε] using tendsto_finsetSum Finset.univ (fun i _ ↦ hE i)
  let k := shiftedKernel G b
  have hk : Continuous k := continuous_shiftedKernel hG b
  have hsym (p : M × M) : k p.swap = k p := by
    simp only [k, shiftedKernel, Prod.fst_swap, Prod.snd_swap, hG.symmetric p.2 p.1]
  have hε₂ : Tendsto (fun n ↦ ε n + ε n) atTop (𝓝 0) := by simpa using hε₀.add hε₀
  refine ⟨μs, hμs, hl, kernelIntegral_tendsto_of_upper hk hl hε₂ ?_⟩
  intro n
  refine kernelIntegral_regularized_le hk.measurable hsym μ (hκ n) (hκprob n) (ε n) fun x y ↦ ?_
  let i := j x
  have hx : x ∈ U i := hj x
  change (∫⁻ x', k (x', y) ∂κi n i x) ≤ k (x, y) + ε n
  simp only [κi, hweq i x hx]
  have h := chartMollifier_kernel_le hG (he i) (hK i) (hKtarget i) (hρI i) (hC i) (hρC i)
    (hρeq i) b hbound y (e i x) (hs n i) (hball n i x hx)
  rw [(e i).left_inv ((hU i).2 hx)] at h
  simp_rw [show ∀ z : M, k (z, y) = k (y, z) from fun z ↦ hsym (y, z)]
  exact h.trans (add_le_add_right (Finset.single_le_sum (fun k _ ↦ show 0 ≤ E n k from zero_le)
    (Finset.mem_univ i)) _)

lemma chart_preimage_image (e : OpenPartialHomeomorph M ℂ) {T : Set ℂ} :
    e '' (e.source ∩ e ⁻¹' T) = T ∩ e.target := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hT⟩, rfl⟩
    exact ⟨hT, e.map_source hy⟩
  · intro hz
    exact ⟨e.symm z, ⟨e.map_target hz.2, by simpa [mem_preimage, e.right_inv hz.2] using hz.1⟩,
      e.right_inv hz.2⟩

lemma chart_density_nonneg_ae (μ : ProbabilityMeasure M) (e : OpenPartialHomeomorph M ℂ)
    {ρ : ℂ → ℝ} (hρI : IntegrableOn ρ e.target)
    (hρeq : ∀ S : Set M, MeasurableSet S → S ⊆ e.source →
      (μ : Measure M).real S = ∫ z in e '' S, ρ z) :
    ∀ᵐ z ∂volume.restrict e.target, 0 ≤ ρ z := by
  apply ae_nonneg_of_forall_setIntegral_nonneg hρI
  intro T hT _
  rw [Measure.restrict_restrict hT, ← chart_preimage_image e, ← hρeq _ (measurable_chart_preimage e hT)
    inter_subset_left]
  exact ENNReal.toReal_nonneg

lemma chart_restrict_eq_density (μ : ProbabilityMeasure M) (e : OpenPartialHomeomorph M ℂ)
    {ρ : ℂ → ℝ} (hρI : IntegrableOn ρ e.target)
    (hρeq : ∀ S : Set M, MeasurableSet S → S ⊆ e.source →
      (μ : Measure M).real S = ∫ z in e '' S, ρ z) {K : Set ℂ}
    (hK : MeasurableSet K) (hKt : K ⊆ e.target) :
    (μ : Measure M).restrict (e.source ∩ e ⁻¹' K) = chartDensityMeasure e K ρ := by
  classical
  ext T hT
  let U := e.source ∩ e ⁻¹' K
  have hU : MeasurableSet U := measurable_chart_preimage e hK
  have hTU : MeasurableSet (e '' (T ∩ U)) :=
    measurable_chart_image e (hT.inter hU) (inter_subset_right.trans inter_subset_left)
  have hset : totalChartInverse e ⁻¹' T ∩ K = e '' (T ∩ U) := by
    ext z
    constructor
    · intro hz
      have ht := hKt hz.2
      have hy : e.symm z ∈ T := by
        simpa only [mem_preimage, totalChartInverse_eq e ht] using hz.1
      exact ⟨e.symm z, ⟨hy, e.map_target ht, by simpa [mem_preimage, e.right_inv ht] using hz.2⟩,
        e.right_inv ht⟩
    · rintro ⟨y, ⟨hyT, hy, hyK⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, totalChartInverse_eq e (e.map_source hy), e.left_inv hy]
        using hyT, hyK⟩
  have hTUtarget : e '' (T ∩ U) ⊆ e.target :=
    (image_mono (inter_subset_right.trans inter_subset_left)).trans e.mapsTo.image_subset
  rw [Measure.restrict_apply hT, chartDensityMeasure, Measure.map_apply (measurable_totalChartInverse e) hT,
    withDensity_apply _ ((measurable_totalChartInverse e) hT), Measure.restrict_restrict
      ((measurable_totalChartInverse e) hT), hset]
  change (μ : Measure M) (T ∩ U) = ∫⁻ z in e '' (T ∩ U), ENNReal.ofReal (ρ z)
  rw [← ofReal_integral_eq_lintegral_ofReal (hρI.mono_set hTUtarget)
    (ae_mono (Measure.restrict_mono hTUtarget le_rfl) (chart_density_nonneg_ae μ e hρI hρeq)),
    ← hρeq _ (hT.inter hU) (inter_subset_right.trans inter_subset_left), measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma smoothProbability_noAtoms (μ : ProbabilityMeasure M) (hμ : SmoothProbability μ) :
    NullSingletonClass (μ : Measure M) := by
  constructor
  intro y
  let e := chartAt ℂ y
  obtain ⟨ρ, _, _, hρ⟩ := hμ e (chart_mem_atlas ℂ y)
  have hy : {y} ⊆ e.source := singleton_subset_iff.mpr (mem_chart_source ℂ y)
  have h := hρ {y} (measurableSet_singleton y) hy
  rw [image_singleton, MeasureTheory.integral_singleton] at h
  have hzero : ((μ : Measure M) {y}).toReal = 0 := by
    simpa [measureReal_def] using h
  exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top _ _)

lemma integrable_smooth_green_row {Λ : SignedMeasure M} {G : M → M → EReal}
    (hG : IsGreenFunction Λ G) (μ : ProbabilityMeasure M) (hμ : SmoothProbability μ) (x : M) :
    Integrable (fun y ↦ (G x y).toReal) (μ : Measure M) := by
  obtain ⟨A, U, r, hr, hU, hKt, hB, hcov⟩ := exists_finite_mollification_cover (M := M)
  let f : M → ℝ := fun y ↦ (G x y).toReal
  have hf : Measurable f := (hG.continuous.comp (continuous_const.prodMk continuous_id)).measurable.ereal_toReal
  have hcover : (⋃ a ∈ A, U a) = univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨a, ha, hy⟩ := hcov y
    exact ⟨a, ha, hy⟩
  suffices IntegrableOn f (⋃ a ∈ A, U a) (μ : Measure M) by
    rwa [hcover, integrableOn_univ] at this
  apply integrableOn_finset_iUnion.mpr
  intro a ha
  let e := chartAt ℂ a
  let K := Metric.closedBall (e a) (2 * r a)
  have hK : IsCompact K := isCompact_closedBall _ _
  have htarget : K ⊆ e.target := hKt a
  have he := chart_mem_atlas ℂ a
  obtain ⟨ρ, hρ, hρI, hρeq⟩ := hμ e he
  have hsub : U a ⊆ e.source ∩ e ⁻¹' K := by
    intro y hy
    exact ⟨(hU a).2 hy, hB a y hy (Metric.mem_closedBall_self (hr a).le)⟩
  refine IntegrableOn.mono_set ?_ hsub
  rw [IntegrableOn, chart_restrict_eq_density μ e hρI hρeq hK.measurableSet htarget,
    chartDensityMeasure, integrable_map_measure hf.aestronglyMeasurable
      (measurable_totalChartInverse e).aemeasurable]
  have hden : AEMeasurable (ENNReal.ofReal ∘ ρ) (volume.restrict K) :=
    (hρI.mono_set htarget).aemeasurable.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul₀' hden
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hρn := ae_mono (Measure.restrict_mono htarget le_rfl) (chart_density_nonneg_ae μ e hρI hρeq)
  have hreal : IntegrableOn (fun z ↦ (G x (e.symm z)).toReal) K := hG.locallyIntegrable x e he K hK htarget
  obtain ⟨C, hC⟩ := hK.bddAbove_image ((hρ.continuousOn.mono htarget).norm)
  refine (hreal.bdd_mul (hρI.mono_set htarget).aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ hC ⟨z, hz, rfl⟩)).congr ?_
  filter_upwards [hρn, ae_restrict_mem hK.measurableSet] with z hz hzk
  simp only [ENNReal.toReal_ofReal hz, smul_eq_mul, Function.comp_apply,
    totalChartInverse_eq e (htarget hzk), f]

lemma integrable_smooth_shifted_row {Λ : SignedMeasure M} {G : M → M → EReal}
    (hG : IsGreenFunction Λ G) (μ : ProbabilityMeasure M) (hμ : SmoothProbability μ)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y) (x : M) :
    Integrable (fun y ↦ (shiftedKernel G b (x, y)).toReal) (μ : Measure M) ∧
    (∫⁻ y, shiftedKernel G b (x, y) ∂(μ : Measure M)) =
      ENNReal.ofReal ((∫ y, (G x y).toReal ∂(μ : Measure M)) + b) := by
  letI := smoothProbability_noAtoms μ hμ
  have hEq (y : M) (hy : y ≠ x) :
      ((G x y).toReal : EReal) = G x y :=
    EReal.coe_toReal (hG.finiteOffDiagonal x y hy.symm).ne
      ((EReal.bot_lt_coe (-b)).trans_le (hbound x y)).ne'
  have hnon (y : M) (hy : y ≠ x) : 0 ≤ (G x y).toReal + b := by
    have h := hbound x y
    rw [← hEq y hy, EReal.coe_le_coe_iff] at h
    linarith
  have hk (y : M) (hy : y ≠ x) :
      shiftedKernel G b (x, y) = ENNReal.ofReal ((G x y).toReal + b) := by
    rw [shiftedKernel]
    change (G x y + (b : EReal)).toENNReal = _
    rw [← hEq y hy, ← EReal.coe_add, EReal.real_coe_toENNReal]
    rfl
  have hae : ∀ᵐ y ∂(μ : Measure M), y ≠ x := by
    rw [ae_iff]
    simp
  have hreal := integrable_smooth_green_row hG μ hμ x
  have hi : Integrable (fun y ↦ (G x y).toReal + b) (μ : Measure M) :=
    hreal.add (integrable_const b)
  refine ⟨hi.congr (hae.mono fun y hy ↦ by
    change (G x y).toReal + b = (shiftedKernel G b (x, y)).toReal
    rw [hk y hy, ENNReal.toReal_ofReal (hnon y hy)]), ?_⟩
  rw [lintegral_congr_ae (hae.mono hk), ← ofReal_integral_eq_lintegral_ofReal hi (hae.mono hnon),
    integral_add hreal (integrable_const b)]
  simp

lemma shiftedKernel_toReal_bound {Λ : SignedMeasure M} {G : M → M → EReal}
    (hG : IsGreenFunction Λ G) (b : ℝ) (hb : 0 ≤ b)
    (hlower : ∀ x y, (-b : ℝ) ≤ G x y) (x y : M) :
    ‖(G x y).toReal‖ ≤ (shiftedKernel G b (x, y)).toReal + b := by
  by_cases heq : x = y
  · subst y
    have h := hG.diagonal x
    simp [shiftedKernel, h, EReal.top_add_coe, hb]
  have hcoe : ((G x y).toReal : EReal) = G x y :=
    EReal.coe_toReal (hG.finiteOffDiagonal x y heq).ne
      ((EReal.bot_lt_coe (-b)).trans_le (hlower x y)).ne'
  have hle := hlower x y
  rw [← hcoe, EReal.coe_le_coe_iff] at hle
  have hk : (shiftedKernel G b (x, y)).toReal = (G x y).toReal + b := by
    change ((G x y + (b : EReal)).toENNReal).toReal = _
    rw [← hcoe, ← EReal.coe_add, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal (by linarith), EReal.toReal_coe]
  rw [hk, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma exists_integrable_green_prod_nhds {Λ : SignedMeasure M} {G : M → M → EReal}
    (hΛ : IsDifferentiableTwoForm Λ) (hG : IsGreenFunction Λ G)
    (μ : ProbabilityMeasure M) (hμ : SmoothProbability μ)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y)
    (e : OpenPartialHomeomorph M ℂ) (he : e ∈ atlas ℂ M) (w : ℂ) (hw : w ∈ e.target) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall w R ⊆ e.target ∧
      Integrable (fun p : ℂ × M ↦ (G p.2 (totalChartInverse e p.1)).toReal)
        ((volume.restrict (Metric.closedBall w R)).prod (μ : Measure M)) := by
  obtain ⟨R, hR, hRt⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hw)
  let s := R / 2
  have hs : 0 < s := half_pos hR
  let K := Metric.closedBall w s
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKt : K ⊆ e.target := (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRt
  obtain ⟨ρ, hρ, hρI, hρeq⟩ := hΛ e he
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove_image (hρ.continuousOn.mono hKt)
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have hρC (z : ℂ) (hz : z ∈ K) : ρ z ≤ C := (hC₀ ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  let k := shiftedKernel G b
  have hk : Measurable k := (continuous_shiftedKernel hG b).measurable
  let d : ℂ → ℝ := fun z ↦ radialDensity mollifierProfile s (z - w) / mollifierMass
  have hd : Continuous d := (continuous_radialDensity_translate s w).div_const _
  have hdw : 0 < d w := by
    simpa [d, sub_self] using div_pos (radialDensity_pos_center hs) mollifierMass_pos
  let B : ℝ := d w / 2
  have hB : 0 < B := half_pos hdw
  obtain ⟨r, hr, hrd⟩ := Metric.mem_nhds_iff.mp (hd.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds (half_lt_self hdw)))
  let R' := min s (r / 2)
  let K' := Metric.closedBall w R'
  have hR' : 0 < R' := lt_min hs (half_pos hr)
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hK'K : K' ⊆ K := Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hK'd (z : ℂ) (hz : z ∈ K') : B ≤ d z :=
    (hrd ((Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr))) hz)).le
  let F : ℂ × M → ℝ≥0∞ := fun p ↦ k (p.2, totalChartInverse e p.1)
  have hF : Measurable F := hk.comp (measurable_snd.prodMk
    ((measurable_totalChartInverse e).comp measurable_fst))
  have hweighted : (∫⁻ p, ENNReal.ofReal (d p.1) * F p ∂(volume.restrict K).prod (μ : Measure M)) < ⊤ := by
    have h : Measurable (fun p : ℂ × M ↦ ENNReal.ofReal (d p.1) * F p) :=
      (hd.measurable.comp measurable_fst).ennreal_ofReal.mul hF
    rw [lintegral_prod _ h.aemeasurable, lintegral_lintegral_swap (f := fun z x ↦ ENNReal.ofReal (d z) * F (z, x)) h.aemeasurable]
    have hsym (x : M) : k (x, e.symm w) = k (e.symm w, x) :=
      congrArg (fun a : EReal ↦ (a + (b : EReal)).toENNReal) (hG.symmetric x (e.symm w))
    calc
      _ ≤ ∫⁻ x : M, k (e.symm w, x) +
          ENNReal.ofReal ((C * Real.pi / 2) * s^2 / mollifierMass) ∂(μ : Measure M) := by
        apply lintegral_mono
        intro x
        change (∫⁻ z in K, ENNReal.ofReal (d z) * F (z,x)) ≤
          k (e.symm w, x) + _
        rw [← hsym x]
        have hx := chartMollifier_kernel_le hG he hK hKt hρI hC hρC hρeq b hbound x w hs
          (Subset.rfl : Metric.closedBall w s ⊆ K)
        have hrow : Measurable (fun y ↦ shiftedKernel G b (x,y)) :=
          hk.comp (measurable_const.prodMk measurable_id)
        rw [chartMollifier_lintegral e hK.measurableSet hKt w s hrow] at hx
        refine le_of_eq_of_le (lintegral_congr_ae ?_) hx
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        simp only [F, totalChartInverse_eq e (hKt hz), d, k]
      _ < ⊤ := by
        rw [lintegral_add_right _ measurable_const,
          (integrable_smooth_shifted_row hG μ hμ b hb hbound (e.symm w)).2,
          lintegral_const]
        simp
  have hFfin : (∫⁻ p, F p ∂(volume.restrict K').prod (μ : Measure M)) < ⊤ := by
    have hM := Measure.prod_mono (Measure.restrict_mono hK'K (μ := volume) le_rfl)
      (le_rfl : (μ : Measure M) ≤ μ)
    have hineq : (∫⁻ p, ENNReal.ofReal B * F p ∂(volume.restrict K').prod (μ : Measure M)) ≤
        ∫⁻ p, ENNReal.ofReal (d p.1) * F p ∂(volume.restrict K).prod (μ : Measure M) := by
      refine (lintegral_mono_ae ?_).trans (lintegral_mono' hM le_rfl)
      have hfst : ∀ᵐ p : ℂ × M ∂(volume.restrict K').prod (μ : Measure M), p.1 ∈ K' :=
        (Measure.ae_prod_iff_ae_ae (measurable_fst hK'.measurableSet)).mpr
          ((ae_restrict_mem hK'.measurableSet).mono fun z hz ↦ Eventually.of_forall fun x ↦ hz)
      exact hfst.mono fun p hp ↦ mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hK'd p.1 hp)) zero_le
    rw [lintegral_const_mul _ hF] at hineq
    rcases ENNReal.mul_lt_top_iff.mp (hineq.trans_lt hweighted) with h | h | h
    · exact h.2
    · exact False.elim ((ENNReal.ofReal_pos.mpr hB).ne' h)
    · rw [h]
      exact ENNReal.zero_lt_top
  have hFI : Integrable (fun p ↦ (F p).toReal) ((volume.restrict K').prod (μ : Measure M)) := by
    refine ⟨hF.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (lintegral_mono fun p ↦ ?_).trans_lt hFfin
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine ⟨R', hR', hK'K.trans hKt, ?_⟩
  haveI : IsFiniteMeasure (volume.restrict K') := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK'.measure_lt_top⟩
  have hGG : Measurable (fun p : ℂ × M ↦ (G p.2 (totalChartInverse e p.1)).toReal) :=
    (hG.continuous.measurable.comp (measurable_snd.prodMk
      ((measurable_totalChartInverse e).comp measurable_fst))).ereal_toReal
  have hsum : Integrable (fun p ↦ (F p).toReal + b) ((volume.restrict K').prod (μ : Measure M)) :=
    hFI.add (integrable_const b)
  exact hsum.mono hGG.aestronglyMeasurable (Eventually.of_forall fun p ↦ by
    rw [Real.norm_eq_abs ((F p).toReal + b), abs_of_nonneg (add_nonneg ENNReal.toReal_nonneg hb)]
    exact shiftedKernel_toReal_bound hG b hb hbound p.2 (totalChartInverse e p.1))

lemma integral_chart_test (μ : ProbabilityMeasure M) (e : OpenPartialHomeomorph M ℂ)
    {ρ : ℂ → ℝ} (hρI : IntegrableOn ρ e.target)
    (hρeq : ∀ S : Set M, MeasurableSet S → S ⊆ e.source →
      (μ : Measure M).real S = ∫ z in e '' S, ρ z)
    {K : Set ℂ} (hK : MeasurableSet K) (hKt : K ⊆ e.target) {φ : ℂ → ℝ}
    (hφ : Continuous φ) (hφK : Function.support φ ⊆ K) :
    (∫ x, e.source.indicator (φ ∘ e) x ∂(μ : Measure M)) = ∫ z in K, ρ z * φ z := by
  classical
  let U := e.source ∩ e ⁻¹' K
  have hU : MeasurableSet U := measurable_chart_preimage e hK
  have hsub : Function.support (e.source.indicator (φ ∘ e)) ⊆ U := by
    intro x hx
    by_cases he : x ∈ e.source
    · exact ⟨he, hφK (by simpa only [Function.mem_support, indicator_of_mem he,
        Function.comp_apply] using hx)⟩
    · exact False.elim (hx (indicator_of_notMem he _))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
    (fun x hx ↦ not_not.mp (fun h ↦ hx (hsub h)))]
  change (∫ x, e.source.indicator (φ ∘ e) x ∂(μ : Measure M).restrict U) = _
  rw [chart_restrict_eq_density μ e hρI hρeq hK hKt, chartDensityMeasure,
    integral_map (measurable_totalChartInverse e).aemeasurable
      (measurable_chart_indicator e hφ).aestronglyMeasurable]
  have hden : AEMeasurable (ENNReal.ofReal ∘ ρ) (volume.restrict K) :=
    (hρI.mono_set hKt).aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hden
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae := ae_mono (Measure.restrict_mono hKt le_rfl) (chart_density_nonneg_ae μ e hρI hρeq)
  apply integral_congr_ae
  filter_upwards [hae, ae_restrict_mem hK] with z hz hzk
  have hzt := hKt hzk
  simp only [Function.comp_apply, ENNReal.toReal_ofReal hz, totalChartInverse_eq e hzt,
    indicator_of_mem (e.map_target hzt), e.right_inv hzt, smul_eq_mul]

noncomputable def greenPotential (G : M → M → EReal) (μ : ProbabilityMeasure M) (z : M) : ℝ :=
  ∫ x, (G x z).toReal ∂(μ : Measure M)

lemma greenPotential_weak_chart {Λ : SignedMeasure M} {G : M → M → EReal}
    (hG : IsGreenFunction Λ G) (μ : ProbabilityMeasure M)
    (e : OpenPartialHomeomorph M ℂ) (he : e ∈ atlas ℂ M)
    {ρ : ℂ → ℝ} (hρI : IntegrableOn ρ e.target)
    (hρeq : ∀ S : Set M, MeasurableSet S → S ⊆ e.source →
      (μ : Measure M).real S = ∫ z in e '' S, ρ z)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hprod : Integrable (fun p : ℂ × M ↦ (G p.2 (totalChartInverse e p.1)).toReal)
      ((volume.restrict K).prod (μ : Measure M)))
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφK : tsupport φ ⊆ K) :
    (∫ z in K, greenPotential G μ (e.symm z) * Δ φ z) =
      -(∫ z in K, ρ z * φ z) + integrateForm Λ (e.source.indicator (φ ∘ e)) := by
  let f : ℂ → M → ℝ := fun z x ↦ (G x (totalChartInverse e z)).toReal * Δ φ z
  have hΔcont : Continuous (Δ φ) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    have hh : Continuous (iteratedFDeriv ℝ 2 φ) := hφ.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
    exact ((continuous_eval_const ![1, 1]).comp hh).add
      ((continuous_eval_const ![Complex.I, Complex.I]).comp hh)
  obtain ⟨B, hB⟩ := hK.bddAbove_image hΔcont.norm.continuousOn
  have hf : Integrable (Function.uncurry f) ((volume.restrict K).prod (μ : Measure M)) := by
    have hfst : ∀ᵐ p : ℂ × M ∂(volume.restrict K).prod (μ : Measure M), p.1 ∈ K :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst hK.measurableSet)).mpr
        ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ Eventually.of_forall fun x ↦ hz)
    exact hprod.mul_bdd (hΔcont.measurable.comp measurable_fst).aestronglyMeasurable
      (hfst.mono fun p hp ↦ hB ⟨p.1, hp, rfl⟩)
  have hswap := integral_integral_swap hf
  have hφI : Integrable (e.source.indicator (φ ∘ e)) (μ : Measure M) := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image hφ.continuous.norm.continuousOn
    refine Integrable.of_bound (measurable_chart_indicator e hφ.continuous).aestronglyMeasurable
      (max 0 B) (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ e.source
    · rw [indicator_of_mem hx]
      by_cases hxe : e x ∈ K
      · exact (hB ⟨e x, hxe, rfl⟩).trans (le_max_right _ _)
      · simp [Function.comp_apply, (not_not.mp (fun h : φ (e x) ≠ 0 ↦ hxe (hφK (subset_tsupport _ h))) : φ (e x) = 0)]
    · simp [indicator_of_notMem hx]
  have hleft :
      (∫ z in K, greenPotential G μ (e.symm z) * Δ φ z) =
        ∫ z in K, ∫ x, f z x ∂(μ : Measure M) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    simp [f, totalChartInverse_eq e (hKt hz), greenPotential, integral_mul_const]
  have hright (x : M) :
      (∫ z in K, f z x) = -(e.source.indicator (φ ∘ e)) x +
        integrateForm Λ (e.source.indicator (φ ∘ e)) := by
    rw [← hG.laplaceEquation x e he φ hφ (hK.of_isClosed_subset isClosed_closure hφK) (hφK.trans hKt)]
    calc
      _ = ∫ z in K, (G x (e.symm z)).toReal * Δ φ z := by
        apply setIntegral_congr_fun hK.measurableSet
        intro z hz
        simp [f, totalChartInverse_eq e (hKt hz)]
      _ = _ := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hKt
        fun z hz ↦ mul_eq_zero_of_right _ (laplacian_eq_zero_off_tsupport φ (fun h ↦ hz.2 (hφK h)))).symm
  rw [hleft, hswap, integral_congr_ae (Eventually.of_forall hright)]
  change (∫ x, (-(e.source.indicator (φ ∘ e))) x + _ ∂(μ : Measure M)) = _
  rw [integral_add hφI.neg (integrable_const _), integral_neg', integral_const,
    probReal_univ, one_smul, integral_chart_test μ e hρI hρeq hK.measurableSet hKt hφ.continuous
      ((subset_tsupport φ).trans hφK)]

lemma localGreenAverage_lower {Λ : SignedMeasure M} {G : M → M → EReal}
    (hG : IsGreenFunction Λ G) {e : OpenPartialHomeomorph M ℂ} (he : e ∈ atlas ℂ M)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y)
    (x : M) (w : ℂ) {s : ℝ} (hs : 0 < s) (hBall : Metric.closedBall w s ⊆ K) :
    -b * mollifierMass ≤ localGreenAverage G e K x w s := by
  let d : ℂ → ℝ := fun z ↦ radialDensity mollifierProfile s (z - w)
  have hd := continuous_radialDensity_translate s w
  have hdI : IntegrableOn d K := hd.continuousOn.integrableOn_compact hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hInt := (hG.locallyIntegrable x e he K hK hKt).mul_bdd hd.aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ hB z hz)
  rw [← radialDensity_integral_on hs w hBall, ← integral_const_mul]
  refine integral_mono_ae (hdI.const_mul _) hInt (Eventually.of_forall fun z ↦ ?_)
  refine mul_le_mul_of_nonneg_right ?_ (radialDensity_nonneg s (z - w))
  by_cases hx : x = e.symm z
  · simp [hx, hG.diagonal, hb]
  · exact (EReal.coe_le_coe_iff).mp (by
      rw [EReal.coe_toReal (hG.finiteOffDiagonal _ _ hx).ne
        ((EReal.bot_lt_coe (-b)).trans_le (hbound _ _)).ne']
      exact hbound _ _)

lemma localGreenAverage_measurable {Λ : SignedMeasure M} {G : M → M → EReal}
    (hG : IsGreenFunction Λ G) (e : OpenPartialHomeomorph M ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target) (w : ℂ) (s : ℝ) :
    StronglyMeasurable (fun x ↦ localGreenAverage G e K x w s) := by
  have hf : Measurable (fun p : M × ℂ ↦ (G p.1 (totalChartInverse e p.2)).toReal *
      radialDensity mollifierProfile s (p.2 - w)) :=
    ((hG.continuous.measurable.comp (measurable_fst.prodMk
      ((measurable_totalChartInverse e).comp measurable_snd))).ereal_toReal).mul
      ((continuous_radialDensity_translate s w).measurable.comp measurable_snd)
  have h := hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict K)
  convert h using 1
  funext x
  exact integral_congr_ae ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ by
    simp [totalChartInverse_eq e (hKt hz)])

lemma tendsto_integral_localGreenAverage {Λ : SignedMeasure M} {G : M → M → EReal}
    (hΛ : IsDifferentiableTwoForm Λ) (hG : IsGreenFunction Λ G)
    (μ : ProbabilityMeasure M) (hμ : SmoothProbability μ)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y)
    {e : OpenPartialHomeomorph M ℂ} (he : e ∈ atlas ℂ M)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (w : ℂ) {R : ℝ} (hR : 0 < R) (hBall : Metric.closedBall w R ⊆ K) :
    Tendsto (fun s ↦ ∫ x, localGreenAverage G e K x w s ∂(μ : Measure M))
      (𝓝[>] (0 : ℝ)) (𝓝 (greenPotential G μ (e.symm w) * mollifierMass)) := by
  haveI := smoothProbability_noAtoms μ hμ
  have hrow : Integrable (fun x ↦ (G x (e.symm w)).toReal) (μ : Measure M) := by
    simpa only [hG.symmetric (e.symm w)] using integrable_smooth_green_row hG μ hμ (e.symm w)
  have hw : w ∈ e.target := hKt (hBall (Metric.mem_closedBall_self hR.le))
  obtain ⟨ρ, hρ, hρI, hρeq⟩ := hΛ e he
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove_image (hρ.continuousOn.mono hKt)
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have hρC (z : ℂ) (hz : z ∈ K) : ρ z ≤ C := (hC₀ ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  let A := C * Real.pi / 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hM := mollifierMass_pos.le
  have hxne : ∀ᵐ x ∂(μ : Measure M), x ≠ e.symm w := (μ : Measure M).ae_ne _
  rw [greenPotential, ← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ |(G x (e.symm w)).toReal| * mollifierMass + (b * mollifierMass + A * R^2))
    (Eventually.of_forall fun s ↦ (localGreenAverage_measurable hG e hK hKt w s).aestronglyMeasurable)
    ?_ ((hrow.abs.mul_const _).add (integrable_const _)) ?_
  · filter_upwards [Ioo_mem_nhdsGT hR] with s hs
    filter_upwards [hxne] with x hx
    have hsB := (Metric.closedBall_subset_closedBall hs.2.le).trans hBall
    have hlo := localGreenAverage_lower hG he hK hKt b hb hbound x w hs.1 hsB
    have hup := localGreenAverage_upper hG he hK hKt hρI hC hρC hρeq x w hx hs.1 hsB
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self ((G x (e.symm w)).toReal)) hM
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le 2) hA
    have h₃ : 0 ≤ b * mollifierMass := mul_nonneg hb hM
    have h₄ : 0 ≤ |(G x (e.symm w)).toReal| * mollifierMass := mul_nonneg (abs_nonneg _) hM
    have h₅ : 0 ≤ A * R^2 := mul_nonneg hA (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    change localGreenAverage G e K x w s ≤ _ at hup
    change localGreenAverage G e K x w s ≤ (G x (e.symm w)).toReal * mollifierMass + A * s^2 at hup
    constructor <;> linarith
  · filter_upwards [hxne] with x hx
    have hGc : Continuous (fun y ↦ G x y) :=
      hG.continuous.comp (continuous_const.prodMk continuous_id)
    have htop := (hG.finiteOffDiagonal x (e.symm w) hx).ne
    have hbot := ((EReal.bot_lt_coe (-b)).trans_le (hbound x (e.symm w))).ne'
    have hcont : ContinuousAt (fun z ↦ (G x (e.symm z)).toReal) w :=
      (EReal.tendsto_toReal htop hbot).comp (hGc.continuousAt.comp (e.continuousAt_symm hw))
    exact radialAverage_tendsto hK (hG.locallyIntegrable x e he K hK hKt) hcont hR hBall

lemma greenPotential_radialAverage_eq {Λ : SignedMeasure M} {G : M → M → EReal}
    (hG : IsGreenFunction Λ G) (μ : ProbabilityMeasure M)
    (e : OpenPartialHomeomorph M ℂ) {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hprod : Integrable (fun p : ℂ × M ↦ (G p.2 (totalChartInverse e p.1)).toReal)
      ((volume.restrict K).prod (μ : Measure M))) (w : ℂ) (s : ℝ) :
    (∫ z in K, greenPotential G μ (e.symm z) * radialDensity mollifierProfile s (z - w)) =
      ∫ x, localGreenAverage G e K x w s ∂(μ : Measure M) := by
  let f : ℂ → M → ℝ := fun z x ↦ (G x (totalChartInverse e z)).toReal *
    radialDensity mollifierProfile s (z - w)
  have hd := continuous_radialDensity_translate s w
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hf : Integrable (Function.uncurry f) ((volume.restrict K).prod (μ : Measure M)) := by
    have hfst : ∀ᵐ p : ℂ × M ∂(volume.restrict K).prod (μ : Measure M), p.1 ∈ K :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst hK.measurableSet)).mpr
        ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ Eventually.of_forall fun _ ↦ hz)
    exact hprod.mul_bdd (hd.measurable.comp measurable_fst).aestronglyMeasurable
      (hfst.mono fun p hp ↦ hB p.1 hp)
  calc
    _ = ∫ z in K, ∫ x, f z x ∂(μ : Measure M) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      simp [f, totalChartInverse_eq e (hKt hz), greenPotential, integral_mul_const]
    _ = ∫ x, (∫ z in K, f z x ∂volume) ∂(μ : Measure M) := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ integral_congr_ae
        ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ by
          simp [f, localGreenAverage, totalChartInverse_eq e (hKt hz)])

lemma greenPotential_integrable_chart {G : M → M → EReal}
    (μ : ProbabilityMeasure M) (e : OpenPartialHomeomorph M ℂ)
    {K : Set ℂ} (hK : MeasurableSet K) (hKt : K ⊆ e.target)
    (hprod : Integrable (fun p : ℂ × M ↦ (G p.2 (totalChartInverse e p.1)).toReal)
      ((volume.restrict K).prod (μ : Measure M))) :
    IntegrableOn (fun z ↦ greenPotential G μ (e.symm z)) K := by
  refine hprod.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem hK] with z hz
  simp only [totalChartInverse_eq e (hKt hz), greenPotential]

lemma greenPotentialDiff_smooth_chart {Λ : SignedMeasure M} {G : M → M → EReal}
    (hΛ : IsDifferentiableTwoForm Λ) (hG : IsGreenFunction Λ G)
    (μ ν : ProbabilityMeasure M) (hμ : SmoothProbability μ) (hν : SmoothProbability ν)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y)
    (e : OpenPartialHomeomorph M ℂ) (he : e ∈ atlas ℂ M) :
    ContDiffOn ℝ ∞ (fun w ↦ greenPotential G μ (e.symm w) - greenPotential G ν (e.symm w))
      e.target := by
  obtain ⟨ρμ, hρμ, hρμI, hρμeq⟩ := hμ e he
  obtain ⟨ρν, hρν, hρνI, hρνeq⟩ := hν e he
  let Uμ := fun w ↦ greenPotential G μ (e.symm w)
  let Uν := fun w ↦ greenPotential G ν (e.symm w)
  let U := fun w ↦ Uμ w - Uν w
  intro w₀ hw₀
  obtain ⟨Rμ, hRμ, hRμt, hRμp⟩ := exists_integrable_green_prod_nhds hΛ hG μ hμ b hb hbound e he w₀ hw₀
  obtain ⟨Rν, hRν, hRνt, hRνp⟩ := exists_integrable_green_prod_nhds hΛ hG ν hν b hb hbound e he w₀ hw₀
  let R := min Rμ Rν
  have hR : 0 < R := lt_min hRμ hRν
  let K := Metric.closedBall w₀ R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKμ : K ⊆ Metric.closedBall w₀ Rμ := Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hKν : K ⊆ Metric.closedBall w₀ Rν := Metric.closedBall_subset_closedBall (min_le_right _ _)
  have hKt := hKμ.trans hRμt
  have hμp := hRμp.mono_measure (Measure.prod_mono (Measure.restrict_mono hKμ le_rfl) le_rfl)
  have hνp := hRνp.mono_measure (Measure.prod_mono (Measure.restrict_mono hKν le_rfl) le_rfl)
  have hUμ := greenPotential_integrable_chart μ e hK.measurableSet hKt hμp
  have hUν := greenPotential_integrable_chart ν e hK.measurableSet hKt hνp
  have hU : IntegrableOn U K := hUμ.sub hUν
  let χ : ContDiffBump w₀ := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  let ρ := fun z ↦ χ z * (ρμ z - ρν z)
  have hχK : tsupport χ ⊆ K := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_closedBall (by dsimp [χ]; linarith)
  have hρ : ContDiff ℝ ∞ ρ :=
    chart_cutoff_density e.open_target hK.isClosed hKt (hρμ.sub hρν) χ χ.contDiff hχK
  have hρc : HasCompactSupport ρ := χ.hasCompactSupport.mul_right
  have hB (w : ℂ) (hw : w ∈ Metric.ball w₀ (R / 4)) :
      Metric.closedBall w (R / 4) ⊆ Metric.closedBall w₀ (R / 2) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have hh := Metric.mem_ball.mp hw
    have ht := dist_triangle z w w₀
    linarith
  have hBK (w : ℂ) (hw : w ∈ Metric.ball w₀ (R / 4)) :
      Metric.closedBall w (R / 4) ⊆ K :=
    (hB w hw).trans (Metric.closedBall_subset_closedBall (half_le_self hR.le))
  have hRU : ContDiffOn ℝ ∞ U (Metric.ball w₀ (R / 4)) := by
    refine radialRegularity hK hU hρ hρc (by positivity : 0 < R / 4) ?_ ?_
    · intro w hw
      have hm := tendsto_integral_localGreenAverage hΛ hG μ hμ b hb hbound he hK hKt
        w (by positivity : 0 < R / 4) (hBK w hw)
      have hn := tendsto_integral_localGreenAverage hΛ hG ν hν b hb hbound he hK hKt
        w (by positivity : 0 < R / 4) (hBK w hw)
      have hlim := hm.sub hn
      rw [← sub_mul] at hlim
      refine hlim.congr (fun s ↦ ?_)
      have hs := continuous_radialDensity_translate s w
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hs.continuousOn
      have hboundAE := (ae_restrict_mem (μ := volume) hK.measurableSet).mono hC
      have hmi := hUμ.mul_bdd hs.aestronglyMeasurable hboundAE
      have hni := hUν.mul_bdd hs.aestronglyMeasurable hboundAE
      rw [← greenPotential_radialAverage_eq hG μ e hK hKt hμp,
        ← greenPotential_radialAverage_eq hG ν e hK hKt hνp, ← integral_sub hmi hni]
      simp only [U, Uμ, Uν, sub_mul]
    · intro w hw s hs
      let φ := fun z ↦ radialTest mollifierProfile s (z - w)
      have hφ : ContDiff ℝ ∞ φ :=
        (contDiff_radialTest mollifierProfile_smooth s).comp (contDiff_id.sub contDiff_const)
      have hφB : tsupport φ ⊆ Metric.closedBall w₀ (R / 2) :=
        (radialTest_translated_tsupport hs.1 w).trans
          ((Metric.closedBall_subset_closedBall hs.2).trans (hB w hw))
      have hφK : tsupport φ ⊆ K := hφB.trans
        (Metric.closedBall_subset_closedBall (half_le_self hR.le))
      have hWeakμ := greenPotential_weak_chart hG μ e he hρμI hρμeq hK hKt hμp hφ hφK
      have hWeakν := greenPotential_weak_chart hG ν e he hρνI hρνeq hK hKt hνp hφ hφK
      have hΔ : Continuous (Δ φ) := by
        rw [laplacian_eq_iteratedFDeriv_complexPlane]
        have hh := hφ.continuous_iteratedFDeriv (m := 2) (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
        exact ((continuous_eval_const ![1, 1]).comp hh).add
          ((continuous_eval_const ![Complex.I, Complex.I]).comp hh)
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΔ.continuousOn
      have hΔb := (ae_restrict_mem (μ := volume) hK.measurableSet).mono hC
      have hmi := hUμ.mul_bdd hΔ.aestronglyMeasurable hΔb
      have hni := hUν.mul_bdd hΔ.aestronglyMeasurable hΔb
      obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn (hφ.continuous.continuousOn)
      have hφb := (ae_restrict_mem (μ := volume) hK.measurableSet).mono hC'
      have hdμ := (hρμI.mono_set hKt).mul_bdd hφ.continuous.aestronglyMeasurable hφb
      have hdν := (hρνI.mono_set hKt).mul_bdd hφ.continuous.aestronglyMeasurable hφb
      have hρφ : (∫ z : ℂ, ρ z * φ z) = ∫ z in K, (ρμ z - ρν z) * φ z := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun z hz ↦
          mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun hh ↦ hz (hφK hh))))]
        apply setIntegral_congr_fun hK.measurableSet
        intro z hz
        by_cases h : z ∈ tsupport φ
        · simp [ρ, χ.one_of_mem_closedBall (hφB h)]
        · simp [image_eq_zero_of_notMem_tsupport h]
      simp only [← laplacian_comp_sub (radialTest mollifierProfile s) w]
      change (∫ z in K, (Uμ z - Uν z) * Δ φ z) = -(∫ z : ℂ, ρ z * φ z)
      simp_rw [sub_mul]
      rw [integral_sub hmi hni, hWeakμ, hWeakν, hρφ]
      simp_rw [sub_mul]
      rw [integral_sub hdμ hdν]
      ring
  exact ((hRU w₀ (Metric.mem_ball_self (by positivity))).contDiffAt
    (Metric.ball_mem_nhds _ (by positivity))).contDiffWithinAt


lemma integral_mul_laplacian_flip {f g : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ z : ℂ, f z * Δ g z) = ∫ z : ℂ, Δ f z * g z := by
  have h := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := (volume : Measure ℂ)) (hfc.toSchwartzMap hf) (hgc.toSchwartzMap hg)
  simp only [SchwartzMap.laplacian_apply] at h
  exact h

lemma directional_hessian_square {u : ℂ → ℝ} {z : ℂ} (h : ContDiffAt ℝ 2 u z) (v : ℂ) :
    iteratedFDeriv ℝ 2 (fun x ↦ (u x)^2) z ![v,v] =
      2 * u z * iteratedFDeriv ℝ 2 u z ![v,v] + 2 * (fderiv ℝ u z v)^2 := by
  have h₁ : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₂ := h.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hv (x : ℂ) (hx : ContDiffAt ℝ 2 u x) :
      fderiv ℝ (fun y ↦ (u y)^2) x v = (2 * u x) * fderiv ℝ u x v := by
    have hh := (hx.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt.pow 2
    rw [hh.fderiv]
    simp
  have heq : (fun x ↦ fderiv ℝ (fun y ↦ (u y)^2) x v) =ᶠ[𝓝 z]
      (fun x ↦ (2 * u x) * fderiv ℝ u x v) :=
    (h.eventually (by norm_num)).mono hv
  have h₃ := h₁.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have h₄ := ((h₂.hasFDerivAt.const_mul 2).mul h₃).congr_of_eventuallyEq heq
  have h₅ : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ (u y)^2)) z :=
    ((h.pow 2).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hh (f : ℂ → ℝ) (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
      fderiv ℝ (fderiv ℝ f) z v v = fderiv ℝ (fun x ↦ fderiv ℝ f x v) z v := by
    rw [(hf.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv]
    simp
  rw [hh _ h₅, h₄.fderiv, hh _ h₁, h₃.fderiv]
  simp
  ring

lemma laplacian_square_bound {u : ℂ → ℝ} {z : ℂ} (h : ContDiffAt ℝ 2 u z) :
    2 * u z * Δ u z ≤ Δ (fun x ↦ (u x)^2) z := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, directional_hessian_square h]
  nlinarith [sq_nonneg (fderiv ℝ u z 1), sq_nonneg (fderiv ℝ u z Complex.I)]

lemma laplacian_eq_of_weak_closedBall {U ρ : ℂ → ℝ} {V : Set ℂ}
    (hV : IsOpen V) (hU : ContDiffOn ℝ ∞ U V) (hρ : ContinuousOn ρ V)
    {w : ℂ} {R : ℝ} (hR : 0 < R) (hBV : Metric.closedBall w R ⊆ V)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.closedBall w R →
      (∫ z in Metric.closedBall w R, U z * Δ φ z) =
        -(∫ z in Metric.closedBall w R, ρ z * φ z)) :
    Δ U w = -ρ w := by
  let K := Metric.closedBall w R
  have hK : IsCompact K := isCompact_closedBall _ _
  let χ : ContDiffBump w := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  let U₀ := fun z ↦ χ z * U z
  have hχK : tsupport χ ⊆ K := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_closedBall (by dsimp [χ]; linarith)
  have hU₀ : ContDiff ℝ ∞ U₀ := chart_cutoff_density hV hK.isClosed hBV hU χ χ.contDiff hχK
  have hU₀c : HasCompactSupport U₀ := χ.hasCompactSupport.mul_right
  have hUeq (z : ℂ) (hz : z ∈ Metric.closedBall w (R / 4)) :
      U₀ =ᶠ[𝓝 z] U := by
    have hz' := Metric.closedBall_subset_ball (show R / 4 < R / 2 by linarith) hz
    filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with x hx
    simp [U₀, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  let g := fun z ↦ Δ U₀ z + ρ z
  have hc : Continuous (Δ U₀) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    have hh := hU₀.continuous_iteratedFDeriv (m := 2) (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
    exact ((continuous_eval_const ![1, 1]).comp hh).add
      ((continuous_eval_const ![Complex.I, Complex.I]).comp hh)
  have hg : ContinuousOn g K := hc.continuousOn.add (hρ.mono hBV)
  have hgI := hg.integrableOn_compact (μ := volume) hK
  have hwK : w ∈ K := Metric.mem_closedBall_self hR.le
  have hgw : ContinuousAt g w := hc.continuousAt.add (hρ.continuousAt (hV.mem_nhds (hBV hwK)))
  have hlim := radialAverage_tendsto hK hgI hgw (by positivity : 0 < R / 4)
    (Metric.closedBall_subset_closedBall (show R / 4 ≤ R by linarith))
  have hzero : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∫ z in K, g z *
      radialDensity mollifierProfile s (z - w)) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < R / 4 by positivity)] with s hs
    let φ := fun z ↦ radialDensity mollifierProfile s (z - w)
    have hφ : ContDiff ℝ ∞ φ :=
      (contDiff_radialDensity mollifierProfile_smooth s).comp (contDiff_id.sub contDiff_const)
    have hφB : tsupport φ ⊆ Metric.closedBall w (R / 4) := by
      intro z hz
      have htrans : z - w ∈ tsupport (radialDensity mollifierProfile s) := by
        -- The chart translation commutes with closure.
        change z ∈ closure (Function.support φ) at hz
        have hmaps : MapsTo (fun x : ℂ ↦ x - w) (Function.support φ)
            (Function.support (radialDensity mollifierProfile s)) := fun x hx ↦ hx
        exact hmaps.closure (continuous_id.sub continuous_const) hz
      simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using
        (Metric.closedBall_subset_closedBall hs.2.le (radialDensity_tsupport hs.1 htrans))
    have hφK : tsupport φ ⊆ K := hφB.trans
      (Metric.closedBall_subset_closedBall (show R / 4 ≤ R by linarith))
    have hφc : HasCompactSupport φ := hK.of_isClosed_subset isClosed_closure hφK
    have hflip := integral_mul_laplacian_flip hU₀ hφ hU₀c hφc
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun z hz ↦
      mul_eq_zero_of_right _ (laplacian_eq_zero_off_tsupport φ (fun h ↦ hz (hφK h)))),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun z hz ↦
       mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hφK h))))] at hflip
    have heq : (∫ z in K, U₀ z * Δ φ z) = ∫ z in K, U z * Δ φ z := by
      apply setIntegral_congr_fun hK.measurableSet
      intro z _
      change U₀ z * Δ φ z = U z * Δ φ z
      by_cases hz : z ∈ tsupport φ
      · rw [mem_of_mem_nhds (hUeq z (hφB hz))]
      · simp [laplacian_eq_zero_off_tsupport φ hz]
    have hwk := hweak φ hφ hφK
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hφb := (ae_restrict_mem (μ := volume) hK.measurableSet).mono hB
    have hI₁ := (hc.continuousOn.integrableOn_compact (μ := volume) hK).mul_bdd hφ.continuous.aestronglyMeasurable hφb
    have hI₂ := ((hρ.mono hBV).integrableOn_compact (μ := volume) hK).mul_bdd hφ.continuous.aestronglyMeasurable hφb
    change (∫ z in K, (Δ U₀ z + ρ z) * φ z) = 0
    simp_rw [add_mul]
    rw [integral_add hI₁ hI₂, ← hflip, heq, hwk, neg_add_cancel]
  have hzero' : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun s ↦ ∫ z in K, g z * radialDensity mollifierProfile s (z - w)) :=
    hzero.mono (fun _ h ↦ h.symm)
  have hg0 : g w * mollifierMass = 0 :=
    tendsto_nhds_unique hlim ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) _ (𝓝 0)).congr' hzero')
  have hgzero := (mul_eq_zero.mp hg0).resolve_right mollifierMass_pos.ne'
  change Δ U₀ w + ρ w = 0 at hgzero
  rw [(laplacian_congr_nhds (hUeq w (Metric.mem_closedBall_self (by positivity)))).eq_of_nhds] at hgzero
  linarith

lemma smooth_laplacian_continuousOn {f : ℂ → ℝ} {V : Set ℂ}
    (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) : ContinuousOn (Δ f) V := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have hn : (2 : ℕ) ≤ (∞ : WithTop ℕ∞) := ENat.natCast_le_of_coe_top_le_withTop le_rfl _
  have hc := hf.continuousOn_iteratedFDerivWithin hn hV.uniqueDiffOn
  have hcd : ContinuousOn (iteratedFDeriv ℝ 2 f) V :=
    hc.congr (fun z hz ↦ (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) 2 hV hz).symm)
  exact ((continuous_eval_const ![1, 1]).comp_continuousOn hcd).add
    ((continuous_eval_const ![Complex.I, Complex.I]).comp_continuousOn hcd)

lemma smooth_cutoff_compact {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) :
    ∃ (χ : ℂ → ℝ) (L : Set ℂ), ContDiff ℝ ∞ χ ∧ IsCompact L ∧ L ⊆ V ∧
      tsupport χ ⊆ L ∧ ∀ z ∈ K, χ =ᶠ[𝓝 z] (fun _ ↦ 1) := by
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  obtain ⟨A, hA, hKA, hAL⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨χ, hχ, _, hχsupp, heq⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := 𝓘(ℝ, ℂ)) (n := ⊤) isOpen_interior hA.isClosed hAL
  refine ⟨χ, L, hχ.contDiff, hL, hLV, ?_, ?_⟩
  · exact closure_minimal (hχsupp ▸ interior_subset) hL.isClosed
  · intro z hz
    filter_upwards [isOpen_interior.mem_nhds (hKA hz)] with w hw
    exact (heq w).mp (interior_subset hw)

lemma integral_laplacian_chart_flip {A V : ℂ → ℝ} {T K : Set ℂ}
    (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hA : ContDiff ℝ ∞ A) (hAK : tsupport A ⊆ K) (hV : ContDiffOn ℝ ∞ V T) :
    (∫ z in T, A z * Δ V z) = ∫ z in T, V z * Δ A z := by
  obtain ⟨χ, L, hχ, hL, hLT, hχL, hχK⟩ := smooth_cutoff_compact hK hT hKT
  let V₀ := fun z ↦ χ z * V z
  have hV₀ : ContDiff ℝ ∞ V₀ := chart_cutoff_density hT hL.isClosed hLT hV χ hχ hχL
  have hχc : HasCompactSupport χ := hL.of_isClosed_subset isClosed_closure hχL
  have hV₀c : HasCompactSupport V₀ := hχc.mul_right
  have hAc : HasCompactSupport A := hK.of_isClosed_subset isClosed_closure hAK
  have heq (z : ℂ) (hz : z ∈ K) : V₀ =ᶠ[𝓝 z] V :=
    (hχK z hz).mono (fun w hw ↦ by change χ w * V w = V w; rw [hw, one_mul])
  calc
    _ = ∫ z in T, A z * Δ V₀ z := by
      apply setIntegral_congr_fun hT.measurableSet
      intro z _
      change A z * Δ V z = A z * Δ V₀ z
      by_cases hz : z ∈ tsupport A
      · rw [(laplacian_congr_nhds (heq z (hAK hz))).eq_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    _ = ∫ z : ℂ, A z * Δ V₀ z := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦
        mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hKT (hAK h)))) _)
    _ = ∫ z : ℂ, Δ A z * V₀ z := integral_mul_laplacian_flip hA hV₀ hAc hV₀c
    _ = ∫ z in T, Δ A z * V₀ z := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦
        mul_eq_zero_of_left (laplacian_eq_zero_off_tsupport A (fun h ↦ hz (hKT (hAK h)))) _)
    _ = _ := by
      apply setIntegral_congr_fun hT.measurableSet
      intro z _
      change Δ A z * V₀ z = V z * Δ A z
      by_cases hz : z ∈ tsupport A
      · rw [(heq z (hAK hz)).eq_of_nhds, mul_comm]
      · simp [laplacian_eq_zero_off_tsupport A hz]

lemma surface_realManifold : IsManifold 𝓘(ℝ, ℂ) ω M := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  have h : ContDiffOn ℝ ω (e.symm.trans f) (e.symm.trans f).source :=
    (chartTransition_contDiff hf he).restrict_scalars ℝ
  simpa using h

lemma surface_partition [IsManifold 𝓘(ℝ, ℂ) ω M] :
    ∃ (S : Finset M) (α : SmoothPartitionOfUnity M 𝓘(ℝ, ℂ) M univ),
      α.IsSubordinate (fun i ↦ (chartAt ℂ i).source) ∧
      ∀ x : M, ∑ i ∈ S, α i x = 1 := by
  classical
  obtain ⟨α, ha⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, ℂ) M
  have hf : {i | (Function.support (α i)).Nonempty}.Finite :=
    α.locallyFinite.finite_nonempty_of_compact
  refine ⟨hf.toFinset, α, ha, fun x ↦ α.sum_finsupport' x (mem_univ x) (fun i hi ↦ ?_)⟩
  exact hf.mem_toFinset.mpr ⟨x, (α.mem_finsupport x).mp hi⟩

lemma smoothPartition_contDiff_chart [IsManifold 𝓘(ℝ, ℂ) ω M]
    (α : SmoothPartitionOfUnity M 𝓘(ℝ, ℂ) M (univ : Set M)) (i j : M) :
    ContDiffOn ℝ ∞ ((α i) ∘ (chartAt ℂ j).symm) (chartAt ℂ j).target := by
  exact ((α i).contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))
    (n := ∞) (x := j))).contDiffOn

lemma chart_zero_nhds (e : OpenPartialHomeomorph M ℂ) (F : M → ℝ)
    {z : ℂ} (hz : z ∈ e.target) (h : e.symm z ∉ tsupport F) :
    F ∘ e.symm =ᶠ[𝓝 z] (fun _ ↦ 0) := by
  filter_upwards [(e.continuousAt_symm hz).preimage_mem_nhds
    (isClosed_closure.isOpen_compl.mem_nhds h)] with w hw
  exact image_eq_zero_of_notMem_tsupport (f := F) hw

lemma chart_laplacian_zero (e : OpenPartialHomeomorph M ℂ) (F : M → ℝ)
    {z : ℂ} (hz : z ∈ e.target) (h : e.symm z ∉ tsupport F) :
    Δ (F ∘ e.symm) z = 0 := by
  simpa using (laplacian_congr_nhds (chart_zero_nhds e F hz h)).eq_of_nhds

lemma compact_chartSupport (e : OpenPartialHomeomorph M ℂ) (F : M → ℝ)
    (hF : tsupport F ⊆ e.source) :
    IsCompact (e '' tsupport F) ∧ e '' tsupport F ⊆ e.target :=
  ⟨(isClosed_closure : IsClosed (tsupport F)).isCompact.image_of_continuousOn
    (e.continuousOn.mono hF), image_subset_iff.mpr (fun _ hx ↦ e.map_source (hF hx))⟩

lemma chart_indicator_smooth (e : OpenPartialHomeomorph M ℂ) (F : M → ℝ)
    (hF : tsupport F ⊆ e.source) (hFs : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target) :
    ContDiff ℝ ∞ (e.target.indicator (F ∘ e.symm)) ∧
      tsupport (e.target.indicator (F ∘ e.symm)) ⊆ e '' tsupport F := by
  have hK := compact_chartSupport e F hF
  have hsub : Function.support (e.target.indicator (F ∘ e.symm)) ⊆ e '' tsupport F := by
    intro z hz
    have hzt : z ∈ e.target := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    refine ⟨e.symm z, subset_tsupport _ ?_, e.right_inv hzt⟩
    simpa only [Function.mem_support, indicator_of_mem hzt, Function.comp_apply] using hz
  have hts := closure_minimal hsub hK.1.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z ↦ ?_), hts⟩
  by_cases hz : z ∈ e.target
  · refine (hFs.contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  · have hzK : z ∉ e '' tsupport F := fun h ↦ hz (hK.2 h)
    refine (contDiffAt_const (c := (0 : ℝ)) (x := z)).congr_of_eventuallyEq ?_
    filter_upwards [hK.1.isClosed.isOpen_compl.mem_nhds hzK] with w hw
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hts h))

noncomputable def weightedChartLaplacian (e : OpenPartialHomeomorph M ℂ)
    (W F : M → ℝ) : ℝ := ∫ z in e.target, W (e.symm z) * Δ (F ∘ e.symm) z

lemma weightedChartLaplacian_flip (e : OpenPartialHomeomorph M ℂ) {W F : M → ℝ}
    (hW : tsupport W ⊆ e.source) (hWs : ContDiffOn ℝ ∞ (W ∘ e.symm) e.target)
    (hFs : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target) :
    weightedChartLaplacian e W F = weightedChartLaplacian e F W := by
  have hK := compact_chartSupport e W hW
  obtain ⟨hA, hAK⟩ := chart_indicator_smooth e W hW hWs
  have heq (z : ℂ) (hz : z ∈ e.target) :
      e.target.indicator (W ∘ e.symm) =ᶠ[𝓝 z] W ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  unfold weightedChartLaplacian
  calc
    _ = ∫ z in e.target, e.target.indicator (W ∘ e.symm) z * Δ (F ∘ e.symm) z :=
      setIntegral_congr_fun e.open_target.measurableSet
        (fun z hz ↦ by rw [(heq z hz).eq_of_nhds]; rfl)
    _ = ∫ z in e.target, (F ∘ e.symm) z * Δ (e.target.indicator (W ∘ e.symm)) z :=
      integral_laplacian_chart_flip e.open_target hK.1 hK.2 hA hAK hFs
    _ = _ := setIntegral_congr_fun e.open_target.measurableSet
      (fun z hz ↦ by rw [(laplacian_congr_nhds (heq z hz)).eq_of_nhds]; rfl)

lemma integrableOn_chart_compactSupport {f : ℂ → ℝ} {T K : Set ℂ}
    (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T) (hf : ContinuousOn f T)
    (hzero : ∀ z ∈ T, z ∉ K → f z = 0) : IntegrableOn f T := by
  have hfi : IntegrableOn f K := (hf.mono hKT).integrableOn_compact hK
  have hi := (integrable_indicator_iff hK.measurableSet).mpr hfi
  refine ((integrableOn_congr_fun ?_ hT.measurableSet).mpr hi.integrableOn)
  intro z hz
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK]
  · rw [indicator_of_notMem hzK, hzero z hz hzK]

lemma weightedChartLaplacian_integrable (e : OpenPartialHomeomorph M ℂ) {W F : M → ℝ}
    (hW : ContinuousOn (W ∘ e.symm) e.target)
    (hF : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target)
    (hs : tsupport W ⊆ e.source ∨ tsupport F ⊆ e.source) :
    IntegrableOn (fun z ↦ W (e.symm z) * Δ (F ∘ e.symm) z) e.target := by
  have h := hW.mul (smooth_laplacian_continuousOn e.open_target hF)
  rcases hs with hs | hs
  · have hK := compact_chartSupport e W hs
    refine integrableOn_chart_compactSupport e.open_target hK.1 hK.2 h ?_
    intro z hz hzk
    have hn : e.symm z ∉ tsupport W := fun hh ↦ hzk ⟨e.symm z, hh, e.right_inv hz⟩
    simp [image_eq_zero_of_notMem_tsupport hn]
  · have hK := compact_chartSupport e F hs
    refine integrableOn_chart_compactSupport e.open_target hK.1 hK.2 h ?_
    intro z hz hzk
    have hn : e.symm z ∉ tsupport F := fun hh ↦ hzk ⟨e.symm z, hh, e.right_inv hz⟩
    simp [chart_laplacian_zero e F hz hn]

lemma greenPotentialDiff_laplacian_chart {Λ : SignedMeasure M} {G : M → M → EReal}
    (hΛ : IsDifferentiableTwoForm Λ) (hG : IsGreenFunction Λ G)
    (μ ν : ProbabilityMeasure M) (hμ : SmoothProbability μ) (hν : SmoothProbability ν)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y)
    (e : OpenPartialHomeomorph M ℂ) (he : e ∈ atlas ℂ M)
    {ρμ ρν : ℂ → ℝ} (hρμ : ContinuousOn ρμ e.target) (hρν : ContinuousOn ρν e.target)
    (hρμI : IntegrableOn ρμ e.target) (hρνI : IntegrableOn ρν e.target)
    (hρμeq : ∀ S : Set M, MeasurableSet S → S ⊆ e.source →
      (μ : Measure M).real S = ∫ z in e '' S, ρμ z)
    (hρνeq : ∀ S : Set M, MeasurableSet S → S ⊆ e.source →
      (ν : Measure M).real S = ∫ z in e '' S, ρν z)
    {w : ℂ} (hw : w ∈ e.target) :
    Δ (fun z ↦ greenPotential G μ (e.symm z) - greenPotential G ν (e.symm z)) w =
      -(ρμ w - ρν w) := by
  obtain ⟨Rμ, hRμ, hRμt, hRμp⟩ := exists_integrable_green_prod_nhds hΛ hG μ hμ b hb hbound e he w hw
  obtain ⟨Rν, hRν, hRνt, hRνp⟩ := exists_integrable_green_prod_nhds hΛ hG ν hν b hb hbound e he w hw
  let R := min Rμ Rν
  let K := Metric.closedBall w R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKμ : K ⊆ Metric.closedBall w Rμ := Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hKν : K ⊆ Metric.closedBall w Rν := Metric.closedBall_subset_closedBall (min_le_right _ _)
  have hKt := hKμ.trans hRμt
  have hμp := hRμp.mono_measure (Measure.prod_mono (Measure.restrict_mono hKμ le_rfl) le_rfl)
  have hνp := hRνp.mono_measure (Measure.prod_mono (Measure.restrict_mono hKν le_rfl) le_rfl)
  refine laplacian_eq_of_weak_closedBall e.open_target
    (greenPotentialDiff_smooth_chart hΛ hG μ ν hμ hν b hb hbound e he)
    (hρμ.sub hρν) (lt_min hRμ hRν) hKt ?_
  intro φ hφ hφK
  have hWeakμ := greenPotential_weak_chart hG μ e he hρμI hρμeq hK hKt hμp hφ hφK
  have hWeakν := greenPotential_weak_chart hG ν e he hρνI hρνeq hK hKt hνp hφ hφK
  have hΔ : Continuous (Δ φ) := continuousOn_univ.mp
    (smooth_laplacian_continuousOn isOpen_univ hφ.contDiffOn)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΔ.continuousOn
  have hΔb := (ae_restrict_mem (μ := volume) hK.measurableSet).mono hC
  have hmi := (greenPotential_integrable_chart μ e hK.measurableSet hKt hμp).mul_bdd hΔ.aestronglyMeasurable hΔb
  have hni := (greenPotential_integrable_chart ν e hK.measurableSet hKt hνp).mul_bdd hΔ.aestronglyMeasurable hΔb
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hφb := (ae_restrict_mem (μ := volume) hK.measurableSet).mono hC'
  have hdμ := (hρμI.mono_set hKt).mul_bdd hφ.continuous.aestronglyMeasurable hφb
  have hdν := (hρνI.mono_set hKt).mul_bdd hφ.continuous.aestronglyMeasurable hφb
  change (∫ z in K, (greenPotential G μ (e.symm z) - greenPotential G ν (e.symm z)) * Δ φ z) =
    -(∫ z in K, (ρμ z - ρν z) * φ z)
  simp_rw [sub_mul]
  rw [integral_sub hmi hni, hWeakμ, hWeakν, integral_sub hdμ hdν]
  ring

/-- The Laplacian and planar Jacobian transform by the same factor on chart overlaps. -/
lemma weightedChartLaplacian_transition {e f : OpenPartialHomeomorph M ℂ}
    (he : e ∈ atlas ℂ M) (hf : f ∈ atlas ℂ M) {W F : M → ℝ}
    (hW : tsupport W ⊆ f.source) (hF : tsupport F ⊆ e.source)
    (hFs : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target) :
    weightedChartLaplacian e W F = weightedChartLaplacian f W F := by
  let g := f.symm.trans e
  have hg : ContDiffOn ℂ ω g g.source := chartTransition_contDiff he hf
  have hsrc : g.source = f.target ∩ f.symm ⁻¹' e.source := OpenPartialHomeomorph.trans_source _ _
  have htgt : g.target = e.target ∩ e.symm ⁻¹' f.source := OpenPartialHomeomorph.trans_target _ _
  have hder (z : ℂ) (hz : z ∈ g.source) : HasDerivAt g (deriv g z) z :=
    ((hg.differentiableOn (by simp) z hz).differentiableAt (g.open_source.mem_nhds hz)).hasDerivAt
  have hreal (z : ℂ) (hz : z ∈ g.source) : HasFDerivWithinAt g (fderiv ℝ g z) g.source z :=
    ((hder z hz).hasFDerivAt.restrictScalars ℝ).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hinv (z : ℂ) (hz : z ∈ g.source) : e.symm (g z) = f.symm z :=
    e.left_inv (show f.symm z ∈ e.source from (hsrc ▸ hz).2)
  unfold weightedChartLaplacian
  calc
    _ = ∫ z in g.target, W (e.symm z) * Δ (F ∘ e.symm) z := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet
        (show g.target ⊆ e.target by rw [htgt]; exact inter_subset_left)
      intro z hz
      have h : e.symm z ∉ tsupport W := fun hh ↦ hz.2 (htgt ▸ ⟨hz.1, hW hh⟩)
      simp [image_eq_zero_of_notMem_tsupport h]
    _ = ∫ z in g.source, |(fderiv ℝ g z).det| • (W (e.symm (g z)) * Δ (F ∘ e.symm) (g z)) := by
      rw [← g.image_source_eq_target]
      exact integral_image_eq_integral_abs_det_fderiv_smul volume
        g.open_source.measurableSet hreal g.injOn _
    _ = ∫ z in g.source, W (f.symm z) * Δ (F ∘ f.symm) z := by
      apply setIntegral_congr_fun g.open_source.measurableSet
      intro z hz
      have hlocal : (F ∘ e.symm) ∘ g =ᶠ[𝓝 z] F ∘ f.symm := by
        filter_upwards [g.open_source.mem_nhds hz] with w hw
        simp only [Function.comp_apply, hinv w hw]
      have hFc : ContDiffAt ℝ 2 (F ∘ e.symm) (g z) :=
        (hFs.contDiffAt (e.open_target.mem_nhds ((htgt ▸ g.map_source hz).1))).of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
      have hgc : ContDiffAt ℂ 2 g z :=
        (hg.contDiffAt (g.open_source.mem_nhds hz)).of_le (by norm_num)
      change |(fderiv ℝ g z).det| • (W (e.symm (g z)) * Δ (F ∘ e.symm) (g z)) =
        W (f.symm z) * Δ (F ∘ f.symm) z
      rw [complex_det_real_fderiv (hder z hz), abs_of_nonneg (Complex.normSq_nonneg _),
        hinv z hz, ← (laplacian_congr_nhds hlocal).eq_of_nhds,
        laplacian_holomorphic_comp hFc hgc, smul_eq_mul]
      ring
    _ = _ := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero f.open_target.measurableSet
        (show g.source ⊆ f.target by rw [hsrc]; exact inter_subset_left)
      intro z hz
      have hn : f.symm z ∉ tsupport F := fun hh ↦ hz.2 (hsrc ▸ ⟨hz.1, hF hh⟩)
      simp [chart_laplacian_zero f F hz.1 hn]

lemma laplacian_finset_sum_apply {ι : Type*} (S : Finset ι) {z : ℂ} {F : ι → ℂ → ℝ}
    (hF : ∀ i ∈ S, ContDiffAt ℝ 2 (F i) z) :
    Δ (fun w ↦ ∑ i ∈ S, F i w) z = ∑ i ∈ S, Δ (F i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hsub : ∀ j ∈ S, ContDiffAt ℝ 2 (F j) z :=
      fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hsum : ContDiffAt ℝ 2 (fun w ↦ ∑ j ∈ S, F j w) z := ContDiffAt.sum hsub
    exact ((hF i (Finset.mem_insert_self i S)).laplacian_add hsum).trans
      (congrArg (Δ (F i) z + ·) (ih hsub))

lemma partition_integral_laplacian_zero [IsManifold 𝓘(ℝ, ℂ) ω M]
    (S : Finset M) (α : SmoothPartitionOfUnity M 𝓘(ℝ, ℂ) M (univ : Set M))
    (ha : α.IsSubordinate (fun i ↦ (chartAt ℂ i).source))
    (hs : ∀ x, ∑ i ∈ S, α i x = 1) {V : M → ℝ}
    (hV : ∀ j : M, ContDiffOn ℝ ∞ (V ∘ (chartAt ℂ j).symm) (chartAt ℂ j).target) :
    ∑ i ∈ S, weightedChartLaplacian (chartAt ℂ i) (α i) V = 0 := by
  classical
  let e := fun i : M ↦ chartAt ℂ i
  let A : M → M → ℝ := fun i ↦ α i
  let B : M → M → ℝ := fun j x ↦ A j x * V x
  have hAs (i : M) : tsupport (A i) ⊆ (e i).source := ha i
  have hBs (i : M) : tsupport (B i) ⊆ (e i).source :=
    (tsupport_mul_subset_left (f := A i) (g := V)).trans (hAs i)
  have hA (i j : M) : ContDiffOn ℝ ∞ (A i ∘ (e j).symm) (e j).target :=
    smoothPartition_contDiff_chart α i j
  have hB (i j : M) : ContinuousOn (B i ∘ (e j).symm) (e j).target :=
    (hA i j).continuousOn.mul (hV j).continuousOn
  -- After integrating by parts in chart i, the partition weights let each term
  -- pass to chart j. There the Laplacians sum to the Laplacian of 1.
  have hsplit (i : M) : weightedChartLaplacian (e i) V (A i) =
      ∑ j ∈ S, weightedChartLaplacian (e i) (B j) (A i) := by
    unfold weightedChartLaplacian
    rw [← integral_finsetSum S (fun j _ ↦
      weightedChartLaplacian_integrable (e i) (hB j i) (hA i i) (.inr (hAs i)))]
    apply setIntegral_congr_fun (e i).open_target.measurableSet
    intro z _
    change V ((e i).symm z) * Δ (A i ∘ (e i).symm) z =
      ∑ j ∈ S, A j ((e i).symm z) * V ((e i).symm z) * Δ (A i ∘ (e i).symm) z
    rw [← Finset.sum_mul, ← Finset.sum_mul, hs ((e i).symm z), one_mul]
  have hz (j : M) : ∑ i ∈ S, weightedChartLaplacian (e j) (B j) (A i) = 0 := by
    unfold weightedChartLaplacian
    rw [← integral_finsetSum S (fun i _ ↦
      weightedChartLaplacian_integrable (e j) (hB j j) (hA i j) (.inl (hBs j)))]
    trans ∫ _z in (e j).target, (0 : ℝ)
    · apply setIntegral_congr_fun (e j).open_target.measurableSet
      intro z hz
      change ∑ i ∈ S, B j ((e j).symm z) * Δ (A i ∘ (e j).symm) z = 0
      have hsum := laplacian_finset_sum_apply S (fun i _ ↦
        ((hA i j).contDiffAt ((e j).open_target.mem_nhds hz)).of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      have hone : (fun w ↦ ∑ i ∈ S, (A i ∘ (e j).symm) w) = (fun _ ↦ (1 : ℝ)) :=
        funext (fun w ↦ hs ((e j).symm w))
      rw [← Finset.mul_sum, ← hsum, hone, laplacian_const]
      simp
    · simp
  change ∑ i ∈ S, weightedChartLaplacian (e i) (A i) V = 0
  calc
    _ = ∑ i ∈ S, weightedChartLaplacian (e i) V (A i) :=
      Finset.sum_congr rfl (fun i _ ↦ weightedChartLaplacian_flip (e i) (hAs i) (hA i i) (hV i))
    _ = ∑ i ∈ S, ∑ j ∈ S, weightedChartLaplacian (e j) (B j) (A i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hsplit i]
      exact Finset.sum_congr rfl (fun j _ ↦
        weightedChartLaplacian_transition (chart_mem_atlas ℂ i) (chart_mem_atlas ℂ j)
          (hBs j) (hAs i) (hA i i))
    _ = _ := by rw [Finset.sum_comm]; simp only [hz, Finset.sum_const_zero]

lemma integral_supported_chart (μ : ProbabilityMeasure M) (e : OpenPartialHomeomorph M ℂ)
    {ρ : ℂ → ℝ} (hρI : IntegrableOn ρ e.target)
    (hρeq : ∀ S : Set M, MeasurableSet S → S ⊆ e.source →
      (μ : Measure M).real S = ∫ z in e '' S, ρ z)
    {F : M → ℝ} (hF : tsupport F ⊆ e.source)
    (hFs : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target) :
    (∫ x, F x ∂(μ : Measure M)) = ∫ z in e.target, ρ z * F (e.symm z) := by
  let φ := e.target.indicator (F ∘ e.symm)
  have hK := compact_chartSupport e F hF
  obtain ⟨hφ, hφK⟩ := chart_indicator_smooth e F hF hFs
  have hφeq : e.source.indicator (φ ∘ e) = F := by
    funext x
    by_cases hx : x ∈ e.source
    · simp [φ, hx, e.map_source hx, e.left_inv hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hF h))]
  calc
    _ = ∫ x, e.source.indicator (φ ∘ e) x ∂(μ : Measure M) := by rw [hφeq]
    _ = ∫ z in e '' tsupport F, ρ z * φ z :=
      integral_chart_test μ e hρI hρeq hK.1.measurableSet hK.2 hφ.continuous
        ((subset_tsupport φ).trans hφK)
    _ = ∫ z in e.target, ρ z * φ z := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hK.2
      intro z hz
      simp [image_eq_zero_of_notMem_tsupport (f := φ) (fun h ↦ hz.2 (hφK h))]
    _ = _ := setIntegral_congr_fun e.open_target.measurableSet
      (fun z hz ↦ by rw [show φ z = F (e.symm z) from indicator_of_mem hz _])

lemma continuous_of_chart_contDiff {F : M → ℝ}
    (hF : ∀ i : M, ContDiffOn ℝ ∞ (F ∘ (chartAt ℂ i).symm) (chartAt ℂ i).target) :
    Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hc : ContinuousAt (F ∘ e.symm) (e x) :=
    ((hF x).continuousOn).continuousAt (e.open_target.mem_nhds (e.map_source hx))
  refine (hc.comp (e.continuousAt hx)).congr ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp [e.left_inv hy]

lemma greenPotentialDiff_nonneg {Λ : SignedMeasure M} {G : M → M → EReal}
    (hΛ : IsDifferentiableTwoForm Λ) (hG : IsGreenFunction Λ G)
    (μ ν : ProbabilityMeasure M) (hμ : SmoothProbability μ) (hν : SmoothProbability ν)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y) :
    0 ≤ (∫ x, greenPotential G μ x - greenPotential G ν x ∂(μ : Measure M)) -
      (∫ x, greenPotential G μ x - greenPotential G ν x ∂(ν : Measure M)) := by
  classical
  let U : M → ℝ := fun x ↦ greenPotential G μ x - greenPotential G ν x
  let V : M → ℝ := fun x ↦ (U x)^2
  let e := fun i : M ↦ chartAt ℂ i
  have hU (i : M) : ContDiffOn ℝ ∞ (U ∘ (e i).symm) (e i).target :=
    greenPotentialDiff_smooth_chart hΛ hG μ ν hμ hν b hb hbound (e i) (chart_mem_atlas ℂ i)
  have hV (i : M) : ContDiffOn ℝ ∞ (V ∘ (e i).symm) (e i).target := (hU i).pow 2
  have hUc := continuous_of_chart_contDiff hU
  letI := surface_realManifold (M := M)
  obtain ⟨S, α, ha, hs⟩ := surface_partition (M := M)
  let A : M → M → ℝ := fun i ↦ α i
  let B : M → M → ℝ := fun i x ↦ A i x * U x
  have hAs (i : M) : tsupport (A i) ⊆ (e i).source := ha i
  have hBs (i : M) : tsupport (B i) ⊆ (e i).source :=
    (tsupport_mul_subset_left (f := A i) (g := U)).trans (hAs i)
  have hA (i j : M) : ContDiffOn ℝ ∞ (A i ∘ (e j).symm) (e j).target :=
    smoothPartition_contDiff_chart α i j
  have hB (i j : M) : ContDiffOn ℝ ∞ (B i ∘ (e j).symm) (e j).target :=
    (hA i j).mul (hU j)
  have hBi (κ : ProbabilityMeasure M) (i : M) : Integrable (B i) (κ : Measure M) :=
    ((α i).contMDiff.continuous.mul hUc).integrable_of_hasCompactSupport
      (isClosed_closure.isCompact : HasCompactSupport (B i))
  have hcol (κ : ProbabilityMeasure M) :
      ∑ i ∈ S, (∫ x, B i x ∂(κ : Measure M)) = ∫ x, U x ∂(κ : Measure M) := by
    rw [← integral_finsetSum S (fun i _ ↦ hBi κ i)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x ↦ by
      change ∑ i ∈ S, (α i x * U x) = U x
      rw [← Finset.sum_mul, hs x, one_mul])
  -- The Poisson equation and the square rule bound each weighted
  -- potential integral by the integral of the Laplacian of its square.
  have hlocal (i : M) : -2 * ((∫ x, B i x ∂(μ : Measure M)) -
      (∫ x, B i x ∂(ν : Measure M))) ≤ weightedChartLaplacian (e i) (A i) V := by
    have hei := chart_mem_atlas ℂ i
    obtain ⟨ρμ, hρμ, hρμI, hρμeq⟩ := hμ (e i) hei
    obtain ⟨ρν, hρν, hρνI, hρνeq⟩ := hν (e i) hei
    have hK := compact_chartSupport (e i) (B i) (hBs i)
    have hρB {ρ : ℂ → ℝ} (hρ : ContinuousOn ρ (e i).target) :
        IntegrableOn (fun z ↦ ρ z * B i ((e i).symm z)) (e i).target := by
      refine integrableOn_chart_compactSupport (e i).open_target hK.1 hK.2
        (hρ.mul (hB i i).continuousOn) ?_
      intro z hz hn
      have hn' : (e i).symm z ∉ tsupport (B i) :=
        fun hh ↦ hn ⟨(e i).symm z, hh, (e i).right_inv hz⟩
      simp [image_eq_zero_of_notMem_tsupport hn']
    have heq : (∫ x, B i x ∂(μ : Measure M)) - (∫ x, B i x ∂(ν : Measure M)) =
        -weightedChartLaplacian (e i) (B i) U := by
      rw [integral_supported_chart μ (e i) hρμI hρμeq (hBs i) (hB i i),
        integral_supported_chart ν (e i) hρνI hρνeq (hBs i) (hB i i),
        ← integral_sub (hρB hρμ.continuousOn) (hρB hρν.continuousOn)]
      unfold weightedChartLaplacian
      rw [← integral_neg]
      apply setIntegral_congr_fun (e i).open_target.measurableSet
      intro z hz
      have hPoisson := greenPotentialDiff_laplacian_chart hΛ hG μ ν hμ hν b hb hbound
        (e i) hei hρμ.continuousOn hρν.continuousOn hρμI hρνI hρμeq hρνeq hz
      change Δ (U ∘ (e i).symm) z = -(ρμ z - ρν z) at hPoisson
      change ρμ z * B i ((e i).symm z) - ρν z * B i ((e i).symm z) =
        -(B i ((e i).symm z) * Δ (U ∘ (e i).symm) z)
      rw [hPoisson]
      ring
    have hleft := weightedChartLaplacian_integrable (e i) (hB i i).continuousOn (hU i) (.inl (hBs i))
    have hright := weightedChartLaplacian_integrable (e i) (hA i i).continuousOn (hV i) (.inl (hAs i))
    have hle : (∫ z in (e i).target, 2 * (B i ((e i).symm z) * Δ (U ∘ (e i).symm) z)) ≤
        weightedChartLaplacian (e i) (A i) V := by
      apply integral_mono_ae (hleft.const_mul 2) hright
      filter_upwards [ae_restrict_mem (e i).open_target.measurableSet] with z hz
      have hu := ((hU i).contDiffAt ((e i).open_target.mem_nhds hz)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
      have hsq := laplacian_square_bound hu
      have hh := mul_le_mul_of_nonneg_left hsq (α.nonneg i ((e i).symm z))
      change 2 * (A i ((e i).symm z) * U ((e i).symm z) * Δ (U ∘ (e i).symm) z) ≤
        A i ((e i).symm z) * Δ (fun z ↦ (U ((e i).symm z))^2) z
      calc
        _ = A i ((e i).symm z) * (2 * U ((e i).symm z) * Δ (U ∘ (e i).symm) z) := by ring
        _ ≤ _ := hh
    rw [integral_const_mul] at hle
    change 2 * weightedChartLaplacian (e i) (B i) U ≤ weightedChartLaplacian (e i) (A i) V at hle
    rw [heq]
    linarith only [hle]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ S) ↦ hlocal i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcol μ, hcol ν,
    partition_integral_laplacian_zero S α ha hs hV] at hh
  change 0 ≤ (∫ x, U x ∂(μ : Measure M)) - (∫ x, U x ∂(ν : Measure M))
  linarith

lemma smooth_cross (Λ : SignedMeasure M) (hΛ : IsDifferentiableTwoForm Λ)
    (hmass : Λ univ = 1) (G : M → M → EReal) (hG : IsGreenFunction Λ G)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y)
    (μ ν : ProbabilityMeasure M) (hμ : SmoothProbability μ) (hν : SmoothProbability ν) :
    kernelIntegral (shiftedKernel G b) μ ν + kernelIntegral (shiftedKernel G b) μ ν ≤
      kernelIntegral (shiftedKernel G b) μ μ + kernelIntegral (shiftedKernel G b) ν ν := by
  let k := shiftedKernel G b
  change kernelIntegral k μ ν + kernelIntegral k μ ν ≤ kernelIntegral k μ μ + kernelIntegral k ν ν
  by_cases hμtop : kernelIntegral k μ μ = ⊤
  · simp [hμtop]
  by_cases hνtop : kernelIntegral k ν ν = ⊤
  · simp [hνtop]
  let U : M → ℝ := fun x ↦ greenPotential G μ x - greenPotential G ν x
  let W : ProbabilityMeasure M → M → ℝ := fun σ x ↦ greenPotential G σ x + b
  let E : ProbabilityMeasure M → ProbabilityMeasure M → ℝ :=
    fun κ σ ↦ ∫ x, W σ x ∂(κ : Measure M)
  have hk : Measurable k := (continuous_shiftedKernel hG b).measurable
  have hrow (σ : ProbabilityMeasure M) (hσ : SmoothProbability σ) (x : M) :
      (∫⁻ y, k (x, y) ∂(σ : Measure M)) = ENNReal.ofReal (W σ x) := by
    have h := (integrable_smooth_shifted_row hG σ hσ b hb hbound x).2
    simpa [k, W, greenPotential, hG.symmetric x] using h
  have hker (κ σ : ProbabilityMeasure M) (hσ : SmoothProbability σ) :
      kernelIntegral k κ σ = ∫⁻ x, ENNReal.ofReal (W σ x) ∂(κ : Measure M) := by
    rw [kernelIntegral, lintegral_prod _ hk.aemeasurable]
    exact lintegral_congr (hrow σ hσ)
  have hmeas (σ : ProbabilityMeasure M) (hσ : SmoothProbability σ) :
      Measurable (fun x ↦ ENNReal.ofReal (W σ x)) := by
    rw [show (fun x ↦ ENNReal.ofReal (W σ x)) =
      (fun x ↦ ∫⁻ y, k (x, y) ∂(σ : Measure M)) from funext (fun x ↦ (hrow σ hσ x).symm)]
    exact hk.lintegral_prod_right'
  have hW (σ : ProbabilityMeasure M) (hσ : SmoothProbability σ) (x : M) : 0 ≤ W σ x := by
    have hlower (y : M) : 0 ≤ (G x y).toReal + b := by
      by_cases hxy : x = y
      · subst y
        simpa [hG.diagonal x] using hb
      · have he := hbound x y
        rw [← EReal.coe_toReal (hG.finiteOffDiagonal x y hxy).ne
          ((EReal.bot_lt_coe (-b)).trans_le he).ne', EReal.coe_le_coe_iff] at he
        linarith
    have h := integral_nonneg (μ := (σ : Measure M))
      (f := fun y ↦ (G x y).toReal + b) hlower
    rw [integral_add (integrable_smooth_green_row hG σ hσ x) (integrable_const b)] at h
    simpa [W, greenPotential, hG.symmetric x] using h
  have hE (κ σ : ProbabilityMeasure M) (hσ : SmoothProbability σ) : 0 ≤ E κ σ :=
    integral_nonneg (hW σ hσ)
  have hdiag (σ : ProbabilityMeasure M) (hσ : SmoothProbability σ)
      (hfin : kernelIntegral k σ σ ≠ ⊤) : Integrable (W σ) (σ : Measure M) := by
    rw [hker σ σ hσ] at hfin
    exact (integrable_toReal_of_lintegral_ne_top (hmeas σ hσ).aemeasurable hfin).congr
      (Eventually.of_forall (fun x ↦ ENNReal.toReal_ofReal (hW σ hσ x)))
  have hUU : Continuous U := continuous_of_chart_contDiff (fun i ↦
    greenPotentialDiff_smooth_chart hΛ hG μ ν hμ hν b hb hbound (chartAt ℂ i) (chart_mem_atlas ℂ i))
  have hUI (κ : ProbabilityMeasure M) : Integrable U (κ : Measure M) :=
    hUU.integrable_of_hasCompactSupport (isClosed_closure.isCompact : HasCompactSupport U)
  have hμμ := hdiag μ hμ hμtop
  have hνν := hdiag ν hν hνtop
  have hμν : Integrable (W ν) (μ : Measure M) := (hμμ.sub (hUI μ)).congr
    (Eventually.of_forall (fun x ↦ by simp only [Pi.sub_apply, W, U]; ring))
  have hνμ : Integrable (W μ) (ν : Measure M) := (hνν.add (hUI ν)).congr
    (Eventually.of_forall (fun x ↦ by simp only [Pi.add_apply, W, U]; ring))
  have hval (κ σ : ProbabilityMeasure M) (hσ : SmoothProbability σ)
      (hi : Integrable (W σ) (κ : Measure M)) : kernelIntegral k κ σ = ENNReal.ofReal (E κ σ) := by
    rw [hker κ σ hσ, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hW σ hσ))]
  have hsym : kernelIntegral k ν μ = kernelIntegral k μ ν := by
    simpa only [kernelIntegral, k, shiftedKernel, Prod.fst_swap, Prod.snd_swap, hG.symmetric]
      using (lintegral_prod_swap (μ := (μ : Measure M)) (ν := (ν : Measure M)) k)
  have hcross := congrArg ENNReal.toReal hsym
  rw [hval ν μ hμ hνμ, hval μ ν hν hμν, ENNReal.toReal_ofReal (hE ν μ hμ),
    ENNReal.toReal_ofReal (hE μ ν hν)] at hcross
  have hdiff (κ : ProbabilityMeasure M) (hiμ : Integrable (W μ) (κ : Measure M))
      (hiν : Integrable (W ν) (κ : Measure M)) :
      (∫ x, U x ∂(κ : Measure M)) = E κ μ - E κ ν := by
    unfold E
    rw [← integral_sub hiμ hiν]
    exact integral_congr_ae (Eventually.of_forall (fun x ↦ by simp only [U, W]; ring))
  have hnonneg := greenPotentialDiff_nonneg hΛ hG μ ν hμ hν b hb hbound
  change 0 ≤ (∫ x, U x ∂(μ : Measure M)) - (∫ x, U x ∂(ν : Measure M)) at hnonneg
  rw [hdiff μ hμμ hμν, hdiff ν hνμ hνν] at hnonneg
  rw [hval μ ν hν hμν, hval μ μ hμ hμμ, hval ν ν hν hνν,
    ← ENNReal.ofReal_add (hE μ ν hν) (hE μ ν hν),
    ← ENNReal.ofReal_add (hE μ μ hμ) (hE ν ν hν)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

set_option maxHeartbeats 600000 in
lemma kernel_convex (Λ : SignedMeasure M) (hΛ : IsDifferentiableTwoForm Λ)
    (hmass : Λ univ = 1) (G : M → M → EReal) (hG : IsGreenFunction Λ G)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x y, (-b : ℝ) ≤ G x y)
    (μ ν : ProbabilityMeasure M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    kernelIntegral (shiftedKernel G b) (mix μ ν t ht) (mix μ ν t ht) ≤
      ENNReal.ofReal t * kernelIntegral (shiftedKernel G b) μ μ +
        ENNReal.ofReal (1 - t) * kernelIntegral (shiftedKernel G b) ν ν := by
  let k := shiftedKernel G b
  have hk : Continuous k := continuous_shiftedKernel hG b
  obtain ⟨μs, hμs, hμ, hμE⟩ := smooth_recovery Λ hΛ hmass G hG b hb hbound μ
  obtain ⟨νs, hνs, hν, hνE⟩ := smooth_recovery Λ hΛ hmass G hG b hb hbound ν
  let seqPair : ℕ → ProbabilityMeasure M × ProbabilityMeasure M := fun n ↦ (μs n, νs n)
  let mixPair : ProbabilityMeasure M × ProbabilityMeasure M → ProbabilityMeasure M :=
    fun p ↦ mix p.1 p.2 t ht
  have hseq : Tendsto seqPair atTop (𝓝 (μ, ν)) := hμ.prodMk_nhds hν
  have hm : Continuous mixPair := continuous_mix (M := M) t ht
  have hm' : Tendsto mixPair (𝓝 (μ, ν)) (𝓝 (mix μ ν t ht)) := hm.tendsto (μ, ν)
  have hmix : Tendsto (mixPair ∘ seqPair) atTop (𝓝 (mix μ ν t ht)) := hm'.comp hseq
  have hleft : Tendsto (fun n ↦ ENNReal.ofReal t * kernelIntegral k (μs n) (μs n)) atTop
      (𝓝 (ENNReal.ofReal t * kernelIntegral k μ μ)) :=
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _).comp hμE
  have hright : Tendsto (fun n ↦ ENNReal.ofReal (1 - t) * kernelIntegral k (νs n) (νs n)) atTop
      (𝓝 (ENNReal.ofReal (1 - t) * kernelIntegral k ν ν)) :=
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _).comp hνE
  refine kernelIntegral_le_limit hk hmix (hleft.add hright) fun n ↦ ?_
  exact kernel_mix hk.measurable (fun p ↦ by simp only [k, shiftedKernel, Prod.fst_swap, Prod.snd_swap, hG.symmetric p.2 p.1])
    ht (smooth_cross Λ hΛ hmass G hG b hb hbound (μs n) (νs n) (hμs n) (hνs n))

end Surface

end GreenEnergyProof

open OMA.S_mo_249560 GreenEnergyProof in
theorem OMA.solution : type_of% @OMA.S_mo_249560.main := by
  intro M _ _ _ _ _ _ _ _ _ Λ hΛ hmass G hG μ ν hμ hν t ht
  let μ' : ProbabilityMeasure M := ⟨μ, hμ⟩
  let ν' : ProbabilityMeasure M := ⟨ν, hν⟩
  obtain ⟨c, hc⟩ := hG.boundedBelow
  let b := max 0 (-c)
  have hb : 0 ≤ b := le_max_left _ _
  have hbound (x y : M) : (-b : ℝ) ≤ G x y :=
    (EReal.coe_le_coe_iff.mpr (by dsimp [b]; linarith [le_max_right 0 (-c)])).trans (hc x y)
  change energy G (mix μ' ν' t ht : Measure M) ≤
    (t : EReal) * energy G (μ' : Measure M) + ((1 - t : ℝ) : EReal) * energy G (ν' : Measure M)
  rw [energy_shift hG b hb hbound (mix μ' ν' t ht), energy_shift hG b hb hbound μ',
    energy_shift hG b hb hbound ν']
  exact shifted_target ht (kernel_convex Λ hΛ hmass G hG b hb hbound μ' ν' t ht)
