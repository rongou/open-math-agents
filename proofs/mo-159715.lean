import OMAStatements.S_mo_159715

/-
Crux. For every pair of universe levels u and v, let E = ULift.{u} (ULift.{0} (ℝ × ℝ))
and M = ULift.{v} (ℝ × ℝ), with the metric lifted from the plane below.
There are a global chart on M with model E and a smooth Riemannian metric on its
tangent bundle such that, for every q r : M, the intrinsic Riemannian distance
between q and r equals the lifted metric distance between q and r, and
ULift.up : ℝ × ℝ → M is smooth.

The plane has metric
  g = (1 - y² + y⁴) dx² + (1 + y²) dy².
Let d be the infimum of the lengths of C¹ paths for g. For every q, r ∈ ℝ²,
if A(x,y) = arccos (cos x / (1 + y² / 2)) and B(x,y) = y² / 2, then
  (A(q) - A(r))² + (B(q) - B(r))² ≤ d(q,r)².
The comparison comes from the round sphere in latitude with cosine 1 / (1 + y² / 2), together
with the extra vertical term in g. The two endpoint images are (0,0)
and (π,0), so equality of the triangle inequality forces any intermediate
point on a minimizing geodesic to have y = 0.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff ENNReal NNReal Topology

namespace OMA.Mo159715

noncomputable section

private abbrev P := ℝ × ℝ

local instance : ChartedSpace P P := chartedSpaceSelf P

private def metricSq (y : ℝ) (v : P) : ℝ :=
  (1 - y ^ 2 + y ^ 4) * v.1 ^ 2 + (1 + y ^ 2) * v.2 ^ 2

private lemma half_sq_le_metricSq_fst (y : ℝ) (v : P) :
    v.1 ^ 2 / 2 ≤ metricSq y v := by
  unfold metricSq
  have h₁ : 0 ≤ (1 - y ^ 2 + y ^ 4 - 1 / 2) := by
    nlinarith [sq_nonneg (y ^ 2 - 1 / 2)]
  nlinarith [mul_nonneg h₁ (sq_nonneg v.1),
    mul_nonneg (show 0 ≤ 1 + y ^ 2 by positivity) (sq_nonneg v.2)]

private lemma sq_le_metricSq_snd (y : ℝ) (v : P) :
    v.2 ^ 2 ≤ metricSq y v := by
  unfold metricSq
  have h₁ : 0 ≤ (1 - y ^ 2 + y ^ 4) := by
    nlinarith [sq_nonneg (y ^ 2 - 1 / 2)]
  nlinarith [mul_nonneg h₁ (sq_nonneg v.1), mul_nonneg (sq_nonneg y) (sq_nonneg v.2)]

private abbrev pr₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev pr₂ := ContinuousLinearMap.snd ℝ ℝ ℝ

private def bilinear (p : P) : P →L[ℝ] P →L[ℝ] ℝ :=
  (1 - p.2 ^ 2 + p.2 ^ 4) • ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp pr₁ pr₁) +
    (1 + p.2 ^ 2) • ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp pr₂ pr₂)

private lemma bilinear_apply (p v w : P) :
    bilinear p v w = (1 - p.2 ^ 2 + p.2 ^ 4) * (v.1 * w.1) +
      (1 + p.2 ^ 2) * (v.2 * w.2) := by
  simp [bilinear]

private lemma bilinear_self (p v : P) : bilinear p v v = metricSq p.2 v := by
  rw [bilinear_apply, metricSq]
  ring

set_option synthInstance.maxHeartbeats 200000 in
private lemma contDiff_bilinear : ContDiff ℝ ∞ bilinear := by
  have h₁ : ContDiff ℝ ∞ (fun p : P ↦ 1 - p.2 ^ 2 + p.2 ^ 4) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun p : P ↦ 1 + p.2 ^ 2) := by fun_prop
  let C := P →L[ℝ] P →L[ℝ] ℝ
  let L₁ : ℝ →L[ℝ] C := (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp pr₁ pr₁)
  let L₂ : ℝ →L[ℝ] C := (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp pr₂ pr₂)
  have hL₁ : ContDiff ℝ ∞ (L₁ : ℝ → C) := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := C) L₁
  have hL₂ : ContDiff ℝ ∞ (L₂ : ℝ → C) := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := C) L₂
  exact (hL₁.comp h₁).add (hL₂.comp h₂)

private lemma bilinear_symm (p v w : P) : bilinear p v w = bilinear p w v := by
  simp only [bilinear_apply]
  ring

private lemma bilinear_pos (p v : P) (hv : v ≠ 0) : 0 < bilinear p v v := by
  rw [bilinear_self]
  by_contra! h
  have h₁ := half_sq_le_metricSq_fst p.2 v
  have h₂ := sq_le_metricSq_snd p.2 v
  apply hv
  change v = (0, 0)
  exact Prod.ext (show v.1 = 0 by nlinarith) (show v.2 = 0 by nlinarith)

private lemma bilinear_bounded (p : P) : Bornology.IsVonNBounded ℝ {v : P | bilinear p v v < 1} := by
  refine (NormedSpace.isVonNBounded_ball ℝ P 2).subset ?_
  intro v hv
  change bilinear p v v < 1 at hv
  rw [bilinear_self] at hv
  have h₁ := half_sq_le_metricSq_fst p.2 v
  have h₂ := sq_le_metricSq_snd p.2 v
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
    Real.norm_eq_abs]
  constructor <;> rw [abs_lt] <;> constructor <;> nlinarith

set_option synthInstance.maxHeartbeats 200000 in
private def planeMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, P) ∞ P (fun p : P ↦ TangentSpace 𝓘(ℝ, P) p) where
  inner := bilinear
  symm := bilinear_symm
  pos := bilinear_pos
  isVonNBounded := bilinear_bounded
  contMDiff := by
    intro p
    let S : ∀ q : P, TangentSpace 𝓘(ℝ, P) q →L[ℝ] TangentSpace 𝓘(ℝ, P) q →L[ℝ] ℝ :=
      bilinear
    change ContMDiffAt 𝓘(ℝ, P) (𝓘(ℝ, P).prod 𝓘(ℝ, P →L[ℝ] P →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' (P →L[ℝ] P →L[ℝ] ℝ) q (S q)) p
    erw [contMDiffAt_section, contMDiffAt_iff_contDiffAt]
    have h : ∀ q : P, (trivializationAt (P →L[ℝ] P →L[ℝ] ℝ)
        (fun x : P ↦ TangentSpace 𝓘(ℝ, P) x →L[ℝ] TangentSpace 𝓘(ℝ, P) x →L[ℝ] ℝ)
        p ⟨q, S q⟩).2 = bilinear q := by
      intro q
      erw [hom_trivializationAt_apply]
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      have ht : q ∈ (trivializationAt P (TangentSpace 𝓘(ℝ, P)) p).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]
        change q ∈ ((chartedSpaceSelf P).chartAt p).source
        exact mem_univ _
      have hr : q ∈ (trivializationAt ℝ (Bundle.Trivial P ℝ) p).baseSet := mem_univ _
      erw [inCoordinates_apply_eq₂ ht ht hr]
      rw [← Trivialization.symmL_apply (R := ℝ) _ ht,
        ← Trivialization.symmL_apply (R := ℝ) _ ht,
        TangentBundle.symmL_model_space]
      change (Bundle.Trivial.trivialization P ℝ).linearMapAt ℝ q _ = _
      simp only [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply]
      rfl
    simp only [h]
    exact contDiff_bilinear.contDiffAt

local instance : RiemannianBundle (fun p : P ↦ TangentSpace 𝓘(ℝ, P) p) :=
  ⟨planeMetric.toRiemannianMetric⟩

local instance :
    IsContMDiffRiemannianBundle 𝓘(ℝ, P) ∞ P (fun p : P ↦ TangentSpace 𝓘(ℝ, P) p) :=
  ⟨planeMetric.inner, planeMetric.contMDiff, fun _ _ _ ↦ rfl⟩

local instance :
    IsContinuousRiemannianBundle P (fun p : P ↦ TangentSpace 𝓘(ℝ, P) p) :=
  ⟨⟨planeMetric.inner, planeMetric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩

private lemma tangent_norm_sq (p : P) (v : TangentSpace 𝓘(ℝ, P) p) :
    ‖v‖ ^ 2 = metricSq p.2 v := by
  rw [← real_inner_self_eq_norm_sq]
  exact bilinear_self p v

private lemma velocity_eq (γ : ℝ → P) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P) γ t 1 : P) = deriv γ t := by
  erw [mfderiv_eq_fderiv]
  rfl


private def speed (γ : ℝ → P) (t : ℝ) : ℝ :=
  Real.sqrt (metricSq (γ t).2 (deriv γ t))

private lemma continuous_speed {γ : ℝ → P} (hγ : ContDiff ℝ 1 γ) :
    Continuous (speed γ) := by
  unfold speed metricSq
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have h : Continuous γ := hγ.continuous
  fun_prop

private lemma speed_nonneg (γ : ℝ → P) (t : ℝ) : 0 ≤ speed γ t :=
  Real.sqrt_nonneg _

private lemma path_length {γ : ℝ → P} (hγ : ContDiff ℝ 1 γ) {a b : ℝ} (hab : a ≤ b) :
    pathELength 𝓘(ℝ, P) γ a b = ENNReal.ofReal (∫ t in a..b, speed γ t) := by
  rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc,
    ofReal_integral_eq_lintegral_ofReal]
  · rw [pathELength_eq_lintegral_mfderiv_Icc]
    apply lintegral_congr
    intro t
    rw [← ofReal_norm]
    congr 1
    let v := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P) γ t 1
    change ‖v‖ = speed γ t
    have hv : (v : P) = deriv γ t := velocity_eq γ t
    unfold speed
    rw [← hv, ← tangent_norm_sq (γ t) v, Real.sqrt_sq (norm_nonneg _)]
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      ((continuous_speed hγ).intervalIntegrable a b)
  · exact ae_of_all _ (speed_nonneg γ)

private lemma edist_le_length {γ : ℝ → P} (hγ : ContDiff ℝ 1 γ) {a b : ℝ}
    (hab : a ≤ b) :
    riemannianEDist 𝓘(ℝ, P) (γ a) (γ b) ≤ ENNReal.ofReal (∫ t in a..b, speed γ t) := by
  rw [← path_length hγ hab]
  exact riemannianEDist_le_pathELength hγ.contMDiff.contMDiffOn rfl rfl hab

private lemma plane_edist_ne_top (q r : P) : riemannianEDist 𝓘(ℝ, P) q r ≠ ⊤ := by
  let γ : ℝ → P := ContinuousAffineMap.lineMap (R := ℝ) q r
  have he := edist_le_length (γ := γ) (ContinuousAffineMap.lineMap (R := ℝ) q r).contDiff zero_le_one
  have h₀ : γ 0 = q := by simp [γ, ContinuousAffineMap.coe_lineMap_eq]
  have h₁ : γ 1 = r := by simp [γ, ContinuousAffineMap.coe_lineMap_eq]
  rw [h₀, h₁] at he
  exact (he.trans_lt ENNReal.ofReal_lt_top).ne

private abbrev planeEMetric : EMetricSpace P :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, P) P

private abbrev planeDistance : MetricSpace P :=
  @EMetricSpace.toMetricSpace P planeEMetric plane_edist_ne_top

private lemma scalar_edist_le (F : P → ℝ) (hF : ContDiff ℝ 1 F)
    (hbound : ∀ q v : P, (fderiv ℝ F q v) ^ 2 ≤ metricSq q.2 v) (q r : P) :
    ENNReal.ofReal |F r - F q| ≤ riemannianEDist 𝓘(ℝ, P) q r := by
  by_contra! h
  obtain ⟨γ, h₀, h₁, hγ, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt h zero_lt_one
  have hγ' : ContDiff ℝ 1 γ := contMDiff_iff_contDiff.mp hγ
  have hc : ContDiff ℝ 1 (F ∘ γ) := hF.comp hγ'
  apply not_lt_of_ge _ hlen
  rw [pathELength_eq_lintegral_mfderiv_Icc, ← Real.enorm_eq_ofReal_abs, ← h₀, ← h₁]
  refine (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hc.contDiffOn zero_le_one).trans ?_
  apply lintegral_mono
  intro t
  change ‖deriv (F ∘ γ) t‖ₑ ≤ ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P) γ t 1‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  have hd := ((hF.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
    (hγ'.differentiable one_ne_zero t).hasDerivAt).deriv
  rw [hd]
  have hs := hbound (γ t) (deriv γ t)
  have hn := tangent_norm_sq (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P) γ t 1)
  have hv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P) γ t 1 : P) = deriv γ t := velocity_eq γ t
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, hn]
  exact hs.trans_eq (congrArg (metricSq (γ t).2) hv).symm


private def scale (y : ℝ) : ℝ := 1 + y ^ 2 / 2

private lemma scale_ge_one (y : ℝ) : 1 ≤ scale y := by
  unfold scale
  linarith [sq_nonneg y]

private lemma scale_pos (y : ℝ) : 0 < scale y := zero_lt_one.trans_le (scale_ge_one y)

private def cosArg (k : ℝ) (q : P) : ℝ := k * Real.cos q.1 / scale q.2

private def spherical (k : ℝ) (q : P) : ℝ := Real.arccos (cosArg k q)

private def height (q : P) : ℝ := q.2 ^ 2 / 2

private lemma cosArg_abs_lt {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) (q : P) :
    |cosArg k q| < 1 := by
  rw [cosArg, abs_div, abs_mul, abs_of_nonneg hk₀, abs_of_pos (scale_pos q.2)]
  apply (div_lt_iff₀ (scale_pos q.2)).2
  rw [one_mul]
  exact (mul_le_of_le_one_right hk₀ (Real.abs_cos_le_one _)).trans_lt
    (hk₁.trans_le (scale_ge_one q.2))

private lemma contDiff_spherical {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) :
    ContDiff ℝ 1 (spherical k) := by
  have harg : ContDiff ℝ 1 (cosArg k) := by
    exact (show ContDiff ℝ 1 (fun q : P ↦ k * Real.cos q.1) by fun_prop).div
      (show ContDiff ℝ 1 (fun q : P ↦ scale q.2) by unfold scale; fun_prop)
      (fun q ↦ (scale_pos q.2).ne')
  rw [contDiff_iff_contDiffAt]
  intro q
  have h := abs_lt.mp (cosArg_abs_lt hk₀ hk₁ q)
  exact (Real.contDiffAt_arccos (ne_of_gt h.1) h.2.ne).comp q harg.contDiffAt

private lemma dot_sq_le (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

private lemma angular_bound {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) (q v : P) :
    ((k * Real.sin q.1 * (v.1 / scale q.2) +
        (k * Real.cos q.1 * q.2 / scale q.2 ^ 2) * v.2) /
      Real.sqrt (1 - cosArg k q ^ 2)) ^ 2 + (q.2 * v.2) ^ 2 ≤ metricSq q.2 v := by
  let s := scale q.2
  have hs : 0 < s := scale_pos _
  have hs₁ : 1 + q.2 ^ 2 ≤ s ^ 2 := by
    dsimp [s, scale]
    nlinarith [sq_nonneg (q.2 ^ 2)]
  have hsmall : q.2 ^ 2 / s ^ 4 + 1 / s ^ 2 ≤ 1 := by
    rw [show 1 / s ^ 2 = s ^ 2 / s ^ 4 by field_simp]
    rw [← add_div, div_le_iff₀ (by positivity : 0 < s ^ 4), one_mul]
    nlinarith [mul_nonneg (show 0 ≤ s ^ 2 - 1 by linarith [sq_nonneg q.2])
      (show 0 ≤ s ^ 2 - 1 by linarith [sq_nonneg q.2])]
  have hcoeff : (k * Real.sin q.1) ^ 2 + (k * Real.cos q.1 * q.2 / s ^ 2) ^ 2 ≤
      1 - cosArg k q ^ 2 := by
    have he := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (k * Real.cos q.1))
    have htrig : (k * Real.sin q.1) ^ 2 + (k * Real.cos q.1) ^ 2 = k ^ 2 := by
      nlinarith [congrArg (fun a : ℝ ↦ k ^ 2 * a) (Real.sin_sq_add_cos_sq q.1)]
    have hk₂ : k ^ 2 ≤ 1 := by nlinarith
    have hsum : (k * Real.cos q.1) ^ 2 * (q.2 ^ 2 / s ^ 4 + 1 / s ^ 2) =
        (k * Real.cos q.1 * q.2 / s ^ 2) ^ 2 + cosArg k q ^ 2 := by
      change _ = _ + (k * Real.cos q.1 / s) ^ 2
      field_simp
    rw [hsum] at he
    linarith
  have hpos : 0 < 1 - cosArg k q ^ 2 := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (cosArg_abs_lt hk₀ hk₁ q)
    nlinarith
  have hangular : ((k * Real.sin q.1 * (v.1 / s) +
      (k * Real.cos q.1 * q.2 / s ^ 2) * v.2) /
      Real.sqrt (1 - cosArg k q ^ 2)) ^ 2 ≤ (v.1 / s) ^ 2 + v.2 ^ 2 := by
    rw [div_pow, Real.sq_sqrt hpos.le, div_le_iff₀ hpos, mul_comm ((v.1 / s) ^ 2 + v.2 ^ 2)]
    exact (dot_sq_le (k * Real.sin q.1) (k * Real.cos q.1 * q.2 / s ^ 2) _ _).trans
      (mul_le_mul_of_nonneg_right hcoeff (by positivity))
  have hf : 1 / s ^ 2 ≤ 1 - q.2 ^ 2 + q.2 ^ 4 := by
    apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 1 + q.2 ^ 2) hs₁).trans
    rw [div_le_iff₀ (by positivity : 0 < 1 + q.2 ^ 2)]
    nlinarith [show 0 ≤ q.2 ^ 6 by positivity]
  have hv : (v.1 / s) ^ 2 ≤ (1 - q.2 ^ 2 + q.2 ^ 4) * v.1 ^ 2 := by
    rw [div_pow, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hf (sq_nonneg _)
  unfold metricSq
  change _ + (q.2 * v.2) ^ 2 ≤ _
  nlinarith

private def testFunction (k a b : ℝ) (q : P) : ℝ := a * spherical k q + b * height q

private lemma contDiff_testFunction {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) (a b : ℝ) :
    ContDiff ℝ 1 (testFunction k a b) := by
  have h := contDiff_spherical hk₀ hk₁
  unfold testFunction height
  fun_prop

private lemma testFunction_fderiv {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (a b : ℝ) (q v : P) :
    fderiv ℝ (testFunction k a b) q v =
      a * ((k * Real.sin q.1 * (v.1 / scale q.2) +
        (k * Real.cos q.1 * q.2 / scale q.2 ^ 2) * v.2) /
        Real.sqrt (1 - cosArg k q ^ 2)) + b * (q.2 * v.2) := by
  let l (t : ℝ) : P := q + t • v
  have hl : HasDerivAt l v 0 := by
    simpa [l] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q)
  have h := ((contDiff_testFunction hk₀ hk₁ a b).differentiable one_ne_zero q).hasFDerivAt
  have hl₀ : l 0 = q := by simp [l]
  rw [← hl₀] at h
  have h' := (h.comp_hasDerivAt 0 hl).deriv
  rw [hl₀] at h'
  rw [← h']
  let u (t : ℝ) := q.1 + t * v.1
  let w (t : ℝ) := q.2 + t * v.2
  have hu : HasDerivAt u v.1 0 := by simpa [u] using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1
  have hw : HasDerivAt w v.2 0 := by simpa [w] using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2
  have hnum := (hu.cos.const_mul k)
  have hhalf := ((hw.pow 2).div_const 2)
  have hden := hhalf.const_add 1
  have hquot := hnum.fun_div hden (by simpa [w, scale] using (scale_pos q.2).ne')
  have harg : HasDerivAt (fun t ↦ cosArg k (l t))
      (-(k * Real.sin q.1 * (v.1 / scale q.2) +
        (k * Real.cos q.1 * q.2 / scale q.2 ^ 2) * v.2)) 0 := by
    convert! hquot using 1
    have hs : 1 + q.2 ^ 2 / 2 ≠ 0 := (scale_pos q.2).ne'
    norm_num [u, w, scale, Pi.pow_apply]
    field_simp
    ring
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (cosArg_abs_lt hk₀ hk₁ q)
  have hac₀ := Real.hasDerivAt_arccos (ne_of_gt hlo) hhi.ne
  rw [← hl₀] at hac₀
  have hac := hac₀.comp 0 harg
  have hh : HasDerivAt (fun t ↦ height (l t)) (q.2 * v.2) 0 := by
    convert! hhalf using 1
    norm_num [w]
    ring
  have hf := (hac.const_mul a).add (hh.const_mul b)
  convert! hf.deriv using 1 <;> simp [testFunction, spherical, Function.comp_def, hl₀] <;> ring

private lemma testFunction_edist {k a b : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hab : a ^ 2 + b ^ 2 ≤ 1) (q r : P) :
    ENNReal.ofReal |testFunction k a b r - testFunction k a b q| ≤
      riemannianEDist 𝓘(ℝ, P) q r := by
  apply scalar_edist_le _ (contDiff_testFunction hk₀ hk₁ a b) _ q r
  intro p v
  rw [testFunction_fderiv hk₀ hk₁]
  refine (dot_sq_le _ _ _ _).trans ?_
  exact (mul_le_of_le_one_left (by positivity) hab).trans (angular_bound hk₀ hk₁ p v)

private abbrev usualMetric : MetricSpace P := inferInstance

local instance (priority := 2000) : MetricSpace P := planeDistance
local instance (priority := 2000) : PseudoMetricSpace P := planeDistance.toPseudoMetricSpace
local instance (priority := 2000) : EMetricSpace P := planeEMetric
local instance (priority := 2000) : PseudoEMetricSpace P := planeEMetric.toPseudoEMetricSpace
local instance (priority := 2000) : Dist P := planeDistance.toDist
local instance (priority := 2000) : EDist P := planeDistance.toEDist

local instance : IsRiemannianManifold 𝓘(ℝ, P) P := ⟨fun _ _ ↦ rfl⟩

private lemma rdist (q r : P) : dist q r = (riemannianEDist 𝓘(ℝ, P) q r).toReal := rfl

private lemma scalar_le_dist (F : P → ℝ) (hF : ContDiff ℝ 1 F)
    (hbound : ∀ q v : P, (fderiv ℝ F q v) ^ 2 ≤ metricSq q.2 v) (q r : P) :
    |F r - F q| ≤ dist q r := by
  rw [rdist]
  exact (ENNReal.ofReal_le_iff_le_toReal (plane_edist_ne_top q r)).mp
    (scalar_edist_le F hF hbound q r)

private lemma dist_le_length {γ : ℝ → P} (hγ : ContDiff ℝ 1 γ) {a b : ℝ}
    (hab : a ≤ b) : dist (γ a) (γ b) ≤ ∫ t in a..b, speed γ t := by
  have hn : 0 ≤ ∫ t in a..b, speed γ t :=
    intervalIntegral.integral_nonneg hab (fun t _ ↦ speed_nonneg γ t)
  rw [rdist, ← ENNReal.toReal_ofReal hn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (edist_le_length hγ hab)

private lemma coordinate_bounds (q r : P) :
    |r.1 - q.1| ≤ 2 * dist q r ∧ |r.2 - q.2| ≤ dist q r := by
  have h₁ := scalar_le_dist (fun q : P ↦ ((1 / 2 : ℝ) • pr₁) q)
    ((1 / 2 : ℝ) • pr₁).contDiff (fun p v ↦ by
      rw [ContinuousLinearMap.fderiv]
      change ((1 / 2) * v.1) ^ 2 ≤ metricSq p.2 v
      nlinarith [half_sq_le_metricSq_fst p.2 v, sq_nonneg v.1]) q r
  have h₂ := scalar_le_dist pr₂ pr₂.contDiff (fun p v ↦ by
    rw [ContinuousLinearMap.fderiv]
    exact sq_le_metricSq_snd p.2 v) q r
  change |(1 / 2) * r.1 - (1 / 2) * q.1| ≤ dist q r at h₁
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h₁
  exact ⟨by linarith, h₂⟩

private lemma usual_dist_bound (q r : P) :
    @dist P usualMetric.toDist q r ≤ 2 * dist q r := by
  have h := coordinate_bounds r q
  change max (dist q.1 r.1) (dist q.2 r.2) ≤ 2 * dist q r
  rw [Real.dist_eq, Real.dist_eq, max_le_iff]
  erw [@dist_comm P planeDistance.toPseudoMetricSpace q r]
  exact ⟨h.1, by linarith [h.2, dist_nonneg (x := r) (y := q)]⟩

local instance (priority := 2000) : UniformSpace P := planeDistance.toUniformSpace

local instance (priority := 2000) : CompleteSpace P := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have h₀ : @CauchySeq P ℕ usualMetric.toUniformSpace _ u := by
    apply (@Metric.cauchySeq_iff P ℕ usualMetric.toPseudoMetricSpace _ _ u).mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    exact (usual_dist_bound (u m) (u n)).trans_lt (by linarith [hN m hm n hn])
  obtain ⟨z, hz⟩ := @cauchySeq_tendsto_of_complete P ℕ usualMetric.toUniformSpace _
    (CompleteSpace.prod (α := ℝ) (β := ℝ)) u h₀
  exact ⟨z, hz⟩

private lemma linear_test_bound {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) (q r : P) :
    |testFunction 1 a b r - testFunction 1 a b q| ≤ dist q r := by
  have hc : Continuous (fun k ↦ |testFunction k a b r - testFunction k a b q|) := by
    unfold testFunction spherical cosArg
    have hq : Continuous (fun k : ℝ ↦ Real.arccos (k * Real.cos q.1 / scale q.2)) :=
      Real.continuous_arccos.comp ((continuous_id.mul continuous_const).div_const _)
    have hr : Continuous (fun k : ℝ ↦ Real.arccos (k * Real.cos r.1 / scale r.2)) :=
      Real.continuous_arccos.comp ((continuous_id.mul continuous_const).div_const _)
    fun_prop
  have hclosure : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  haveI : NeBot (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  apply le_of_tendsto (hc.continuousWithinAt (s := Ioo (0 : ℝ) 1) (x := 1))
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioo (0 : ℝ) 1)] with k hk
  rw [rdist]
  exact (ENNReal.ofReal_le_iff_le_toReal (plane_edist_ne_top q r)).mp
    (testFunction_edist hk.1.le hk.2 hab q r)

private lemma comparison (q r : P) :
    (spherical 1 r - spherical 1 q) ^ 2 + (height r - height q) ^ 2 ≤ dist q r ^ 2 := by
  let A := spherical 1 r - spherical 1 q
  let B := height r - height q
  let L := Real.sqrt (A ^ 2 + B ^ 2)
  have hL : L ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  change A ^ 2 + B ^ 2 ≤ dist q r ^ 2
  rw [← hL]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg).2
  by_cases hzero : L = 0
  · change L ≤ dist q r
    rw [hzero]
    exact dist_nonneg
  · have he : (A / L) ^ 2 + (B / L) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hL, div_self (pow_ne_zero _ hzero)]
    have h := linear_test_bound he.le q r
    have h' : testFunction 1 (A / L) (B / L) r - testFunction 1 (A / L) (B / L) q = L := by
      unfold testFunction
      calc
        _ = (A ^ 2 + B ^ 2) / L := by
          dsimp only [A, B]
          ring
        _ = L := by rw [← hL]; field_simp
    rw [h', abs_of_nonneg (Real.sqrt_nonneg _)] at h
    exact h

private def axis (t : ℝ) : P := (t, 0)

private lemma spherical_axis {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ Real.pi) :
    spherical 1 (axis t) = t := by
  simpa [spherical, cosArg, scale, axis] using Real.arccos_cos h₀ h₁

private lemma dist_axis {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi) :
    dist (axis s) (axis t) = t - s := by
  apply le_antisymm
  · have hcd : ContDiff ℝ 1 axis := by unfold axis; fun_prop
    have hv (a : ℝ) : deriv axis a = (1, 0) :=
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a (0 : ℝ))).deriv
    have hv' : speed axis = fun _ ↦ 1 := by
      funext a
      simp [speed, axis, metricSq, hv]
    simpa [hv'] using dist_le_length hcd hst
  · have h := comparison (axis s) (axis t)
    rw [spherical_axis hs (hst.trans ht), spherical_axis (hs.trans hst) ht] at h
    exact (sq_le_sq₀ (sub_nonneg.mpr hst) dist_nonneg).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans h)

private def equator (t : unitInterval) : P := axis (Real.pi * (t : ℝ))

private lemma equator_minimizing :
    OMA.S_mo_159715.IsMinimizingGeodesic (axis 0) (axis Real.pi) equator := by
  refine ⟨by simp [equator], by simp [equator], ?_⟩
  intro s t
  have hπ := Real.pi_pos
  have hb (u : unitInterval) : Real.pi * (u : ℝ) ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hπ.le u.2.1, mul_le_of_le_one_right hπ.le u.2.2⟩
  rw [dist_axis le_rfl hπ.le le_rfl]
  by_cases h : (s : ℝ) ≤ t
  · rw [equator, equator, dist_axis (hb s).1 (by gcongr) (hb t).2,
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have ht := (le_of_not_ge h)
    rw [dist_comm (equator s) (equator t), equator, equator,
      dist_axis (hb t).1 (by gcongr) (hb s).2, abs_of_nonneg (sub_nonneg.mpr ht)]
    ring

private lemma minimizing_equator_unique (γ : unitInterval → P)
    (hγ : OMA.S_mo_159715.IsMinimizingGeodesic (axis 0) (axis Real.pi) γ) : γ = equator := by
  have hπ := Real.pi_pos
  have hd : dist (axis 0) (axis Real.pi) = Real.pi := by
    rw [dist_axis le_rfl hπ.le le_rfl, sub_zero]
  have h₀ (t : unitInterval) : dist (axis 0) (γ t) = Real.pi * (t : ℝ) := by
    rw [← hγ.1, hγ.2.2, hd]
    simp [abs_of_nonneg t.2.1]
  have h₁ (t : unitInterval) : dist (γ t) (axis Real.pi) = Real.pi * (1 - (t : ℝ)) := by
    rw [← hγ.2.1, hγ.2.2, hd]
    rw [show ((1 : unitInterval) : ℝ) = 1 by rfl, abs_of_nonpos (sub_nonpos.mpr t.2.2)]
    ring
  have hA (t : unitInterval) : spherical 1 (γ t) = Real.pi * (t : ℝ) := by
    have hl := comparison (axis 0) (γ t)
    have hr := comparison (γ t) (axis Real.pi)
    rw [spherical_axis le_rfl hπ.le, sub_zero, h₀] at hl
    rw [spherical_axis hπ.le le_rfl, h₁] at hr
    have hL : spherical 1 (γ t) ≤ Real.pi * (t : ℝ) :=
      (sq_le_sq₀ (Real.arccos_nonneg _) (mul_nonneg hπ.le t.2.1)).mp
        ((le_add_of_nonneg_right (sq_nonneg _)).trans hl)
    have hR : Real.pi - spherical 1 (γ t) ≤ Real.pi * (1 - (t : ℝ)) :=
      (sq_le_sq₀ (sub_nonneg.mpr (Real.arccos_le_pi _))
        (mul_nonneg hπ.le (sub_nonneg.mpr t.2.2))).mp
        ((le_add_of_nonneg_right (sq_nonneg _)).trans hr)
    linarith
  have hB (t : unitInterval) : (γ t).2 = 0 := by
    have hl := comparison (axis 0) (γ t)
    rw [spherical_axis le_rfl hπ.le, sub_zero, h₀, hA] at hl
    have hz : (height (γ t) - height (axis 0)) ^ 2 = 0 := by nlinarith
    have hw : height (γ t) - height (axis 0) = 0 := by nlinarith
    simp [height, axis] at hw
    nlinarith
  have hcont : Continuous γ := by
    apply (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Real.pi) _).continuous
    intro s t
    rw [hγ.2.2, hd, Real.coe_toNNReal _ hπ.le]
    rfl
  let f (t : ℝ) := (γ (projIcc 0 1 zero_le_one t)).1
  have hf : Continuous f := continuous_fst.comp (hcont.comp continuous_projIcc)
  have ha (t : unitInterval) : spherical 1 (axis ((γ t).1)) = Real.pi * (t : ℝ) := by
    rw [← hA]
    congr 2
    exact Prod.ext rfl (hB t).symm
  have hend₀ : f 0 = 0 := by simp [f, hγ.1, axis]
  have hend₁ : f 1 = Real.pi := by simp [f, hγ.2.1, axis]
  have hproj {t : ℝ} (ht : t ∈ Icc 0 1) : (projIcc 0 1 zero_le_one t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hfa {t : ℝ} (ht : t ∈ Icc 0 1) : spherical 1 (axis (f t)) = Real.pi * t := by
    simpa only [f, hproj ht] using ha (projIcc 0 1 zero_le_one t)
  funext t
  have hft : f t = (γ t).1 := by simp [f, projIcc_of_mem zero_le_one t.2]
  have hft₀ : 0 ≤ f t := by
    by_contra! hn
    obtain ⟨u, hu, hu₀⟩ := intermediate_value_Icc t.2.2 hf.continuousOn
      (show 0 ∈ Icc (f t) (f 1) by rw [hend₁]; exact ⟨hn.le, hπ.le⟩)
    have hwu := hfa ⟨t.2.1.trans hu.1, hu.2⟩
    rw [hu₀, spherical_axis le_rfl hπ.le] at hwu
    have hu' : u = 0 := by nlinarith
    have ht' : (t : ℝ) = 0 := le_antisymm (hu' ▸ hu.1) t.2.1
    rw [ht', hend₀] at hn
    exact lt_irrefl _ hn
  have hft₁ : f t ≤ Real.pi := by
    by_contra! hn
    obtain ⟨u, hu, hu₁⟩ := intermediate_value_Icc t.2.1 hf.continuousOn
      (show Real.pi ∈ Icc (f 0) (f t) by rw [hend₀]; exact ⟨hπ.le, hn.le⟩)
    have hwu := hfa ⟨hu.1, hu.2.trans t.2.2⟩
    rw [hu₁, spherical_axis hπ.le le_rfl] at hwu
    have hu' : u = 1 := by nlinarith
    have ht' : (t : ℝ) = 1 := le_antisymm t.2.2 (hu' ▸ hu.2)
    rw [ht', hend₁] at hn
    exact lt_irrefl _ hn
  have he := hfa t.2
  rw [spherical_axis hft₀ hft₁, hft] at he
  exact Prod.ext he (hB t)

private def trial (a b e t : ℝ) : P :=
  (Real.pi * t, e * (a * Real.sin (Real.pi * t) + b * t))

private lemma trial_dist {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 1000)
    {e : ℝ} (he : e = 1 ∨ e = -1) :
    dist (axis 0) (Real.pi, e * (1000 * a ^ 3)) ≤ Real.pi - a ^ 4 := by
  let b := 1000 * a ^ 3
  let γ := trial a b e
  let y (t : ℝ) := a * Real.sin (Real.pi * t) + b * t
  let w (t : ℝ) := a * (Real.pi * Real.cos (Real.pi * t)) + b
  let J (t : ℝ) := a ^ 2 / 2 * (Real.sin (Real.pi * t) * Real.cos (Real.pi * t)) +
    a * b * (t * Real.cos (Real.pi * t))
  let J' (t : ℝ) := a ^ 2 / 2 *
    ((Real.pi * Real.cos (Real.pi * t)) * Real.cos (Real.pi * t) +
      Real.sin (Real.pi * t) * (-(Real.pi * Real.sin (Real.pi * t)))) +
    a * b * (Real.cos (Real.pi * t) + t * (-(Real.pi * Real.sin (Real.pi * t))))
  have hγ : ContDiff ℝ 1 γ := by unfold γ trial; fun_prop
  have hJ : ∀ t : ℝ, HasDerivAt J (J' t) t := by
    intro t
    have h₁ := (hasDerivAt_id t).const_mul Real.pi
    have hs := h₁.sin
    have hc := h₁.cos
    convert! (((hs.mul hc).const_mul (a ^ 2 / 2)).add
      (((hasDerivAt_id t).mul hc).const_mul (a * b))) using 1 <;>
      simp [J, J', id] <;> ring
  have hvel (t : ℝ) : deriv γ t = (Real.pi, e * w t) := by
    have h₁ : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h₂ : HasDerivAt (fun u : ℝ ↦ e * (a * Real.sin (Real.pi * u) + b * u))
        (e * w t) t := by
      convert! ((h₁.sin.const_mul a).add ((hasDerivAt_id t).const_mul b)).const_mul e
        using 1 <;> simp [w, id, mul_comm Real.pi (Real.cos _)]
    exact (h₁.prodMk h₂).deriv
  have hpi₀ := Real.pi_pos
  have hpi₃ := Real.pi_gt_three
  have hpi₄ := Real.pi_lt_four
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : b ≤ a ^ 2 := by
    dsimp [b]
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1 - 1000 * a by linarith)]
  have hb' : b ≤ a := by nlinarith [mul_nonneg ha.le (show 0 ≤ 1 - a by linarith)]
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      speed γ t ≤ Real.pi + J' t + 100 * a ^ 4 := by
    have hpt : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hy : |y t| ≤ 2 * a := by
      dsimp [y]
      calc
        _ ≤ |a * Real.sin (Real.pi * t)| + |b * t| := abs_add_le _ _
        _ ≤ a + b := by
          simp only [abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hb]
          exact add_le_add (mul_le_of_le_one_right ha.le (Real.abs_sin_le_one _))
            (mul_le_of_le_one_right hb hpt)
        _ ≤ _ := by linarith
    have hw : |w t| ≤ 5 * a := by
      dsimp [w]
      calc
        _ ≤ |a * (Real.pi * Real.cos (Real.pi * t))| + |b| := abs_add_le _ _
        _ ≤ a * 4 + b := by
          simp only [abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hb, abs_of_nonneg hpi₀.le]
          exact add_le_add_left (mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_right hpi₀.le (Real.abs_cos_le_one _)).trans hpi₄.le) ha.le) _
        _ ≤ _ := by linarith
    have hy₂ : y t ^ 2 ≤ (2 * a) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hw₂ : w t ^ 2 ≤ (5 * a) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
    have hb₂ : b ^ 2 ≤ a ^ 4 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ hb hab 2
    have hy₄ : y t ^ 4 ≤ (2 * a) ^ 4 := by
      simpa only [pow_abs, abs_of_nonneg (show 0 ≤ y t ^ 4 by positivity)] using
        pow_le_pow_left₀ (abs_nonneg _) hy 4
    have hcross : y t ^ 2 * w t ^ 2 ≤ (2 * a) ^ 2 * (5 * a) ^ 2 :=
      mul_le_mul hy₂ hw₂ (sq_nonneg _) (sq_nonneg _)
    have hp₄ : Real.pi ^ 2 * y t ^ 4 ≤ (4 : ℝ) ^ 2 * (2 * a) ^ 4 :=
      mul_le_mul (pow_le_pow_left₀ hpi₀.le hpi₄.le 2) hy₄ (by positivity) (by positivity)
    have hid : w t ^ 2 - Real.pi ^ 2 * y t ^ 2 =
        2 * Real.pi * J' t + b ^ 2 - (Real.pi * b * t) ^ 2 := by
      dsimp only [w, y, J']
      ring
    have hsq : speed γ t ^ 2 =
        (1 - y t ^ 2 + y t ^ 4) * Real.pi ^ 2 + (1 + y t ^ 2) * w t ^ 2 := by
      unfold speed
      rw [Real.sq_sqrt ((sq_nonneg _).trans (sq_le_metricSq_snd _ _)), hvel]
      change metricSq (e * y t) (Real.pi, e * w t) = _
      rcases he with rfl | rfl <;> simp [metricSq] <;> ring
    have hraw : speed γ t ^ 2 ≤ Real.pi ^ 2 + 2 * Real.pi * J' t + 400 * a ^ 4 := by
      rw [hsq]
      nlinarith [sq_nonneg (Real.pi * b * t), (show 0 ≤ a ^ 4 by positivity)]
    have hcoef : 400 * a ^ 4 ≤ 2 * Real.pi * (100 * a ^ 4) := by
      nlinarith [mul_nonneg (show 0 ≤ Real.pi - 3 by linarith) (show 0 ≤ a ^ 4 by positivity)]
    apply le_of_mul_le_mul_left (a := 2 * Real.pi) _ (by positivity)
    nlinarith [sq_nonneg (speed γ t - Real.pi)]
  have hcJ' : Continuous J' := by dsimp [J']; fun_prop
  have hg : Continuous (fun t ↦ Real.pi + J' t + 100 * a ^ 4) :=
    (continuous_const.add hcJ').add continuous_const
  have hmon := intervalIntegral.integral_mono_on (μ := volume) (f := speed γ)
    (g := fun t ↦ Real.pi + J' t + 100 * a ^ 4)
    (show (0 : ℝ) ≤ 1 by norm_num)
    ((continuous_speed hγ).intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) hspeed
  have hIntegral : ∫ t in (0 : ℝ)..1, Real.pi + J' t + 100 * a ^ 4 =
      Real.pi - a * b + 100 * a ^ 4 := by
    have hc (c : ℝ) : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hJint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hJ t)
      (hcJ'.intervalIntegrable 0 1)
    have hsum := intervalIntegral.integral_add (hc Real.pi) (hcJ'.intervalIntegrable 0 1)
    have hsum' := intervalIntegral.integral_add ((hc Real.pi).add (hcJ'.intervalIntegrable 0 1))
      (hc (100 * a ^ 4))
    calc
      _ = (∫ t in (0 : ℝ)..1, Real.pi + J' t) + ∫ t in (0 : ℝ)..1, 100 * a ^ 4 := hsum'
      _ = _ := by rw [hsum, hJint]; simp [J]; ring
  have hpath := dist_le_length hγ (show (0 : ℝ) ≤ 1 by norm_num)
  have hγ₀ : γ 0 = axis 0 := by simp [γ, trial, axis]
  have hγ₁ : γ 1 = (Real.pi, e * b) := by simp [γ, trial]
  rw [hγ₀, hγ₁] at hpath
  rw [hIntegral] at hmon
  change dist (axis 0) (Real.pi, e * b) ≤ _
  exact hpath.trans (hmon.trans (by dsimp [b]; nlinarith [show 0 ≤ a ^ 4 by positivity]))


private lemma local_quadratic (f : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ y : ℝ, |y| < δ → |f y - (f 0 + y * deriv f 0)| ≤ C * y ^ 2 := by
  have hc : ContinuousAt (iteratedDeriv 2 f) 0 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hf.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  let C := |iteratedDeriv 2 f 0| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hfirst : ∀ᶠ y in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f y := hf.eventually (by norm_num)
  have hsecond : ∀ᶠ y in 𝓝 (0 : ℝ), |iteratedDeriv 2 f y| < C :=
    hc.abs.eventually_lt continuousAt_const (by dsimp [C]; linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hfirst.and hsecond)
  refine ⟨δ, C, hδ, hC, fun y hy ↦ ?_⟩
  by_cases hzero : y = 0
  · simp [hzero]
  have hmem (z : ℝ) (hz : z ∈ uIcc 0 y) : z ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hy' := abs_lt.mp hy
    rcases le_total 0 y with h | h
    · rw [uIcc_of_le h] at hz
      exact ⟨by linarith [hz.1], hz.2.trans_lt hy'.2⟩
    · rw [uIcc_of_ge h] at hz
      exact ⟨hy'.1.trans_le hz.1, by linarith [hz.2]⟩
  have hcd : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) f (uIcc 0 y) :=
    fun z hz ↦ (hball (hmem z hz)).1.contDiffWithinAt
  obtain ⟨z, hz, hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) (Ne.symm hzero) hcd
  have hu : UniqueDiffWithinAt ℝ (uIcc 0 y) 0 :=
    uniqueDiffOn_uIcc (Ne.symm hzero) 0 left_mem_uIcc
  have hd : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have ht : taylorWithinEval f 1 (uIcc 0 y) 0 y = f 0 + y * deriv f 0 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, taylorWithinEval_succ]
    simp [hd.hasDerivAt.hasDerivWithinAt.derivWithin hu, smul_eq_mul]
  rw [ht, sub_zero] at hr
  rw [hr, abs_div, abs_mul, abs_of_nonneg (sq_nonneg y)]
  norm_num [Nat.factorial]
  have hb := (hball (hmem z (uIoo_subset_uIcc_self hz))).2
  nlinarith [mul_le_mul_of_nonneg_right hb.le (sq_nonneg y),
    mul_nonneg hC.le (sq_nonneg y)]

private lemma radial_not_contDiff :
    ¬ ContDiffAt ℝ 2 (fun y : ℝ ↦ dist (axis 0) (Real.pi, y)) 0 := by
  let f (y : ℝ) := dist (axis 0) (Real.pi, y)
  intro hf
  obtain ⟨δ, C, hδ, hC, hrem⟩ := local_quadratic f hf
  let a : ℝ := min (1 / 1000) (min (δ / 2) (1 / (1000000 * (C + 1))))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₀ : a ≤ 1 / 1000 := min_le_left _ _
  have haδ : a ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have haC : a ≤ 1 / (1000000 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let b : ℝ := 1000 * a ^ 3
  have hb : 0 < b := by dsimp [b]; positivity
  have hbδ : b < δ := by
    have hb' : b ≤ a ^ 2 := by
      dsimp [b]
      nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1 - 1000 * a by linarith)]
    nlinarith [mul_nonneg ha.le (show 0 ≤ 1 - a by linarith)]
  have hp : f b ≤ Real.pi - a ^ 4 := by
    simpa [f, b] using trial_dist ha ha₀ (e := 1) (Or.inl rfl)
  have hm : f (-b) ≤ Real.pi - a ^ 4 := by
    simpa [f, b] using trial_dist ha ha₀ (e := -1) (Or.inr rfl)
  have hfp : |f b - (f 0 + b * deriv f 0)| ≤ C * b ^ 2 :=
    hrem b (by rwa [abs_of_pos hb])
  have hfm : |f (-b) - (f 0 + (-b) * deriv f 0)| ≤ C * (-b) ^ 2 :=
    hrem (-b) (by rwa [abs_neg, abs_of_pos hb])
  have hf₀ : f 0 = Real.pi := by
    change dist (axis 0) (axis Real.pi) = Real.pi
    rw [dist_axis le_rfl Real.pi_pos.le le_rfl, sub_zero]
  have hbad : a ^ 4 ≤ C * b ^ 2 := by
    rw [hf₀] at hfp hfm
    linarith [(abs_le.mp hfp).1, (abs_le.mp hfm).1, hp, hm]
  have hsmall : 1000000 * C * a ^ 2 < 1 := by
    have h := (le_div_iff₀ (show 0 < 1000000 * (C + 1) by positivity)).mp haC
    have h' := mul_le_mul_of_nonneg_right h ha.le
    nlinarith [mul_nonneg (sq_nonneg a) (show (0 : ℝ) ≤ 1000000 by norm_num)]
  have := mul_lt_mul_of_pos_right hsmall (show 0 < a ^ 4 by positivity)
  dsimp [b] at hbad
  nlinarith [hbad]

universe u v

private abbrev LP := ULift.{u} (ULift.{0} P)
private abbrev LM := ULift.{v} P

private abbrev ld : LP.{u} ≃L[ℝ] P :=
  ContinuousLinearEquiv.ulift.trans ContinuousLinearEquiv.ulift

private abbrev lc : LM.{v} ≃ₜ LP.{u} := Homeomorph.ulift.trans ld.symm.toHomeomorph

local instance : ChartedSpace LP.{u} LM.{v} := lc.isOpenEmbedding.singletonChartedSpace

local instance : IsManifold 𝓘(ℝ, LP.{u}) ∞ LM.{v} :=
  lc.isOpenEmbedding.isManifold_singleton

private lemma coord_smooth : ContMDiff 𝓘(ℝ, LP.{u}) 𝓘(ℝ, LP.{u}) ∞ (lc : LM.{v} → LP.{u}) :=
  contMDiff_isOpenEmbedding lc.isOpenEmbedding

private lemma embedding_symm_eq (c : LM.{v} ≃ₜ LP.{u}) :
    ((c.isOpenEmbedding.toOpenPartialHomeomorph c).symm : LP.{u} → LM.{v}) = c.symm := by
  funext x
  apply c.injective
  rw [c.apply_symm_apply]
  exact c.isOpenEmbedding.toOpenPartialHomeomorph_right_inv c (c.surjective x)

private lemma coord_symm_smooth :
    ContMDiff 𝓘(ℝ, LP.{u}) 𝓘(ℝ, LP.{u}) ∞ (lc.symm : LP.{u} → LM.{v}) := by
  have h := contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, LP.{u})) (n := ∞)
    lc.isOpenEmbedding
  rw [lc.surjective.range_eq, contMDiffOn_univ] at h
  rwa [embedding_symm_eq] at h

private lemma down_smooth : ContMDiff 𝓘(ℝ, LP.{u}) 𝓘(ℝ, P) ∞ (ULift.down : LM.{v} → P) :=
  ld.toContinuousLinearMap.contDiff.contMDiff.comp coord_smooth

private lemma up_smooth : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LP.{u}) ∞ (ULift.up : P → LM.{v}) :=
  coord_symm_smooth.comp ld.symm.toContinuousLinearMap.contDiff.contMDiff

private lemma lift_chart_eq (q : LM.{v}) :
    (extChartAt 𝓘(ℝ, LP.{u}) q : LM.{v} → LP.{u}) = lc := rfl

private lemma lift_chart_symm_eq (q : LM.{v}) :
    ((extChartAt 𝓘(ℝ, LP.{u}) q).symm : LP.{u} → LM.{v}) = lc.symm :=
  embedding_symm_eq _

set_option synthInstance.maxHeartbeats 200000 in
private lemma down_mfderiv (q : LM.{v}) :
    mfderiv 𝓘(ℝ, LP.{u}) 𝓘(ℝ, P) ULift.down q = (show TangentSpace 𝓘(ℝ, LP.{u}) q →L[ℝ]
      TangentSpace 𝓘(ℝ, P) q.down from ld.toContinuousLinearMap) := by
  apply HasMFDerivAt.mfderiv
  refine ⟨down_smooth.{u,v}.continuous.continuousAt, ?_⟩
  rw [writtenInExtChartAt, lift_chart_symm_eq]
  change HasFDerivWithinAt (ld : LP.{u} → P) ld.toContinuousLinearMap _ _
  exact ld.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt

local instance : NormedAddCommGroup (LP.{u} →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedAddCommGroup (LP.{u} →L[ℝ] LP.{u} →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private def liftBilinear (q : LP.{u}) : LP.{u} →L[ℝ] LP.{u} →L[ℝ] ℝ :=
  (bilinear q.down.down).bilinearComp ld.toContinuousLinearMap ld.toContinuousLinearMap

set_option synthInstance.maxHeartbeats 200000 in
private lemma contDiff_liftBilinear : ContDiff ℝ ∞ liftBilinear.{u} := by
  let C := LP.{u} →L[ℝ] LP.{u} →L[ℝ] ℝ
  let A := (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (pr₁.comp ld.toContinuousLinearMap) (pr₁.comp ld.toContinuousLinearMap)
  let B := (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (pr₂.comp ld.toContinuousLinearMap) (pr₂.comp ld.toContinuousLinearMap)
  let L₁ : ℝ →L[ℝ] C := (ContinuousLinearMap.id ℝ ℝ).smulRight A
  let L₂ : ℝ →L[ℝ] C := (ContinuousLinearMap.id ℝ ℝ).smulRight B
  have h₁ : ContDiff ℝ ∞ (fun q : LP.{u} ↦ 1 - (pr₂.comp ld.toContinuousLinearMap) q ^ 2 +
      (pr₂.comp ld.toContinuousLinearMap) q ^ 4) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun q : LP.{u} ↦ 1 + (pr₂.comp ld.toContinuousLinearMap) q ^ 2) := by fun_prop
  have hL₁ : ContDiff ℝ ∞ (L₁ : ℝ → C) := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := C) L₁
  have hL₂ : ContDiff ℝ ∞ (L₂ : ℝ → C) := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := C) L₂
  convert (hL₁.comp h₁).add (hL₂.comp h₂) using 1
  funext q
  ext x y
  simp [liftBilinear, bilinear, A, B, L₁, L₂, Function.comp_def]
  rfl

local instance : ContinuousSMul ℝ LP.{u} := by
  refine ⟨?_⟩
  exact ld.symm.continuous.comp (continuous_fst.smul (ld.continuous.comp continuous_snd))

set_option synthInstance.maxHeartbeats 200000 in
private lemma lift_symmL (p q : LM.{v}) :
    (trivializationAt LP.{u} (TangentSpace 𝓘(ℝ, LP.{u})) p).symmL ℝ q =
      (1 : LP.{u} →L[ℝ] LP.{u}) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (show q ∈ (chartAt LP.{u} p).source from mem_univ _)]
  simp only [tangentBundleCore_coordChange]
  change fderivWithin ℝ ((extChartAt 𝓘(ℝ, LP.{u}) q) ∘ (extChartAt 𝓘(ℝ, LP.{u}) p).symm)
    (range (modelWithCornersSelf ℝ LP.{u})) _ = _
  have hcomp : (lc.{u,v} : LM.{v} → LP.{u}) ∘ lc.{u,v}.symm = id :=
    funext (fun z ↦ lc.{u,v}.apply_symm_apply z)
  rw [lift_chart_eq, lift_chart_symm_eq, hcomp]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := LP.{u}) (F := LP.{u}) (ContinuousLinearMap.id ℝ LP.{u})

set_option synthInstance.maxHeartbeats 200000 in
private def liftMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, LP.{u}) ∞ LP.{u}
      (fun q : LM.{v} ↦ TangentSpace 𝓘(ℝ, LP.{u}) q) where
  inner q := liftBilinear (lc q)
  symm q x y := bilinear_symm q.down x.down.down y.down.down
  pos q x hx := bilinear_pos q.down x.down.down (fun h ↦ hx (ULift.ext _ _ (ULift.ext _ _ h)))
  isVonNBounded q := by
    refine ((bilinear_bounded q.down).image ld.symm.toContinuousLinearMap).subset ?_
    intro x hx
    exact ⟨ld x, hx, ld.symm_apply_apply x⟩
  contMDiff := by
    intro p
    erw [contMDiffAt_section]
    have h : ∀ q : LM.{v}, (trivializationAt (LP.{u} →L[ℝ] LP.{u} →L[ℝ] ℝ)
        (fun x : LM.{v} ↦ TangentSpace 𝓘(ℝ, LP.{u}) x →L[ℝ]
          TangentSpace 𝓘(ℝ, LP.{u}) x →L[ℝ] ℝ)
        p ⟨q, liftBilinear (lc q)⟩).2 = liftBilinear (lc q) := by
      intro q
      erw [hom_trivializationAt_apply]
      apply ContinuousLinearMap.ext
      intro x
      apply ContinuousLinearMap.ext
      intro y
      have ht : q ∈ (trivializationAt LP.{u} (TangentSpace 𝓘(ℝ, LP.{u})) p).baseSet := mem_univ _
      have hr : q ∈ (trivializationAt ℝ (Bundle.Trivial LM.{v} ℝ) p).baseSet := mem_univ _
      erw [inCoordinates_apply_eq₂ ht ht hr]
      rw [← Trivialization.symmL_apply (R := ℝ) _ ht,
        ← Trivialization.symmL_apply (R := ℝ) _ ht, lift_symmL]
      change (Bundle.Trivial.trivialization LM.{v} ℝ).linearMapAt ℝ q _ = _
      simp only [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply]
      rfl
    simp only [h]
    exact (contDiff_liftBilinear.contMDiff.comp coord_smooth).contMDiffAt

local instance : RiemannianBundle (fun q : LM.{v} ↦ TangentSpace 𝓘(ℝ, LP.{u}) q) :=
  ⟨liftMetric.toRiemannianMetric⟩

local instance : IsContMDiffRiemannianBundle 𝓘(ℝ, LP.{u}) ∞ LP.{u}
    (fun q : LM.{v} ↦ TangentSpace 𝓘(ℝ, LP.{u}) q) :=
  ⟨liftMetric.inner, liftMetric.contMDiff, fun _ _ _ ↦ rfl⟩

private lemma lift_enorm (q : LM.{v}) (x : TangentSpace 𝓘(ℝ, LP.{u}) q) :
    ‖x‖ₑ = ‖(show TangentSpace 𝓘(ℝ, P) q.down from x.down.down)‖ₑ := by
  let y : TangentSpace 𝓘(ℝ, P) q.down := x.down.down
  have h : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    calc
      ‖x‖ ^ 2 = inner ℝ x x := (real_inner_self_eq_norm_sq x).symm
      _ = metricSq q.down.2 y := bilinear_self _ _
      _ = ‖y‖ ^ 2 := (tangent_norm_sq q.down y).symm
  change ‖x‖ₑ = ‖y‖ₑ
  rw [← ofReal_norm, ← ofReal_norm, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h]

private lemma lift_length {γ : ℝ → LM.{v}} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, LP.{u}) 1 γ) :
    pathELength 𝓘(ℝ, LP.{u}) γ 0 1 = pathELength 𝓘(ℝ, P) (ULift.down ∘ γ) 0 1 := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  have hdown := down_smooth.{u,v}.of_le (ENat.LEInfty.out (m := 1))
  rw [mfderiv_comp_apply t (hdown.mdifferentiable one_ne_zero (γ t))
      (hγ.mdifferentiable one_ne_zero t), down_mfderiv]
  exact lift_enorm _ _

private lemma lift_riemannianEDist (q r : LM.{v}) :
    riemannianEDist 𝓘(ℝ, LP.{u}) q r = riemannianEDist 𝓘(ℝ, P) q.down r.down := by
  apply le_antisymm
  · by_contra! hn
    obtain ⟨γ, h₀, h₁, hγ, hlen, _, _⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hn zero_lt_one
    have hg := (up_smooth.{u,v}.of_le (ENat.LEInfty.out (m := 1))).comp hγ
    have hp := riemannianEDist_le_pathELength hg.contMDiffOn
      (show (ULift.up ∘ γ) 0 = q by simp [h₀])
      (show (ULift.up ∘ γ) 1 = r by simp [h₁]) zero_le_one
    rw [lift_length hg] at hp
    exact (not_lt_of_ge hp) hlen
  · by_contra! hn
    obtain ⟨γ, h₀, h₁, hγ, hlen, _, _⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hn zero_lt_one
    have hg := (down_smooth.{u,v}.of_le (ENat.LEInfty.out (m := 1))).comp hγ
    have hp := riemannianEDist_le_pathELength hg.contMDiffOn
      (show (ULift.down ∘ γ) 0 = q.down by simp [h₀])
      (show (ULift.down ∘ γ) 1 = r.down by simp [h₁]) zero_le_one
    rw [← lift_length hγ] at hp
    exact (not_lt_of_ge hp) hlen

local instance : IsRiemannianManifold 𝓘(ℝ, LP.{u}) LM.{v} :=
  ⟨fun q r ↦ (lift_riemannianEDist q r).symm⟩

private lemma counterexample :
    ¬ (type_of% @OMA.S_mo_159715.main.{u,v}) := by
  intro h
  let p : LM.{v} := ULift.up (axis 0)
  let x : LM.{v} := ULift.up (axis Real.pi)
  have hne : x ≠ p := fun h ↦ Real.pi_ne_zero (congrArg (fun q : LM.{v} ↦ q.down.1) h)
  let e : unitInterval → LM.{v} := ULift.up ∘ equator
  have huniq : ∃! γ : unitInterval → LM.{v}, OMA.S_mo_159715.IsMinimizingGeodesic p x γ := by
    refine ⟨e, ⟨congrArg ULift.up equator_minimizing.1, congrArg ULift.up equator_minimizing.2.1,
      equator_minimizing.2.2⟩, ?_⟩
    intro γ hγ
    have h' : OMA.S_mo_159715.IsMinimizingGeodesic (axis 0) (axis Real.pi) (ULift.down ∘ γ) :=
      ⟨congrArg ULift.down hγ.1, congrArg ULift.down hγ.2.1, hγ.2.2⟩
    exact funext (fun t ↦ ULift.ext _ _ (congrFun (minimizing_equator_unique _ h') t))
  letI : FiniteDimensional ℝ LP.{u} := ld.symm.toLinearEquiv.finiteDimensional
  obtain ⟨U, hU, hx, hs⟩ := h (E := LP.{u}) (M := LM.{v}) p x hne huniq
  have hAt := hs.contMDiffAt (hU.mem_nhds hx)
  let g (y : ℝ) : P := (Real.pi, y)
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, P) ∞ g := by
    apply ContDiff.contMDiff
    unfold g
    fun_prop
  have hg' := up_smooth.comp hg
  apply radial_not_contDiff
  exact ((hAt.comp 0 hg'.contMDiffAt).contDiffAt).of_le (ENat.LEInfty.out (m := 2))

end

end OMA.Mo159715

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159715.main) :=
  OMA.Mo159715.counterexample
