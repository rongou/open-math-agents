import OMAStatements.S_mo_497582

/-
Crux: Let S be the unit sphere in EuclideanSpace ℝ (Fin 3), with its
standard stereographic smooth atlas and the metric g induced by the
Euclidean inner product via the differential of the inclusion.
For every λ : ℝ and every β : OneForm 2 S, if β is smooth, β ≠ 0, and
for every p : S, every x : Coordinates 2 in (chart 2 p).target and
every k : Fin 2, hodgeLaplacianOne (metricMatrix g p)
(coefficients β p) k x = λ * coefficients β p k x, then 2 ≤ λ.
-/

open OMA.S_mo_497582
open scoped Manifold ContDiff RealInnerProductSpace Topology
open Bundle Set Metric Filter

namespace OMA.SphereTwo

noncomputable section

universe u

private abbrev E : Type u := ULift.{u} (EuclideanSpace ℝ (Fin 3))

private instance : InnerProductSpace ℝ E where
  inner v w := inner ℝ v.down w.down
  norm_sq_eq_re_inner v := by
    change ‖v.down‖ ^ 2 = _
    exact InnerProductSpace.norm_sq_eq_re_inner v.down
  conj_inner_symm v w := by
    exact InnerProductSpace.conj_inner_symm v.down w.down
  add_left v w z := by
    exact InnerProductSpace.add_left v.down w.down z.down
  smul_left v w r := by
    exact InnerProductSpace.smul_left v.down w.down r
private abbrev S := sphere (0 : E) 1

private instance : Fact (Module.finrank ℝ E = 2 + 1) :=
  ⟨by rw [finrank_ulift, finrank_euclideanSpace_fin]⟩

private def inclusionDifferential (p : S) :
    Tangent 2 p →L[ℝ] E :=
  mfderiv 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, E) Subtype.val p

private def inducedInner (p : S) :
    Tangent 2 p →L[ℝ] Tangent 2 p →L[ℝ] ℝ :=
  let L : Coordinates 2 →L[ℝ] E := inclusionDifferential p
  ContinuousLinearMap.bilinearComp (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) L L

open ContinuousLinearMap in
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem inducedInner_smooth :
    ContMDiff 𝓘(ℝ, Coordinates 2)
      (𝓘(ℝ, Coordinates 2).prod
        𝓘(ℝ, Coordinates 2 →L[ℝ] Coordinates 2 →L[ℝ] ℝ)) ∞
      (fun p : S ↦ TotalSpace.mk' (Coordinates 2 →L[ℝ] Coordinates 2 →L[ℝ] ℝ)
        p (inducedInner p)) := by
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let A := inTangentCoordinates 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, E)
    (id : S → S) (Subtype.val : S → E) inclusionDifferential p
  have hA : ContMDiffAt 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, Coordinates 2 →L[ℝ] E) ∞ A p :=
    ((contMDiff_coe_sphere (n := 2) (m := ∞) p).mfderiv_const (m := ∞) (by simp))
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let L : (Coordinates 2 →L[ℝ] E) →L[ℝ] E →L[ℝ] Coordinates 2 →L[ℝ] ℝ :=
    ContinuousLinearMap.precompL (Coordinates 2) B
  have hL : ContMDiff 𝓘(ℝ, Coordinates 2 →L[ℝ] E)
      𝓘(ℝ, E →L[ℝ] Coordinates 2 →L[ℝ] ℝ) ∞ L := by
    apply ContDiff.contMDiff
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := Coordinates 2 →L[ℝ] E) (F := E →L[ℝ] Coordinates 2 →L[ℝ] ℝ) L
  have hLA : ContMDiffAt 𝓘(ℝ, Coordinates 2) 𝓘(ℝ, E →L[ℝ] Coordinates 2 →L[ℝ] ℝ) ∞
      (fun q ↦ L (A q)) p := hL.contMDiffAt.comp p hA
  have hC := hLA.clm_comp hA
  apply hC.congr_of_eventuallyEq
  filter_upwards [(chartAt (Coordinates 2) p).open_source.mem_nhds (mem_chart_source _ p)]
    with q hq
  have hq' : q ∈ (trivializationAt (Coordinates 2) (Tangent 2 : S → Type) p).baseSet := hq
  ext v w
  rw [inCoordinates_apply_eq₂ hq' hq' (by simp)]
  simp only [L, ContinuousLinearMap.precompL_apply, A, inTangentCoordinates, inCoordinates, id,
    TangentBundle.continuousLinearMapAt_model_space]
  have hq'' : q ∈
      (trivializationAt (Coordinates 2) (TangentSpace 𝓘(ℝ, Coordinates 2) : S → Type) p).baseSet := hq
  simp only [inducedInner, ContinuousLinearMap.bilinearComp_apply,
    Trivial.fiberBundle_trivializationAt', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_apply, Trivialization.symmL_apply _ hq'', B, innerSL_apply_apply]
  rw [Trivialization.linearMapAt_apply]
  have hqR : q ∈ (Trivial.trivialization S ℝ).baseSet := Set.mem_univ q
  rw [if_pos hqR]
  have hA' (z : Coordinates 2) :
      ((1 : E →L[ℝ] E).comp ((inclusionDifferential q).comp
        ((trivializationAt (Coordinates 2) (Tangent 2 : S → Type) p).symmL ℝ q))) z =
      inclusionDifferential q
        ((trivializationAt (Coordinates 2) (Tangent 2 : S → Type) p).symm q z) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hq']
  rw [ContinuousLinearMap.precompL_apply]
  exact (real_inner_comm
    (inclusionDifferential q
      ((trivializationAt (Coordinates 2) (Tangent 2 : S → Type) p).symm q w))
    (inclusionDifferential q
      ((trivializationAt (Coordinates 2) (Tangent 2 : S → Type) p).symm q v))).trans
    (congrArg₂ (fun a b : E ↦ ⟪a,b⟫) (hA' w).symm (hA' v).symm)

private def roundMetric : OMA.S_mo_497582.Metric 2 S where
  inner := inducedInner
  symm p v w := real_inner_comm (inclusionDifferential p w) (inclusionDifferential p v)
  pos p v hv := by
    change 0 < ⟪inclusionDifferential p v, inclusionDifferential p v⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun he ↦ hv
      ((injective_mvfderiv_subtypeVal_sphere p) (he.trans ((inclusionDifferential p).map_zero).symm))))
  isVonNBounded p := by
    let L : Coordinates 2 →L[ℝ] E := inclusionDifferential p
    change Bornology.IsVonNBounded ℝ {v : Coordinates 2 | ⟪L v, L v⟫ < 1}
    rw [NormedSpace.isVonNBounded_iff]
    obtain ⟨K, _, hK⟩ := L.toLinearMap.injective_iff_antilipschitz.mp
      (injective_mvfderiv_subtypeVal_sphere p)
    apply (hK.isBounded_preimage (isBounded_ball (x := (0 : E)) (r := 1))).subset
    intro v hv
    simp only [Set.mem_setOf_eq, real_inner_self_eq_norm_sq] at hv
    change L v ∈ ball (0 : E) 1
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg (L v)]
  contMDiff := inducedInner_smooth

private abbrev C := Coordinates 2

private theorem point_pos : Nonempty S := by
  refine ⟨⟨ULift.up (EuclideanSpace.single 0 1), ?_⟩⟩
  rw [mem_sphere_zero_iff_norm]
  change ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1
  simp

private def q (x : C) : ℝ := ‖x‖ ^ 2 + 4

private theorem q_pos (x : C) : 0 < q x := by
  unfold q
  positivity

private def scale (x : C) : ℝ := 4 / q x

private def rho (x : C) : ℝ := scale x ^ 2

private theorem rho_pos (x : C) : 0 < rho x := by
  exact sq_pos_of_pos (div_pos (by norm_num) (q_pos x))

private def inverseAmbient (p : S) (x : C) : E :=
  ((chart 2 p).symm x).val

private theorem chart_target (p : S) : (chart 2 p).target = Set.univ := by
  change (extChartAt 𝓘(ℝ, C) p).target = _
  rw [extChartAt_target]
  change (stereographic' 2 (-p)).target ∩ _ = _
  simp

private theorem chart_center (p : S) : chart 2 p p = 0 := by
  change stereographic' 2 (-p) p = 0
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-p))).repr
  change U (stereographic (norm_eq_of_mem_sphere (-p)) p) = 0
  rw [stereographic_neg_apply, map_zero]

private theorem chart_symm_center (p : S) : (chart 2 p).symm 0 = p := by
  rw [← chart_center p]
  exact (chart 2 p).left_inv (mem_extChartAt_source p)

private def chartBasis (p : S) : C ≃ₗᵢ[ℝ] (ℝ ∙ ((-p : S) : E))ᗮ :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (ne_zero_of_mem_unit_sphere (-p))).repr.symm

private def chartLinear (p : S) : C →L[ℝ] E :=
  (ℝ ∙ ((-p : S) : E))ᗮ.subtypeL.comp (chartBasis p).toContinuousLinearEquiv.toContinuousLinearMap

private theorem chartLinear_apply (p : S) (x : C) :
    chartLinear p x = (chartBasis p x : E) := rfl

private theorem chartLinear_inner (p : S) (x y : C) :
    ⟪chartLinear p x, chartLinear p y⟫ = ⟪x, y⟫ :=
  (chartBasis p).inner_map_map x y

private theorem chartLinear_orthogonal (p : S) (x : C) :
    ⟪((-p : S) : E), chartLinear p x⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (chartBasis p x).property

private theorem chartLinear_norm (p : S) (x : C) : ‖chartLinear p x‖ = ‖x‖ :=
  (chartBasis p).norm_map x

private theorem inverseAmbient_formula (p : S) (x : C) :
    inverseAmbient p x = ((-p : S) : E) +
      scale x • (chartLinear p x - (2 : ℝ) • ((-p : S) : E)) := by
  have h := stereographic'_symm_apply (n := 2) (-p) x
  change ((stereographic' 2 (-p)).symm x : E) = _
  rw [h]
  change (‖chartLinear p x‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • chartLinear p x +
    (‖chartLinear p x‖ ^ 2 + 4)⁻¹ • (‖chartLinear p x‖ ^ 2 - 4) • ((-p : S) : E)
    = _
  rw [chartLinear_norm]
  let r := ‖x‖ ^ 2
  change (r + 4)⁻¹ • (4 : ℝ) • chartLinear p x +
    (r + 4)⁻¹ • (r - 4) • ((-p : S) : E) =
    ((-p : S) : E) + (4 / (r + 4)) • (chartLinear p x - (2 : ℝ) • ((-p : S) : E))
  have hr : r + 4 ≠ 0 := (q_pos x).ne'
  simp only [smul_sub, smul_smul]
  have h₁ : (r + 4)⁻¹ * 4 = 4 / (r + 4) := by ring
  have h₂ : (r + 4)⁻¹ * (r - 4) = 1 - 4 / (r + 4) * 2 := by
    field_simp
    <;> ring
  rw [h₁, h₂]
  rw [sub_smul, one_smul]
  abel

set_option synthInstance.maxHeartbeats 90000 in
private theorem ambient_derivative (p : S) (x v : C) :
    fderiv ℝ (inverseAmbient p) x v =
      scale x • (chartLinear p v -
        (2 * ⟪x, v⟫ / q x) • (chartLinear p x - (2 : ℝ) • ((-p : S) : E))) := by
  let P : E := (-p : S)
  let T := chartLinear p
  have hf : inverseAmbient p = fun y ↦ P + scale y • (T y - (2 : ℝ) • P) :=
    funext (inverseAmbient_formula p)
  have hq : HasFDerivAt q (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const 4
  have hs := ((hasFDerivAt_inv (q_pos x).ne').comp x hq).const_mul 4
  have hv := T.hasFDerivAt.sub_const ((2 : ℝ) • P) (x := x)
  have h := (hs.smul hv).const_add P
  have hh : (fun y ↦ P + scale y • (T y - (2 : ℝ) • P)) =
      fun y ↦ P + (4 * (q y)⁻¹) • (T y - (2 : ℝ) • P) := by
    funext y
    rw [scale, div_eq_mul_inv]
  rw [hf, hh]
  have hh' := h.fderiv
  change fderiv ℝ (fun y ↦ P + (4 * (q y)⁻¹) • (T y - (2 : ℝ) • P)) x = _ at hh'
  rw [hh']
  change _ = scale x • (T v - _ • (T x - (2 : ℝ) • P))
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, Function.comp_apply, scale,
    div_eq_mul_inv]
  simp only [smul_eq_mul, smul_sub, smul_smul]
  congr 2 <;> try ring
  simp only [neg_smul, sub_eq_add_neg, neg_add_rev, neg_neg]
  abel

private theorem ambient_derivative_inner (p : S) (x v w : C) :
    ⟪fderiv ℝ (inverseAmbient p) x v, fderiv ℝ (inverseAmbient p) x w⟫ =
      rho x * ⟪v,w⟫ := by
  let P : E := (-p : S)
  let T := chartLinear p
  let W := T x - (2 : ℝ) • P
  have hP : ⟪P,P⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (-p)]
    norm_num
  have hPo (v : C) : ⟪P,T v⟫ = 0 := chartLinear_orthogonal p v
  have hoP (v : C) : ⟪T v,P⟫ = 0 := by rw [real_inner_comm, hPo]
  have hT (v w : C) : ⟪T v,T w⟫ = ⟪v,w⟫ := chartLinear_inner p v w
  have hW (v : C) : ⟪W,T v⟫ = ⟪x,v⟫ := by
    simp [W, inner_sub_left, real_inner_smul_left, hPo, hT]
  have hW' (v : C) : ⟪T v,W⟫ = ⟪x,v⟫ := by rw [real_inner_comm, hW]
  have hWW : ⟪W,W⟫ = q x := by
    simp only [W, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hPo, hoP, hP, hT, q]
    rw [real_inner_self_eq_norm_sq]
    <;> ring
  rw [ambient_derivative, ambient_derivative]
  change ⟪scale x • (T v - (2 * ⟪x,v⟫ / q x) • W),
    scale x • (T w - (2 * ⟪x,w⟫ / q x) • W)⟫ = _
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, hW, hW', hWW, hT, rho] -- expand the inner product
  field_simp [(q_pos x).ne']
  <;> ring

private theorem chart_inverse_smooth (p : S) :
    ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, C) ∞ (chart 2 p).symm := by
  intro x
  have hx : x ∈ (chart 2 p).target := by rw [chart_target]; trivial
  have h := contMDiffWithinAt_extChartAt_symm_target (I := 𝓘(ℝ, C)) (n := ∞) p hx
  apply h.contMDiffAt
  change (chart 2 p).target ∈ _
  rw [chart_target]
  exact Filter.univ_mem

private theorem inclusion_coordinateVector (p : S) (x : C) (i : Fin 2) :
    inclusionDifferential ((chart 2 p).symm x) (coordinateVector p x i) =
      fderiv ℝ (inverseAmbient p) x (EuclideanSpace.single i 1) := by
  have h := mfderiv_comp (I := 𝓘(ℝ, C)) (I' := 𝓘(ℝ, C)) (I'' := 𝓘(ℝ, E)) x
    ((contMDiff_coe_sphere (n := 2) (m := ∞) ((chart 2 p).symm x)).mdifferentiableAt (by simp))
    ((chart_inverse_smooth p x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun L : C →L[ℝ] E ↦ L (EuclideanSpace.single i 1)) h.symm

private theorem roundMetric_matrix (p : S) :
    metricMatrix roundMetric p = fun x ↦ Matrix.diagonal (fun _ : Fin 2 ↦ rho x) := by
  funext x i j
  change ⟪inclusionDifferential ((chart 2 p).symm x) (coordinateVector p x i),
    inclusionDifferential ((chart 2 p).symm x) (coordinateVector p x j)⟫ = _
  rw [inclusion_coordinateVector, inclusion_coordinateVector, ambient_derivative_inner]
  have h (i j : Fin 2) : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
      if i = j then (1 : ℝ) else 0 := by
    simp [EuclideanSpace.inner_single_left, eq_comm]
  rw [h]
  by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]

private abbrev D := @coordinateDerivative 2

private def conf (rho : C → ℝ) (x : C) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun _ ↦ rho x)

private theorem conf_density (rho : C → ℝ) (hr : ∀ x, 0 < rho x) :
    volumeDensity (conf rho) = rho := by
  funext x
  simp [volumeDensity, conf, Matrix.det_diagonal, Fin.prod_univ_two, ← pow_two, (hr x).le]

private theorem conf_inverse (rho : C → ℝ) (hr : ∀ x, 0 < rho x)
    (x : C) (i j : Fin 2) :
    (conf rho x)⁻¹ i j = if i = j then (rho x)⁻¹ else 0 := by
  have hinv : (conf rho x)⁻¹ = Matrix.diagonal (fun _ ↦ (rho x)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    simp [conf, Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ (hr x).ne']
  rw [hinv, Matrix.diagonal_apply]

private def localDivergence (a : Fin 2 → C → ℝ) (x : C) : ℝ :=
  D 0 (a 0) x + D 1 (a 1) x

private def localCodiff (rho : C → ℝ) (a : Fin 2 → C → ℝ) (x : C) : ℝ :=
  -localDivergence a x / rho x

private def localCurl (rho : C → ℝ) (a : Fin 2 → C → ℝ) (x : C) : ℝ :=
  exteriorDerivative a 0 1 x / rho x

private theorem conf_codiff_one (rho : C → ℝ) (hr : ∀ x, 0 < rho x)
    (a : Fin 2 → C → ℝ) : codifferentialOne (conf rho) a = localCodiff rho a := by
  classical
  unfold codifferentialOne localCodiff localDivergence
  simp_rw [conf_density rho hr, conf_inverse rho hr]
  have h (i : Fin 2) :
      (fun y ↦ rho y * ∑ j : Fin 2, (if i = j then (rho y)⁻¹ else 0) * a j y) = a i := by
    funext y
    simp_rw [ite_mul, zero_mul]
    simp [Finset.sum_ite_eq, mul_inv_cancel_left₀ (hr y).ne']
  simp_rw [h]
  simp [Fin.sum_univ_two]

private theorem conf_codiff_two (rho : C → ℝ) (hr : ∀ x, 0 < rho x)
    (b : Fin 2 → Fin 2 → C → ℝ) (k : Fin 2) (x : C) :
    codifferentialTwo (conf rho) b k x =
      -(∑ i, D i (fun y ↦ b i k y / rho y) x) := by
  classical
  unfold codifferentialTwo
  simp_rw [conf_density rho hr, conf_inverse rho hr]
  have h (i j : Fin 2) :
      (fun y ↦ rho y * ∑ r : Fin 2, ∑ s : Fin 2,
        (if i = r then (rho y)⁻¹ else 0) * (if j = s then (rho y)⁻¹ else 0) * b r s y)
        = fun y ↦ b i j y / rho y := by
    funext y
    simp_rw [ite_mul, zero_mul, mul_ite, mul_zero]
    simp [Finset.sum_ite_eq]
    field_simp [(hr y).ne']
  simp_rw [h]
  simp only [conf, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [neg_div, mul_div_cancel_left₀ _ (hr x).ne']

private theorem d_smooth (f : C → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem d_add (i : Fin 2) {f g : C → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : C) :
    D i (fun y ↦ f y + g y) x = D i f x + D i g x := by
  unfold D coordinateDerivative
  change (fderiv ℝ (f + g) x) _ = _
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem d_sub (i : Fin 2) {f g : C → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : C) :
    D i (fun y ↦ f y - g y) x = D i f x - D i g x := by
  unfold D coordinateDerivative
  change (fderiv ℝ (f - g) x) _ = _
  rw [fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem d_mul (i : Fin 2) {f g : C → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : C) :
    D i (fun y ↦ f y * g y) x = D i f x * g x + f x * D i g x := by
  unfold D coordinateDerivative
  change (fderiv ℝ (f * g) x) _ = _
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [mul_comm, add_comm]

private theorem d_const_mul (i : Fin 2) (c : ℝ) (f : C → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : C) :
    D i (fun y ↦ c * f y) x = c * D i f x := by
  rw [d_mul i contDiff_const hf]
  simp [coordinateDerivative]

private theorem d_neg (i : Fin 2) (f : C → ℝ) (x : C) :
    D i (fun y ↦ -f y) x = -D i f x := by
  simp [coordinateDerivative, fderiv_neg]

private theorem d_zero (i : Fin 2) (x : C) : D i (fun _ ↦ 0) x = 0 := by
  simp [coordinateDerivative]

private theorem d_comm (i j : Fin 2) (f : C → ℝ) (hf : ContDiff ℝ ∞ f) (x : C) :
    D i (D j f) x = D j (D i f) x := by
  let F := fderiv ℝ f
  have hF : Differentiable ℝ F := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h (k l : Fin 2) :
      D k (D l f) x = fderiv ℝ F x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    change fderiv ℝ (fun y ↦ F y (EuclideanSpace.single l 1)) x _ = _
    exact congrFun (congrArg DFunLike.coe
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).hasFDerivAt.comp x
        (hF x).hasFDerivAt).fderiv)) _
  rw [h, h]
  exact second_derivative_symmetric
    (fun y ↦ (hf.differentiable (by simp) y).hasFDerivAt)
    (hF x).hasFDerivAt _ _

private theorem conf_hodge_zero (rho : C → ℝ) (hr : ∀ x, 0 < rho x)
    (a : Fin 2 → C → ℝ) (x : C) :
    hodgeLaplacianOne (conf rho) a 0 x = D 0 (localCodiff rho a) x + D 1 (localCurl rho a) x := by
  unfold hodgeLaplacianOne
  rw [conf_codiff_one rho hr, conf_codiff_two rho hr]
  have h₁ : (fun y ↦ exteriorDerivative a 0 0 y / rho y) = fun _ ↦ 0 := by
    funext y
    simp [exteriorDerivative]
  have h₂ : (fun y ↦ exteriorDerivative a 1 0 y / rho y) = fun y ↦ -localCurl rho a y := by
    funext y
    simp [exteriorDerivative, localCurl, ← neg_div, neg_sub]
  rw [Fin.sum_univ_two, h₁, h₂, d_zero, d_neg, zero_add, neg_neg]

private theorem conf_hodge_one (rho : C → ℝ) (hr : ∀ x, 0 < rho x)
    (a : Fin 2 → C → ℝ) (x : C) :
    hodgeLaplacianOne (conf rho) a 1 x = D 1 (localCodiff rho a) x - D 0 (localCurl rho a) x := by
  unfold hodgeLaplacianOne
  rw [conf_codiff_one rho hr, conf_codiff_two rho hr]
  have h : (fun y ↦ exteriorDerivative a 1 1 y / rho y) = fun _ ↦ 0 := by
    funext y
    simp [exteriorDerivative]
  rw [Fin.sum_univ_two, h, d_zero, add_zero]
  rfl

private def lap (f : C → ℝ) (x : C) : ℝ :=
  D 0 (D 0 f) x + D 1 (D 1 f) x

private theorem conf_eigen_scalar (rho : C → ℝ) (hr : ∀ x, 0 < rho x)
    (hr' : ContDiff ℝ ∞ rho) (a : Fin 2 → C → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (lam : ℝ)
    (he : ∀ k x, hodgeLaplacianOne (conf rho) a k x = lam * a k x) :
    (∀ x, lap (localCodiff rho a) x = -lam * rho x * localCodiff rho a x) ∧
      (∀ x, lap (localCurl rho a) x = -lam * rho x * localCurl rho a x) := by
  let U := localCodiff rho a
  let V := localCurl rho a
  have hU : ContDiff ℝ ∞ U :=
    ((d_smooth _ (ha 0) 0).add (d_smooth _ (ha 1) 1)).neg.div hr' (fun x ↦ (hr x).ne')
  have hV : ContDiff ℝ ∞ V :=
    ((d_smooth _ (ha 1) 0).sub (d_smooth _ (ha 0) 1)).div hr' (fun x ↦ (hr x).ne')
  have he₀ : (fun x ↦ D 0 U x + D 1 V x) = fun x ↦ lam * a 0 x := by
    funext x
    rw [← conf_hodge_zero rho hr]
    exact he 0 x
  have he₁ : (fun x ↦ D 1 U x - D 0 V x) = fun x ↦ lam * a 1 x := by
    funext x
    rw [← conf_hodge_one rho hr]
    exact he 1 x
  constructor <;> intro x
  · have e₀ := congrFun (congrArg (D 0) he₀) x
    have e₁ := congrFun (congrArg (D 1) he₁) x
    rw [d_add _ (d_smooth U hU 0) (d_smooth V hV 1), d_const_mul _ _ _ (ha 0)] at e₀
    rw [d_sub _ (d_smooth U hU 1) (d_smooth V hV 0), d_const_mul _ _ _ (ha 1)] at e₁
    rw [d_comm 0 1 V hV x] at e₀
    change lap U x = -lam * rho x * U x
    have h : rho x * U x = -(D 0 (a 0) x + D 1 (a 1) x) := by
      change rho x * (-localDivergence a x / rho x) = _
      unfold localDivergence
      field_simp [(hr x).ne']
    unfold lap
    linear_combination e₀ + e₁ + lam * h
  · have e₀ := congrFun (congrArg (D 1) he₀) x
    have e₁ := congrFun (congrArg (D 0) he₁) x
    rw [d_add _ (d_smooth U hU 0) (d_smooth V hV 1), d_const_mul _ _ _ (ha 0)] at e₀
    rw [d_sub _ (d_smooth U hU 1) (d_smooth V hV 0), d_const_mul _ _ _ (ha 1)] at e₁
    rw [d_comm 1 0 U hU x] at e₀
    change lap V x = -lam * rho x * V x
    have h : rho x * V x = D 0 (a 1) x - D 1 (a 0) x := by
      change rho x * ((D 0 (a 1) x - D 1 (a 0) x) / rho x) = _
      field_simp [(hr x).ne']
    unfold lap
    linear_combination e₀ - e₁ + lam * h

private theorem d_lap (f : C → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 2) (x : C) :
    D i (lap f) x = lap (D i f) x := by
  have h₀ := d_smooth f hf 0
  have h₁ := d_smooth f hf 1
  unfold lap
  rw [d_add _ (d_smooth _ h₀ 0) (d_smooth _ h₁ 1)]
  rw [d_comm i 0 (D 0 f) h₀, d_comm i 1 (D 1 f) h₁]
  have e (j : Fin 2) : D i (D j f) = D j (D i f) := funext (d_comm i j f hf)
  rw [e 0, e 1]

private theorem lap_add {f g : C → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : C) : lap (fun y ↦ f y + g y) x = lap f x + lap g x := by
  have e (i : Fin 2) :
      D i (fun y ↦ f y + g y) = fun y ↦ D i f y + D i g y := funext (d_add i hf hg)
  unfold lap
  rw [e 0, e 1, d_add _ (d_smooth _ hf 0) (d_smooth _ hg 0),
    d_add _ (d_smooth _ hf 1) (d_smooth _ hg 1)]
  ring

private theorem lap_mul {f g : C → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : C) :
    lap (fun y ↦ f y * g y) x = lap f x * g x + f x * lap g x +
      2 * (D 0 f x * D 0 g x + D 1 f x * D 1 g x) := by
  have e (i : Fin 2) :
      D i (fun y ↦ f y * g y) = fun y ↦ D i f y * g y + f y * D i g y := funext (d_mul i hf hg)
  have h (i : Fin 2) :
      D i (D i (fun y ↦ f y * g y)) x = D i (D i f) x * g x +
        f x * D i (D i g) x + 2 * (D i f x * D i g x) := by
    have hfi := d_smooth f hf i
    have hgi := d_smooth g hg i
    rw [e i, d_add _ (hfi.mul hg) (hf.mul hgi), d_mul _ hfi hg, d_mul _ hf hgi]
    ring
  unfold lap
  rw [h 0, h 1]
  ring

private theorem lap_const_mul (c : ℝ) (f : C → ℝ) (hf : ContDiff ℝ ∞ f) (x : C) :
    lap (fun y ↦ c * f y) x = c * lap f x := by
  rw [lap_mul (f := fun _ ↦ c) contDiff_const hf]
  have h (i : Fin 2) : D i (fun _ : C ↦ c) = fun _ ↦ 0 := by
    funext y
    simp [coordinateDerivative]
  simp [lap, h, d_zero]

private def gradSq (f : C → ℝ) (x : C) : ℝ :=
  D 0 f x * D 0 f x + D 1 f x * D 1 f x

private theorem gradSq_smooth (f : C → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradSq f) :=
  ((d_smooth _ hf 0).mul (d_smooth _ hf 0)).add ((d_smooth _ hf 1).mul (d_smooth _ hf 1))

private def bernstein (w : C → ℝ) (c : ℝ) (f : C → ℝ) (x : C) : ℝ :=
  w x * gradSq f x + c * (f x * f x)

private theorem bernstein_smooth {w f : C → ℝ} (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ContDiff ℝ ∞ (bernstein w c f) :=
  (hw.mul (gradSq_smooth f hf)).add (contDiff_const.mul (hf.mul hf))

private theorem bernstein_bound {r w f : C → ℝ} {lam c : ℝ}
    (hr : ContDiff ℝ ∞ r) (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f)
    (hr₀ : r 0 = 1) (hrD : ∀ i, D i r 0 = 0)
    (hw₀ : w 0 = 1) (hwD : ∀ i, D i w 0 = 0) (hwL : lap w 0 = 2)
    (he : ∀ x, lap f x = -lam * r x * f x) :
    2 * (1 - lam + c) * gradSq f 0 + (lam ^ 2 - 2 * c * lam) * (f 0) ^ 2 ≤
      lap (bernstein w c f) 0 := by
  have heq : lap f = fun x ↦ -lam * (r x * f x) := by
    funext x
    rw [he x, mul_assoc]
  have he' (i : Fin 2) : lap (D i f) 0 = -lam * D i f 0 := by
    rw [← d_lap f hf, heq, d_const_mul _ _ _ (hr.mul hf), d_mul _ hr hf, hrD, hr₀]
    ring
  have htrace : D 0 (D 0 f) 0 + D 1 (D 1 f) 0 = -lam * f 0 := by
    simpa only [lap, hr₀, mul_one] using he 0
  have h₀ := d_smooth f hf 0
  have h₁ := d_smooth f hf 1
  unfold bernstein
  rw [lap_add (hw.mul (gradSq_smooth f hf)) (contDiff_const.mul (hf.mul hf)),
    lap_mul hw (gradSq_smooth f hf), lap_const_mul c _ (hf.mul hf), lap_mul hf hf,
    hw₀, hwD, hwD, hwL, he 0, hr₀]
  have hl : lap (gradSq f) 0 =
      lap (fun x ↦ D 0 f x * D 0 f x) 0 + lap (fun x ↦ D 1 f x * D 1 f x) 0 :=
    lap_add (h₀.mul h₀) (h₁.mul h₁) 0
  rw [hl, lap_mul h₀ h₀, lap_mul h₁ h₁, he', he']
  unfold gradSq
  nlinarith [sq_nonneg (D 0 (D 0 f) 0 - D 1 (D 1 f) 0),
    sq_nonneg (D 0 (D 1 f) 0), sq_nonneg (D 1 (D 0 f) 0),
    congrArg (fun t : ℝ ↦ t ^ 2) htrace]

private theorem localMax_deriv2_nonpos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hmax : IsLocalMax f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! hp
  let c := deriv (deriv f) 0 / 4
  let g := fun t ↦ f t - c * (t * t)
  have hc : 0 < c := by dsimp [c]; positivity
  have hg' (t : ℝ) : deriv g t = deriv f t - (2 * c) * t := by
    unfold g
    have hq : HasDerivAt (fun y : ℝ ↦ c * (y * y)) (c * (1 * t + t * 1)) t :=
      ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul c
    have e := ((hf.differentiable (by simp) t).hasDerivAt.sub hq).deriv
    change deriv (fun s ↦ f s - c * (s * s)) t = _ at e
    rw [e]
    ring
  have hg'₀ : deriv g 0 = 0 := by
    rw [hg', hmax.deriv_eq_zero]
    ring
  have hg'' : 0 < deriv (deriv g) 0 := by
    rw [show deriv g = fun t ↦ deriv f t - (2 * c) * t from funext hg']
    have hd : DifferentiableAt ℝ (deriv f) 0 :=
      (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) _
    have hq := (hasDerivAt_id (0 : ℝ)).const_mul (2 * c)
    have e := (hd.hasDerivAt.sub hq).deriv
    change deriv (fun t ↦ deriv f t - 2 * c * t) 0 = _ at e
    rw [e, mul_one]
    dsimp [c]
    linarith
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos hg'' hg'₀
    (hf.continuous.continuousAt.sub (continuous_const.mul (continuous_id.mul continuous_id)).continuousAt)
  have hmin' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g 0 ≤ g t := nhdsWithin_le_nhds hmin
  have hmax' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≤ f 0 := nhdsWithin_le_nhds hmax
  obtain ⟨t, hmin, hmax, ht⟩ := (hmin'.and (hmax'.and self_mem_nhdsWithin)).exists
  have hne : t ≠ 0 := ht
  have hpos : 0 < c * (t * t) := mul_pos hc (mul_self_pos.mpr hne)
  dsimp [g] at hmin
  linarith

private theorem localMax_lap_nonpos {f : C → ℝ} (hf : ContDiff ℝ ∞ f)
    (hmax : IsLocalMax f 0) : lap f 0 ≤ 0 := by
  have h (i : Fin 2) : D i (D i f) 0 ≤ 0 := by
    let e := EuclideanSpace.single i (1 : ℝ)
    let l : ℝ →L[ℝ] C := (1 : ℝ →L[ℝ] ℝ).smulRight e
    have hl (t : ℝ) : l t = t • e := rfl
    have hcomp {F : C → ℝ} (hF : ContDiff ℝ ∞ F) (t : ℝ) :
        deriv (F ∘ l) t = D i F (l t) :=
      (((hF.differentiable (by simp) (l t)).hasFDerivAt.comp t l.hasFDerivAt).hasDerivAt.deriv).trans
        (by simp [D, coordinateDerivative, hl, e])
    have hmax' : IsLocalMax (f ∘ l) 0 := by
      have hh : IsLocalMax f (l 0) := by simpa only [map_zero] using hmax
      exact hh.comp_continuous l.continuous.continuousAt
    have h₂ := localMax_deriv2_nonpos (hf.comp l.contDiff) hmax'
    rw [show deriv (f ∘ l) = D i f ∘ l from funext (hcomp hf),
      hcomp (d_smooth f hf i), map_zero] at h₂
    exact h₂
  exact add_nonpos (h 0) (h 1)

private def coord (i : Fin 2) : C →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i 1)

private theorem coord_eval (i : Fin 2) (x : C) : coord i x = x i := by
  simp [coord, EuclideanSpace.inner_single_left]

private theorem d_clm (i : Fin 2) (L : C →L[ℝ] ℝ) (x : C) :
    D i L x = L (EuclideanSpace.single i 1) := by
  exact congrArg (fun f : C →L[ℝ] ℝ ↦ f (EuclideanSpace.single i 1)) L.hasFDerivAt.fderiv

private theorem d_coord (i j : Fin 2) (x : C) :
    D i (coord j) x = if i = j then 1 else 0 := by
  rw [d_clm, coord_eval]
  simp [eq_comm]

private theorem q_smooth : ContDiff ℝ ∞ q :=
  (contDiff_norm_sq ℝ).add contDiff_const

private theorem scale_smooth : ContDiff ℝ ∞ scale :=
  contDiff_const.div q_smooth (fun x ↦ (q_pos x).ne')

private theorem rho_smooth : ContDiff ℝ ∞ rho :=
  scale_smooth.pow 2

private theorem d_q (i : Fin 2) (x : C) : D i q x = 2 * coord i x := by
  have hh : HasFDerivAt q (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const 4
  unfold D coordinateDerivative
  rw [hh.fderiv]
  simp [coord_eval, EuclideanSpace.inner_single_right]

private def gamma (i : Fin 2) (x : C) : ℝ := -2 * coord i x / q x

private theorem gamma_smooth (i : Fin 2) : ContDiff ℝ ∞ (gamma i) :=
  (contDiff_const.mul (coord i).contDiff).div q_smooth (fun x ↦ (q_pos x).ne')

private theorem d_div (i : Fin 2) {f g : C → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {x : C} (h : g x ≠ 0) :
    D i (fun y ↦ f y / g y) x = (D i f x * g x - f x * D i g x) / (g x)^2 := by
  have hi := (hasFDerivAt_inv h).comp x (hg.differentiable (by simp) x).hasFDerivAt
  have hF := ((hf.differentiable (by simp) x).hasFDerivAt.mul hi).fderiv
  change fderiv ℝ (fun y ↦ f y * (g y)⁻¹) x = _ at hF
  unfold D coordinateDerivative
  simp_rw [div_eq_mul_inv]
  rw [hF]
  simp
  field_simp [h] <;> ring

private theorem d_constant (i : Fin 2) (c : ℝ) (x : C) :
    D i (fun _ ↦ c) x = 0 := by simp [coordinateDerivative, fderiv_const_apply]

private theorem d_scale (i : Fin 2) (x : C) : D i scale x = gamma i x * scale x := by
  unfold scale
  rw [d_div i contDiff_const q_smooth (q_pos x).ne', d_q]
  simp only [d_constant, zero_mul, zero_sub]
  unfold gamma
  field_simp [(q_pos x).ne']
  <;> ring

private theorem d_gamma (i j : Fin 2) (x : C) :
    D i (gamma j) x = -2 / q x * (if i = j then 1 else 0) + gamma i x * gamma j x := by
  unfold gamma
  rw [d_div _ (contDiff_const.mul (coord j).contDiff) q_smooth (q_pos x).ne',
    d_const_mul _ _ _ (coord j).contDiff, d_coord, d_q]
  field_simp [(q_pos x).ne']
  <;> ring

private theorem gamma_sumSq (x : C) :
    gamma 0 x ^ 2 + gamma 1 x ^ 2 = 4 * (q x - 4) / q x ^ 2 := by
  have h : ‖x‖ ^ 2 = coord 0 x ^ 2 + coord 1 x ^ 2 := by
    simp [coord_eval, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  unfold gamma
  field_simp [(q_pos x).ne']
  unfold q
  rw [h]
  ring

private def height (a : ℝ) (b : C →L[ℝ] ℝ) (x : C) : ℝ :=
  a + scale x * (b x - 2 * a)

private theorem height_smooth (a : ℝ) (b : C →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (height a b) :=
  contDiff_const.add (scale_smooth.mul (b.contDiff.sub contDiff_const))

private theorem d_height (a : ℝ) (b : C →L[ℝ] ℝ) (i : Fin 2) (x : C) :
    D i (height a b) x = gamma i x * (height a b x - a) +
      scale x * b (EuclideanSpace.single i 1) := by
  unfold height
  rw [d_add _ contDiff_const (scale_smooth.mul (b.contDiff.sub contDiff_const)),
    d_mul _ scale_smooth (b.contDiff.sub contDiff_const),
    d_sub _ b.contDiff contDiff_const, d_clm, d_scale]
  simp only [d_constant, zero_add, sub_zero, add_sub_cancel_left]
  ring

private theorem d2_height (a : ℝ) (b : C →L[ℝ] ℝ) (i j : Fin 2) (x : C) :
    D i (D j (height a b)) x =
      gamma i x * D j (height a b) x + gamma j x * D i (height a b) x -
      (if i = j then 1 else 0) *
        (rho x * height a b x +
          (gamma 0 x * D 0 (height a b) x + gamma 1 x * D 1 (height a b) x)) := by
  have e := funext (d_height a b j)
  rw [e, d_add _ ((gamma_smooth j).mul ((height_smooth a b).sub contDiff_const))
    (scale_smooth.mul contDiff_const),
    d_mul _ (gamma_smooth j) ((height_smooth a b).sub contDiff_const),
    d_mul _ scale_smooth contDiff_const,
    d_sub _ (height_smooth a b) contDiff_const, d_gamma, d_scale]
  simp only [d_constant, sub_zero, mul_zero, add_zero]
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl, if_true, ↓reduceIte, one_mul]
    rw [d_height a b 0, d_height a b 1]
    have hs : gamma 0 x * gamma 0 x + gamma 1 x * gamma 1 x =
        4 * (q x - 4) / q x ^ 2 := by simpa only [← pow_two] using gamma_sumSq x
    have hb : coord 0 x * b (EuclideanSpace.single 0 1) +
        coord 1 x * b (EuclideanSpace.single 1 1) = b x := by
      have hb' := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.sum_repr x
      have hb'' := congrArg b hb'
      simpa [Fin.sum_univ_two, EuclideanSpace.basisFun_apply, coord_eval] using hb''
    unfold rho height
    have hh : gamma 0 x * (scale x * b (EuclideanSpace.single 0 1)) +
        gamma 1 x * (scale x * b (EuclideanSpace.single 1 1)) =
        (-2 / q x) * scale x * b x := by
      unfold gamma
      rw [← hb]
      ring
    rw [show gamma 0 x * (gamma 0 x * (a + scale x * (b x - 2 * a) - a) + scale x * b (EuclideanSpace.single 0 1)) + gamma 1 x * (gamma 1 x * (a + scale x * (b x - 2 * a) - a) + scale x * b (EuclideanSpace.single 1 1)) =
        (gamma 0 x * gamma 0 x + gamma 1 x * gamma 1 x) * (scale x * (b x - 2 * a)) +
          (gamma 0 x * (scale x * b (EuclideanSpace.single 0 1)) + gamma 1 x * (scale x * b (EuclideanSpace.single 1 1))) by ring, hs, hh]
    unfold scale
    field_simp [(q_pos x).ne']
    <;> ring
  · simp only [if_neg hij, mul_zero, zero_add, zero_mul, sub_zero]
    ring

private theorem lap_height (a : ℝ) (b : C →L[ℝ] ℝ) (x : C) :
    lap (height a b) x = -2 * rho x * height a b x := by
  unfold lap
  rw [d2_height, d2_height]
  simp
  ring

private def rotationCoeffs (f g : C → ℝ) (i : Fin 2) (x : C) : ℝ :=
  f x * D i g x - g x * D i f x

private theorem rotationCoeffs_smooth {f g : C → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 2) : ContDiff ℝ ∞ (rotationCoeffs f g i) :=
  (hf.mul (d_smooth g hg i)).sub (hg.mul (d_smooth f hf i))

private theorem d_rotation {f g : C → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin 2) (x : C) :
    D i (rotationCoeffs f g j) x =
      D i f x * D j g x + f x * D i (D j g) x -
      (D i g x * D j f x + g x * D i (D j f) x) := by
  unfold rotationCoeffs
  rw [d_sub _ (hf.mul (d_smooth g hg j)) (hg.mul (d_smooth f hf j)),
    d_mul _ hf (d_smooth g hg j), d_mul _ hg (d_smooth f hf j)]

private theorem rotation_curl {f g : C → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    localCurl rho (rotationCoeffs f g) =
      fun x ↦ 2 * (D 0 f x * D 1 g x - D 1 f x * D 0 g x) / rho x := by
  funext x
  unfold localCurl exteriorDerivative
  change (D 0 (rotationCoeffs f g 1) x - D 1 (rotationCoeffs f g 0) x) / rho x = _
  rw [d_rotation hf hg, d_rotation hf hg, d_comm 0 1 f hf, d_comm 0 1 g hg]
  congr 1
  ring

private theorem d_rho (i : Fin 2) (x : C) : D i rho x = 2 * gamma i x * rho x := by
  unfold rho
  rw [show (fun y ↦ scale y ^ 2) = (fun y ↦ scale y * scale y) by simp only [pow_two],
    d_mul _ scale_smooth scale_smooth, d_scale]
  ring

private theorem rotation_eigen (a a' : ℝ) (b b' : C →L[ℝ] ℝ) (k : Fin 2) (x : C) :
    hodgeLaplacianOne (conf rho) (rotationCoeffs (height a b) (height a' b')) k x =
      2 * rotationCoeffs (height a b) (height a' b') k x := by
  let f := height a b
  let g := height a' b'
  have hf : ContDiff ℝ ∞ f := height_smooth a b
  have hg : ContDiff ℝ ∞ g := height_smooth a' b'
  have hcodiff : localCodiff rho (rotationCoeffs f g) = 0 := by
    funext y
    unfold localCodiff localDivergence
    rw [d_rotation hf hg, d_rotation hf hg]
    have ef := lap_height a b y
    have eg := lap_height a' b' y
    change lap f y = -2 * rho y * f y at ef
    change lap g y = -2 * rho y * g y at eg
    unfold lap at ef eg
    have hzero :
      D 0 f y * D 0 g y + f y * D 0 (D 0 g) y -
        (D 0 g y * D 0 f y + g y * D 0 (D 0 f) y) +
        (D 1 f y * D 1 g y + f y * D 1 (D 1 g) y -
          (D 1 g y * D 1 f y + g y * D 1 (D 1 f) y)) = 0 := by
      linear_combination f y * eg - g y * ef
    rw [hzero]
    simp
  have hcurl := rotation_curl hf hg
  have hD (i : Fin 2) :
      D i (localCurl rho (rotationCoeffs f g)) x =
        if i = 0 then -2 * rotationCoeffs f g 1 x else 2 * rotationCoeffs f g 0 x := by
    have hf' (i : Fin 2) := d_smooth f hf i
    have hg' (i : Fin 2) := d_smooth g hg i
    rw [hcurl, d_div _ (contDiff_const.mul
      (((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0)))) rho_smooth (rho_pos x).ne',
      d_const_mul _ _ _ (((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0))),
      d_sub _ ((hf' 0).mul (hg' 1)) ((hf' 1).mul (hg' 0)),
      d_mul _ (hf' 0) (hg' 1), d_mul _ (hf' 1) (hg' 0), d_rho]
    have eF (i j : Fin 2) := d2_height a b i j x
    have eG (i j : Fin 2) := d2_height a' b' i j x
    change ∀ i j : Fin 2, _ at eF eG
    unfold f g at *
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, hi⟩
    · subst i
      rw [eF, eG, eF, eG]
      norm_num
      unfold rotationCoeffs
      field_simp [(rho_pos x).ne']
      ring
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have h : i = 1 := hi
      subst i
      rw [eF, eG, eF, eG]
      norm_num
      unfold rotationCoeffs
      field_simp [(rho_pos x).ne']
      ring
  change hodgeLaplacianOne (conf rho) (rotationCoeffs f g) k x = _
  rcases Fin.eq_zero_or_eq_succ k with hk | ⟨j, hk⟩
  · subst k
    rw [conf_hodge_zero rho rho_pos, hcodiff, hD]
    simp [coordinateDerivative]
    rfl
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have h : k = 1 := hk
    subst k
    change hodgeLaplacianOne (conf rho) (rotationCoeffs f g) 1 x = 2 * rotationCoeffs f g 1 x
    rw [conf_hodge_one rho rho_pos, hcodiff, hD]
    simp [coordinateDerivative]

private theorem ambient_height (p : S) (L : E →L[ℝ] ℝ) :
    L ∘ inverseAmbient p = height (L ((-p : S) : E)) (L.comp (chartLinear p)) := by
  funext x
  simp [inverseAmbient_formula, height, smul_eq_mul]
  ring

private theorem ambient_height_d (p : S) (L : E →L[ℝ] ℝ) (x : C) (i : Fin 2) :
    D i (L ∘ inverseAmbient p) x =
      L (fderiv ℝ (inverseAmbient p) x (EuclideanSpace.single i 1)) := by
  have hs : ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, E) ∞ (inverseAmbient p) :=
    (show ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, E) ∞ (Subtype.val : S → E) from
      fun y ↦ contMDiff_coe_sphere (n := 2) (m := ∞) y).comp (chart_inverse_smooth p)
  change (fderiv ℝ (L ∘ inverseAmbient p) x) _ = _
  have hd := ((hs.contDiff).differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun T : C →L[ℝ] ℝ ↦ T (EuclideanSpace.single i 1))
    (L.hasFDerivAt.comp x hd).fderiv

private def rotationForm (L M : E →L[ℝ] ℝ) : OneForm 2 S :=
  fun p ↦ L p.val • (M.comp (inclusionDifferential p)) -
    M p.val • (L.comp (inclusionDifferential p))

private theorem rotationForm_coefficients (L M : E →L[ℝ] ℝ) (p : S) :
    coefficients (rotationForm L M) p =
      rotationCoeffs (L ∘ inverseAmbient p) (M ∘ inverseAmbient p) := by
  funext i x
  unfold coefficients rotationCoeffs
  rw [ambient_height_d, ambient_height_d]
  simp only [rotationForm, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, inclusion_coordinateVector, smul_eq_mul]
  rfl

private theorem rotationForm_smooth (L M : E →L[ℝ] ℝ) : Smooth (rotationForm L M) := by
  intro p i
  rw [rotationForm_coefficients, ambient_height p L, ambient_height p M]
  exact (rotationCoeffs_smooth (height_smooth _ _) (height_smooth _ _) i).contDiffOn

private theorem rotationForm_eigen (L M : E →L[ℝ] ℝ) (p : S) (x : C) (i : Fin 2) :
    hodgeLaplacianOne (metricMatrix roundMetric p) (coefficients (rotationForm L M) p) i x =
      2 * coefficients (rotationForm L M) p i x := by
  rw [roundMetric_matrix, rotationForm_coefficients, ambient_height p L, ambient_height p M]
  exact rotation_eigen _ _ _ _ i x

private theorem height_d_center (p : S) (L : E →L[ℝ] ℝ) (i : Fin 2) :
    D i (L ∘ inverseAmbient p) 0 = L (chartLinear p (EuclideanSpace.single i 1)) := by
  rw [ambient_height, d_height]
  simp [gamma, coord_eval, scale, q]

private theorem round_killing_form :
    ∃ α : OneForm 2 S, Eigenform roundMetric 2 α ∧ ¬ Closed α := by
  let e (i : Fin 2) := EuclideanSpace.single i (1 : ℝ)
  obtain ⟨p⟩ := point_pos
  let L : E →L[ℝ] ℝ := innerSL ℝ (chartLinear p (e 0))
  let M : E →L[ℝ] ℝ := innerSL ℝ (chartLinear p (e 1))
  let α := rotationForm L M
  have he (i j : Fin 2) : ⟪e i,e j⟫ = if i = j then (1 : ℝ) else 0 := by
    simp [e, EuclideanSpace.inner_single_left, eq_comm]
  have hL (i : Fin 2) : D i (L ∘ inverseAmbient p) 0 = if (0 : Fin 2) = i then 1 else 0 := by
    rw [height_d_center]
    exact (chartLinear_inner p (e 0) (e i)).trans (he 0 i)
  have hM (i : Fin 2) : D i (M ∘ inverseAmbient p) 0 = if (1 : Fin 2) = i then 1 else 0 := by
    rw [height_d_center]
    exact (chartLinear_inner p (e 1) (e i)).trans (he 1 i)
  have hcurl : localCurl rho (coefficients α p) 0 = 2 := by
    have hLf : ContDiff ℝ ∞ (L ∘ inverseAmbient p) := by rw [ambient_height]; exact height_smooth _ _
    have hMf : ContDiff ℝ ∞ (M ∘ inverseAmbient p) := by rw [ambient_height]; exact height_smooth _ _
    rw [rotationForm_coefficients, rotation_curl hLf hMf]
    dsimp only
    rw [hL 0, hM 1, hL 1, hM 0]
    norm_num [rho, scale, q]
  have hnc : ¬ Closed α := by
    intro hc
    have hh := hc p 0 (by rw [chart_target]; trivial) 0 1
    unfold localCurl at hcurl
    rw [hh, zero_div] at hcurl
    norm_num at hcurl
  refine ⟨α, ⟨rotationForm_smooth L M, ?_, fun p x _ i ↦ rotationForm_eigen L M p x i⟩, hnc⟩
  intro he
  apply hnc
  rw [he]
  intro p x hx i j
  have hh (k : Fin 2) : coefficients (0 : OneForm 2 S) p k = fun _ ↦ 0 := by
    funext y
    simp [coefficients]
  simp [exteriorDerivative, hh, coordinateDerivative, fderiv_const_apply]

private theorem chart_source (p : S) : (chart 2 p).source = {(-p : S)}ᶜ := by
  change (extChartAt 𝓘(ℝ, C) p).source = _
  rw [extChartAt_source]
  exact stereographic'_source (-p)

private theorem chart_source_open (p : S) : IsOpen (chart 2 p).source := by
  rw [chart_source]
  exact isClosed_singleton.isOpen_compl

private theorem smooth_coefficients {α : OneForm 2 S} (hα : Smooth α) (p : S) (i : Fin 2) :
    ContDiff ℝ ∞ (coefficients α p i) := by
  simpa only [chart_target, contDiffOn_univ] using hα p i

private def frame (p : S) (x : C) :
    C →L[ℝ] Tangent 2 ((chart 2 p).symm x) :=
  mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chart 2 p).symm x

private def chartDifferential (p y : S) : Tangent 2 y →L[ℝ] C :=
  mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chart 2 p) y

private theorem frame_left (p y : S) (hy : y ∈ (chart 2 p).source) :
    (frame p (chart 2 p y)).comp (chartDifferential p y) = ContinuousLinearMap.id ℝ C := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, C)) (x := p) hy
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact h

private theorem frame_right (p : S) (x : C) :
    (chartDifferential p ((chart 2 p).symm x)).comp (frame p x) = ContinuousLinearMap.id ℝ C := by
  have hx : x ∈ (chart 2 p).target := by rw [chart_target]; trivial
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, C)) (x := p) hx
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact h

private def covector (a : Fin 2 → C → ℝ) (x : C) : C →L[ℝ] ℝ :=
  ∑ i, a i x • (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))

private theorem covector_eval_single (a : Fin 2 → C → ℝ) (x : C) (i : Fin 2) :
    covector a x (EuclideanSpace.single i 1) = a i x := by
  fin_cases i <;> simp [covector, ContinuousLinearMap.sum_apply,
    EuclideanSpace.inner_single_left, PiLp.single_apply]

private theorem single_ext {F G : C →L[ℝ] ℝ}
    (h : ∀ i : Fin 2, F (EuclideanSpace.single i 1) = G (EuclideanSpace.single i 1)) : F = G := by
  apply DFunLike.coe_injective (F := _ →L[ℝ] _)
  change ((_ : C →ₗ[ℝ] _) : C → _) = ((_ : C →ₗ[ℝ] _) : C → _)
  apply congrArg DFunLike.coe
  apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
  intro i
  simpa [EuclideanSpace.basisFun_apply] using h i

private theorem covector_frame (α : OneForm 2 S) (p : S) (x : C) :
    covector (coefficients α p) x = (α ((chart 2 p).symm x)).comp (frame p x) := by
  apply single_ext
  intro i
  rw [covector_eval_single]
  rfl

private theorem covector_smooth {a : Fin 2 → C → ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) : ContDiff ℝ ∞ (covector a) :=
  by
    unfold covector
    simp only [Fin.sum_univ_two]
    exact ((ha 0).smul contDiff_const).add ((ha 1).smul contDiff_const)

private theorem local_primitive {α : OneForm 2 S} (ha : Smooth α) (hc : Closed α) (p : S) :
    ∃ f : C → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, fderiv ℝ f x = covector (coefficients α p) x := by
  let a := coefficients α p
  let F := covector a
  have hF : ContDiff ℝ ∞ F := covector_smooth (smooth_coefficients ha p)
  have hF' : Differentiable ℝ F := hF.differentiable (by simp)
  have h (x : C) (i j : Fin 2) :
      fderiv ℝ F x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        coordinateDerivative i (a j) x := by
    let ev := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
    have he : ev ∘ F = a j := funext (fun y ↦ covector_eval_single a y j)
    have hh := (ev.hasFDerivAt.comp x (hF' x).hasFDerivAt).fderiv
    rw [he] at hh
    exact congrArg (fun L : C →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hh.symm
  have hs (x : C) (hx : x ∈ (Set.univ : Set C)) (v w : C) :
      fderiv ℝ F x v w = fderiv ℝ F x w v := by
    have hsingle (i j : Fin 2) :
        fderiv ℝ F x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ F x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
      rw [h, h]
      exact sub_eq_zero.mp (hc p x (by rwa [chart_target]) i j)
    have hj (i : Fin 2) : fderiv ℝ F x (EuclideanSpace.single i 1) =
        (fderiv ℝ F x).flip (EuclideanSpace.single i 1) := single_ext (hsingle i)
    have hall : fderiv ℝ F x = (fderiv ℝ F x).flip := by
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
      intro i
      simpa [EuclideanSpace.basisFun_apply] using hj i
    exact congrArg (fun L : C →L[ℝ] C →L[ℝ] ℝ ↦ L v w) hall
  obtain ⟨f, hf⟩ := (convex_univ : Convex ℝ (Set.univ : Set C)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ hF'.differentiableOn hs
  have hd (x : C) := (hf x (mem_univ x)).fderiv
  refine ⟨f, ?_, hd⟩
  have hS : ContDiff ℝ (∞ + 1) f :=
    contDiff_succ_iff_fderiv.mpr
      ⟨fun x ↦ (hf x (mem_univ x)).differentiableAt, by simp, (funext hd).symm ▸ hF⟩
  simpa using hS

private theorem local_primitive_pull {α : OneForm 2 S} {p : S} {f : C → ℝ}
    (hf : ContDiff ℝ ∞ f) (hd : ∀ x, fderiv ℝ f x = covector (coefficients α p) x) :
    ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, ℝ) ∞ (f ∘ chart 2 p) (chart 2 p).source ∧
    ∀ y ∈ (chart 2 p).source,
      mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) (f ∘ chart 2 p) y = α y := by
  have hs : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, C) ∞ (chart 2 p) (chart 2 p).source :=
    by
      change ContMDiffOn _ _ _ _ (extChartAt 𝓘(ℝ, C) p).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
  refine ⟨hf.contMDiff.comp_contMDiffOn hs, ?_⟩
  intro y hy
  have hm := (hs y hy).contMDiffAt ((chart_source_open p).mem_nhds hy)
  rw [mfderiv_comp y (hf.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (hm.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hd, covector_frame]
  change ((α ((chart 2 p).symm (chart 2 p y))).comp _).comp (chartDifferential p y) = _
  rw [ContinuousLinearMap.comp_assoc, frame_left p y hy]
  ext v
  change α ((chart 2 p).symm (chart 2 p y)) v = α y v
  rw [(chart 2 p).left_inv hy]

private theorem antipode_ne (p : S) : -p ≠ p := by
  intro h
  have he : -(p : E) = (p : E) := congrArg Subtype.val h
  have he' : -(p : E).down = (p : E).down := congrArg ULift.down he
  have hcoord (i : Fin 3) : (p : E).down i = 0 := by
    have h₁ : -((p : E).down i) = (p : E).down i := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) he'
    linarith
  have h0 : (p : E) = 0 := ULift.ext _ _ (PiLp.ext fun i ↦ hcoord i)
  have hp := norm_eq_of_mem_sphere p
  rw [h0, norm_zero] at hp
  norm_num at hp

set_option maxHeartbeats 650000 in
private theorem overlap_primitive_constant (α : OneForm 2 S) (p : S) (F G : S → ℝ)
    (hF : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, ℝ) ∞ F (chart 2 p).source)
    (hG : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, ℝ) ∞ G (chart 2 (-p)).source)
    (hFd : ∀ y ∈ (chart 2 p).source, mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) F y = α y)
    (hGd : ∀ y ∈ (chart 2 (-p)).source, mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) G y = α y) :
    ∃ c : ℝ, ∀ y ∈ (chart 2 p).source, y ∈ (chart 2 (-p)).source → F y = G y + c := by
  let U := (chart 2 p).source
  let V := (chart 2 (-p)).source
  let P := ({0}ᶜ : Set C)
  have hU : IsOpen U := chart_source_open p
  have hV : IsOpen V := chart_source_open (-p)
  have hu (x : C) : (chart 2 p).symm x ∈ U :=
    (chart 2 p).map_target (by rw [chart_target]; trivial)
  have hv (x : C) (hx : x ∈ P) : (chart 2 p).symm x ∈ V := by
    rw [show V = {(-(-p) : S)}ᶜ from chart_source (-p), neg_neg, mem_compl_iff, mem_singleton_iff]
    intro he
    apply hx
    rw [← (chart 2 p).right_inv (show x ∈ (chart 2 p).target by rw [chart_target]; trivial),
      he, chart_center]
    rfl
  have hrank : 1 < Module.rank ℝ C := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hP : IsPreconnected P := (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).isConnected.isPreconnected
  have hPo : IsOpen P := isClosed_singleton.isOpen_compl
  have hDiffF (x : C) : MDifferentiableAt 𝓘(ℝ, C) 𝓘(ℝ, ℝ) F ((chart 2 p).symm x) :=
    ((hF _ (hu x)).contMDiffAt (hU.mem_nhds (hu x))).mdifferentiableAt (by simp)
  have hDiffG (x : C) (hx : x ∈ P) :
      MDifferentiableAt 𝓘(ℝ, C) 𝓘(ℝ, ℝ) G ((chart 2 p).symm x) :=
    ((hG _ (hv x hx)).contMDiffAt (hV.mem_nhds (hv x hx))).mdifferentiableAt (by simp)
  have hDiffI (x : C) : MDifferentiableAt 𝓘(ℝ, C) 𝓘(ℝ, C) (chart 2 p).symm x :=
    (chart_inverse_smooth p x).mdifferentiableAt (by simp)
  obtain ⟨c, hc⟩ := hPo.exists_eq_add_of_fderiv_eq hP
    (f := F ∘ (chart 2 p).symm) (g := G ∘ (chart 2 p).symm)
    (fun x _ ↦ ((hDiffF x).comp x (hDiffI x)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ((hDiffG x hx).comp x (hDiffI x)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have e₁ := mfderiv_comp x (hDiffF x) (hDiffI x)
      have e₂ := mfderiv_comp x (hDiffG x hx) (hDiffI x)
      rw [mfderiv_eq_fderiv, hFd _ (hu x)] at e₁
      rw [mfderiv_eq_fderiv, hGd _ (hv x hx)] at e₂
      exact e₁.trans e₂.symm)
  refine ⟨c, ?_⟩
  intro y hy hy'
  have hFG (y : S) (hy : y ∈ U) (hy' : y ∈ V) : F y = G y + c := by
    have hx : chart 2 p y ∈ P := by
      intro hz
      have h0 : chart 2 p y = 0 := hz
      have he := (chart 2 p).left_inv hy
      rw [h0, chart_symm_center] at he
      rw [show V = {(-(-p) : S)}ᶜ from chart_source (-p), neg_neg] at hy'
      exact hy' he.symm
    have e := hc hx
    simpa only [Function.comp_apply, (chart 2 p).left_inv hy] using e
  exact hFG y hy hy'

set_option maxHeartbeats 450000 in
private theorem patch_primitives (α : OneForm 2 S) (U V : Set S) (F G : S → ℝ)
    (c : ℝ) (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, ℝ) ∞ F U)
    (hG : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, ℝ) ∞ G V)
    (hFd : ∀ y ∈ U, mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) F y = α y)
    (hGd : ∀ y ∈ V, mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) G y = α y)
    (hFG : ∀ y ∈ U, y ∈ V → F y = G y + c)
    (hcover : ∀ y, y ∈ U ∨ y ∈ V) :
    ∃ J : S → ℝ, ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, ℝ) ∞ J ∧
      ∀ y v, α y v = mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) J y v := by
  classical
  let J : S → ℝ := fun y ↦ if y ∈ U then F y else G y + c
  have eU (y : S) (hy : y ∈ U) : J y = F y := if_pos hy
  have eV (y : S) (hy : y ∈ V) : J y = G y + c := by
    by_cases hy' : y ∈ U
    · simp only [J, if_pos hy', hFG y hy' hy]
    · exact if_neg hy'
  have hGc : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, ℝ) ∞ (fun y ↦ G y + c) V :=
    hG.add contMDiffOn_const
  have hE {y : S} (hy : y ∈ U) : J =ᶠ[𝓝 y] F :=
    Filter.Eventually.mono (hU.mem_nhds hy) eU
  have hE' {y : S} (hy : y ∈ V) : J =ᶠ[𝓝 y] (fun y ↦ G y + c) :=
    Filter.Eventually.mono (hV.mem_nhds hy) eV
  refine ⟨J, fun y ↦ ?_, fun y v ↦ ?_⟩
  · rcases hcover y with hy | hy
    · exact ((hF y hy).contMDiffAt (hU.mem_nhds hy)).congr_of_eventuallyEq (hE hy)
    · exact ((hGc y hy).contMDiffAt (hV.mem_nhds hy)).congr_of_eventuallyEq (hE' hy)
  · rcases hcover y with hy | hy
    · have e := (hE hy).mfderiv_eq (I := 𝓘(ℝ, C)) (I' := 𝓘(ℝ, ℝ))
      change α y v = mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) J y v
      rw [e, hFd y hy]
      rfl
    · have e := (hE' hy).mfderiv_eq (I := 𝓘(ℝ, C)) (I' := 𝓘(ℝ, ℝ))
      rw [e]
      have hD : MDifferentiableAt 𝓘(ℝ, C) 𝓘(ℝ, ℝ) G y :=
        ((hG y hy).contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
      let k : ℝ → ℝ := fun t ↦ t + c
      have hk : HasFDerivAt k (ContinuousLinearMap.id ℝ ℝ) (G y) :=
        (hasFDerivAt_id (G y)).add_const _
      change α y v = mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) (k ∘ G) y v
      rw [mfderiv_comp y hk.differentiableAt.mdifferentiableAt hD, mfderiv_eq_fderiv,
        hk.fderiv]
      change α y v = mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) G y v
      rw [hGd y hy]
      rfl

set_option maxHeartbeats 550000 in
private theorem sphere_deRham : FirstDeRhamVanishes 2 S := by
  intro α ha hc
  obtain ⟨p⟩ := point_pos
  obtain ⟨f, hf, hf'⟩ := local_primitive ha hc p
  obtain ⟨g, hg, hg'⟩ := local_primitive ha hc (-p)
  let U := (chart 2 p).source
  let V := (chart 2 (-p)).source
  let F := f ∘ chart 2 p
  let G := g ∘ chart 2 (-p)
  let P := ({0}ᶜ : Set C)
  have hU : IsOpen U := chart_source_open p
  have hV : IsOpen V := chart_source_open (-p)
  have hcover (y : S) : y ∈ U ∨ y ∈ V := by
    by_cases hy : y ∈ U
    · exact Or.inl hy
    right
    have hy' : y = -p := by simpa [U, chart_source] using hy
    subst y
    simpa [V, chart_source] using antipode_ne p
  have ⟨hF, hFd⟩ := local_primitive_pull hf hf'
  have ⟨hG, hGd⟩ := local_primitive_pull hg hg'
  obtain ⟨c, hFG⟩ := overlap_primitive_constant α p F G hF hG hFd hGd
  exact patch_primitives α U V F G c hU hV hF hG hFd hGd hFG hcover

private def invRho (x : C) : ℝ := (q x / 4) ^ 2

private theorem invRho_smooth : ContDiff ℝ ∞ invRho :=
  (q_smooth.div_const 4).pow 2

private theorem invRho_pos (x : C) : 0 < invRho x :=
  sq_pos_of_pos (div_pos (q_pos x) (by norm_num))

private theorem invRho_cancel (x : C) : invRho x * rho x = 1 := by
  unfold invRho rho scale
  field_simp [(q_pos x).ne']

private theorem rho_zero : rho 0 = 1 := by norm_num [rho, scale, q]

private theorem d_rho_zero (i : Fin 2) : D i rho 0 = 0 := by
  rw [d_rho]
  simp [gamma, coord_eval]

private theorem invRho_zero : invRho 0 = 1 := by norm_num [invRho, q]

private theorem d_invRho (i : Fin 2) (x : C) : D i invRho x = q x * coord i x / 4 := by
  have e : invRho = fun x ↦ (1 / 16 : ℝ) * (q x * q x) := by
    funext x
    unfold invRho
    ring
  rw [e, d_const_mul _ _ _ (q_smooth.mul q_smooth), d_mul _ q_smooth q_smooth, d_q]
  ring

private theorem d_invRho_zero (i : Fin 2) : D i invRho 0 = 0 := by
  rw [d_invRho]
  simp [coord_eval]

private theorem lap_invRho_zero : lap invRho 0 = 2 := by
  have e (i : Fin 2) : D i invRho = fun x ↦ (1 / 4 : ℝ) * (q x * coord i x) := by
    funext x
    rw [d_invRho]
    ring
  unfold lap
  rw [e 0, e 1, d_const_mul _ _ _ (q_smooth.mul (coord 0).contDiff),
    d_const_mul _ _ _ (q_smooth.mul (coord 1).contDiff),
    d_mul _ q_smooth (coord 0).contDiff, d_mul _ q_smooth (coord 1).contDiff,
    d_coord, d_coord, d_q, d_q]
  norm_num [q, coord_eval]

private def formMass (a : Fin 2 → C → ℝ) (x : C) : ℝ :=
  invRho x * (a 0 x * a 0 x + a 1 x * a 1 x)

private theorem formMass_smooth {a : Fin 2 → C → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ContDiff ℝ ∞ (formMass a) :=
  invRho_smooth.mul (((ha 0).mul (ha 0)).add ((ha 1).mul (ha 1)))

private theorem formMass_pos {a : Fin 2 → C → ℝ} {i : Fin 2} {x : C} (h : a i x ≠ 0) :
    0 < formMass a x := by
  apply mul_pos (invRho_pos x)
  rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, hi⟩
  · subst i
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hi' : i = 1 := hi
    subst i
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)

private theorem lap_coeff_center (a : Fin 2 → C → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (lam : ℝ)
    (he : ∀ k x, hodgeLaplacianOne (conf rho) a k x = lam * a k x) :
    lap (a 0) 0 = -lam * a 0 0 ∧ lap (a 1) 0 = -lam * a 1 0 := by
  let U := localCodiff rho a
  let V := localCurl rho a
  have hU : ContDiff ℝ ∞ U :=
    ((d_smooth _ (ha 0) 0).add (d_smooth _ (ha 1) 1)).neg.div rho_smooth
      (fun x ↦ (rho_pos x).ne')
  have hV : ContDiff ℝ ∞ V :=
    ((d_smooth _ (ha 1) 0).sub (d_smooth _ (ha 0) 1)).div rho_smooth
      (fun x ↦ (rho_pos x).ne')
  have hdiv : (fun x ↦ -rho x * U x) = fun x ↦ D 0 (a 0) x + D 1 (a 1) x := by
    funext x
    change -rho x * (-localDivergence a x / rho x) = _
    unfold localDivergence
    field_simp [(rho_pos x).ne']
  have hcurl : (fun x ↦ rho x * V x) = fun x ↦ D 0 (a 1) x - D 1 (a 0) x := by
    funext x
    change rho x * ((D 0 (a 1) x - D 1 (a 0) x) / rho x) = _
    field_simp [(rho_pos x).ne']
  have ed (i : Fin 2) := congrFun (congrArg (D i) hdiv) 0
  have ec (i : Fin 2) := congrFun (congrArg (D i) hcurl) 0
  have ed' (i : Fin 2) : -D i U 0 = D i (D 0 (a 0)) 0 + D i (D 1 (a 1)) 0 := by
    have h := ed i
    rw [d_mul _ rho_smooth.neg hU,
      d_add _ (d_smooth _ (ha 0) 0) (d_smooth _ (ha 1) 1), d_neg,
      d_rho_zero, rho_zero] at h
    simpa using h
  have ec' (i : Fin 2) : D i V 0 = D i (D 0 (a 1)) 0 - D i (D 1 (a 0)) 0 := by
    have h := ec i
    rw [d_mul _ rho_smooth hV,
      d_sub _ (d_smooth _ (ha 1) 0) (d_smooth _ (ha 0) 1), d_rho_zero, rho_zero] at h
    simpa using h
  have e₀ := he 0 0
  have e₁ := he 1 0
  rw [conf_hodge_zero rho rho_pos] at e₀
  rw [conf_hodge_one rho rho_pos] at e₁
  change D 0 U 0 + D 1 V 0 = _ at e₀
  change D 1 U 0 - D 0 V 0 = _ at e₁
  constructor
  · unfold lap
    have h := d_comm 0 1 (a 1) (ha 1) 0
    linear_combination -ed' 0 + ec' 1 - e₀ - h
  · unfold lap
    have h := d_comm 0 1 (a 0) (ha 0) 0
    linear_combination -ed' 1 - ec' 0 - e₁ + h

private theorem formMass_lap_bound {a : Fin 2 → C → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (lam : ℝ) (he : ∀ k x, hodgeLaplacianOne (conf rho) a k x = lam * a k x) :
    2 * (1 - lam) * (a 0 0 ^ 2 + a 1 0 ^ 2) ≤ lap (formMass a) 0 := by
  obtain ⟨e₀,e₁⟩ := lap_coeff_center a ha lam he
  unfold formMass
  rw [lap_mul invRho_smooth (((ha 0).mul (ha 0)).add ((ha 1).mul (ha 1))), lap_invRho_zero,
    invRho_zero, d_invRho_zero, d_invRho_zero,
    lap_add ((ha 0).mul (ha 0)) ((ha 1).mul (ha 1)), lap_mul (ha 0) (ha 0),
    lap_mul (ha 1) (ha 1), e₀, e₁]
  nlinarith [sq_nonneg (D 0 (a 0) 0), sq_nonneg (D 1 (a 0) 0),
    sq_nonneg (D 0 (a 1) 0), sq_nonneg (D 1 (a 1) 0)]

private def localEnergy (a : Fin 2 → C → ℝ) (c : ℝ) (x : C) : ℝ :=
  bernstein invRho c (localCodiff rho a) x + bernstein invRho c (localCurl rho a) x

private theorem localEnergy_smooth {a : Fin 2 → C → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i)) (c : ℝ) :
    ContDiff ℝ ∞ (localEnergy a c) := by
  have hU : ContDiff ℝ ∞ (localCodiff rho a) :=
    ((d_smooth _ (ha 0) 0).add (d_smooth _ (ha 1) 1)).neg.div rho_smooth
      (fun x ↦ (rho_pos x).ne')
  have hV : ContDiff ℝ ∞ (localCurl rho a) :=
    ((d_smooth _ (ha 1) 0).sub (d_smooth _ (ha 0) 1)).div rho_smooth
      (fun x ↦ (rho_pos x).ne')
  exact (bernstein_smooth invRho_smooth hU c).add (bernstein_smooth invRho_smooth hV c)

private theorem localEnergy_pos {a : Fin 2 → C → ℝ} {c lam : ℝ}
    (hc : 0 < c) (hl : lam ≠ 0) (he : ∀ k x, hodgeLaplacianOne (conf rho) a k x = lam * a k x)
    {x : C} {i : Fin 2} (h : a i x ≠ 0) :
    0 < localEnergy a c x := by
  let U := localCodiff rho a
  let V := localCurl rho a
  have hn : 0 < gradSq U x + gradSq V x := by
    by_contra! hge
    have hzero (y z t u : ℝ) (h : y*y + z*z + (t*t + u*u) ≤ 0) :
        y = 0 ∧ z = 0 ∧ t = 0 ∧ u = 0 := by
      exact ⟨by nlinarith [sq_nonneg z,sq_nonneg t,sq_nonneg u],
        by nlinarith [sq_nonneg y,sq_nonneg t,sq_nonneg u],
        by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg u],
        by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg t]⟩
    obtain ⟨e₀,e₁,e₂,e₃⟩ := hzero _ _ _ _ hge
    have h₀ := he 0 x
    have h₁ := he 1 x
    rw [conf_hodge_zero rho rho_pos] at h₀
    rw [conf_hodge_one rho rho_pos] at h₁
    change D 0 U x + D 1 V x = _ at h₀
    change D 1 U x - D 0 V x = _ at h₁
    rw [e₀,e₃,zero_add] at h₀
    rw [e₁,e₂,sub_self] at h₁
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, hi⟩
    · subst i
      exact (mul_ne_zero hl h) h₀.symm
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have hi' : i = 1 := hi
      subst i
      exact (mul_ne_zero hl h) h₁.symm
  change 0 < bernstein invRho c U x + bernstein invRho c V x
  unfold bernstein
  have e := mul_pos (invRho_pos x) hn
  nlinarith [mul_nonneg hc.le (mul_self_nonneg (U x)), mul_nonneg hc.le (mul_self_nonneg (V x))]

private theorem localEnergy_lap_bound {a : Fin 2 → C → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (lam c : ℝ) (he : ∀ k x, hodgeLaplacianOne (conf rho) a k x = lam * a k x)
    (hc : 0 < c) (h₀ : 0 < 1 - lam + c) (h₁ : 0 < lam ^ 2 - 2 * c * lam) :
    0 < localEnergy a c 0 → 0 < lap (localEnergy a c) 0 := by
  let U := localCodiff rho a
  let V := localCurl rho a
  have hU : ContDiff ℝ ∞ U :=
    ((d_smooth _ (ha 0) 0).add (d_smooth _ (ha 1) 1)).neg.div rho_smooth
      (fun x ↦ (rho_pos x).ne')
  have hV : ContDiff ℝ ∞ V :=
    ((d_smooth _ (ha 1) 0).sub (d_smooth _ (ha 0) 1)).div rho_smooth
      (fun x ↦ (rho_pos x).ne')
  obtain ⟨eU,eV⟩ := conf_eigen_scalar rho rho_pos rho_smooth a ha lam he
  have bU := bernstein_bound (c := c) rho_smooth invRho_smooth hU rho_zero d_rho_zero
    invRho_zero d_invRho_zero lap_invRho_zero eU
  have bV := bernstein_bound (c := c) rho_smooth invRho_smooth hV rho_zero d_rho_zero
    invRho_zero d_invRho_zero lap_invRho_zero eV
  change 0 < bernstein invRho c U 0 + bernstein invRho c V 0 → _
  intro hp
  unfold bernstein at hp
  rw [invRho_zero, one_mul, one_mul] at hp
  change 0 < lap (fun x ↦ bernstein invRho c U x + bernstein invRho c V x) 0
  rw [lap_add (bernstein_smooth invRho_smooth hU c) (bernstein_smooth invRho_smooth hV c)]
  have nn₀ : 0 ≤ gradSq U 0 + gradSq V 0 :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have nn₁ : 0 ≤ (U 0)^2 + (V 0)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpos :
      0 < 2 * (1 - lam + c) * (gradSq U 0 + gradSq V 0) +
        (lam ^ 2 - 2 * c * lam) * ((U 0)^2 + (V 0)^2) := by
    rcases nn₀.eq_or_lt with hz | hz
    · have hh : 0 < (U 0)^2 + (V 0)^2 := by
        by_contra! he
        have h_eq := le_antisymm he nn₁
        nlinarith
      rw [← hz, mul_zero, zero_add]
      exact mul_pos h₁ hh
    · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hz) (mul_nonneg h₁.le nn₁)
  linarith only [hpos, bU, bV]

private def transition (p r : S) (x : C) : C :=
  chart 2 r ((chart 2 p).symm x)

private def overlap (p r : S) : Set C :=
  (chart 2 p).symm ⁻¹' (chart 2 r).source

private theorem open_overlap (p r : S) : IsOpen (overlap p r) :=
  (chart_source_open r).preimage (chart_inverse_smooth p).continuous

private theorem transition_smooth (p r : S) {x : C} (hx : x ∈ overlap p r) :
    ContDiffAt ℝ ∞ (transition p r) x := by
  have h : ContMDiffAt 𝓘(ℝ, C) 𝓘(ℝ, C) ∞ (chart 2 r) ((chart 2 p).symm x) := by
    apply contMDiffAt_extChartAt'
    rw [← extChartAt_source (I := 𝓘(ℝ, C))]
    exact hx
  exact (h.comp x (chart_inverse_smooth p x)).contDiffAt

private theorem transition_inverse (p r : S) {x : C} (hx : x ∈ overlap p r) :
    (chart 2 r).symm ∘ transition p r =ᶠ[𝓝 x] (chart 2 p).symm := by
  filter_upwards [(open_overlap p r).mem_nhds hx] with y hy
  exact (chart 2 r).left_inv hy

private theorem inverseAmbient_smooth (r : S) : ContDiff ℝ ∞ (inverseAmbient r) := by
  rw [funext (inverseAmbient_formula r)]
  exact contDiff_const.add (scale_smooth.smul ((chartLinear r).contDiff.sub contDiff_const))

private theorem transition_ambient (p r : S) {x : C} (hx : x ∈ overlap p r) (v : C) :
    fderiv ℝ (inverseAmbient r) (transition p r x) (fderiv ℝ (transition p r) x v) =
      fderiv ℝ (inverseAmbient p) x v := by
  have e : inverseAmbient r ∘ transition p r =ᶠ[𝓝 x] inverseAmbient p :=
    (transition_inverse p r hx).mono (fun y hy ↦ congrArg Subtype.val hy)
  have h := fderiv_comp x ((inverseAmbient_smooth r).differentiable (by simp) (transition p r x))
    ((transition_smooth p r hx).differentiableAt (by simp))
  exact congrArg (fun L : C →L[ℝ] E ↦ L v) (h.symm.trans e.fderiv_eq)

private theorem transition_conformal (p r : S) {x : C} (hx : x ∈ overlap p r) (v w : C) :
    rho (transition p r x) * ⟪fderiv ℝ (transition p r) x v, fderiv ℝ (transition p r) x w⟫ =
      rho x * ⟪v,w⟫ := by
  let y := transition p r x
  let J := fderiv ℝ (transition p r) x
  calc
    _ = ⟪fderiv ℝ (inverseAmbient r) y (J v), fderiv ℝ (inverseAmbient r) y (J w)⟫ :=
      (ambient_derivative_inner r y (J v) (J w)).symm
    _ = ⟪fderiv ℝ (inverseAmbient p) x v, fderiv ℝ (inverseAmbient p) x w⟫ :=
      congrArg₂ (fun a b : E ↦ ⟪a,b⟫) (transition_ambient p r hx v) (transition_ambient p r hx w)
    _ = _ := ambient_derivative_inner p x v w


private def frameEval (p : S) (x v : C) : C := frame p x v

private def ambientEval (p : S) (v : C) : E := inclusionDifferential p v

private theorem ambientEval_injective (p : S) : Function.Injective (ambientEval p) :=
  injective_mvfderiv_subtypeVal_sphere p

private theorem frameEval_ambient (p : S) (x v : C) :
    ambientEval ((chart 2 p).symm x) (frameEval p x v) =
      fderiv ℝ (inverseAmbient p) x v := by
  let L : C →L[ℝ] E := (inclusionDifferential ((chart 2 p).symm x)).comp (frame p x)
  let R : C →L[ℝ] E := fderiv ℝ (inverseAmbient p) x
  have h (i : Fin 2) : L (EuclideanSpace.single i 1) = R (EuclideanSpace.single i 1) :=
    inclusion_coordinateVector p x i
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext j
    fin_cases j <;> simp [PiLp.single_apply]
  change L v = R v
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, h]

private theorem transition_frameEval (p r : S) {x : C} (hx : x ∈ overlap p r) (v : C) :
    frameEval r (transition p r x) (fderiv ℝ (transition p r) x v) = frameEval p x v := by
  let y := transition p r x
  let w := fderiv ℝ (transition p r) x v
  let q := (chart 2 p).symm x
  let q' := (chart 2 r).symm y
  have e : q' = q := (chart 2 r).left_inv hx
  apply ambientEval_injective q
  calc
    ambientEval q (frameEval r y w) = ambientEval q' (frameEval r y w) :=
      congrArg (fun t : S ↦ ambientEval t (frameEval r y w)) e.symm
    _ = fderiv ℝ (inverseAmbient r) y w := frameEval_ambient r y w
    _ = fderiv ℝ (inverseAmbient p) x v := transition_ambient p r hx v
    _ = ambientEval q (frameEval p x v) := (frameEval_ambient p x v).symm

private def formEval (α : OneForm 2 S) (q : S) (v : C) : ℝ := α q v

private theorem transition_covector (α : OneForm 2 S) (p r : S) {x : C} (hx : x ∈ overlap p r) :
    covector (coefficients α p) x =
      (covector (coefficients α r) (transition p r x)).comp (fderiv ℝ (transition p r) x) := by
  let y := transition p r x
  have e : (chart 2 r).symm y = (chart 2 p).symm x := (chart 2 r).left_inv hx
  apply ContinuousLinearMap.ext
  intro v
  let w := fderiv ℝ (transition p r) x v
  have hv := transition_frameEval p r hx v
  calc
    covector (coefficients α p) x v = formEval α ((chart 2 p).symm x) (frameEval p x v) :=
      congrArg (fun L : C →L[ℝ] ℝ ↦ L v) (covector_frame α p x)
    _ = formEval α ((chart 2 r).symm y) (frameEval p x v) :=
      congrArg (fun q : S ↦ formEval α q (frameEval p x v)) e.symm
    _ = formEval α ((chart 2 r).symm y) (frameEval r y w) :=
      congrArg (formEval α ((chart 2 r).symm y)) hv.symm
    _ = covector (coefficients α r) y w :=
      (congrArg (fun L : C →L[ℝ] ℝ ↦ L w) (covector_frame α r y)).symm

private def entry (z : C → C) (i j : Fin 2) (x : C) : ℝ :=
  D j (fun y ↦ coord i (z y)) x

private theorem entry_eq (z : C → C) {x : C} (hz : DifferentiableAt ℝ z x)
    (i j : Fin 2) :
    entry z i j x = coord i (fderiv ℝ z x (EuclideanSpace.single j 1)) := by
  simp only [entry, D, coordinateDerivative]
  change fderiv ℝ ((coord i) ∘ z) x _ = _
  rw [fderiv_comp x (coord i).differentiableAt hz]
  rw [(coord i).fderiv]
  rfl

private theorem d_comm_at (i j : Fin 2) (f : C → ℝ) {x : C}
    (hf : ContDiffAt ℝ ∞ f x)
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :
    D i (D j f) x = D j (D i f) x := by
  have hF := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hh (k l : Fin 2) :
      D k (D l f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single l 1)) x _ = _
    exact congrFun (congrArg DFunLike.coe
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).hasFDerivAt.comp x
        hF.hasFDerivAt).fderiv)) _
  rw [hh, hh]
  exact second_derivative_symmetric_of_eventually
    (h.mono fun y hy ↦ hy.hasFDerivAt) hF.hasFDerivAt _ _

private theorem d_smooth_at (i : Fin 2) {f : C → ℝ} {x : C} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (D i f) x := by
  change ContDiffAt ℝ ∞
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderiv ℝ f) x
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp x
    (hf.fderiv_right (m := ∞) (by simp))

private theorem entry_smooth {z : C → C} {x : C} (hz : ContDiffAt ℝ ∞ z x) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (entry z i j) x :=
  d_smooth_at j ((coord i).contDiff.contDiffAt.comp x hz)

private theorem d_congr (i : Fin 2) {f g : C → ℝ} {x : C}
    (h : f =ᶠ[𝓝 x] g) : D i f x = D i g x := by
  simp only [D, coordinateDerivative]
  rw [h.fderiv_eq]

private theorem d_const_mul_at (i : Fin 2) (c : ℝ) {f : C → ℝ} {x : C}
    (hf : DifferentiableAt ℝ f x) : D i (fun y ↦ c * f y) x = c * D i f x := by
  have h := hf.hasFDerivAt.const_mul c
  change HasFDerivAt (fun y ↦ c * f y) _ x at h
  simp only [D, coordinateDerivative, h.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem d_chain (f : C → ℝ) (z : C → C) {x : C}
    (hf : DifferentiableAt ℝ f (z x)) (hz : DifferentiableAt ℝ z x) (i : Fin 2) :
    D i (fun y ↦ f (z y)) x =
      D 0 f (z x) * entry z 0 i x + D 1 f (z x) * entry z 1 i x := by
  simp only [D, coordinateDerivative]
  rw [show (fun y ↦ f (z y)) = f ∘ z from rfl, fderiv_comp x hf hz]
  simp only [ContinuousLinearMap.comp_apply, entry_eq z hz, coord_eval]
  generalize fderiv ℝ z x (EuclideanSpace.single i 1) = v
  generalize fderiv ℝ f (z x) = L
  have h : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext j
    fin_cases j <;> simp [PiLp.single_apply]
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

private theorem similarity_entries {a b c d s : ℝ}
    (h₀ : a ^ 2 + b ^ 2 = s) (h₁ : c ^ 2 + d ^ 2 = s)
    (h₂ : a * c + b * d = 0) (hs : 0 < s) :
    let ε := (a * d - b * c) / s
    ε ^ 2 = 1 ∧ c = -ε * b ∧ d = ε * a := by
  dsimp only
  have hdet : (a * d - b * c) ^ 2 = s ^ 2 := by
    calc
      _ = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 := by ring
      _ = _ := by rw [h₀, h₁, h₂]; ring
  refine ⟨by rw [div_pow, hdet, div_self (pow_ne_zero _ hs.ne')], ?_, ?_⟩
  · field_simp
    linear_combination -c * h₀ + a * h₂
  · field_simp
    linear_combination -d * h₀ + b * h₂

private theorem entries_inner (z : C → C) {x : C} (hz : DifferentiableAt ℝ z x)
    (i j : Fin 2) :
    ⟪fderiv ℝ z x (EuclideanSpace.single i 1), fderiv ℝ z x (EuclideanSpace.single j 1)⟫ =
      entry z 0 i x * entry z 0 j x + entry z 1 i x * entry z 1 j x := by
  simp only [entry_eq z hz, coord_eval, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, star_trivial]
  ring

private theorem similarity_locally {z : C → C} {s : C → ℝ} {x : C}
    (hz : ContDiffAt ℝ ∞ z x) (hs : ContinuousAt s x)
    (hpos : 0 < s x)
    (h : ∀ᶠ y in 𝓝 x,
      entry z 0 0 y ^ 2 + entry z 1 0 y ^ 2 = s y ∧
      entry z 0 1 y ^ 2 + entry z 1 1 y ^ 2 = s y ∧
      entry z 0 0 y * entry z 0 1 y + entry z 1 0 y * entry z 1 1 y = 0 ∧
      0 < s y) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ᶠ y in 𝓝 x, entry z 0 1 y = -ε * entry z 1 0 y) ∧
      (∀ᶠ y in 𝓝 x, entry z 1 1 y = ε * entry z 0 0 y) := by
  let e : C → ℝ := fun y ↦
    (entry z 0 0 y * entry z 1 1 y - entry z 1 0 y * entry z 0 1 y) / s y
  have he : ContinuousAt e x :=
    (((entry_smooth hz 0 0).continuousAt.mul (entry_smooth hz 1 1).continuousAt).sub
      ((entry_smooth hz 1 0).continuousAt.mul (entry_smooth hz 0 1).continuousAt)).div hs
      hpos.ne'
  have hh : ∀ᶠ y in 𝓝 x, (e y = 1 ∨ e y = -1) ∧
      entry z 0 1 y = -(e y) * entry z 1 0 y ∧
      entry z 1 1 y = e y * entry z 0 0 y := by
    filter_upwards [h] with y hy
    obtain ⟨h₀,h₁,h₂,hp⟩ := hy
    obtain ⟨h₃,h₄,h₅⟩ := similarity_entries h₀ h₁ h₂ hp
    have h₆ : (e y - 1) * (e y + 1) = 0 := by
      change e y ^ 2 = 1 at h₃
      linear_combination h₃
    rcases mul_eq_zero.mp h₆ with h₆ | h₆
    · exact ⟨Or.inl (by linarith), h₄, h₅⟩
    · exact ⟨Or.inr (by linarith), h₄, h₅⟩
  have hconst : e =ᶠ[𝓝 x] fun _ ↦ e x := by
    rcases hh.self_of_nhds.1 with hx | hx
    · have hsign : ∀ᶠ y in 𝓝 x, 0 < e y := he (Ioi_mem_nhds (by rw [hx]; norm_num))
      filter_upwards [hh, hsign] with y hy hy'
      rcases hy.1 with h₁ | h₁ <;> linarith
    · have hsign : ∀ᶠ y in 𝓝 x, e y < 0 := he (Iio_mem_nhds (by rw [hx]; norm_num))
      filter_upwards [hh, hsign] with y hy hy'
      rcases hy.1 with h₁ | h₁ <;> linarith
  refine ⟨e x, hh.self_of_nhds.1, ?_, ?_⟩
  · filter_upwards [hh, hconst] with y hy hy'
    simpa only [hy'] using hy.2.1
  · filter_upwards [hh, hconst] with y hy hy'
    simpa only [hy'] using hy.2.2

private theorem local_transform {a b : Fin 2 → C → ℝ} {z : C → C}
    {x : C} {ε s : ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hz : ContDiffAt ℝ ∞ z x) (hz' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ z y)
    (he : ε = 1 ∨ ε = -1)
    (h₀ : entry z 0 0 x ^ 2 + entry z 1 0 x ^ 2 = s)
    (h₁ : ∀ᶠ y in 𝓝 x, entry z 0 1 y = -ε * entry z 1 0 y)
    (h₂ : ∀ᶠ y in 𝓝 x, entry z 1 1 y = ε * entry z 0 0 y)
    (hab : ∀ i, ∀ᶠ y in 𝓝 x,
      a i y = b 0 (z y) * entry z 0 i y + b 1 (z y) * entry z 1 i y) :
    localDivergence a x = s * localDivergence b (z x) ∧
      exteriorDerivative a 0 1 x = ε * s * exteriorDerivative b 0 1 (z x) := by
  let A := entry z 0 0
  let B := entry z 1 0
  have hb0 := (hb 0).contDiffAt.comp x hz
  have hb1 := (hb 1).contDiffAt.comp x hz
  have hprod (j : Fin 2) {f g : C → ℝ}
      (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
      D j (fun y ↦ f y * g y) x = D j f x * g x + f x * D j g x := by
    simp only [D, coordinateDerivative]
    change fderiv ℝ (f * g) x _ = _
    rw [fderiv_mul hf hg]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hadd (j : Fin 2) {f g : C → ℝ}
      (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
      D j (fun y ↦ f y + g y) x = D j f x + D j g x := by
    unfold D coordinateDerivative
    change fderiv ℝ (f + g) x _ = _
    rw [fderiv_add hf hg]
    rfl
  have ha' (i j : Fin 2) : D j (a i) x =
      ((D 0 (b 0) (z x) * entry z 0 j x + D 1 (b 0) (z x) * entry z 1 j x) *
        entry z 0 i x + b 0 (z x) * D j (entry z 0 i) x) +
      ((D 0 (b 1) (z x) * entry z 0 j x + D 1 (b 1) (z x) * entry z 1 j x) *
        entry z 1 i x + b 1 (z x) * D j (entry z 1 i) x) := by
    have hj0 := (entry_smooth hz 0 i).differentiableAt (by simp)
    have hj1 := (entry_smooth hz 1 i).differentiableAt (by simp)
    have hb0' := hb0.differentiableAt (by simp)
    have hb1' := hb1.differentiableAt (by simp)
    rw [d_congr j (hab i)]
    change D j (fun y ↦ ((b 0 ∘ z) * entry z 0 i) y + ((b 1 ∘ z) * entry z 1 i) y) x = _
    rw [hadd j (hb0'.mul hj0) (hb1'.mul hj1)]
    change D j (fun y ↦ (b 0 ∘ z) y * entry z 0 i y) x +
      D j (fun y ↦ (b 1 ∘ z) y * entry z 1 i y) x = _
    rw [hprod j hb0' hj0, hprod j hb1' hj1,
      show (b 0 ∘ z) = (fun y ↦ b 0 (z y)) from rfl,
      show (b 1 ∘ z) = (fun y ↦ b 1 (z y)) from rfl,
      d_chain _ z ((hb 0).differentiable (by simp) _) (hz.differentiableAt (by simp)),
      d_chain _ z ((hb 1).differentiable (by simp) _) (hz.differentiableAt (by simp))]
  have hsymm (i : Fin 2) : D 0 (entry z i 1) x = D 1 (entry z i 0) x :=
    d_comm_at 0 1 _ ((coord i).contDiff.contDiffAt.comp x hz)
      (hz'.mono fun y hy ↦ (coord i).differentiableAt.comp y hy)
  have hh₁ (j : Fin 2) : D j (entry z 0 1) x = -ε * D j (entry z 1 0) x := by
    rw [d_congr j h₁, d_const_mul_at j _ ((entry_smooth hz 1 0).differentiableAt (by simp))]
  have hh₂ (j : Fin 2) : D j (entry z 1 1) x = ε * D j (entry z 0 0) x := by
    rw [d_congr j h₂, d_const_mul_at j _ ((entry_smooth hz 0 0).differentiableAt (by simp))]
  have hsum₀ : D 0 A x + D 1 (entry z 0 1) x = 0 := by
    have h := hsymm 1
    rw [hh₂] at h
    rw [hh₁]
    change D 0 (entry z 0 0) x + -ε * D 1 (entry z 1 0) x = 0
    rcases he with rfl | rfl <;> linarith
  have hsum₁ : D 0 B x + D 1 (entry z 1 1) x = 0 := by
    have h := hsymm 0
    rw [hh₁] at h
    rw [hh₂]
    change D 0 (entry z 1 0) x + ε * D 1 (entry z 0 0) x = 0
    rcases he with rfl | rfl <;> linarith
  have h₁x := h₁.self_of_nhds
  have h₂x := h₂.self_of_nhds
  refine ⟨?_, ?_⟩
  · unfold localDivergence
    rw [ha', ha', h₁x, h₂x, ← h₀]
    change D 0 (entry z 0 0) x + D 1 (entry z 0 1) x = 0 at hsum₀
    change D 0 (entry z 1 0) x + D 1 (entry z 1 1) x = 0 at hsum₁
    rw [show D 1 (entry z 0 1) x = -D 0 (entry z 0 0) x by linarith,
      show D 1 (entry z 1 1) x = -D 0 (entry z 1 0) x by linarith]
    rcases he with rfl | rfl <;> ring
  · change D 0 (a 1) x - D 1 (a 0) x = ε * s * (D 0 (b 1) (z x) - D 1 (b 0) (z x))
    rw [ha', ha', hsymm 0, hsymm 1, h₁x, h₂x, ← h₀]
    ring

private theorem covector_apply (a : Fin 2 → C → ℝ) (x v : C) :
    covector a x v = a 0 x * coord 0 v + a 1 x * coord 1 v := by
  simp [covector, coord, Fin.sum_univ_two, ContinuousLinearMap.add_apply, smul_eq_mul]

private theorem transition_entries {p r : S} {x : C} (hx : x ∈ overlap p r) :
    let z := transition p r
    let s := rho x / rho (z x)
    entry z 0 0 x ^ 2 + entry z 1 0 x ^ 2 = s ∧
      entry z 0 1 x ^ 2 + entry z 1 1 x ^ 2 = s ∧
      entry z 0 0 x * entry z 0 1 x + entry z 1 0 x * entry z 1 1 x = 0 ∧
      0 < s := by
  dsimp only
  have hz := (transition_smooth p r hx).differentiableAt (by simp)
  have h (i j : Fin 2) := transition_conformal p r hx
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simp only [entries_inner _ hz] at h
  have h₀ := h 0 0
  have h₁ := h 1 1
  have h₂ := h 0 1
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply] at h₀ h₁ h₂
  rw [← pow_two, ← pow_two] at h₀ h₁
  refine ⟨(eq_div_iff (rho_pos _).ne').mpr ?_, (eq_div_iff (rho_pos _).ne').mpr ?_,
    h₂.resolve_left (rho_pos _).ne', div_pos (rho_pos _) (rho_pos _)⟩
  · rw [mul_comm]
    exact h₀
  · rw [mul_comm]
    exact h₁

private theorem transition_coefficients (β : OneForm 2 S) {p r : S} {x : C}
    (hx : x ∈ overlap p r) (i : Fin 2) :
    coefficients β p i x =
      coefficients β r 0 (transition p r x) * entry (transition p r) 0 i x +
      coefficients β r 1 (transition p r x) * entry (transition p r) 1 i x := by
  have h := congrArg (fun L : C →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    (transition_covector β p r hx)
  rw [covector_eval_single, ContinuousLinearMap.comp_apply, covector_apply] at h
  simpa only [entry_eq _ ((transition_smooth p r hx).differentiableAt (by simp))] using h

private theorem transition_similarity {p r : S} {x : C} (hx : x ∈ overlap p r) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ᶠ y in 𝓝 x, entry (transition p r) 0 1 y = -ε * entry (transition p r) 1 0 y) ∧
      (∀ᶠ y in 𝓝 x, entry (transition p r) 1 1 y = ε * entry (transition p r) 0 0 y) := by
  have hz := transition_smooth p r hx
  have hOpen : ∀ᶠ y in 𝓝 x, y ∈ overlap p r := (open_overlap p r).mem_nhds hx
  exact similarity_locally (s := fun y ↦ rho y / rho (transition p r y)) hz
    (rho_smooth.continuous.continuousAt.div (rho_smooth.continuous.continuousAt.comp hz.continuousAt)
      (rho_pos _).ne')
    (transition_entries hx).2.2.2
    (hOpen.mono fun _ hy ↦ transition_entries hy)

private theorem invRho_ratio (x y : C) : invRho x * (rho x / rho y) = invRho y := by
  rw [← mul_div_assoc, invRho_cancel]
  exact ((eq_div_iff (rho_pos y).ne').mpr (invRho_cancel y)).symm

private theorem transition_mass (β : OneForm 2 S) {p r : S} {x : C}
    (hx : x ∈ overlap p r) :
    formMass (coefficients β p) x = formMass (coefficients β r) (transition p r x) := by
  obtain ⟨ε, he, h₁, h₂⟩ := transition_similarity hx
  unfold formMass
  rw [transition_coefficients β hx 0, transition_coefficients β hx 1,
    h₁.self_of_nhds, h₂.self_of_nhds, ← invRho_ratio x (transition p r x),
    ← (transition_entries hx).1]
  rcases he with rfl | rfl <;> ring

set_option maxHeartbeats 450000 in
private theorem transition_codiff_curl (β : OneForm 2 S) (hβ : Smooth β)
    {p r : S} {x : C} (hx : x ∈ overlap p r) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ᶠ y in 𝓝 x, localCodiff rho (coefficients β p) y =
        localCodiff rho (coefficients β r) (transition p r y)) ∧
      (∀ᶠ y in 𝓝 x, localCurl rho (coefficients β p) y =
        ε * localCurl rho (coefficients β r) (transition p r y)) := by
  obtain ⟨ε, he, h₁, h₂⟩ := transition_similarity hx
  have hOpen := (open_overlap p r).mem_nhds hx
  have hh : ∀ᶠ y in 𝓝 x, localDivergence (coefficients β p) y =
      (rho y / rho (transition p r y)) * localDivergence (coefficients β r) (transition p r y) ∧
      exteriorDerivative (coefficients β p) 0 1 y =
        ε * (rho y / rho (transition p r y)) *
          exteriorDerivative (coefficients β r) 0 1 (transition p r y) := by
    filter_upwards [hOpen, h₁.eventually_nhds, h₂.eventually_nhds] with y hy hy₁ hy₂
    have hny : ∀ᶠ u in 𝓝 y, u ∈ overlap p r := (open_overlap p r).mem_nhds hy
    have hD : ∀ᶠ u in 𝓝 y, DifferentiableAt ℝ (transition p r) u :=
      hny.mono fun u hu ↦ (transition_smooth p r hu).differentiableAt (by simp)
    exact local_transform (a := coefficients β p) (b := coefficients β r) (z := transition p r)
      (smooth_coefficients hβ r) (transition_smooth p r hy) hD he
      (transition_entries hy).1 hy₁ hy₂
      (fun i ↦ hny.mono fun _ hu ↦ transition_coefficients β hu i)
  refine ⟨ε, he, ?_, ?_⟩
  · filter_upwards [hh] with y hy
    simp only [localCodiff, hy.1]
    field_simp [(rho_pos y).ne', (rho_pos (transition p r y)).ne']
  · filter_upwards [hh] with y hy
    simp only [localCurl, hy.2]
    field_simp [(rho_pos y).ne', (rho_pos (transition p r y)).ne']

private theorem localCodiff_smooth {a : Fin 2 → C → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ContDiff ℝ ∞ (localCodiff rho a) :=
  ((d_smooth _ (ha 0) 0).add (d_smooth _ (ha 1) 1)).neg.div rho_smooth
    (fun x ↦ (rho_pos x).ne')

private theorem localCurl_smooth {a : Fin 2 → C → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ContDiff ℝ ∞ (localCurl rho a) :=
  ((d_smooth _ (ha 1) 0).sub (d_smooth _ (ha 0) 1)).div rho_smooth
    (fun x ↦ (rho_pos x).ne')

private theorem transition_bernstein {p r : S} {x : C} (hx : x ∈ overlap p r)
    {f g : C → ℝ} (hg : ContDiff ℝ ∞ g) (c ε : ℝ) (he : ε = 1 ∨ ε = -1)
    (h : f =ᶠ[𝓝 x] fun y ↦ ε * g (transition p r y)) :
    bernstein invRho c f x = bernstein invRho c g (transition p r x) := by
  obtain ⟨δ, hd, h₁, h₂⟩ := transition_similarity hx
  have hz := (transition_smooth p r hx).differentiableAt (by simp)
  have hg' := hg.differentiable (by simp) (transition p r x)
  have hD (i : Fin 2) : D i f x = ε *
      (D 0 g (transition p r x) * entry (transition p r) 0 i x +
        D 1 g (transition p r x) * entry (transition p r) 1 i x) := by
    rw [d_congr i h, d_const_mul_at i ε (show DifferentiableAt ℝ
      (fun y ↦ g (transition p r y)) x from hg'.comp x hz)]
    rw [d_chain g (transition p r) hg' hz i]
  unfold bernstein gradSq
  rw [hD 0, hD 1, h.self_of_nhds, h₁.self_of_nhds, h₂.self_of_nhds,
    ← invRho_ratio x (transition p r x), ← (transition_entries hx).1]
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> ring

private theorem transition_energy (β : OneForm 2 S) (hβ : Smooth β) (c : ℝ)
    {p r : S} {x : C} (hx : x ∈ overlap p r) :
    localEnergy (coefficients β p) c x = localEnergy (coefficients β r) c (transition p r x) := by
  obtain ⟨ε, he, hU, hV⟩ := transition_codiff_curl β hβ hx
  unfold localEnergy
  rw [transition_bernstein hx (localCurl_smooth (smooth_coefficients hβ r)) c ε he hV]
  rw [transition_bernstein hx (localCodiff_smooth (smooth_coefficients hβ r)) c 1 (Or.inl rfl)]
  filter_upwards [hU] with y hy
  change localCodiff rho (coefficients β p) y = 1 * localCodiff rho (coefficients β r) (transition p r y)
  rw [one_mul, hy]

private theorem positive_chart_maximum (F : S → C → ℝ)
    (hF : ∀ p, Continuous (F p))
    (hcompat : ∀ p x, F ((chart 2 p).symm x) 0 = F p x)
    (hsome : ∃ p, 0 < F p 0) :
    ∃ p, 0 < F p 0 ∧ IsLocalMax (F p) 0 := by
  let H : S → ℝ := fun p ↦ F p 0
  have hEq (p : S) : H ∘ (chart 2 p).symm = F p := funext (hcompat p)
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro p
    let e := chartAt C p
    have hs : p ∈ e.symm.target := mem_chart_source C p
    apply (e.symm.continuousAt_iff_continuousAt_comp_right (f := H) hs).mpr
    change ContinuousAt (H ∘ (chart 2 p).symm) (chart 2 p p)
    rw [hEq, chart_center]
    exact (hF p).continuousAt
  obtain ⟨p0, hp0⟩ := hsome
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn
    ⟨p0, mem_univ p0⟩ hH.continuousOn
  refine ⟨p, lt_of_lt_of_le hp0 (hp (mem_univ p0)), ?_⟩
  exact Filter.Eventually.of_forall fun x ↦ (hcompat p x).symm ▸ hp (mem_univ ((chart 2 p).symm x))

private theorem form_nonzero_center {α : OneForm 2 S} (hα : α ≠ 0) :
    ∃ p i, coefficients α p i 0 ≠ 0 := by
  by_contra! h
  apply hα
  funext p
  have hh : covector (coefficients α p) 0 = 0 := by
    apply single_ext
    intro i
    simpa only [covector_eval_single, ContinuousLinearMap.zero_apply] using h p i
  rw [covector_frame] at hh
  have hleft := frame_left p p (mem_extChartAt_source p)
  rw [chart_center] at hleft
  ext v
  have ev := congrArg (fun L : C →L[ℝ] C ↦ L v) hleft
  -- The inverse frame spans the tangent space at the chart center.
  have hz := congrArg (fun L : C →L[ℝ] ℝ ↦ L (chartDifferential p p v)) hh
  change frame p 0 (chartDifferential p p v) = v at ev
  change α ((chart 2 p).symm 0) (frame p 0 (chartDifferential p p v)) = 0 at hz
  rw [ev, chart_symm_center] at hz
  exact hz

private theorem round_gap (lam : ℝ) (β : OneForm 2 S) (hβ : Eigenform roundMetric lam β) :
    2 ≤ lam := by
  have hMass (p : S) (x : C) :
      formMass (coefficients β ((chart 2 p).symm x)) 0 = formMass (coefficients β p) x := by
    let r := (chart 2 p).symm x
    have hx : x ∈ overlap p r := mem_extChartAt_source r
    simpa only [transition, chart_center, r] using (transition_mass β hx).symm
  have hEnergy (c : ℝ) (p : S) (x : C) :
      localEnergy (coefficients β ((chart 2 p).symm x)) c 0 =
        localEnergy (coefficients β p) c x := by
    let r := (chart 2 p).symm x
    have hx : x ∈ overlap p r := mem_extChartAt_source r
    simpa only [transition, chart_center, r] using (transition_energy β hβ.1 c hx).symm
  have he (p : S) (k : Fin 2) (x : C) :
      hodgeLaplacianOne (conf rho) (coefficients β p) k x = lam * coefficients β p k x := by
    have hm : metricMatrix roundMetric p = conf rho := roundMetric_matrix p
    simpa only [hm] using hβ.2.2 p x (by rw [chart_target]; trivial) k
  have hs (p : S) := smooth_coefficients hβ.1 p
  obtain ⟨p0, i, hne⟩ := form_nonzero_center hβ.2.1
  obtain ⟨p, hp, hm⟩ := positive_chart_maximum (fun r ↦ formMass (coefficients β r))
    (fun r ↦ (formMass_smooth (hs r)).continuous) hMass ⟨p0, formMass_pos hne⟩
  have h₁ : 1 ≤ lam := by
    have hh := (formMass_lap_bound (hs p) lam (he p)).trans
      (localMax_lap_nonpos (formMass_smooth (hs p)) hm)
    unfold formMass at hp
    rw [invRho_zero, one_mul] at hp
    by_contra! hl
    have e := mul_pos (show 0 < 2 * (1 - lam) by linarith) (show
      0 < (coefficients β p 0 0)^2 + (coefficients β p 1 0)^2 by simpa only [pow_two] using hp)
    exact (not_lt_of_ge hh) e
  by_contra! hlam
  let c : ℝ := (lam - 1 + lam / 2) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc₀ : 0 < 1 - lam + c := by dsimp [c]; linarith
  have hc₁ : 0 < lam ^ 2 - 2 * c * lam := by
    have h := mul_pos (show 0 < lam by linarith) (show 0 < lam - 2*c by dsimp [c]; linarith)
    nlinarith only [h]
  obtain ⟨r, hr, hmax⟩ := positive_chart_maximum
    (fun r ↦ localEnergy (coefficients β r) c)
    (fun r ↦ (localEnergy_smooth (hs r) c).continuous) (hEnergy c)
    ⟨p0, localEnergy_pos hc (by linarith : lam ≠ 0) (he p0) hne⟩
  exact (not_lt_of_ge (localMax_lap_nonpos (localEnergy_smooth (hs r) c) hmax))
    (localEnergy_lap_bound (hs r) lam c (he r) hc hc₀ hc₁ hr)


end

end OMA.SphereTwo

open OMA.SphereTwo in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497582.main) := by
  intro h
  obtain ⟨α, hα, hnc⟩ := round_killing_form
  apply hnc
  exact h 2 ↥S roundMetric sphere_deRham 2 α hα
    ⟨⟨α, hα⟩, fun lam ⟨β, hβ⟩ ↦ round_gap lam β hβ⟩
