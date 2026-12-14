import OMAStatements.S_mo_407340

/-
Crux. For each universe u, write S₂ := ULift.{u} (Metric.sphere
  (0 : EuclideanSpace ℝ (Fin 3)) 1), with the lifted stereographic charts.
For every g : ProductMetric (S := S₂.{u}) and α β : OneForm (S := S₂.{u}),
if IsHarmonic g α and IsHarmonic g β, then for all c : ℝ and all
  v : Circle × S₂.{u} → ℝ with ContMDiff productModel 𝓘(ℝ, ℝ) ∞ v,
  (∀ p : Circle × S₂.{u}, α p - c • β p = mfderiv productModel 𝓘(ℝ, ℝ) v p)
  implies ∀ p : Circle × S₂.{u}, α p = c • β p.
-/

open Bundle Manifold Matrix Set IsManifold OMA.S_mo_407340
open scoped Manifold ContDiff BigOperators Matrix Topology

namespace OMA.Mo407340

universe u

private abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev S₂ := ULift.{u} Sphere

private noncomputable def sphereLiftChart (e : OpenPartialHomeomorph Sphere SurfaceModel) :
    OpenPartialHomeomorph S₂.{u} SurfaceModel :=
  Homeomorph.ulift.toOpenPartialHomeomorph.trans e

private noncomputable instance : ChartedSpace SurfaceModel S₂.{u} where
  atlas := sphereLiftChart '' atlas SurfaceModel Sphere
  chartAt p := sphereLiftChart (chartAt SurfaceModel p.down)
  mem_chart_source p := by
    simpa [sphereLiftChart, OpenPartialHomeomorph.trans_source, Homeomorph.ulift] using
      mem_chart_source SurfaceModel p.down
  chart_mem_atlas p := ⟨_, chart_mem_atlas SurfaceModel p.down, rfl⟩

private instance : IsManifold (𝓡 2) ∞ S₂.{u} where
  compatible := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    rw [sphereLiftChart, sphereLiftChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc
        Homeomorph.ulift.toOpenPartialHomeomorph.symm
        Homeomorph.ulift.toOpenPartialHomeomorph,
      ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph]
    simpa using (contDiffGroupoid ∞ (𝓡 2)).compatible he he'

private instance : SecondCountableTopology S₂.{u} :=
  Homeomorph.ulift.secondCountableTopology

-- In dimension three a positive flux matrix determines the metric matrix.
private theorem metric_of_flux (P : Matrix CoordinateIndex CoordinateIndex ℝ)
    (hP : P.PosDef) :
    ∃ G : Matrix CoordinateIndex CoordinateIndex ℝ, G.PosDef ∧
      Real.sqrt G.det • G⁻¹ = P := by
  have hdet := hP.det_pos
  letI : Invertible P.det := invertibleOfNonzero hdet.ne'
  have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hdet.ne'
  have hiunit : IsUnit (P⁻¹).det := hP.inv.isUnit.map Matrix.detMonoidHom
  refine ⟨P.det • P⁻¹, hP.inv.smul hdet, ?_⟩
  rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Matrix.inv_smul _ _ hiunit,
    Matrix.nonsing_inv_nonsing_inv _ hunit]
  have hcard : Fintype.card CoordinateIndex = 3 := by decide
  rw [hcard]
  have hdet_sq : P.det ^ 3 * P.det⁻¹ = P.det ^ 2 := by
    field_simp
  rw [hdet_sq, Real.sqrt_sq hdet.le, smul_smul, invOf_eq_inv,
    mul_inv_cancel₀ hdet.ne', one_smul]

-- Where the planar saddle is quadratic, the two transverse components
-- can be matched by a positive diagonal matrix, including at a common zero.
private theorem inner_flux_pairing (A B kD kQ t x y : ℝ)
    (hA : |kD| < A) (hB : |kQ| < 2 * B) :
    0 ≤ t * t + (2 * (A + kD) * x) * ((2 * B - kQ) * x) +
      (2 * (A - kD) * y) * ((2 * B + kQ) * y) := by
  obtain ⟨hAl, hAr⟩ := abs_lt.mp hA
  obtain ⟨hBl, hBr⟩ := abs_lt.mp hB
  have h₁ : 0 ≤ 2 * (A + kD) * (2 * B - kQ) :=
    mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ 2 * (A - kD) * (2 * B + kQ) :=
    mul_nonneg (by linarith) (by linarith)
  calc
    _ = t ^ 2 + (2 * (A + kD) * (2 * B - kQ)) * x ^ 2 +
      (2 * (A - kD) * (2 * B + kQ)) * y ^ 2 := by ring
    _ ≥ 0 := by positivity

private theorem mixed_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) (v w : E) :
    fderiv ℝ (fun x ↦ fderiv ℝ f x w) z v =
      fderiv ℝ (fun x ↦ fderiv ℝ f x v) z w := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hD (differentiableAt_const w), fderiv_clm_apply hD (differentiableAt_const v)]
  simpa using (hf.isSymmSndFDerivAt (by simp [minSmoothness])).eq v w

private theorem local_exact_isSmooth_closed
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfaceModel S] [IsManifold (𝓡 2) ∞ S]
    (α : OneForm (S := S))
    (h : ∀ p, ∃ f : Circle × S → ℝ, ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ f p ∧
      ∀ᶠ q in 𝓝 p, α q = mfderiv productModel 𝓘(ℝ, ℝ) f q ∧
        MDifferentiableAt productModel 𝓘(ℝ, ℝ) f q) :
    IsSmooth α ∧
      ∀ (p : Circle × S) (y : ProductModel), y ∈ (extChartAt productModel p).target →
        ∀ i j, fderiv ℝ (formCoefficient α p j) y (coordinateBasis i) =
          fderiv ℝ (formCoefficient α p i) y (coordinateBasis j) := by
  constructor
  · intro p
    obtain ⟨f, hf, he⟩ := h p
    have hd := hf.mfderiv_const (m := ∞) (by simp)
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    apply hd.congr_of_eventuallyEq
    let D := fun q ↦ mfderiv productModel 𝓘(ℝ, ℝ) f q
    filter_upwards [he] with q ⟨hq, _⟩
    change ContinuousLinearMap.inCoordinates ProductModel (TangentSpace productModel) ℝ
      (Bundle.Trivial (Circle × S) ℝ) p q p q (α q) =
      inTangentCoordinates productModel 𝓘(ℝ, ℝ) id f D p q
    unfold ContinuousLinearMap.inCoordinates inTangentCoordinates
    have hTriv : (trivializationAt ℝ (Bundle.Trivial (Circle × S) ℝ) p).continuousLinearMapAt ℝ q =
        ContinuousLinearMap.id ℝ ℝ :=
      Bundle.Trivial.continuousLinearMapAt_trivialization ℝ (Circle × S) ℝ q
    rw [hTriv]
    have hR : (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (f p)).continuousLinearMapAt ℝ (f q) =
        ContinuousLinearMap.id ℝ ℝ := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
        (show f q ∈ (chartAt ℝ (f p)).source by exact mem_univ _)]
      exact TangentBundle.coordChange_model_space _ _ _
    change _ = (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (f p)).continuousLinearMapAt ℝ (f q) ∘SL
      (D q).comp ((trivializationAt ProductModel (TangentSpace productModel) p).symmL ℝ q)
    rw [hR, hq]
    rfl
  · intro b y hy i j
    let Φ := (extChartAt productModel b).symm
    obtain ⟨f, hf, he⟩ := h (Φ y)
    have hΦ (z : ProductModel) (hz : z ∈ (extChartAt productModel b).target) :
        ContMDiffAt 𝓘(ℝ, ProductModel) productModel ∞ Φ z :=
      (contMDiffOn_extChartAt_symm _ z hz).contMDiffAt (extChartAt_target_mem_nhds' hz)
    have hF : ContDiffAt ℝ 2 (f ∘ Φ) y :=
      ((hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp y
        ((hΦ y hy).of_le (show (2 : ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).contDiffAt
    have hc (k : CoordinateIndex) : formCoefficient α b k =ᶠ[𝓝 y]
        (fun q ↦ fderiv ℝ (f ∘ Φ) q (coordinateBasis k)) := by
      have ht := (hΦ y hy).continuousAt
      filter_upwards [ht.eventually he, extChartAt_target_mem_nhds' hy]
        with q ⟨hq, hdiff⟩ hqy
      have hcomp := mfderiv_comp q hdiff ((hΦ q hqy).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hcomp
      exact (DFunLike.congr_fun (congrArg (fun L ↦ L.comp
        (mfderiv 𝓘(ℝ, ProductModel) productModel Φ q)) hq) (coordinateBasis k)).trans
        (DFunLike.congr_fun hcomp.symm (coordinateBasis k))
    rw [(hc j).fderiv_eq, (hc i).fderiv_eq]
    exact mixed_derivative hF _ _

-- The transverse stream function contributes zero divergence. The remaining
-- transverse correction cancels the derivative of the longitudinal flux.
private theorem cylinder_flux_divergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E) (z : ℝ × E) (κ : ℝ → ℝ) (χ ψ Q₁ Q₂ : E → ℝ)
    (hκ : ContDiff ℝ 3 κ) (hχ : DifferentiableAt ℝ χ z.2)
    (hψ : ContDiffAt ℝ 2 ψ z.2)
    (hQ₁ : DifferentiableAt ℝ Q₁ z.2) (hQ₂ : DifferentiableAt ℝ Q₂ z.2)
    (hd : fderiv ℝ Q₁ z.2 v + fderiv ℝ Q₂ z.2 w = χ z.2) :
    fderiv ℝ (fun p : ℝ × E ↦ 1 + deriv κ p.1 * χ p.2) z (1, 0) +
      fderiv ℝ (fun p : ℝ × E ↦ fderiv ℝ ψ p.2 w - deriv (deriv κ) p.1 * Q₁ p.2)
        z (0, v) +
      fderiv ℝ (fun p : ℝ × E ↦ -fderiv ℝ ψ p.2 v - deriv (deriv κ) p.1 * Q₂ p.2)
        z (0, w) = 0 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ ψ) z.2 :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hψv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ψ y v) z.2 :=
    hD.clm_apply (differentiableAt_const v)
  have hψw : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ψ y w) z.2 :=
    hD.clm_apply (differentiableAt_const w)
  have hκ' : DifferentiableAt ℝ (deriv κ) z.1 :=
    (hκ.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)).differentiable_deriv_two _
  have hκ'' : DifferentiableAt ℝ (deriv (deriv κ)) z.1 := by
    exact (hκ.deriv' (n := 2)).differentiable_deriv_two _
  have ht : fderiv ℝ (fun p : ℝ × E ↦ 1 + deriv κ p.1 * χ p.2) z (1, 0) =
      deriv (deriv κ) z.1 * χ z.2 := by
    let f : ℝ × E → ℝ := deriv κ ∘ Prod.fst
    let q : ℝ × E → ℝ := χ ∘ Prod.snd
    change fderiv ℝ (fun p ↦ 1 + f p * q p) z (1, 0) = _
    rw [fderiv_const_add, fderiv_fun_mul (show DifferentiableAt ℝ f z from
      hκ'.comp z differentiableAt_fst) (show DifferentiableAt ℝ q z from
      hχ.comp z differentiableAt_snd)]
    dsimp only [f, q]
    rw [fderiv_comp z hκ' differentiableAt_fst, fderiv_comp z hχ differentiableAt_snd]
    simp [fderiv_fst, fderiv_snd, fderiv_apply_one_eq_deriv, mul_comm]
  have hspace (D Q : E → ℝ) (hD : DifferentiableAt ℝ D z.2)
      (hQ : DifferentiableAt ℝ Q z.2) (e : E) :
      fderiv ℝ (fun p : ℝ × E ↦ D p.2 - deriv (deriv κ) p.1 * Q p.2) z (0, e) =
        fderiv ℝ D z.2 e - deriv (deriv κ) z.1 * fderiv ℝ Q z.2 e := by
    let F : ℝ × E → ℝ := deriv (deriv κ) ∘ Prod.fst
    let R : ℝ × E → ℝ := Q ∘ Prod.snd
    let T : ℝ × E → ℝ := D ∘ Prod.snd
    change fderiv ℝ (fun p ↦ T p - (F * R) p) z (0, e) = _
    have hf : DifferentiableAt ℝ F z := hκ''.comp z differentiableAt_fst
    have hq : DifferentiableAt ℝ R z := hQ.comp z differentiableAt_snd
    have ht : DifferentiableAt ℝ T z := hD.comp z differentiableAt_snd
    rw [fderiv_fun_sub ht (hf.mul hq), fderiv_mul hf hq]
    dsimp only [F, R, T]
    rw [fderiv_comp z hD differentiableAt_snd, fderiv_comp z hκ'' differentiableAt_fst,
      fderiv_comp z hQ differentiableAt_snd]
    simp [fderiv_fst, fderiv_snd]
  have hneg : DifferentiableAt ℝ (fun y ↦ -(fderiv ℝ ψ y) v) z.2 := hψv.neg
  rw [ht, hspace _ Q₁ hψw hQ₁, hspace _ Q₂ hneg hQ₂, fderiv_fun_neg]
  simp only [ContinuousLinearMap.neg_apply]
  rw [mixed_derivative hψ v w, ← hd]
  ring

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfaceModel S]
  [IsManifold (𝓡 2) ∞ S]

private theorem chartInverse_isInvertible (p : Circle × S) (y : ProductModel)
    (hy : y ∈ (extChartAt productModel p).target) :
    (mfderiv 𝓘(ℝ, ProductModel) productModel (extChartAt productModel p).symm y).IsInvertible := by
  simpa only [productModel.range_eq_univ, mfderivWithin_univ] using
    isInvertible_mfderivWithin_extChartAt_symm hy

private theorem metricMatrix_posDef (g : ProductMetric (S := S)) (p : Circle × S)
    (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) :
    (metricMatrix g p y).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa [metricMatrix] using g.symm _ (coordinateVector p y j) (coordinateVector p y i)
  · intro x hx
    let L := mfderiv 𝓘(ℝ, ProductModel) productModel (extChartAt productModel p).symm y
    let v := coordinateBasis.equivFun.symm x
    have hv : v ≠ 0 := by
      intro hv
      exact hx (coordinateBasis.equivFun.symm.injective (hv.trans coordinateBasis.equivFun.symm.map_zero.symm))
    have hL : L v ≠ 0 := by
      obtain ⟨F, hF⟩ := chartInverse_isInvertible p y hy
      intro hz
      change (F : TangentSpace 𝓘(ℝ, ProductModel) y →L[ℝ] _) = L at hF
      rw [← hF] at hz
      exact hv (F.injective (hz.trans F.map_zero.symm))
    have hsum : L v = ∑ i, x i • coordinateVector p y i := by
      dsimp only [v]
      rw [Module.Basis.equivFun_symm_apply]
      calc
        _ = ∑ i, L (x i • coordinateBasis i) :=
          map_sum L (fun i ↦ x i • (coordinateBasis i : TangentSpace 𝓘(ℝ, ProductModel) y)) _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          exact L.map_smul (x i) (coordinateBasis i)
    have hpos := g.pos ((extChartAt productModel p).symm y) (L v) hL
    suffices he : dotProduct (star x) ((metricMatrix g p y) *ᵥ x) =
        g.inner ((extChartAt productModel p).symm y) (L v) (L v) by
      rw [he]
      exact hpos
    rw [hsum]
    simp only [Pi.star_def, star_trivial, dotProduct, Matrix.mulVec, metricMatrix, map_sum,
      map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [g.symm _ (coordinateVector p y j) (coordinateVector p y i)]
    ring

private theorem exact_formCoefficient (f : Circle × S → ℝ)
    (hf : ContMDiff productModel 𝓘(ℝ, ℝ) ∞ f) (p : Circle × S)
    (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) (i : CoordinateIndex) :
    formCoefficient (fun q ↦ mfderiv productModel 𝓘(ℝ, ℝ) f q) p i y =
      fderiv ℝ (f ∘ (extChartAt productModel p).symm) y (coordinateBasis i) := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, ProductModel) productModel
      (extChartAt productModel p).symm y :=
    (mdifferentiableOn_extChartAt_symm y hy).mdifferentiableAt
      (extChartAt_target_mem_nhds' hy)
  have h := mfderiv_comp y (hf.mdifferentiableAt (by simp)) hsymm
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h.symm (coordinateBasis i)

end

private noncomputable def radiusSq (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2 ^ 2

private theorem radial_divergence (η : ℝ → ℝ) (p : ℝ × ℝ)
    (hη : DifferentiableAt ℝ η (radiusSq p)) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ η (radiusSq q) * q.1 / 2) p (1, 0) +
      fderiv ℝ (fun q : ℝ × ℝ ↦ η (radiusSq q) * q.2 / 2) p (0, 1) =
      η (radiusSq p) + radiusSq p * deriv η (radiusSq p) := by
  have hr : DifferentiableAt ℝ radiusSq p := by
    unfold radiusSq
    fun_prop
  have he : DifferentiableAt ℝ (η ∘ radiusSq) p := hη.comp p hr
  have hs (v : ℝ × ℝ) : fderiv ℝ radiusSq p v = 2 * p.1 * v.1 + 2 * p.2 * v.2 := by
    unfold radiusSq
    rw [fderiv_fun_add (differentiableAt_fst.pow _) (differentiableAt_snd.pow _),
      fderiv_fun_pow 2 differentiableAt_fst, fderiv_fun_pow 2 differentiableAt_snd]
    simp [fderiv_fst, fderiv_snd]
  have hd (v : ℝ × ℝ) : fderiv ℝ (η ∘ radiusSq) p v =
      deriv η (radiusSq p) * (2 * p.1 * v.1 + 2 * p.2 * v.2) := by
    rw [fderiv_comp p hη hr, ContinuousLinearMap.comp_apply, hs, ← fderiv_apply_one_eq_deriv]
    let a : ℝ := 2 * p.1 * v.1 + 2 * p.2 * v.2
    change (fderiv ℝ η (radiusSq p)) a = (fderiv ℝ η (radiusSq p)) 1 * a
    have h := (fderiv ℝ η (radiusSq p)).map_smul a (1 : ℝ)
    rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
    exact h
  change fderiv ℝ (fun q ↦ (η ∘ radiusSq) q * Prod.fst q / 2) p (1, 0) +
    fderiv ℝ (fun q ↦ (η ∘ radiusSq) q * Prod.snd q / 2) p (0, 1) = _
  have hhalf (f : ℝ × ℝ → ℝ) (hf : DifferentiableAt ℝ f p) :
      fderiv ℝ (fun q ↦ (η ∘ radiusSq) q * f q / 2) p =
        (2 : ℝ)⁻¹ • ((η ∘ radiusSq) p • fderiv ℝ f p + f p • fderiv ℝ (η ∘ radiusSq) p) := by
    simp only [div_eq_mul_inv]
    exact ((he.hasFDerivAt.mul hf.hasFDerivAt).mul_const _).fderiv
  rw [hhalf _ differentiableAt_fst, hhalf _ differentiableAt_snd]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
    hd, fderiv_fst, fderiv_snd]
  change (2 : ℝ)⁻¹ * (η (radiusSq p) * 1 + p.1 * _) +
    (2 : ℝ)⁻¹ * (η (radiusSq p) * 1 + p.2 * _) = _
  simp only [radiusSq]
  ring

-- The second planar form is the rotated differential of the stream function.
-- Its pairing with the first planar form is the radial derivative of the
-- square of the rescaled saddle amplitude.
private theorem planar_saddle_pairing (h h' x y : ℝ) :
    (2 * x * (h + h' * (x ^ 2 - y ^ 2))) * (2 * x * (h + 2 * h' * y ^ 2)) +
      (2 * y * (-h + h' * (x ^ 2 - y ^ 2))) * (-2 * y * (h + 2 * h' * x ^ 2)) =
      4 * ((x ^ 2 + y ^ 2) * h) * (h + (x ^ 2 + y ^ 2) * h') := by
  ring

private noncomputable def fluxMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a w : ι → ℝ) : Matrix ι ι ℝ :=
  (a ⬝ᵥ w)⁻¹ • vecMulVec w w + (1 - (a ⬝ᵥ a)⁻¹ • vecMulVec a a)

private theorem real_dot_self {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : a ≠ 0) :
    0 < a ⬝ᵥ a := by
  simpa [Pi.star_def] using dotProduct_star_self_pos_iff.mpr ha

private theorem fluxMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a w : ι → ℝ) (h : 0 < a ⬝ᵥ w) : fluxMatrix a w *ᵥ a = w := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have haa := real_dot_self ha
  simp only [fluxMatrix, add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, one_mulVec]
  rw [dotProduct_comm w a, smul_smul, smul_smul,
    inv_mul_cancel₀ h.ne', inv_mul_cancel₀ haa.ne', one_smul, one_smul, sub_self, add_zero]

private theorem fluxMatrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a w : ι → ℝ) (h : 0 < a ⬝ᵥ w) : (fluxMatrix a w).PosDef := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have haa := real_dot_self ha
  apply PosDef.of_dotProduct_mulVec_pos
  · apply IsHermitian.ext
    intro i j
    simp [fluxMatrix, vecMulVec_apply, mul_comm, one_apply, eq_comm]
  · intro x hx
    let b : ℝ := (a ⬝ᵥ x) / (a ⬝ᵥ a)
    let y : ι → ℝ := x - b • a
    have hy : y ⬝ᵥ y = x ⬝ᵥ x - (a ⬝ᵥ a)⁻¹ * (a ⬝ᵥ x)^2 := by
      dsimp [y, b]
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, dotProduct_comm x a]
      simp only [smul_eq_mul]
      field_simp
      ring
    simp only [Pi.star_def, star_trivial, fluxMatrix, add_mulVec, sub_mulVec, smul_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    rw [dotProduct_comm x w, dotProduct_comm x a, ← pow_two, ← pow_two, ← hy]
    have hwx : 0 ≤ (a ⬝ᵥ w)⁻¹ * (w ⬝ᵥ x)^2 := by positivity
    by_cases hy0 : y = 0
    · have hx' : x = b • a := sub_eq_zero.mp hy0
      have hb : b ≠ 0 := fun hb ↦ hx (by simp [hx', hb])
      have hwx' : w ⬝ᵥ x ≠ 0 := by
        rw [hx', dotProduct_smul, dotProduct_comm w a, smul_eq_mul]
        exact mul_ne_zero hb h.ne'
      have hpos : 0 < (a ⬝ᵥ w)⁻¹ * (w ⬝ᵥ x)^2 :=
        mul_pos (inv_pos.mpr h) (sq_pos_of_ne_zero hwx')
      simpa [hy0] using hpos
    · exact add_pos_of_nonneg_of_pos hwx (real_dot_self hy0)

private noncomputable def jacobian3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Fin 3 → E) (φ : Fin 3 → E → ℝ) (z : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ fderiv ℝ (φ i) z (e j)

-- A cross product of two gradients has zero divergence.
private theorem divergence_cross_grad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Fin 3 → E) (f g : E → ℝ) {z : E}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    ∑ i, fderiv ℝ (fun x ↦ ((fun j ↦ fderiv ℝ f x (e j)) ⨯₃
      (fun j ↦ fderiv ℝ g x (e j))) i) z (e i) = 0 := by
  let D (j : Fin 3) (x : E) := fderiv ℝ f x (e j)
  let U (j : Fin 3) (x : E) := fderiv ℝ g x (e j)
  have hD (j : Fin 3) : DifferentiableAt ℝ (D j) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (e j))
  have hU (j : Fin 3) : DifferentiableAt ℝ (U j) z :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (e j))
  have hsymD (j k : Fin 3) : fderiv ℝ (D j) z (e k) = fderiv ℝ (D k) z (e j) :=
    mixed_derivative hf _ _
  have hsymU (j k : Fin 3) : fderiv ℝ (U j) z (e k) = fderiv ℝ (U k) z (e j) :=
    mixed_derivative hg _ _
  have hrule (i j : Fin 3) :
      fderiv ℝ (fun x ↦ D i x * U j x - D j x * U i x) z =
        (D i z • fderiv ℝ (U j) z + U j z • fderiv ℝ (D i) z) -
          (D j z • fderiv ℝ (U i) z + U i z • fderiv ℝ (D j) z) :=
    ((hD i).hasFDerivAt.mul (hU j).hasFDerivAt |>.sub
      ((hD j).hasFDerivAt.mul (hU i).hasFDerivAt)).fderiv
  rw [Fin.sum_univ_three]
  change fderiv ℝ (fun x ↦ D 1 x * U 2 x - D 2 x * U 1 x) z (e 0) +
    fderiv ℝ (fun x ↦ D 2 x * U 0 x - D 0 x * U 2 x) z (e 1) +
    fderiv ℝ (fun x ↦ D 0 x * U 1 x - D 1 x * U 0 x) z (e 2) = 0
  simp only [hrule, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hsymD 1 0, hsymD 2 0, hsymD 2 1,
    hsymU 1 0, hsymU 2 0, hsymU 2 1]
  ring

private theorem adjugate_col (J : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    J.adjugate i j = (J (j + 1) ⨯₃ J (j + 2)) i := by
  rw [Matrix.adjugate_fin_three, cross_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val, Fin.reduceAdd] <;> ring

-- Each column of the adjugate of the Jacobian is divergence-free.
private theorem adjugate_divergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Fin 3 → E) (φ : Fin 3 → E → ℝ) {z : E}
    (hφ : ∀ i, ContDiffAt ℝ 2 (φ i) z) (j : Fin 3) :
    ∑ i, fderiv ℝ (fun x ↦ (jacobian3 e φ x).adjugate i j) z (e i) = 0 := by
  simp_rw [adjugate_col]
  exact divergence_cross_grad e _ _ (hφ _) (hφ _)


-- The flux computed from the pulled back metric and covector is a vector density.
private theorem metric_flux_transform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G J : Matrix ι ι ℝ) (a : ι → ℝ) (hG : G.PosDef) (hJ : J.det ≠ 0) :
    Real.sqrt (Jᵀ * G * J).det • ((Jᵀ * G * J)⁻¹ *ᵥ (Jᵀ *ᵥ a)) =
      |J.det| • (J⁻¹ *ᵥ (Real.sqrt G.det • (G⁻¹ *ᵥ a))) := by
  have hJT : IsUnit Jᵀ.det := by simpa using isUnit_iff_ne_zero.mpr hJ
  have hdet : (Jᵀ * G * J).det = G.det * J.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hdet, Real.sqrt_mul hG.det_pos.le, Real.sqrt_sq_eq_abs, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc J⁻¹,
    Matrix.mul_assoc G⁻¹, Matrix.nonsing_inv_mul _ hJT, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, smul_smul]
  rw [mul_comm]

private theorem abs_det_smul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (hJ : J.det ≠ 0) :
    |J.det| • J⁻¹ = (if 0 < J.det then (1 : ℝ) else -1) • J.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul]
  rcases hJ.lt_or_gt with h | h
  · rw [if_neg (not_lt.mpr h.le), abs_of_neg h, neg_mul, mul_inv_cancel₀ hJ]
  · rw [if_pos h, abs_of_pos h, mul_inv_cancel₀ hJ]

private theorem transition_deriv_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv Real.smoothTransition s| ≤ C := by
  have hc : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous (deriv Real.smoothTransition) := hc.continuous_deriv (by norm_num)
  have hb : BddAbove ((fun x ↦ |deriv Real.smoothTransition x|) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.bddAbove_image hd.abs.continuousOn
  obtain ⟨C, hC⟩ := hb
  refine ⟨max C 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hC ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  · have hz : deriv Real.smoothTransition s = 0 := by
      rcases not_and_or.mp hs with hs | hs
      · have he : Real.smoothTransition =ᶠ[𝓝 s] (fun _ ↦ 0) := by
          filter_upwards [eventually_lt_nhds (lt_of_not_ge hs)] with t ht
          exact Real.smoothTransition.zero_of_nonpos ht.le
        simpa using he.deriv_eq
      · have he : Real.smoothTransition =ᶠ[𝓝 s] (fun _ ↦ 1) := by
          filter_upwards [eventually_gt_nhds (lt_of_not_ge hs)] with t ht
          exact Real.smoothTransition.one_of_one_le ht.le
        simpa using he.deriv_eq
    rw [hz, abs_zero]
    exact le_max_right _ _

private noncomputable def cappedRadius (r s : ℝ) : ℝ :=
  s + Real.smoothTransition (s / r - 5) * (6 * r - s)

private theorem cappedRadius_eq_self {r s : ℝ} (hr : 0 < r) (hs : s ≤ 5 * r) :
    cappedRadius r s = s := by
  rw [cappedRadius, Real.smoothTransition.zero_of_nonpos, zero_mul, add_zero]
  exact sub_nonpos.mpr ((div_le_iff₀ hr).mpr hs)

private theorem cappedRadius_eq_cap {r s : ℝ} (hr : 0 < r) (hs : 6 * r ≤ s) :
    cappedRadius r s = 6 * r := by
  rw [cappedRadius, Real.smoothTransition.one_of_one_le, one_mul, add_sub_cancel]
  have h : (6 : ℝ) ≤ s / r := (le_div_iff₀ hr).mpr hs
  linarith

private theorem cappedRadius_smooth (r : ℝ) : ContDiff ℝ ∞ (cappedRadius r) := by
  unfold cappedRadius
  fun_prop

private theorem cappedRadius_bounds {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    0 ≤ cappedRadius r s ∧ cappedRadius r s ≤ 6 * r := by
  by_cases h : 6 * r ≤ s
  · rw [cappedRadius_eq_cap hr h]
    exact ⟨by positivity, le_rfl⟩
  unfold cappedRadius
  constructor
  · exact add_nonneg hs (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))
  · have hne := mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one (s / r - 5)))
      (sub_nonneg.mpr (le_of_not_ge h))
    nlinarith only [hne]

private theorem cappedRadius_monotone {r : ℝ} (hr : 0 < r) : Monotone (cappedRadius r) := by
  intro s t hst
  by_cases hs : 6 * r ≤ s
  · rw [cappedRadius_eq_cap hr hs, cappedRadius_eq_cap hr (hs.trans hst)]
  by_cases ht : 6 * r ≤ t
  · rw [cappedRadius_eq_cap hr ht]
    unfold cappedRadius
    have h := mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one (s / r - 5)))
      (sub_nonneg.mpr (le_of_not_ge hs))
    nlinarith only [h]
  have hθ : Real.smoothTransition (s / r - 5) ≤ Real.smoothTransition (t / r - 5) :=
    Real.smoothTransition.monotone (by gcongr)
  have h₁ := mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr (le_of_not_ge hs))
  have h₂ := mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one (t / r - 5)))
    (sub_nonneg.mpr hst)
  unfold cappedRadius
  nlinarith only [h₁, h₂]

private noncomputable def cutRadius (r s : ℝ) : ℝ :=
  cappedRadius r s * (1 - Real.smoothTransition (s - 1))

private theorem cutRadius_smooth (r : ℝ) : ContDiff ℝ ∞ (cutRadius r) := by
  unfold cutRadius
  exact (cappedRadius_smooth r).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

private theorem cutRadius_eq_self {r s : ℝ} (hr : 0 < r) (hs : s ≤ 5 * r) (hs' : s ≤ 1) :
    cutRadius r s = s := by
  simp [cutRadius, cappedRadius_eq_self hr hs,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs')]

private theorem cutRadius_eq_zero {r s : ℝ} (hs : 2 ≤ s) : cutRadius r s = 0 := by
  simp [cutRadius, Real.smoothTransition.one_of_one_le (show 1 ≤ s - 1 by linarith)]

private theorem cutRadius_deriv_lower (C : ℝ) (hC : 0 ≤ C)
    (hσ : ∀ s, |deriv Real.smoothTransition s| ≤ C)
    {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    -(36 * r ^ 2 * C) ≤ cutRadius r s * deriv (cutRadius r) s := by
  let ρ : ℝ → ℝ := fun s ↦ 1 - Real.smoothTransition (s - 1)
  have hρ (s : ℝ) : 0 ≤ ρ s := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hρle (s : ℝ) : ρ s ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hρ' : HasDerivAt ρ (-deriv Real.smoothTransition (s - 1)) s := by
    have h := (Real.smoothTransition.contDiffAt (n := 1) (x := s - 1)).differentiableAt
      one_ne_zero |>.hasDerivAt
    simpa using (h.comp s ((hasDerivAt_id s).sub_const 1)).const_sub 1
  have hcap := cappedRadius_bounds hr hs
  have hder := (cappedRadius_monotone hr).deriv_nonneg (x := s)
  have hd : deriv (cutRadius r) s =
      deriv (cappedRadius r) s * ρ s -
        cappedRadius r s * deriv Real.smoothTransition (s - 1) := by
    have hc := ((cappedRadius_smooth r).differentiable (by simp) s).hasDerivAt
    change deriv (cappedRadius r * ρ) s = _
    rw [(hc.mul hρ').deriv]
    ring
  have hcut : 0 ≤ cutRadius r s := mul_nonneg hcap.1 (hρ s)
  have hcut' : cutRadius r s ≤ 6 * r := by
    calc
      _ ≤ cappedRadius r s * 1 := mul_le_mul_of_nonneg_left (hρle s) hcap.1
      _ ≤ _ := by simpa using hcap.2
  have hε : -(6 * r * C) ≤ deriv (cutRadius r) s := by
    rw [hd]
    have h₂ : cappedRadius r s * deriv Real.smoothTransition (s - 1) ≤ 6 * r * C :=
      mul_le_mul hcap.2 ((le_abs_self _).trans (hσ _))
        (Real.smoothTransition.monotone.deriv_nonneg) (by positivity)
    linarith only [h₂, mul_nonneg hder (hρ s)]
  calc
    -(36 * r ^ 2 * C) = (6 * r) * -(6 * r * C) := by ring
    _ ≤ cutRadius r s * -(6 * r * C) :=
      mul_le_mul_of_nonpos_right hcut' (neg_nonpos.mpr (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left hε hcut

private noncomputable def radiusFactor (r s : ℝ) : ℝ :=
  if s ≤ 4 * r then 1 else cutRadius r s / s

private theorem radiusFactor_times (r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1) (s : ℝ) :
    s * radiusFactor r s = cutRadius r s := by
  unfold radiusFactor
  split
  · rw [mul_one, cutRadius_eq_self hr (by linarith) (by linarith)]
  · have hs : 0 < s := by linarith [lt_of_not_ge ‹¬ s ≤ 4 * r›]
    field_simp

private theorem radiusFactor_smooth (r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1) :
    ContDiff ℝ ∞ (radiusFactor r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases hs : s ≤ 4 * r
  · have h₁ : s < 5 * r := by linarith
    have h₂ : s < 1 := hs.trans_lt hr'
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h₁, eventually_lt_nhds h₂] with x hx hx'
    unfold radiusFactor
    split
    · rfl
    · have hxpos : 0 < x := by linarith [lt_of_not_ge ‹¬ x ≤ 4 * r›]
      rw [cutRadius_eq_self hr hx.le hx'.le, div_self hxpos.ne']
  · have hs' : 4 * r < s := lt_of_not_ge hs
    apply (((cutRadius_smooth r).contDiffAt).div contDiffAt_id
      (show s ≠ 0 by linarith)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hs'] with x hx
    simp [radiusFactor, not_le.mpr hx]

private theorem radiusFactor_deriv (r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1) (s : ℝ) :
    deriv (cutRadius r) s = radiusFactor r s + s * deriv (radiusFactor r) s := by
  have h : cutRadius r = (fun s ↦ s * radiusFactor r s) :=
    funext fun s ↦ (radiusFactor_times r hr hr' s).symm
  have hd := ((radiusFactor_smooth r hr hr').differentiable (by simp) s).hasDerivAt
  calc
    _ = deriv (fun s ↦ s * radiusFactor r s) s := congrFun (congrArg deriv h) s
    _ = _ := by
      change deriv (id * radiusFactor r) s = _
      rw [((hasDerivAt_id s).mul hd).deriv]
      simp

private theorem outside_core_positive
    (C A B r : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hσ : ∀ s, |deriv Real.smoothTransition s| ≤ C)
    (hr : 0 < r) (hsmall : 144 * A * B * r ^ 2 * C < 1) (s : ℝ) (hs : 0 ≤ s) :
    0 < 1 + 4 * A * B * (cutRadius r s * deriv (cutRadius r) s) := by
  have h := mul_le_mul_of_nonneg_left (cutRadius_deriv_lower C hC hσ hr hs)
    (show 0 ≤ 4 * A * B by positivity)
  linarith only [h, hsmall]

private noncomputable def saddleCoreFlux (A B kD kQ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![1, (2 * B - kQ) / (2 * (A + kD)), (2 * B + kQ) / (2 * (A - kD))]

private theorem saddleCoreFlux_posDef (A B kD kQ : ℝ)
    (hA : |kD| < A) (hB : |kQ| < 2 * B) : (saddleCoreFlux A B kD kQ).PosDef := by
  obtain ⟨hAl, hAr⟩ := abs_lt.mp hA
  obtain ⟨hBl, hBr⟩ := abs_lt.mp hB
  rw [saddleCoreFlux, posDef_diagonal_iff]
  intro i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact zero_lt_one
  · exact div_pos (by linarith) (by linarith)
  · exact div_pos (by linarith) (by linarith)

private theorem saddleCoreFlux_mulVec (A B kD kQ t x y : ℝ) (hA : |kD| < A) :
    saddleCoreFlux A B kD kQ *ᵥ ![t, 2 * (A + kD) * x, -2 * (A - kD) * y] =
      ![t, (2 * B - kQ) * x, -(2 * B + kQ) * y] := by
  obtain ⟨hAl, hAr⟩ := abs_lt.mp hA
  have h₁ : 2 * (A + kD) ≠ 0 := by linarith
  have h₂ : 2 * (A - kD) ≠ 0 := by linarith
  funext i
  rw [saddleCoreFlux, mulVec_diagonal]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · change 1 * t = t
    exact one_mul _
  · change (2 * B - kQ) / (2 * (A + kD)) * (2 * (A + kD) * x) = (2 * B - kQ) * x
    rw [← mul_assoc, div_mul_cancel₀ _ h₁]
  · change (2 * B + kQ) / (2 * (A - kD)) * (-2 * (A - kD) * y) = -(2 * B + kQ) * y
    rw [neg_mul, neg_mul, mul_neg, ← mul_assoc, div_mul_cancel₀ _ h₂]
    exact (neg_mul _ _).symm

private noncomputable def angularPerturbation (n : ℕ) (t : ℝ) : ℝ :=
  -(2 / (n : ℝ)) * Real.sin (n * t)

private theorem angularPerturbation_smooth (n : ℕ) :
    ContDiff ℝ ∞ (angularPerturbation n) := by
  unfold angularPerturbation
  fun_prop

private theorem angularPerturbation_periodic (n : ℕ) :
    Function.Periodic (angularPerturbation n) (2 * Real.pi) := by
  intro t
  simp only [angularPerturbation, mul_add, Real.sin_add_nat_mul_two_pi]

private theorem angularPerturbation_deriv (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    deriv (angularPerturbation n) t = -2 * Real.cos (n * t) := by
  have h := ((Real.hasDerivAt_sin ((n : ℝ) * t)).comp t
    ((hasDerivAt_id t).const_mul (n : ℝ))).const_mul (-(2 / (n : ℝ)))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc
    _ = -(2 / (n : ℝ)) * (Real.cos (n * t) * (n * 1)) := h.deriv
    _ = _ := by field_simp

private theorem angularPerturbation_stationary (n : ℕ) (hn : n ≠ 0) :
    1 + deriv (angularPerturbation n) (Real.pi / (3 * n)) = 0 := by
  rw [angularPerturbation_deriv n hn]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [show (n : ℝ) * (Real.pi / (3 * n)) = Real.pi / 3 by field_simp,
    Real.cos_pi_div_three]
  norm_num

private theorem angularPerturbation_abs_le (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    |angularPerturbation n t| ≤ 2 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [angularPerturbation, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 / (n : ℝ))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private theorem angularPerturbation_second (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    deriv (deriv (angularPerturbation n)) t = 2 * n * Real.sin (n * t) := by
  have he : deriv (angularPerturbation n) = fun z ↦ -2 * Real.cos (n * z) :=
    funext (angularPerturbation_deriv n hn)
  rw [he]
  have h := ((Real.hasDerivAt_cos ((n : ℝ) * t)).comp t
    ((hasDerivAt_id t).const_mul (n : ℝ))).const_mul (-2)
  calc
    _ = -2 * (-Real.sin (n * t) * (n * 1)) := h.deriv
    _ = _ := by ring

private theorem angularPerturbation_second_abs_le (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    |deriv (deriv (angularPerturbation n)) t| ≤ 2 * n := by
  rw [angularPerturbation_second n hn, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private theorem piola_transform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (e : Module.Basis (Fin 3) ℝ E) (d : Module.Basis (Fin 3) ℝ H)
    (F : E → H) (W : Fin 3 → H → ℝ) {z : E}
    (hF : ContDiffAt ℝ 2 F z) (hW : ∀ j, DifferentiableAt ℝ (W j) (F z)) :
    let J := jacobian3 e (fun i x ↦ d.coord i (F x))
    ∑ i, fderiv ℝ (fun x ↦ ∑ j, (J x).adjugate i j * W j (F x)) z (e i) =
      (J z).det * ∑ i, fderiv ℝ (W i) (F z) (d i) := by
  classical
  let φ (i : Fin 3) (x : E) := d.coord i (F x)
  let J := jacobian3 e φ
  change ∑ i, fderiv ℝ (fun x ↦ ∑ j, (J x).adjugate i j * W j (F x)) z (e i) = _
  have hφ (i : Fin 3) : ContDiffAt ℝ 2 (φ i) z :=
    (d.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp z hF
  have hD (i j : Fin 3) : DifferentiableAt ℝ (fun x ↦ J x i j) z :=
    ((hφ i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      |>.clm_apply (differentiableAt_const (e j))
  have hAdj (i j : Fin 3) : DifferentiableAt ℝ (fun x ↦ (J x).adjugate i j) z := by
    simp_rw [adjugate_col, cross_apply]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ((hD _ 1).mul (hD _ 2)).sub ((hD _ 2).mul (hD _ 1))
    · exact ((hD _ 2).mul (hD _ 0)).sub ((hD _ 0).mul (hD _ 2))
    · exact ((hD _ 0).mul (hD _ 1)).sub ((hD _ 1).mul (hD _ 0))
  have hF' := hF.differentiableAt (by norm_num)
  have hp (i j : Fin 3) :
      fderiv ℝ (fun x ↦ (J x).adjugate i j * W j (F x)) z (e i) =
        W j (F z) * fderiv ℝ (fun x ↦ (J x).adjugate i j) z (e i) +
          (J z).adjugate i j * fderiv ℝ (W j) (F z) (fderiv ℝ F z (e i)) := by
    have h := ((hAdj i j).hasFDerivAt.mul ((hW j).hasFDerivAt.comp z hF'.hasFDerivAt)).fderiv
    change fderiv ℝ ((fun x ↦ (J x).adjugate i j) * (W j ∘ F)) z (e i) = _
    rw [h]
    simp [add_comm]
  have hv (j : Fin 3) :
      (∑ i, (J z).adjugate i j • fderiv ℝ F z (e i)) = (J z).det • d j := by
    apply d.equivFun.injective
    funext k
    have hJ (i : Fin 3) : J z k i = d.coord k (fderiv ℝ F z (e i)) := by
      change fderiv ℝ (φ k) z (e i) = _
      exact DFunLike.congr_fun
        (((d.coord k).toContinuousLinearMap.hasFDerivAt.comp z hF'.hasFDerivAt).fderiv) _
    have h := congr_fun (congr_fun (Matrix.mul_adjugate (J z)) k) j
    simp only [Matrix.mul_apply] at h
    change d.coord k (∑ i, (J z).adjugate i j • fderiv ℝ F z (e i)) =
      d.coord k ((J z).det • d j)
    rw [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [map_smul, smul_eq_mul]
    simpa only [hJ, mul_comm, Matrix.smul_apply, Matrix.one_apply, eq_comm, smul_eq_mul] using h
  have hsum (i : Fin 3) :
      fderiv ℝ (fun x ↦ ∑ j, (J x).adjugate i j * W j (F x)) z (e i) =
        ∑ j, (W j (F z) * fderiv ℝ (fun x ↦ (J x).adjugate i j) z (e i) +
          (J z).adjugate i j * fderiv ℝ (W j) (F z) (fderiv ℝ F z (e i))) := by
    have h := fderiv_fun_sum (𝕜 := ℝ) (x := z) (u := Finset.univ)
      (A := fun j x ↦ (J x).adjugate i j * W j (F x))
      (fun j _ ↦ (hAdj i j).mul ((hW j).comp z hF'))
    rw [h, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun j _ ↦ hp i j)
  simp_rw [hsum]
  rw [Finset.sum_comm]
  have hdiv (j : Fin 3) :
      ∑ i, fderiv ℝ (fun x ↦ (J x).adjugate i j) z (e i) = 0 :=
    adjugate_divergence e φ hφ j
  simp only [Finset.sum_add_distrib]
  have hz (j : Fin 3) :
      (∑ i, W j (F z) * fderiv ℝ (fun x ↦ (J x).adjugate i j) z (e i)) = 0 := by
    rw [← Finset.mul_sum, hdiv j, mul_zero]
  simp only [hz, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let D := fderiv ℝ (W j) (F z)
  calc
    _ = ∑ i, D ((J z).adjugate i j • fderiv ℝ F z (e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (D.map_smul _ _).symm
    _ = D (∑ i, (J z).adjugate i j • fderiv ℝ F z (e i)) :=
      (map_sum D (fun i ↦ (J z).adjugate i j • fderiv ℝ F z (e i)) _).symm
    _ = _ := by rw [hv j]; exact D.map_smul _ _

private theorem divergence_pullback
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (e : Module.Basis (Fin 3) ℝ E) (d : Module.Basis (Fin 3) ℝ H)
    (F : E → H) (G : H → Matrix (Fin 3) (Fin 3) ℝ) (a : H → Fin 3 → ℝ) {z : E}
    (hF : ContDiffAt ℝ 2 F z)
    (hG : ∀ᶠ x in 𝓝 z, (G (F x)).PosDef)
    (hJ : (jacobian3 e (fun i x ↦ d.coord i (F x)) z).det ≠ 0)
    (W : Fin 3 → H → ℝ)
    (hW : ∀ᶠ x in 𝓝 z, Real.sqrt (G (F x)).det • ((G (F x))⁻¹ *ᵥ a (F x)) =
      fun j ↦ W j (F x))
    (hWd : ∀ i, DifferentiableAt ℝ (W i) (F z))
    (hdiv : ∑ i, fderiv ℝ (W i) (F z) (d i) = 0) :
    let J := jacobian3 e (fun i x ↦ d.coord i (F x))
    let B := fun x ↦ (J x)ᵀ * G (F x) * J x
    let A := fun x ↦ (J x)ᵀ *ᵥ a (F x)
    ∑ i, fderiv ℝ (fun x ↦ (Real.sqrt (B x).det • ((B x)⁻¹ *ᵥ A x)) i)
      z (e i) = 0 := by
  let J := jacobian3 e (fun i x ↦ d.coord i (F x))
  let B := fun x ↦ (J x)ᵀ * G (F x) * J x
  let A := fun x ↦ (J x)ᵀ *ᵥ a (F x)
  let s : ℝ := if 0 < (J z).det then 1 else -1
  have hcont : ContinuousAt (fun x ↦ (J x).det) z := by
    have hd : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.det) :=
      continuous_id.matrix_det
    apply hd.continuousAt.comp
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    have h := (d.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp z hF
    exact ((h.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const :
      ContinuousAt (fun x ↦ fderiv ℝ (fun y ↦ d.coord i (F y)) x (e j)) z)
  have hs (x : E) : (if 0 < (J x).det then (1 : ℝ) else -1) = s → (J x).det ≠ 0 →
      |(J x).det| • (J x)⁻¹ = s • (J x).adjugate := by
    intro hx hn
    rw [abs_det_smul_inv _ hn, hx]
  have hsign : ∀ᶠ x in 𝓝 z, |(J x).det| • (J x)⁻¹ = s • (J x).adjugate ∧
      (J x).det ≠ 0 := by
    rcases hJ.lt_or_gt with hn | hp
    · filter_upwards [hcont.eventually_lt continuousAt_const hn] with x hx
      change (J x).det < 0 at hx
      change (J z).det < 0 at hn
      exact ⟨hs x (by dsimp only [s]; rw [if_neg (not_lt.mpr hx.le), if_neg (not_lt.mpr hn.le)]) hx.ne, hx.ne⟩
    · filter_upwards [continuousAt_const.eventually_lt hcont hp] with x hx
      change 0 < (J x).det at hx
      change 0 < (J z).det at hp
      exact ⟨hs x (by dsimp only [s]; rw [if_pos hx, if_pos hp]) hx.ne', hx.ne'⟩
  have he (i : Fin 3) : (fun x ↦ (Real.sqrt (B x).det • ((B x)⁻¹ *ᵥ A x)) i) =ᶠ[𝓝 z]
      (fun x ↦ s * ∑ j, (J x).adjugate i j * W j (F x)) := by
    filter_upwards [hG, hW, hsign] with x hx hw ⟨hxs, hxn⟩
    rw [show B x = (J x)ᵀ * G (F x) * J x from rfl,
      show A x = (J x)ᵀ *ᵥ a (F x) from rfl, metric_flux_transform _ _ _ hx hxn,
      hw, ← smul_mulVec, hxs, smul_mulVec]
    rfl
  have h (i : Fin 3) : fderiv ℝ (fun x ↦ (Real.sqrt (B x).det • ((B x)⁻¹ *ᵥ A x)) i) z (e i) =
      s * fderiv ℝ (fun x ↦ ∑ j, (J x).adjugate i j * W j (F x)) z (e i) := by
    rw [(he i).fderiv_eq]
    change fderiv ℝ (s • (fun x ↦ ∑ j, (J x).adjugate i j * W j (F x))) z (e i) = _
    rw [fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change ∑ i, fderiv ℝ (fun x ↦ (Real.sqrt (B x).det • ((B x)⁻¹ *ᵥ A x)) i) z (e i) = 0
  simp_rw [h]
  rw [← Finset.mul_sum, piola_transform e d F W hF hWd, hdiv, mul_zero, mul_zero]

private theorem saddle_parameters (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ A r : ℝ,
      0 < r ∧ 5 * r < 1 ∧ 2 * (n : ℝ) * D < A ∧ (n : ℝ) < A ∧
        r = ((n : ℝ) ^ 2)⁻¹ ∧ 144 * A * A * r ^ 2 * C < 1 := by
  let K := 2 * D + 2
  obtain ⟨n, hn⟩ := exists_nat_gt (max 5 (144 * K ^ 2 * C))
  have h₁ : (5 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have h₂ : 144 * K ^ 2 * C < n := (le_max_right _ _).trans_lt hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hn₀.le (show 0 ≤ (n : ℝ) - 1 by linarith)]
  have hd : 0 < (n : ℝ) ^ 2 := by positivity
  refine ⟨n, ?_, K * n, ((n : ℝ) ^ 2)⁻¹, inv_pos.mpr hd, ?_, ?_, ?_, rfl, ?_⟩
  · intro h
    rw [h, Nat.cast_zero] at hn₀
    exact (lt_irrefl _ hn₀)
  · rw [← div_eq_mul_inv, div_lt_one hd]
    exact h₁.trans_le hnn
  · dsimp [K]
    nlinarith
  · dsimp [K]
    nlinarith [mul_nonneg hD hn₀.le]
  · have hh : 144 * (K * (n : ℝ)) * (K * (n : ℝ)) * (((n : ℝ) ^ 2)⁻¹) ^ 2 * C =
        (144 * K ^ 2 * C) / ((n : ℝ) ^ 2) := by
      field_simp
    rw [hh, div_lt_one hd]
    exact h₂.trans_le hnn

open scoped Matrix.Norms.Elementwise

private abbrev CylinderModel := ℝ × (ℝ × ℝ)

private noncomputable def saddleBump (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - 1) / 3)

private noncomputable def saddleBumpDiv (s : ℝ) : ℝ :=
  saddleBump s + s * deriv saddleBump s

private theorem saddleBump_smooth : ContDiff ℝ ∞ saddleBump := by
  unfold saddleBump
  fun_prop

private theorem saddleBumpDiv_smooth : ContDiff ℝ ∞ saddleBumpDiv := by
  exact saddleBump_smooth.add (contDiff_id.mul (contDiff_infty_iff_deriv.mp saddleBump_smooth).2)

private theorem saddleBump_bounds (s : ℝ) : 0 ≤ saddleBump s ∧ saddleBump s ≤ 1 := by
  unfold saddleBump
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem saddleBump_eq_one {s : ℝ} (hs : s ≤ 1) : saddleBump s = 1 := by
  simp [saddleBump, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by norm_num : (0 : ℝ) ≤ 3))]

private theorem saddleBump_eq_zero {s : ℝ} (hs : 4 ≤ s) : saddleBump s = 0 := by
  simp [saddleBump, Real.smoothTransition.one_of_one_le (show 1 ≤ (s - 1) / 3 by linarith)]

private theorem deriv_eq_zero_of_right_constant {f : ℝ → ℝ} {s c : ℝ}
    (hf : DifferentiableAt ℝ f s) (hc : ∀ x ≥ s, f x = c) : deriv f s = 0 := by
  have hd : HasDerivWithinAt f 0 (Ici s) s :=
    (hasDerivWithinAt_const s (Ici s) c).congr (fun x hx ↦ hc x hx) (hc s le_rfl)
  have hu := uniqueDiffWithinAt_Ici s
  exact (hf.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hd.derivWithin hu)

private theorem saddleBumpDiv_eq_zero {s : ℝ} (hs : 4 ≤ s) : saddleBumpDiv s = 0 := by
  have hd := deriv_eq_zero_of_right_constant (saddleBump_smooth.differentiable (by simp) s)
    (fun x hx ↦ saddleBump_eq_zero (hs.trans hx))
  simp [saddleBumpDiv, saddleBump_eq_zero hs, hd]

private theorem saddleBumpDiv_deriv_zero {s : ℝ} (hs : 4 ≤ s) : deriv saddleBumpDiv s = 0 :=
  deriv_eq_zero_of_right_constant (saddleBumpDiv_smooth.differentiable (by simp) s)
    (fun x hx ↦ saddleBumpDiv_eq_zero (hs.trans hx))

private theorem saddleBumpDiv_zero_radius : saddleBumpDiv 0 = 1 := by
  simp [saddleBumpDiv, saddleBump_eq_one (by norm_num : (0 : ℝ) ≤ 1)]

private theorem saddleBumpDiv_deriv_bounded :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s, |deriv saddleBumpDiv s| ≤ D := by
  have hd : Continuous (deriv saddleBumpDiv) := (contDiff_infty_iff_deriv.mp saddleBumpDiv_smooth).2.continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Icc (0 : ℝ) 4) hd.abs.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 4
  · exact (hM ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  · suffices hz : deriv saddleBumpDiv s = 0 by rw [hz, abs_zero]; exact le_max_left _ _
    change ¬ (0 ≤ s ∧ s ≤ 4) at hs
    push_neg at hs
    by_cases h : s < 0
    · have h₁ : saddleBumpDiv =ᶠ[𝓝 s] (fun _ ↦ 1) := by
        filter_upwards [eventually_lt_nhds (show s < 1 by linarith)] with t ht
        have hη : saddleBump =ᶠ[𝓝 t] (fun _ ↦ 1) := by
          filter_upwards [eventually_lt_nhds ht] with x hx
          exact saddleBump_eq_one hx.le
        have hz : deriv saddleBump t = 0 := by simpa using hη.deriv_eq
        simp [saddleBumpDiv, saddleBump_eq_one ht.le, hz]
      simpa using h₁.deriv_eq
    · exact saddleBumpDiv_deriv_zero (hs (le_of_not_gt h)).le

private noncomputable def saddleEta (r s : ℝ) : ℝ := saddleBump (s / r)
private noncomputable def saddleChi (r s : ℝ) : ℝ := saddleBumpDiv (s / r)

private theorem saddleEta_smooth (r : ℝ) : ContDiff ℝ ∞ (saddleEta r) :=
  saddleBump_smooth.comp (contDiff_id.div_const _)

private theorem saddleChi_smooth (r : ℝ) : ContDiff ℝ ∞ (saddleChi r) :=
  saddleBumpDiv_smooth.comp (contDiff_id.div_const _)

private theorem deriv_scale (f : ℝ → ℝ) (r s : ℝ)
    (hf : DifferentiableAt ℝ f (s / r)) :
    deriv (fun x ↦ f (x / r)) s = deriv f (s / r) / r := by
  have hd := hf.hasDerivAt.comp s ((hasDerivAt_id s).div_const r)
  simpa [Function.comp_def, div_eq_mul_inv] using hd.deriv

private theorem saddleChi_formula (r s : ℝ) :
    saddleChi r s = saddleEta r s + s * deriv (saddleEta r) s := by
  unfold saddleChi saddleBumpDiv saddleEta
  rw [deriv_scale _ _ _ (saddleBump_smooth.differentiable (by simp) _)]
  ring

private theorem saddleChi_deriv_bound (D r s : ℝ) (hr : 0 < r)
    (hD : ∀ s, |deriv saddleBumpDiv s| ≤ D) : |deriv (saddleChi r) s| ≤ D / r := by
  unfold saddleChi
  rw [deriv_scale _ _ _ (saddleBumpDiv_smooth.differentiable (by simp) _), abs_div,
    abs_of_pos hr]
  exact div_le_div_of_nonneg_right (hD _) hr.le

private theorem saddleRad_smooth : ContDiff ℝ ∞ radiusSq := by
  unfold radiusSq
  fun_prop

private theorem saddleRad_fderiv (p v : ℝ × ℝ) :
    fderiv ℝ radiusSq p v = 2 * p.1 * v.1 + 2 * p.2 * v.2 := by
  unfold radiusSq
  rw [fderiv_fun_add (differentiableAt_fst.pow _) (differentiableAt_snd.pow _),
    fderiv_fun_pow 2 differentiableAt_fst, fderiv_fun_pow 2 differentiableAt_snd]
  simp [fderiv_fst, fderiv_snd]

private theorem saddleRadial_fderiv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (p v : ℝ × ℝ) :
    fderiv ℝ (f ∘ radiusSq) p v =
      deriv f (radiusSq p) * (2 * p.1 * v.1 + 2 * p.2 * v.2) := by
  rw [fderiv_comp p (hf.differentiable (by simp) _) (saddleRad_smooth.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply, saddleRad_fderiv, fderiv_eq_smul_deriv]
  simp [mul_comm]

private noncomputable def saddlePotential (n : ℕ) (A r : ℝ) (z : CylinderModel) : ℝ :=
  z.1 + angularPerturbation n z.1 * saddleChi r (radiusSq z.2) +
    A * radiusFactor r (radiusSq z.2) * (z.2.1 ^ 2 - z.2.2 ^ 2)

private noncomputable def saddleStream (A r : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * A * radiusFactor r (radiusSq p) * (p.1 * p.2)

private def cylinderBasis : Fin 3 → CylinderModel := ![(1, 0), (0, 1, 0), (0, 0, 1)]

private noncomputable def saddleCovector (n : ℕ) (A r : ℝ) (z : CylinderModel) : Fin 3 → ℝ :=
  fun i ↦ fderiv ℝ (saddlePotential n A r) z (cylinderBasis i)

private noncomputable def saddleVector (n : ℕ) (A r : ℝ) (z : CylinderModel) : Fin 3 → ℝ :=
  let s := radiusSq z.2
  let k := deriv (deriv (angularPerturbation n)) z.1
  ![1 + deriv (angularPerturbation n) z.1 * saddleChi r s,
    fderiv ℝ (saddleStream A r) z.2 (0, 1) - k * (saddleEta r s * z.2.1 / 2),
    -fderiv ℝ (saddleStream A r) z.2 (1, 0) - k * (saddleEta r s * z.2.2 / 2)]

private theorem saddlePotential_smooth (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1) :
    ContDiff ℝ ∞ (saddlePotential n A r) := by
  unfold saddlePotential
  have hκ := angularPerturbation_smooth n
  have hχ := (saddleChi_smooth r).comp saddleRad_smooth
  have hh := (radiusFactor_smooth r hr hr').comp saddleRad_smooth
  exact (contDiff_fst.add ((hκ.comp contDiff_fst).mul (hχ.comp contDiff_snd))).add
    ((contDiff_const.mul (hh.comp contDiff_snd)).mul (by fun_prop))

private theorem saddleStream_smooth (A r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1) :
    ContDiff ℝ ∞ (saddleStream A r) :=
  (contDiff_const.mul ((radiusFactor_smooth r hr hr').comp saddleRad_smooth)).mul
    (contDiff_fst.mul contDiff_snd)

private theorem saddleVector_divergence (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1)
    (z : CylinderModel) :
    ∑ i, fderiv ℝ (fun p ↦ saddleVector n A r p i) z (cylinderBasis i) = 0 := by
  have hη := saddleEta_smooth r
  have he := hη.comp saddleRad_smooth
  have hχ := (saddleChi_smooth r).comp saddleRad_smooth
  have hQ₁ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ saddleEta r (radiusSq p) * p.1 / 2) :=
    (he.mul contDiff_fst).div_const _
  have hQ₂ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ saddleEta r (radiusSq p) * p.2 / 2) :=
    (he.mul contDiff_snd).div_const _
  rw [Fin.sum_univ_three]
  convert
    cylinder_flux_divergence (1, 0) (0, 1) z (angularPerturbation n)
      (saddleChi r ∘ radiusSq) (saddleStream A r)
      (fun p ↦ saddleEta r (radiusSq p) * p.1 / 2) (fun p ↦ saddleEta r (radiusSq p) * p.2 / 2)
      ((angularPerturbation_smooth n).of_le (show (3 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
      (hχ.differentiable (by simp) _) ((saddleStream_smooth A r hr hr').contDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
      (hQ₁.differentiable (by simp) _) (hQ₂.differentiable (by simp) _)
      ((radial_divergence (saddleEta r) z.2 (hη.differentiable (by simp) _)).trans
        (saddleChi_formula r (radiusSq z.2)).symm) using 1
  simp [cylinderBasis, saddleVector]

private theorem saddlePotential_fderiv (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1)
    (z v : CylinderModel) :
    let t := z.1
    let x := z.2.1
    let y := z.2.2
    let s := radiusSq z.2
    let h := radiusFactor r
    fderiv ℝ (saddlePotential n A r) z v =
      (1 + deriv (angularPerturbation n) t * saddleChi r s) * v.1 +
      (2 * x * (angularPerturbation n t * deriv (saddleChi r) s +
        A * (h s + deriv h s * (x ^ 2 - y ^ 2)))) * v.2.1 +
      (2 * y * (angularPerturbation n t * deriv (saddleChi r) s +
        A * (-h s + deriv h s * (x ^ 2 - y ^ 2)))) * v.2.2 := by
  let k := angularPerturbation n
  let χ := saddleChi r ∘ radiusSq
  let h := radiusFactor r ∘ radiusSq
  let q : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2
  have hk := (angularPerturbation_smooth n).differentiable (by simp) z.1
  have hχ := ((saddleChi_smooth r).comp saddleRad_smooth).differentiable (by simp) z.2
  have hh := ((radiusFactor_smooth r hr hr').comp saddleRad_smooth).differentiable (by simp) z.2
  have hq : DifferentiableAt ℝ q z.2 := by
    unfold q
    fun_prop
  have dq : fderiv ℝ q z.2 v.2 = 2 * z.2.1 * v.2.1 - 2 * z.2.2 * v.2.2 := by
    unfold q
    rw [fderiv_fun_sub (differentiableAt_fst.pow _) (differentiableAt_snd.pow _),
      fderiv_fun_pow 2 differentiableAt_fst, fderiv_fun_pow 2 differentiableAt_snd]
    simp [fderiv_fst, fderiv_snd]
  have h₁ : DifferentiableAt ℝ (fun w : CylinderModel ↦ w.1 + k w.1 * χ w.2) z :=
    differentiableAt_fst.add ((hk.comp z differentiableAt_fst).mul (hχ.comp z differentiableAt_snd))
  have h₂ : DifferentiableAt ℝ (fun w : CylinderModel ↦ A * h w.2) z :=
    (hh.comp z differentiableAt_snd).const_mul A
  change fderiv ℝ (fun w : CylinderModel ↦ (w.1 + k w.1 * χ w.2) +
    (A * h w.2) * q w.2) z v = _
  erw [fderiv_fun_add h₁ (h₂.mul (hq.comp z differentiableAt_snd)),
    fderiv_fun_add differentiableAt_fst
      ((hk.comp z differentiableAt_fst).mul (hχ.comp z differentiableAt_snd)),
    fderiv_fun_mul (hk.comp z differentiableAt_fst) (hχ.comp z differentiableAt_snd),
    fderiv_fun_mul h₂ (hq.comp z differentiableAt_snd),
    fderiv_const_mul (hh.comp z differentiableAt_snd) A,
    fderiv_comp z hk differentiableAt_fst, fderiv_comp z hχ differentiableAt_snd,
    fderiv_comp z hh differentiableAt_snd, fderiv_comp z hq differentiableAt_snd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, fderiv_fst, fderiv_snd, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', dq]
  rw [show fderiv ℝ χ z.2 v.2 = _ from saddleRadial_fderiv _ (saddleChi_smooth r) _ _,
    show fderiv ℝ h z.2 v.2 = _ from saddleRadial_fderiv _ (radiusFactor_smooth r hr hr') _ _]
  rw [fderiv_eq_smul_deriv]
  simp only [smul_eq_mul, Function.comp_apply, h, χ, k, q]
  ring

private theorem saddleStream_fderiv (A r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1)
    (p v : ℝ × ℝ) :
    fderiv ℝ (saddleStream A r) p v =
      2 * A * (radiusFactor r (radiusSq p) * (v.1 * p.2 + p.1 * v.2) +
        deriv (radiusFactor r) (radiusSq p) * (2 * p.1 * v.1 + 2 * p.2 * v.2) * (p.1 * p.2)) := by
  let h := radiusFactor r ∘ radiusSq
  have hh := ((radiusFactor_smooth r hr hr').comp saddleRad_smooth).differentiable (by simp) p
  change fderiv ℝ (fun q : ℝ × ℝ ↦ (2 * A * h q) * (q.1 * q.2)) p v = _
  erw [fderiv_fun_mul (hh.const_mul (2 * A)) (differentiableAt_fst.mul differentiableAt_snd),
    fderiv_const_mul hh (2 * A), fderiv_mul differentiableAt_fst differentiableAt_snd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, fderiv_fst,
    fderiv_snd, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [show fderiv ℝ h p v = _ from saddleRadial_fderiv _ (radiusFactor_smooth r hr hr') _ _]
  simp only [Function.comp_apply, Pi.mul_apply]
  ring

private theorem saddleCovector_formula (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1)
    (z : CylinderModel) :
    let t := z.1
    let x := z.2.1
    let y := z.2.2
    let s := radiusSq z.2
    let h := radiusFactor r
    saddleCovector n A r z =
      ![1 + deriv (angularPerturbation n) t * saddleChi r s,
        2 * x * (angularPerturbation n t * deriv (saddleChi r) s +
          A * (h s + deriv h s * (x ^ 2 - y ^ 2))),
        2 * y * (angularPerturbation n t * deriv (saddleChi r) s +
          A * (-h s + deriv h s * (x ^ 2 - y ^ 2)))] := by
  dsimp only
  funext i
  rw [saddleCovector, saddlePotential_fderiv n A r hr hr']
  fin_cases i <;> simp [cylinderBasis]

private theorem saddleVector_formula (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1)
    (z : CylinderModel) :
    let t := z.1
    let x := z.2.1
    let y := z.2.2
    let s := radiusSq z.2
    let h := radiusFactor r
    let kQ := deriv (deriv (angularPerturbation n)) t * saddleEta r s / 2
    saddleVector n A r z =
      ![1 + deriv (angularPerturbation n) t * saddleChi r s,
        A * (2 * x * (h s + 2 * deriv h s * y ^ 2)) - kQ * x,
        A * (-2 * y * (h s + 2 * deriv h s * x ^ 2)) - kQ * y] := by
  dsimp only
  unfold saddleVector
  rw [saddleStream_fderiv A r hr hr', saddleStream_fderiv A r hr hr']
  congr 1 <;> ext i <;> fin_cases i <;> simp <;> ring

private theorem radiusFactor_eq_one_near {r s : ℝ} (hr : 0 < r) (hs : s < 5 * r)
    (h₁ : 5 * r < 1) :
    radiusFactor r s = 1 ∧ deriv (radiusFactor r) s = 0 := by
  have he : radiusFactor r =ᶠ[𝓝 s] (fun _ ↦ 1) := by
    filter_upwards [eventually_lt_nhds hs] with x hx
    unfold radiusFactor
    split
    · rfl
    · have hxpos : 0 < x := by linarith [lt_of_not_ge ‹¬ x ≤ 4 * r›]
      rw [cutRadius_eq_self hr hx.le (hx.trans h₁).le, div_self hxpos.ne']
  exact ⟨he.self_of_nhds, by simpa using he.deriv_eq⟩

private theorem radiusFactor_eq_zero_near {r s : ℝ} (hs : 2 < s) (hr : 5 * r < 1) :
    radiusFactor r s = 0 ∧ deriv (radiusFactor r) s = 0 := by
  have he : radiusFactor r =ᶠ[𝓝 s] (fun _ ↦ 0) := by
    filter_upwards [eventually_gt_nhds hs] with x hx
    rw [radiusFactor, if_neg (show ¬ x ≤ 4 * r by linarith), cutRadius_eq_zero hx.le, zero_div]
  exact ⟨he.self_of_nhds, by simpa using he.deriv_eq⟩

private theorem saddleCutoffs_vanish {r s : ℝ} (hr : 0 < r) (hs : 4 * r ≤ s) :
    saddleEta r s = 0 ∧ saddleChi r s = 0 ∧ deriv (saddleChi r) s = 0 := by
  have h : 4 ≤ s / r := (le_div_iff₀ hr).mpr hs
  refine ⟨saddleBump_eq_zero h, saddleBumpDiv_eq_zero h, ?_⟩
  unfold saddleChi
  rw [deriv_scale _ _ _ (saddleBumpDiv_smooth.differentiable (by simp) _),
    saddleBumpDiv_deriv_zero h, zero_div]

private noncomputable def saddleKD (n : ℕ) (r : ℝ) (z : CylinderModel) : ℝ :=
  angularPerturbation n z.1 * deriv (saddleChi r) (radiusSq z.2)

private noncomputable def saddleKQ (n : ℕ) (r : ℝ) (z : CylinderModel) : ℝ :=
  deriv (deriv (angularPerturbation n)) z.1 * saddleEta r (radiusSq z.2) / 2

private theorem saddleKD_bound (n : ℕ) (hn : n ≠ 0) (D r : ℝ)
    (hr : 0 < r) (hrn : r = ((n : ℝ) ^ 2)⁻¹)
    (hD : ∀ s, |deriv saddleBumpDiv s| ≤ D) (z : CylinderModel) :
    |saddleKD n r z| ≤ 2 * (n : ℝ) * D := by
  rw [saddleKD, abs_mul]
  calc
    _ ≤ (2 / (n : ℝ)) * (D / r) :=
      mul_le_mul (angularPerturbation_abs_le n hn z.1)
        (saddleChi_deriv_bound D r _ hr hD) (abs_nonneg _) (by positivity)
    _ = _ := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [hrn]
      field_simp

private theorem saddleKQ_bound (n : ℕ) (hn : n ≠ 0) (r : ℝ) (z : CylinderModel) :
    |saddleKQ n r z| ≤ n := by
  have hη : 0 ≤ saddleEta r (radiusSq z.2) ∧ saddleEta r (radiusSq z.2) ≤ 1 :=
    saddleBump_bounds (radiusSq z.2 / r)
  unfold saddleKQ
  rw [abs_div, abs_mul, abs_of_nonneg hη.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := mul_le_mul (angularPerturbation_second_abs_le n hn z.1) hη.2 hη.1
    (by positivity : 0 ≤ 2 * (n : ℝ))
  linarith

private theorem saddleCovector_core (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 5 * r < 1)
    (z : CylinderModel) (hz : radiusSq z.2 < 5 * r) :
    saddleCovector n A r z =
      ![1 + deriv (angularPerturbation n) z.1 * saddleChi r (radiusSq z.2),
        2 * (A + saddleKD n r z) * z.2.1, -2 * (A - saddleKD n r z) * z.2.2] := by
  rw [saddleCovector_formula n A r hr (by linarith)]
  obtain ⟨h, hd⟩ := radiusFactor_eq_one_near hr hz hr'
  rw [h, hd]
  ext i
  fin_cases i <;> simp [saddleKD] <;> ring

private theorem saddleVector_core (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 5 * r < 1)
    (z : CylinderModel) (hz : radiusSq z.2 < 5 * r) :
    saddleVector n A r z =
      ![1 + deriv (angularPerturbation n) z.1 * saddleChi r (radiusSq z.2),
        (2 * A - saddleKQ n r z) * z.2.1, -(2 * A + saddleKQ n r z) * z.2.2] := by
  rw [saddleVector_formula n A r hr (by linarith)]
  obtain ⟨h, hd⟩ := radiusFactor_eq_one_near hr hz hr'
  rw [h, hd]
  ext i
  fin_cases i <;> simp [saddleKQ] <;> ring

private theorem saddle_pairing_outside (n : ℕ) (A r : ℝ)
    (hr : 0 < r) (hr' : 4 * r < 1) (z : CylinderModel)
    (hz : 4 * r ≤ radiusSq z.2) :
    saddleCovector n A r z ⬝ᵥ saddleVector n A r z =
      1 + 4 * A * A * (cutRadius r (radiusSq z.2) * deriv (cutRadius r) (radiusSq z.2)) := by
  obtain ⟨hη, hχ, hχ'⟩ := saddleCutoffs_vanish hr hz
  rw [saddleCovector_formula n A r hr hr', saddleVector_formula n A r hr hr']
  rw [hη, hχ, hχ', ← radiusFactor_times r hr hr', radiusFactor_deriv r hr hr']
  simp [dotProduct, Fin.sum_univ_three]
  unfold radiusSq
  linear_combination A ^ 2 * planar_saddle_pairing (radiusFactor r (radiusSq z.2))
    (deriv (radiusFactor r) (radiusSq z.2)) z.2.1 z.2.2

private theorem saddle_fields_far (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 5 * r < 1)
    (z : CylinderModel) (hz : 2 < radiusSq z.2) :
    saddleCovector n A r z = ![1, 0, 0] ∧ saddleVector n A r z = ![1, 0, 0] := by
  obtain ⟨hη, hχ, hχ'⟩ := saddleCutoffs_vanish hr (show 4 * r ≤ radiusSq z.2 by linarith)
  obtain ⟨h, hd⟩ := radiusFactor_eq_zero_near hz hr'
  rw [saddleCovector_formula n A r hr (by linarith), saddleVector_formula n A r hr (by linarith)]
  simp [hη, hχ, hχ', h, hd]

private noncomputable def saddleBlend (r : ℝ) (z : CylinderModel) : ℝ :=
  Real.smoothTransition (radiusSq z.2 / r - 4)

private theorem saddleBlend_low {r : ℝ} {z : CylinderModel} (hr : 0 < r)
    (hz : radiusSq z.2 ≤ 4 * r) : saddleBlend r z = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hr).mpr hz))

private theorem saddleBlend_high {r : ℝ} {z : CylinderModel} (hr : 0 < r)
    (hz : 5 * r ≤ radiusSq z.2) : saddleBlend r z = 1 := by
  have h : (5 : ℝ) ≤ radiusSq z.2 / r := (le_div_iff₀ hr).mpr hz
  exact Real.smoothTransition.one_of_one_le (by linarith)

private noncomputable def saddleFluxMatrix (n : ℕ) (A r : ℝ) (z : CylinderModel) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - saddleBlend r z) • saddleCoreFlux A A (saddleKD n r z) (saddleKQ n r z) +
    saddleBlend r z • fluxMatrix (saddleCovector n A r z) (saddleVector n A r z)

private theorem saddleFluxMatrix_properties (n : ℕ) (A r : ℝ) (hr : 0 < r)
    (hr' : 5 * r < 1) (z : CylinderModel)
    (hD : |saddleKD n r z| < A) (hQ : |saddleKQ n r z| < 2 * A)
    (hp : 4 * r ≤ radiusSq z.2 → 0 < saddleCovector n A r z ⬝ᵥ saddleVector n A r z) :
    (saddleFluxMatrix n A r z).PosDef ∧
      saddleFluxMatrix n A r z *ᵥ saddleCovector n A r z = saddleVector n A r z := by
  let a := saddleCovector n A r z
  let w := saddleVector n A r z
  let P := saddleCoreFlux A A (saddleKD n r z) (saddleKQ n r z)
  let T := saddleBlend r z
  change ((1 - T) • P + T • fluxMatrix a w).PosDef ∧
    ((1 - T) • P + T • fluxMatrix a w) *ᵥ a = w
  have hcore : ∀ hs : radiusSq z.2 < 5 * r, P *ᵥ a = w := by
    intro hs
    change P *ᵥ saddleCovector n A r z = saddleVector n A r z
    rw [saddleCovector_core n A r hr hr' z hs, saddleVector_core n A r hr hr' z hs]
    exact saddleCoreFlux_mulVec _ _ _ _ _ _ _ hD
  by_cases ht : T = 0
  · have hs : radiusSq z.2 < 5 * r := by
      by_contra! h
      have hone : T = 1 := saddleBlend_high hr h
      linarith
    simpa [ht] using And.intro (saddleCoreFlux_posDef A A _ _ hD hQ) (hcore hs)
  · have hs : 4 * r ≤ radiusSq z.2 := by
      by_contra! h
      exact ht (saddleBlend_low hr h.le)
    have hout := hp hs
    have houtmap := fluxMatrix_mulVec a w hout
    have houtpos := fluxMatrix_posDef a w hout
    by_cases ht' : T = 1
    · simpa [ht'] using And.intro houtpos houtmap
    have hs' : radiusSq z.2 < 5 * r := by
      by_contra! h
      exact ht' (saddleBlend_high hr h)
    have hn : 0 < T := lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm ht)
    have hlt : T < 1 := lt_of_le_of_ne (Real.smoothTransition.le_one _) ht'
    refine ⟨((saddleCoreFlux_posDef A A _ _ hD hQ).smul (sub_pos.mpr hlt)).add
      (houtpos.smul hn), ?_⟩
    rw [add_mulVec, smul_mulVec, smul_mulVec, hcore hs', houtmap, ← add_smul,
      sub_add_cancel, one_smul]

private theorem saddleCovector_smooth (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1) :
    ContDiff ℝ ∞ (saddleCovector n A r) := by
  apply contDiff_pi.mpr
  intro i
  exact ((saddlePotential_smooth n A r hr hr').fderiv_right (by simp)).clm_apply contDiff_const

private theorem saddleVector_smooth (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1) :
    ContDiff ℝ ∞ (saddleVector n A r) := by
  have hκ := (contDiff_infty_iff_deriv.mp (angularPerturbation_smooth n)).2
  have hκ' := (contDiff_infty_iff_deriv.mp hκ).2
  have hχ := ((saddleChi_smooth r).comp saddleRad_smooth).comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : CylinderModel → ℝ × ℝ))
  have hη := ((saddleEta_smooth r).comp saddleRad_smooth).comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : CylinderModel → ℝ × ℝ))
  have hψ := ((saddleStream_smooth A r hr hr').fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : CylinderModel → ℝ × ℝ))
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : CylinderModel ↦ 1 +
      deriv (angularPerturbation n) z.1 * saddleChi r (radiusSq z.2))
    exact contDiff_const.add ((hκ.comp contDiff_fst).mul hχ)
  · change ContDiff ℝ ∞ (fun z : CylinderModel ↦
      fderiv ℝ (saddleStream A r) z.2 (0, 1) -
        deriv (deriv (angularPerturbation n)) z.1 * (saddleEta r (radiusSq z.2) * z.2.1 / 2))
    exact (hψ.clm_apply contDiff_const).sub
      ((hκ'.comp contDiff_fst).mul ((hη.mul (contDiff_fst.comp contDiff_snd)).div_const _))
  · change ContDiff ℝ ∞ (fun z : CylinderModel ↦
      -fderiv ℝ (saddleStream A r) z.2 (1, 0) -
        deriv (deriv (angularPerturbation n)) z.1 * (saddleEta r (radiusSq z.2) * z.2.2 / 2))
    exact (hψ.clm_apply contDiff_const).neg.sub
      ((hκ'.comp contDiff_fst).mul ((hη.mul (contDiff_snd.comp contDiff_snd)).div_const _))

private theorem saddleBlend_smooth (r : ℝ) : ContDiff ℝ ∞ (saddleBlend r) :=
  Real.smoothTransition.contDiff.comp
    (((saddleRad_smooth.comp contDiff_snd).div_const _).sub contDiff_const)

private theorem saddleCoreFlux_smooth (n : ℕ) (A r : ℝ)
    (hD : ∀ z, |saddleKD n r z| < A) :
    ContDiff ℝ ∞ (fun z ↦ saddleCoreFlux A A (saddleKD n r z) (saddleKQ n r z)) := by
  have hkd : ContDiff ℝ ∞ (saddleKD n r) :=
    ((angularPerturbation_smooth n).comp contDiff_fst).mul
      (((contDiff_infty_iff_deriv.mp (saddleChi_smooth r)).2.comp saddleRad_smooth).comp contDiff_snd)
  have hk := (contDiff_infty_iff_deriv.mp (angularPerturbation_smooth n)).2
  have hkq : ContDiff ℝ ∞ (saddleKQ n r) :=
    (((contDiff_infty_iff_deriv.mp hk).2.comp contDiff_fst).mul
      (((saddleEta_smooth r).comp saddleRad_smooth).comp contDiff_snd)).div_const _
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst j
    simp only [saddleCoreFlux, diagonal_apply_eq]
    fin_cases i
    · exact contDiff_const
    · change ContDiff ℝ ∞ (fun z ↦ (2 * A - saddleKQ n r z) / (2 * (A + saddleKD n r z)))
      exact (contDiff_const.sub hkq).div (contDiff_const.mul (contDiff_const.add hkd))
        (fun z ↦ by linarith [(abs_lt.mp (hD z)).1])
    · change ContDiff ℝ ∞ (fun z ↦ (2 * A + saddleKQ n r z) / (2 * (A - saddleKD n r z)))
      exact (contDiff_const.add hkq).div (contDiff_const.mul (contDiff_const.sub hkd))
        (fun z ↦ by linarith [(abs_lt.mp (hD z)).2])
  · simpa only [saddleCoreFlux, diagonal_apply_ne _ hij] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : CylinderModel ↦ (0 : ℝ)))

private theorem fluxMatrix_smooth_at {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {a w : E → ι → ℝ} {z : E}
    (ha : ContDiffAt ℝ ∞ a z) (hw : ContDiffAt ℝ ∞ w z) (h : 0 < a z ⬝ᵥ w z) :
    ContDiffAt ℝ ∞ (fun x ↦ fluxMatrix (a x) (w x)) z := by
  have ha' := contDiffAt_pi.mp ha
  have hw' := contDiffAt_pi.mp hw
  have haw : ContDiffAt ℝ ∞ (fun x ↦ a x ⬝ᵥ w x) z := by
    exact ContDiffAt.sum (fun i _ ↦ (ha' i).mul (hw' i))
  have haa : ContDiffAt ℝ ∞ (fun x ↦ a x ⬝ᵥ a x) z := by
    exact ContDiffAt.sum (fun i _ ↦ (ha' i).mul (ha' i))
  have han : a z ≠ 0 := by
    intro he
    simp [he] at h
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  simp only [fluxMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  exact ((haw.inv h.ne').mul ((hw' i).mul (hw' j))).add
    (contDiffAt_const.sub ((haa.inv (real_dot_self han).ne').mul ((ha' i).mul (ha' j))))

private theorem saddleFluxMatrix_smooth (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 4 * r < 1)
    (hD : ∀ z, |saddleKD n r z| < A)
    (hp : ∀ z, 4 * r ≤ radiusSq z.2 → 0 < saddleCovector n A r z ⬝ᵥ saddleVector n A r z) :
    ContDiff ℝ ∞ (saddleFluxMatrix n A r) := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  have hc := saddleCoreFlux_smooth n A r hD
  by_cases hz : radiusSq z.2 < 4 * r
  · apply hc.contDiffAt.congr_of_eventuallyEq
    have hh := ((saddleRad_smooth.comp (contDiff_snd (𝕜 := ℝ))).continuous.continuousAt
      (x := z)).eventually_lt continuousAt_const hz
    filter_upwards [hh] with x hx
    have he : saddleBlend r x = 0 := saddleBlend_low hr hx.le
    simp [saddleFluxMatrix, he]
  · have ht := (saddleBlend_smooth r).contDiffAt (x := z)
    have hf := fluxMatrix_smooth_at (saddleCovector_smooth n A r hr hr').contDiffAt
      (saddleVector_smooth n A r hr hr').contDiffAt (hp z (le_of_not_gt hz))
    refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
    simp only [saddleFluxMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((contDiffAt_const.sub ht).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hc.contDiffAt i) j)).add
      (ht.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hf i) j))

private theorem adjugate_smooth {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {P : E → Matrix ι ι ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (fun z ↦ (P z).adjugate) := by
  have hp i j := contDiff_pi.mp (contDiff_pi.mp hP i) j
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply contDiff_const.mul
  apply contDiff_prod
  intro k _
  by_cases h : σ k = j
  · simpa only [Matrix.updateRow_apply, h, if_pos] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ (Pi.single i 1 : ι → ℝ) k))
  · simpa [Matrix.updateRow_apply, h] using hp (σ k) k

private theorem adjugate_metric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 3) (P : Matrix ι ι ℝ) (hP : P.PosDef) :
    P.adjugate.PosDef ∧ Real.sqrt P.adjugate.det • P.adjugate⁻¹ = P := by
  have hdet := hP.det_pos
  have hu := isUnit_iff_ne_zero.mpr hdet.ne'
  have hAdj : P.adjugate = P.det • P⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hdet.ne', one_smul]
  have hiunit : IsUnit (P⁻¹).det := hP.inv.isUnit.map Matrix.detMonoidHom
  letI : Invertible P.det := invertibleOfNonzero hdet.ne'
  rw [hAdj]
  refine ⟨hP.inv.smul hdet, ?_⟩
  rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Matrix.inv_smul _ _ hiunit,
    Matrix.nonsing_inv_nonsing_inv _ hu, hcard]
  have hdet_sq : P.det ^ 3 * P.det⁻¹ = P.det ^ 2 := by field_simp
  rw [hdet_sq, Real.sqrt_sq hdet.le, smul_smul, invOf_eq_inv,
    mul_inv_cancel₀ hdet.ne', one_smul]

private theorem saddleFluxMatrix_far (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 5 * r < 1)
    (z : CylinderModel) (hz : 2 < radiusSq z.2) : saddleFluxMatrix n A r z = 1 := by
  obtain ⟨ha, hw⟩ := saddle_fields_far n A r hr hr' z hz
  rw [saddleFluxMatrix, saddleBlend_high hr (by linarith), sub_self, zero_smul, one_smul,
    zero_add, ha, hw]
  have hd : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
    norm_num [dotProduct, Fin.sum_univ_three, Matrix.cons_val] <;> rfl
  rw [fluxMatrix, hd, inv_one, one_smul]
  abel

private theorem saddleCovector_stationary (n : ℕ) (hn : n ≠ 0) (A r : ℝ)
    (hr : 0 < r) (hr' : 5 * r < 1) :
    saddleCovector n A r (Real.pi / (3 * n), 0) = 0 := by
  have hs : radiusSq (0 : ℝ × ℝ) < 5 * r := by
    simp [radiusSq]
    positivity
  rw [saddleCovector_core n A r hr hr' _ hs]
  have hχ : saddleChi r (radiusSq (0 : ℝ × ℝ)) = 1 := by
    simpa [saddleChi, radiusSq] using saddleBumpDiv_zero_radius
  change ![1 + deriv (angularPerturbation n) (Real.pi / (3 * n)) *
    saddleChi r (radiusSq (0 : ℝ × ℝ)), _ * (0 : ℝ), _ * (0 : ℝ)] = 0
  rw [hχ, mul_one, angularPerturbation_stationary n hn, mul_zero, mul_zero]
  ext i
  fin_cases i <;> rfl

private theorem saddleFluxMatrix_periodic (n : ℕ) (hn : n ≠ 0) (A r : ℝ)
    (hr : 0 < r) (hr' : 4 * r < 1) (p : ℝ × ℝ) :
    Function.Periodic (fun t ↦ saddleFluxMatrix n A r (t, p)) (2 * Real.pi) := by
  have hk := angularPerturbation_periodic n
  have hd : Function.Periodic (deriv (angularPerturbation n)) (2 * Real.pi) := by
    intro t
    simp only [angularPerturbation_deriv n hn, mul_add, Real.cos_add_nat_mul_two_pi]
  have hdd : Function.Periodic (deriv (deriv (angularPerturbation n))) (2 * Real.pi) := by
    intro t
    simp only [angularPerturbation_second n hn, mul_add, Real.sin_add_nat_mul_two_pi]
  intro t
  change saddleFluxMatrix n A r (t + 2 * Real.pi, p) = saddleFluxMatrix n A r (t, p)
  have ha : saddleCovector n A r (t + 2 * Real.pi, p) = saddleCovector n A r (t, p) := by
    rw [saddleCovector_formula n A r hr hr', saddleCovector_formula n A r hr hr']
    simp only [hk t, hd t]
  have hw : saddleVector n A r (t + 2 * Real.pi, p) = saddleVector n A r (t, p) := by
    rw [saddleVector_formula n A r hr hr', saddleVector_formula n A r hr hr']
    simp only [hd t, hdd t]
  simp only [saddleFluxMatrix, ha, hw, saddleBlend, saddleCoreFlux, saddleKD, saddleKQ,
    Prod.fst, Prod.snd, hk t, hdd t]

private theorem saddleCylinderMetric :
    ∃ (n : ℕ) (A r : ℝ) (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ),
      n ≠ 0 ∧ 0 < r ∧ 5 * r < 1 ∧
      ContDiff ℝ ∞ G ∧
      (∀ z, (G z).PosDef) ∧
      (∀ p, Function.Periodic (fun t ↦ G (t, p)) (2 * Real.pi)) ∧
      (∀ z, Real.sqrt (G z).det • ((G z)⁻¹ *ᵥ saddleCovector n A r z) = saddleVector n A r z) ∧
      (∀ z, 2 < radiusSq z.2 → G z = 1 ∧ saddleCovector n A r z = ![1, 0, 0]) ∧
      saddleCovector n A r (Real.pi / (3 * n), 0) = 0 := by
  obtain ⟨C, hC, hσ⟩ := transition_deriv_bounded
  obtain ⟨D, hD, hχ⟩ := saddleBumpDiv_deriv_bounded
  obtain ⟨n, hn, A, r, hr, hr', ha, ha', hrn, hsmall⟩ := saddle_parameters C D hC hD
  have h₄ : 4 * r < 1 := by linarith
  have hA : 0 ≤ A := (Nat.cast_nonneg n).trans ha'.le
  have hkd (z : CylinderModel) : |saddleKD n r z| < A :=
    (saddleKD_bound n hn D r hr hrn hχ z).trans_lt ha
  have hkq (z : CylinderModel) : |saddleKQ n r z| < 2 * A :=
    (saddleKQ_bound n hn r z).trans_lt (by linarith)
  have hp (z : CylinderModel) (hz : 4 * r ≤ radiusSq z.2) :
      0 < saddleCovector n A r z ⬝ᵥ saddleVector n A r z := by
    rw [saddle_pairing_outside n A r hr h₄ z hz]
    exact outside_core_positive C A A r hC hA hA hσ hr hsmall _ (by unfold radiusSq; positivity)
  let P := saddleFluxMatrix n A r
  have hP (z) := saddleFluxMatrix_properties n A r hr hr' z (hkd z) (hkq z) (hp z)
  have hG (z) := adjugate_metric (by decide : Fintype.card (Fin 3) = 3) (P z) (hP z).1
  refine ⟨n, A, r, fun z ↦ (P z).adjugate, hn, hr, hr',
    adjugate_smooth (saddleFluxMatrix_smooth n A r hr h₄ hkd hp),
    fun z ↦ (hG z).1, ?_, ?_, ?_, saddleCovector_stationary n hn A r hr hr'⟩
  · intro p t
    exact congrArg Matrix.adjugate (saddleFluxMatrix_periodic n hn A r hr h₄ p t)
  · intro z
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ saddleCovector n A r z) (hG z).2
    rw [smul_mulVec] at h
    exact h.trans (hP z).2
  · intro z hz
    exact ⟨by simp [P, saddleFluxMatrix_far n A r hr hr' z hz],
      (saddle_fields_far n A r hr hr' z hz).1⟩

private noncomputable def circleAngle (t : ℝ) (x : Circle) : ℝ :=
  t + Complex.arg ((x * (Circle.exp t)⁻¹ : Circle) : ℂ)

private theorem circleAngle_rightInverse (t : ℝ) (x : Circle) :
    Circle.exp (circleAngle t x) = x := by
  rw [circleAngle, Circle.exp_add, Circle.exp_arg, mul_left_comm, mul_inv_cancel, mul_one]

private theorem circleAngle_self (t : ℝ) : circleAngle t (Circle.exp t) = t := by
  simp [circleAngle]

private theorem circleAngle_leftInverse_nhds (t : ℝ) :
    circleAngle t ∘ Circle.exp =ᶠ[𝓝 t] id := by
  have h₁ : t - Real.pi < t := by linarith [Real.pi_pos]
  have h₂ : t < t + Real.pi := by linarith [Real.pi_pos]
  filter_upwards [eventually_gt_nhds h₁, eventually_lt_nhds h₂] with x hx hx'
  change t + Complex.arg ((Circle.exp x * (Circle.exp t)⁻¹ : Circle) : ℂ) = x
  rw [← Circle.exp_neg, ← Circle.exp_add, Circle.arg_exp (by linarith) (by linarith)]
  ring

private theorem circleAngle_smoothAt_of_re_pos (t : ℝ) (x : Circle)
    (h : 0 < (((x * (Circle.exp t)⁻¹ : Circle) : ℂ)).re) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleAngle t) x := by
  let f : Circle → Circle := fun x ↦ x * (Circle.exp t)⁻¹
  have hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f := contMDiff_id.mul contMDiff_const
  let g : Circle → ℂ := fun x ↦ (f x : ℂ)
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ g :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hf
  have hg_norm (y : Circle) : ‖g y‖ = 1 := Circle.norm_coe (f y)
  have him : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun x ↦ (g x).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hg
  have huv : (g x).re * (g x).re + (g x).im * (g x).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hg_norm]
    norm_num
  have hθ : ContDiffAt ℝ ∞ Real.arcsin ((g x).im) :=
    Real.contDiffAt_arcsin (by change 0 < (g x).re at h; nlinarith)
      (by change 0 < (g x).re at h; nlinarith)
  have hθ' : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.arcsin ((g x).im) :=
    hθ.contMDiffAt
  apply (contMDiffAt_const.add (hθ'.comp x him.contMDiffAt)).congr_of_eventuallyEq
  have he := Complex.arg_eq_nhds_of_re_pos (x := g x) h
  filter_upwards [he.comp_tendsto hg.continuous.continuousAt] with y hy
  change Complex.arg (g y) = Real.arcsin ((g y).im / ‖g y‖) at hy
  change t + Complex.arg (g y) = t + Real.arcsin ((g y).im)
  rw [hy, hg_norm, div_one]

private theorem circleAngle_smoothAt (t : ℝ) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleAngle t) (Circle.exp t) :=
  circleAngle_smoothAt_of_re_pos t _ (by simp)

private theorem circleExp_mfderiv_left_inv (t : ℝ) :
    (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) (Circle.exp t)).comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) = ContinuousLinearMap.id ℝ ℝ := by
  rw [← mfderiv_comp t ((circleAngle_smoothAt t).mdifferentiableAt (by simp))
    ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)),
    Filter.EventuallyEq.mfderiv_eq (circleAngle_leftInverse_nhds t), mfderiv_id]
  rfl

private theorem circleExp_mfderiv_invertible (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t).IsInvertible := by
  let f := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  let g := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) (Circle.exp t)
  have h₁ : g.comp f = ContinuousLinearMap.id ℝ ℝ := circleExp_mfderiv_left_inv t
  have h₂ : f.comp g = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    have he : Circle.exp ∘ circleAngle t = id := funext (circleAngle_rightInverse t)
    have h := mfderiv_comp (Circle.exp t)
      (show MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (circleAngle t (Circle.exp t)) from
        (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
      ((circleAngle_smoothAt t).mdifferentiableAt (by simp))
    rw [he, mfderiv_id, circleAngle_self] at h
    exact h.symm
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinear f.toLinearMap g.toLinearMap
              (congrArg ContinuousLinearMap.toLinearMap h₂) (congrArg ContinuousLinearMap.toLinearMap h₁)
           continuous_toFun := f.continuous
           continuous_invFun := g.continuous }, rfl⟩


private theorem circleAngle_leftInverse_branch (t u : ℝ) (h₁ : t - Real.pi < u)
    (h₂ : u < t + Real.pi) :
    circleAngle t ∘ Circle.exp =ᶠ[𝓝 u] id := by
  filter_upwards [eventually_gt_nhds h₁, eventually_lt_nhds h₂] with x hx hx'
  change t + Complex.arg ((Circle.exp x * (Circle.exp t)⁻¹ : Circle) : ℂ) = x
  rw [← Circle.exp_neg, ← Circle.exp_add, Circle.arg_exp (by linarith) (by linarith)]
  ring

private theorem circleExp_mfderiv_eq {t u : ℝ} (h : Circle.exp t = Circle.exp u) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp u : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  let T : ℝ → ℝ := fun x ↦ x + m * (2 * Real.pi)
  have hT : T u = t := hm.symm
  have he : Circle.exp ∘ T = Circle.exp := by
    funext x
    exact (Circle.periodic_exp.int_mul m) x
  have hd : ContDiff ℝ ∞ T := contDiff_id.add contDiff_const
  have hcomp := mfderiv_comp u
    (show MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (T u) from
      (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
    (hd.contMDiff.mdifferentiableAt (by simp))
  have hD : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) T u = ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_id u).add_const _ |>.fderiv
  rw [he, hT, hD] at hcomp
  exact (hcomp.trans (ContinuousLinearMap.comp_id _)).symm

private noncomputable def circleAngular (x : Circle) :
    TangentSpace (𝓡 1) x →L[ℝ] ℝ :=
  mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle (Complex.arg (x : ℂ))) x

private theorem circleAngular_point (t : ℝ) (x : Circle) (hx : Circle.exp t = x) :
    circleAngular x = mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) x := by
  subst x
  let x := Circle.exp t
  have hx : Circle.exp t = x := rfl
  let s := Complex.arg (x : ℂ)
  have hs : Circle.exp s = x := Circle.exp_arg x
  let L : ℝ →L[ℝ] TangentSpace (𝓡 1) x := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  have hL : L.IsInvertible := circleExp_mfderiv_invertible t
  obtain ⟨F, hF⟩ := hL
  ext v
  obtain ⟨w, rfl⟩ := F.surjective v
  have h₁ : (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) x).comp L =
      ContinuousLinearMap.id ℝ ℝ := by
    have h := circleExp_mfderiv_left_inv t
    change (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) (Circle.exp t)).comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) = _ at h
    exact h
  have h₂ : (circleAngular x).comp L = ContinuousLinearMap.id ℝ ℝ := by
    have h := circleExp_mfderiv_left_inv s
    rw [hs] at h
    change (circleAngular x).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s) = _ at h
    rw [← circleExp_mfderiv_eq (hx.trans hs.symm)] at h
    exact h
  rw [← hF] at h₁ h₂
  exact (DFunLike.congr_fun h₂ w).trans (DFunLike.congr_fun h₁ w).symm

private theorem circleAngular_eq_angle_nhds (t : ℝ) :
    ∀ᶠ x in 𝓝 (Circle.exp t), circleAngular x =
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) x := by
  have hθ := (circleAngle_smoothAt t).continuousAt
  have hx₁ : t - Real.pi < circleAngle t (Circle.exp t) := by
    rw [circleAngle_self]
    linarith [Real.pi_pos]
  have hx₂ : circleAngle t (Circle.exp t) < t + Real.pi := by
    rw [circleAngle_self]
    linarith [Real.pi_pos]
  let f : Circle → ℝ := fun x ↦ (((x * (Circle.exp t)⁻¹ : Circle) : ℂ)).re
  have hf : Continuous f := Complex.continuous_re.comp
    (continuous_subtype_val.comp (continuous_id.mul continuous_const))
  have hf₀ : 0 < f (Circle.exp t) := by
    unfold f
    rw [mul_inv_cancel]
    norm_num
  filter_upwards [continuousAt_const.eventually_lt hθ hx₁, hθ.eventually_lt continuousAt_const hx₂,
    continuousAt_const.eventually_lt hf.continuousAt hf₀] with x hx₁ hx₂ hx₃
  let u := circleAngle t x
  have hu : Circle.exp u = x := circleAngle_rightInverse t x
  let L : ℝ →L[ℝ] TangentSpace (𝓡 1) x := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp u
  obtain ⟨F, hF⟩ := circleExp_mfderiv_invertible u
  change F.toContinuousLinearMap = L at hF
  change circleAngular x = mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) x
  rw [circleAngular_point u x hu]
  have h₁ := circleExp_mfderiv_left_inv u
  rw [hu] at h₁
  have h₂ : (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) x).comp L =
      ContinuousLinearMap.id ℝ ℝ := by
    have hd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) x :=
      (circleAngle_smoothAt_of_re_pos t x hx₃).mdifferentiableAt (by simp)
    rw [← hu] at hd
    have hc := mfderiv_comp u hd
      ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
    rw [(circleAngle_leftInverse_branch t u hx₁ hx₂).mfderiv_eq, mfderiv_id, hu] at hc
    exact hc.symm
  ext v
  obtain ⟨w, rfl⟩ := F.surjective v
  rw [← hF] at h₂
  change (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle u) x).comp L = _ at h₁
  rw [← hF] at h₁
  exact (DFunLike.congr_fun h₁ w).trans (DFunLike.congr_fun h₂ w).symm

private noncomputable def descendCircle {X V : Type*} (F : ℝ × X → V)
    (p : Circle × X) : V := F (Complex.arg (p.1 : ℂ), p.2)

private theorem descendCircle_exp {X V : Type*} (F : ℝ × X → V)
    (hF : ∀ x : X, Function.Periodic (fun t ↦ F (t, x)) (2 * Real.pi)) (t : ℝ) (x : X) :
    descendCircle F (Circle.exp t, x) = F (t, x) := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp t))
  change F (Complex.arg (Circle.exp t : ℂ), x) = F (t, x)
  exact (congrArg (fun v : ℝ ↦ F (v, x)) hn).trans (((hF x).int_mul n) t)

private theorem descendCircle_angle {X V : Type*} (F : ℝ × X → V)
    (hF : ∀ x : X, Function.Periodic (fun t ↦ F (t, x)) (2 * Real.pi)) (t : ℝ)
    (p : Circle × X) :
    descendCircle F p = F (circleAngle t p.1, p.2) := by
  have h := descendCircle_exp F hF (circleAngle t p.1) p.2
  rw [circleAngle_rightInverse] at h
  exact h

private theorem descendCircle_smooth {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ × X → V} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x : X, Function.Periodic (fun t ↦ F (t, x)) (2 * Real.pi)) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, X)) 𝓘(ℝ, V) ∞ (descendCircle F) := by
  intro p
  let t := Complex.arg (p.1 : ℂ)
  have ht : Circle.exp t = p.1 := Circle.exp_arg p.1
  have hθ : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleAngle t) p.1 := ht ▸ circleAngle_smoothAt t
  have h := (hθ.comp p contMDiff_fst.contMDiffAt).prodMk_space (contMDiff_snd.contMDiffAt
    (I := (𝓡 1).prod 𝓘(ℝ, X)) (I' := 𝓘(ℝ, X)))
  exact (hF.contMDiff.contMDiffAt.comp p h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun q ↦ descendCircle_angle F hper t q))


private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private noncomputable def sphereChart (N : S₂.{u}) :
    OpenPartialHomeomorph S₂.{u} SurfaceModel :=
  sphereLiftChart (stereographic' 2 N.down)

private theorem sphereChart_source (N : S₂.{u}) : (sphereChart N).source = {N}ᶜ := by
  rw [sphereChart, sphereLiftChart, OpenPartialHomeomorph.trans_source, stereographic'_source]
  ext x
  change x ∈ (univ ∩ ULift.down ⁻¹' {N.down}ᶜ) ↔ x ∈ {N}ᶜ
  simpa only [univ_inter, mem_preimage, mem_compl_iff, mem_singleton_iff] using
    (not_congr (show x.down = N.down ↔ x = N from ⟨ULift.ext x N, congrArg ULift.down⟩))

private theorem sphereChart_target (N : S₂.{u}) : (sphereChart N).target = univ := by
  simp [sphereChart, sphereLiftChart, OpenPartialHomeomorph.trans_target,
    stereographic'_target]

private theorem sphereChart_maximal (N : S₂.{u}) :
    sphereChart N ∈ maximalAtlas (𝓡 2) ∞ S₂.{u} := by
  apply subset_maximalAtlas
  exact ⟨stereographic' 2 N.down, ⟨N.down, rfl⟩, rfl⟩

private theorem sphereChart_smoothAt (N x : S₂.{u}) (hx : x ≠ N) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, SurfaceModel) ∞ (sphereChart N) x :=
  contMDiffAt_of_mem_maximalAtlas (sphereChart_maximal N)
    (by simpa only [sphereChart_source, mem_compl_iff, mem_singleton_iff] using hx)

private theorem sphereChart_symm_smooth (N : S₂.{u}) :
    ContMDiff 𝓘(ℝ, SurfaceModel) (𝓡 2) ∞ (sphereChart N).symm :=
  contMDiffOn_univ.mp (by
    simpa only [sphereChart_target] using contMDiffOn_symm_of_mem_maximalAtlas (sphereChart_maximal N))

private theorem sphereChart_symm_ne (N : S₂.{u}) (x : SurfaceModel) :
    (sphereChart N).symm x ≠ N := by
  have h := (sphereChart N).map_target (show x ∈ (sphereChart N).target by simp [sphereChart_target])
  simpa only [sphereChart_source, mem_compl_iff, mem_singleton_iff] using h

private theorem sphereChart_right_inv (N : S₂.{u}) (x : SurfaceModel) :
    sphereChart N ((sphereChart N).symm x) = x :=
  (sphereChart N).right_inv (by simp [sphereChart_target])

private theorem sphereChart_left_inv (N x : S₂.{u}) (hx : x ≠ N) :
    (sphereChart N).symm (sphereChart N x) = x :=
  (sphereChart N).left_inv (by simpa [sphereChart_source] using hx)

private theorem sphereChart_symm_mfderiv_invertible (N : S₂.{u}) (x : SurfaceModel) :
    (mfderiv 𝓘(ℝ, SurfaceModel) (𝓡 2) (sphereChart N).symm x).IsInvertible := by
  let f := (sphereChart N).symm
  let g := sphereChart N
  have hf := (sphereChart_symm_smooth N).mdifferentiable (by simp)
  have hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, SurfaceModel) g (f x) :=
    (sphereChart_smoothAt N _ (sphereChart_symm_ne N x)).mdifferentiableAt (by simp)
  let F := mfderiv 𝓘(ℝ, SurfaceModel) (𝓡 2) f x
  let G := mfderiv (𝓡 2) 𝓘(ℝ, SurfaceModel) g (f x)
  have h₁ : G.comp F = ContinuousLinearMap.id ℝ SurfaceModel := by
    have h := mfderiv_comp x hg (hf x)
    have he : g ∘ f = id := funext (sphereChart_right_inv N)
    rw [he, mfderiv_id] at h
    exact h.symm
  have h₂ : F.comp G = ContinuousLinearMap.id ℝ SurfaceModel := by
    have h := mfderiv_comp (f x) (hf (g (f x))) hg
    have he : f ∘ g =ᶠ[𝓝 (f x)] id := by
      have hopen : IsOpen ({N}ᶜ : Set S₂.{u}) := isClosed_singleton.isOpen_compl
      have hx : f x ∈ ({N}ᶜ : Set S₂.{u}) := sphereChart_symm_ne N x
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact sphereChart_left_inv N y hy
    rw [he.mfderiv_eq, mfderiv_id] at h
    have hfg : g (f x) = x := sphereChart_right_inv N x
    rw [hfg] at h
    exact h.symm
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinear F.toLinearMap G.toLinearMap
              (congrArg ContinuousLinearMap.toLinearMap h₂) (congrArg ContinuousLinearMap.toLinearMap h₁)
           continuous_toFun := F.continuous
           continuous_invFun := G.continuous }, rfl⟩

private noncomputable def surfacePlane : SurfaceModel ≃L[ℝ] ℝ × ℝ :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv

private noncomputable def sphereExtend {V : Type*} [Zero V] (N : S₂.{u})
    (F : Circle × SurfaceModel → V) (p : Circle × S₂.{u}) : V :=
  if p.2 = N then 0 else F (p.1, sphereChart N p.2)

private theorem sphereExtend_eq {V : Type*} [Zero V] (N : S₂.{u})
    (F : Circle × SurfaceModel → V) (p : Circle × S₂.{u}) (hp : p.2 ≠ N) :
    sphereExtend N F p = F (p.1, sphereChart N p.2) := by simp only [sphereExtend, if_neg hp]

private theorem sphereExtend_eq_zero_nhds {V : Type*} [Zero V] (N : S₂.{u})
    (F : Circle × SurfaceModel → V) (K : Set SurfaceModel) (hK : IsCompact K)
    (hF : ∀ p : Circle × SurfaceModel, p.2 ∉ K → F p = 0) (t : Circle) :
    sphereExtend N F =ᶠ[𝓝 (t, N)] 0 := by
  have hc := (hK.image (sphereChart_symm_smooth N).continuous).isClosed
  have hN : N ∉ (sphereChart N).symm '' K := by
    rintro ⟨q, _, hq⟩
    exact sphereChart_symm_ne N q hq
  have he := (hc.isOpen_compl.mem_nhds hN)
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds he] with p hp
  by_cases hn : p.2 = N
  · simp [sphereExtend, hn]
  · rw [sphereExtend_eq N F p hn]
    apply hF
    intro hq
    exact hp ⟨sphereChart N p.2, hq, sphereChart_left_inv N p.2 hn⟩

private theorem sphereExtend_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : S₂.{u}) {F : Circle × SurfaceModel → V}
    (hF : ContMDiff ((𝓡 1).prod 𝓘(ℝ, SurfaceModel)) 𝓘(ℝ, V) ∞ F)
    (K : Set SurfaceModel) (hK : IsCompact K)
    (hzero : ∀ p : Circle × SurfaceModel, p.2 ∉ K → F p = 0) :
    ContMDiff productModel 𝓘(ℝ, V) ∞ (sphereExtend N F) := by
  intro p
  by_cases hp : p.2 = N
  · rw [show p = (p.1, N) from Prod.ext rfl hp]
    exact contMDiffAt_const.congr_of_eventuallyEq (sphereExtend_eq_zero_nhds N F K hK hzero p.1)
  · have hchart : ContMDiffAt productModel ((𝓡 1).prod 𝓘(ℝ, SurfaceModel)) ∞
        (fun q : Circle × S₂.{u} ↦ (q.1, sphereChart N q.2)) p :=
      contMDiff_fst.contMDiffAt.prodMk ((sphereChart_smoothAt N p.2 hp).comp p
        contMDiff_snd.contMDiffAt)
    apply (hF.contMDiffAt.comp p hchart).congr_of_eventuallyEq
    have hv : ({N}ᶜ : Set S₂.{u}) ∈ 𝓝 p.2 := isClosed_singleton.isOpen_compl.mem_nhds hp
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hv] with q hq
    exact sphereExtend_eq N F q hq


private noncomputable def saddlePerturbation (n : ℕ) (A r : ℝ) (p : CylinderModel) : ℝ :=
  saddlePotential n A r p - p.1

private theorem saddlePerturbation_periodic (n : ℕ) (A r : ℝ) (p : ℝ × ℝ) :
    Function.Periodic (fun t ↦ saddlePerturbation n A r (t, p)) (2 * Real.pi) := by
  intro t
  simp only [saddlePerturbation, saddlePotential, Prod.fst, Prod.snd,
    angularPerturbation_periodic n t]
  ring

private theorem saddlePerturbation_far (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 5 * r < 1)
    (p : CylinderModel) (hp : 2 < radiusSq p.2) : saddlePerturbation n A r p = 0 := by
  obtain ⟨_, hχ, _⟩ := saddleCutoffs_vanish hr (show 4 * r ≤ radiusSq p.2 by linarith)
  obtain ⟨h, _⟩ := radiusFactor_eq_zero_near hp hr'
  simp [saddlePerturbation, saddlePotential, hχ, h]

private noncomputable def cylinderReparam (p : ℝ × SurfaceModel) : CylinderModel :=
  (p.1, surfacePlane p.2)

private noncomputable def globalSaddlePerturbation (N : S₂.{u}) (n : ℕ) (A r : ℝ) :
    Circle × S₂.{u} → ℝ :=
  sphereExtend N (descendCircle (saddlePerturbation n A r ∘ cylinderReparam))

private theorem globalSaddlePerturbation_smooth (N : S₂.{u}) (n : ℕ) (A r : ℝ)
    (hr : 0 < r) (hr' : 5 * r < 1) :
    ContMDiff productModel 𝓘(ℝ, ℝ) ∞ (globalSaddlePerturbation N n A r) := by
  have hπ : ContDiff ℝ ∞ cylinderReparam :=
    contDiff_fst.prodMk (surfacePlane.contDiff.comp contDiff_snd)
  let K := surfacePlane.symm '' (Metric.closedBall 0 2 : Set (ℝ × ℝ))
  have hK : IsCompact K := (isCompact_closedBall _ _).image surfacePlane.symm.continuous
  refine sphereExtend_smooth N (K := K) ?_ hK ?_
  · apply descendCircle_smooth
    · exact (((saddlePotential_smooth n A r hr (by linarith)).sub contDiff_fst).comp hπ)
    · exact fun p ↦ saddlePerturbation_periodic n A r (surfacePlane p)
  · intro p hp
    have hz : 2 < radiusSq (surfacePlane p.2) := by
      apply lt_of_not_ge
      intro h
      have h₀ : ‖surfacePlane p.2‖ ≤ 2 := by
        rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
        unfold radiusSq at h
        constructor <;> (apply abs_le.mpr; constructor <;> nlinarith)
      apply hp
      exact ⟨surfacePlane p.2, by simpa only [Metric.mem_closedBall, dist_zero_right] using h₀,
        surfacePlane.symm_apply_apply p.2⟩
    exact saddlePerturbation_far n A r hr hr' _ hz

private theorem globalSaddlePerturbation_eq (N : S₂.{u}) (n : ℕ) (A r t : ℝ)
    (x : S₂.{u}) (hx : x ≠ N) :
    globalSaddlePerturbation N n A r (Circle.exp t, x) =
      saddlePerturbation n A r (t, surfacePlane (sphereChart N x)) := by
  rw [globalSaddlePerturbation, sphereExtend_eq N _ _ hx]
  exact descendCircle_exp _ (fun p ↦ saddlePerturbation_periodic n A r (surfacePlane p)) t
    (sphereChart N x)

private noncomputable def localSaddlePrimitive (N : S₂.{u}) (n : ℕ) (A r t : ℝ)
    (p : Circle × S₂.{u}) : ℝ :=
  circleAngle t p.1 + globalSaddlePerturbation N n A r p

private noncomputable def globalSaddleForm (N : S₂.{u}) (n : ℕ) (A r : ℝ) :
    OneForm (S := S₂.{u}) :=
  fun p ↦ mfderiv productModel 𝓘(ℝ, ℝ) (localSaddlePrimitive N n A r
    (Complex.arg (p.1 : ℂ))) p

private theorem localSaddlePrimitive_smoothAt (N : S₂.{u}) (n : ℕ) (A r t : ℝ)
    (hr : 0 < r) (hr' : 5 * r < 1) (x : S₂.{u}) :
    ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ (localSaddlePrimitive N n A r t) (Circle.exp t, x) := by
  have h₁ : ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞
      (circleAngle t ∘ Prod.fst) (Circle.exp t, x) :=
    (circleAngle_smoothAt t).comp (Circle.exp t, x) contMDiff_fst.contMDiffAt
  exact h₁.add (globalSaddlePerturbation_smooth N n A r hr hr').contMDiffAt

private theorem globalSaddleForm_local (N : S₂.{u}) (n : ℕ) (A r t : ℝ)
    (hr : 0 < r) (hr' : 5 * r < 1) (x : S₂.{u}) :
    ∀ᶠ p in 𝓝 (Circle.exp t, x), globalSaddleForm N n A r p =
      mfderiv productModel 𝓘(ℝ, ℝ) (localSaddlePrimitive N n A r t) p ∧
        MDifferentiableAt productModel 𝓘(ℝ, ℝ) (localSaddlePrimitive N n A r t) p := by
  have hP := (globalSaddlePerturbation_smooth N n A r hr hr').mdifferentiable (by simp)
  have hev := (continuous_fst.continuousAt (x := (Circle.exp t, x))).eventually
    (circleAngular_eq_angle_nhds t)
  have hreal : Continuous (fun p : Circle × S₂.{u} ↦ (((p.1 * (Circle.exp t)⁻¹ : Circle) : ℂ)).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_fst.mul continuous_const))
  have hpos : 0 < (((Circle.exp t * (Circle.exp t)⁻¹ : Circle) : ℂ)).re := by
    rw [mul_inv_cancel]
    norm_num
  filter_upwards [hev, continuousAt_const.eventually_lt hreal.continuousAt hpos] with p hp hpos
  let s := Complex.arg (p.1 : ℂ)
  have hs : Circle.exp s = p.1 := Circle.exp_arg p.1
  have hd₁ : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle s) p.1 := by
    rw [← hs]
    exact (circleAngle_smoothAt s).mdifferentiableAt (by simp)
  have hd₂ : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) p.1 :=
    (circleAngle_smoothAt_of_re_pos t p.1 hpos).mdifferentiableAt (by simp)
  let proj : Circle × S₂.{u} → Circle := Prod.fst
  have hproj : MDifferentiableAt productModel (𝓡 1) proj p :=
    (contMDiff_fst (n := ∞)).mdifferentiableAt (by simp)
  have hg₁ := mfderiv_comp p hd₁ hproj
  have hg₂ := mfderiv_comp p hd₂ hproj
  constructor
  · change mfderiv productModel 𝓘(ℝ, ℝ)
        ((circleAngle s ∘ proj) + globalSaddlePerturbation N n A r) p =
      mfderiv productModel 𝓘(ℝ, ℝ)
        ((circleAngle t ∘ proj) + globalSaddlePerturbation N n A r) p
    rw [mfderiv_add (hd₁.comp p hproj) (hP p), mfderiv_add (hd₂.comp p hproj) (hP p), hg₁, hg₂]
    change circleAngular p.1 ∘L mfderiv productModel (𝓡 1) proj p + _ = _
    rw [hp]
    rfl
  · exact (hd₂.comp p hproj).add (hP p)

private theorem globalSaddleForm_smooth_closed (N : S₂.{u}) (n : ℕ) (A r : ℝ)
    (hr : 0 < r) (hr' : 5 * r < 1) :
    IsSmooth (globalSaddleForm N n A r) ∧
      ∀ (p : Circle × S₂.{u}) (y : ProductModel), y ∈ (extChartAt productModel p).target →
        ∀ i j, fderiv ℝ (formCoefficient (globalSaddleForm N n A r) p j) y (coordinateBasis i) =
          fderiv ℝ (formCoefficient (globalSaddleForm N n A r) p i) y (coordinateBasis j) := by
  apply local_exact_isSmooth_closed
  rintro ⟨c, x⟩
  let t := Complex.arg (c : ℂ)
  have ht : Circle.exp t = c := Circle.exp_arg c
  rw [← ht]
  exact ⟨localSaddlePrimitive N n A r t, localSaddlePrimitive_smoothAt N n A r t hr hr' x,
    globalSaddleForm_local N n A r t hr hr' x⟩

private noncomputable def sphereCylinder (N : S₂.{u}) : CylinderModel → Circle × S₂.{u} :=
  Prod.map Circle.exp ((sphereChart N).symm ∘ surfacePlane.symm)

private theorem sphereCylinder_smooth (N : S₂.{u}) :
    ContMDiff 𝓘(ℝ, CylinderModel) productModel ∞ (sphereCylinder N) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (contMDiff_circleExp (m := ∞)).prodMap
    ((sphereChart_symm_smooth N).comp surfacePlane.symm.contDiff.contMDiff)

private theorem sphereCylinder_invertible (N : S₂.{u}) (z : CylinderModel) :
    (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z).IsInvertible := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  let h := (sphereChart N).symm ∘ surfacePlane.symm
  have h₁ := (contMDiff_circleExp (m := ∞)).mdifferentiableAt (x := z.1) (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) h z.2 :=
    ((sphereChart_symm_smooth N).comp surfacePlane.symm.contDiff.contMDiff).mdifferentiableAt (by simp)
  rw [sphereCylinder, mfderiv_prodMap h₁ h₂]
  have hM : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) h z.2).IsInvertible := by
    change (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      ((sphereChart N).symm ∘ surfacePlane.symm) z.2).IsInvertible
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, SurfaceModel) surfacePlane.symm z.2 :=
      (surfacePlane.symm.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    have he : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, SurfaceModel) surfacePlane.symm z.2 =
        surfacePlane.symm.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact surfacePlane.symm.toContinuousLinearMap.fderiv
    rw [mfderiv_comp z.2 ((sphereChart_symm_smooth N).mdifferentiableAt (by simp)) hd, he]
    exact (sphereChart_symm_mfderiv_invertible N _).comp ⟨surfacePlane.symm, rfl⟩
  obtain ⟨e₁, he₁⟩ := circleExp_mfderiv_invertible z.1
  obtain ⟨e₂, he₂⟩ := hM
  exact ⟨e₁.prodCongr e₂, by rw [← he₁, ← he₂]; rfl⟩

private theorem globalSaddleForm_pullback (N : S₂.{u}) (n : ℕ) (A r : ℝ)
    (hr : 0 < r) (hr' : 5 * r < 1) (z : CylinderModel) :
    (globalSaddleForm N n A r (sphereCylinder N z)).comp
      (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z) =
      fderiv ℝ (saddlePotential n A r) z := by
  let x := (sphereChart N).symm (surfacePlane.symm z.2)
  let F := localSaddlePrimitive N n A r z.1
  have hF : ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ F (sphereCylinder N z) :=
    localSaddlePrimitive_smoothAt N n A r z.1 hr hr' x
  have he : F ∘ sphereCylinder N =ᶠ[𝓝 z] saddlePotential n A r := by
    filter_upwards [continuous_fst.continuousAt.eventually (circleAngle_leftInverse_nhds z.1)]
      with q hq
    change circleAngle z.1 (Circle.exp q.1) +
      globalSaddlePerturbation N n A r (Circle.exp q.1, (sphereChart N).symm (surfacePlane.symm q.2)) =
      saddlePotential n A r q
    change circleAngle z.1 (Circle.exp q.1) = q.1 at hq
    rw [hq, globalSaddlePerturbation_eq N n A r q.1 _ (sphereChart_symm_ne N _),
      sphereChart_right_inv, surfacePlane.apply_symm_apply]
    unfold saddlePerturbation
    simp
  have hh := mfderiv_comp z (hF.mdifferentiableAt (by simp))
    ((sphereCylinder_smooth N).mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_eq_fderiv] at hh
  change globalSaddleForm N n A r (Circle.exp z.1, x) ∘L _ = _
  rw [(globalSaddleForm_local N n A r z.1 hr hr' x).self_of_nhds.1]
  exact hh.symm

private noncomputable def cylinderFrame : Module.Basis (Fin 3) ℝ CylinderModel :=
  ((Module.Basis.singleton (Fin 1) ℝ).prod (Module.Basis.finTwoProd ℝ)).reindex finSumFinEquiv

private theorem cylinderFrame_eq (i : Fin 3) : cylinderFrame i = cylinderBasis i := by
  have h₀ : (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 := by decide
  have h₁ : (finSumFinEquiv (m := 1) (n := 2)).symm 1 = Sum.inr 0 := by decide
  have h₂ : (finSumFinEquiv (m := 1) (n := 2)).symm 2 = Sum.inr 1 := by decide
  fin_cases i <;> simp [cylinderFrame, cylinderBasis, h₀, h₁, h₂]

private noncomputable def matrixBilin
    (M : Matrix (Fin 3) (Fin 3) ℝ) : CylinderModel →L[ℝ] CylinderModel →L[ℝ] ℝ :=
  ∑ i, ∑ j, M i j •
    (cylinderFrame.coord i).toContinuousLinearMap.smulRight
      (cylinderFrame.coord j).toContinuousLinearMap

private theorem matrixBilin_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v w : CylinderModel) :
    matrixBilin M v w = ∑ i, ∑ j, M i j * cylinderFrame.coord i v * cylinderFrame.coord j w := by
  simp only [matrixBilin, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change M i j * (cylinderFrame.coord i v * cylinderFrame.coord j w) = _
  ring

private theorem matrixBilin_pos (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef)
    (v : CylinderModel) (hv : v ≠ 0) : 0 < matrixBilin M v v := by
  let a := cylinderFrame.equivFun v
  have ha : a ≠ 0 := fun h ↦ hv (cylinderFrame.equivFun.injective (h.trans (map_zero _).symm))
  have he : matrixBilin M v v = star a ⬝ᵥ (M *ᵥ a) := by
    simp only [matrixBilin_apply, dotProduct, Matrix.mulVec, Pi.star_def, star_trivial, Finset.mul_sum, a]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change _ * _ * _ = cylinderFrame.coord i v * (M i j * cylinderFrame.coord j v)
    ring
  rw [he]
  exact hM.dotProduct_mulVec_pos ha

private theorem matrixBilin_symm (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian)
    (v w : CylinderModel) : matrixBilin M v w = matrixBilin M w v := by
  simp only [matrixBilin_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : M j i = M i j := by simpa using congr_fun (congr_fun hM.eq i) j
  rw [h]
  ring

private theorem matrixBilin_basis (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    matrixBilin M (cylinderFrame i) (cylinderFrame j) = M i j := by
  rw [matrixBilin_apply]
  simp [Module.Basis.coord_apply, Finsupp.single_apply, Finset.sum_ite_eq', eq_comm]

private noncomputable def spherePlane (N : S₂.{u}) (x : S₂.{u}) : ℝ × ℝ :=
  surfacePlane (sphereChart N x)

private theorem spherePlane_smoothAt (N x : S₂.{u}) (hx : x ≠ N) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (spherePlane N) x :=
  surfacePlane.contDiff.contMDiff.contMDiffAt.comp x (sphereChart_smoothAt N x hx)

private noncomputable def cylinderCoords (N : S₂.{u}) (t : ℝ) :
    Circle × S₂.{u} → CylinderModel := Prod.map (circleAngle t) (spherePlane N)

private noncomputable def sphereFrame (N : S₂.{u}) (p : Circle × S₂.{u}) :
    TangentSpace productModel p →L[ℝ] CylinderModel :=
  (circleAngular p.1).prodMap (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (spherePlane N) p.2)

private theorem cylinderCoords_smoothAt (N x : S₂.{u}) (hx : x ≠ N) (t : ℝ) :
    ContMDiffAt productModel 𝓘(ℝ, CylinderModel) ∞ (cylinderCoords N t) (Circle.exp t, x) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (circleAngle_smoothAt t).prodMap (spherePlane_smoothAt N x hx)

private theorem sphereFrame_coords (N : S₂.{u}) (t : ℝ) (p : Circle × S₂.{u}) (hp : p.2 ≠ N)
    (ht : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) p.1)
    (ha : circleAngular p.1 = mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleAngle t) p.1) :
    sphereFrame N p = mfderiv productModel 𝓘(ℝ, CylinderModel) (cylinderCoords N t) p := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  rw [cylinderCoords, mfderiv_prodMap ht
    ((spherePlane_smoothAt N p.2 hp).mdifferentiableAt (by simp)), sphereFrame, ha]
  rfl

private theorem sphereFrame_coords_nhds (N x : S₂.{u}) (hx : x ≠ N) (t : ℝ) :
    ∀ᶠ p in 𝓝 (Circle.exp t, x),
      sphereFrame N p = mfderiv productModel 𝓘(ℝ, CylinderModel) (cylinderCoords N t) p := by
  have h : {N}ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hx
  let g (c : Circle) := (((c * (Circle.exp t)⁻¹ : Circle) : ℂ)).re
  have hg : Continuous g := Complex.continuous_re.comp
    (continuous_subtype_val.comp (continuous_id.mul continuous_const))
  have hg₀ : 0 < g (Circle.exp t) := by
    change 0 < (((Circle.exp t * (Circle.exp t)⁻¹ : Circle) : ℂ)).re
    rw [mul_inv_cancel]
    norm_num
  have he := continuousAt_const.eventually_lt hg.continuousAt hg₀
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h,
    continuous_fst.continuousAt.eventually he,
    continuous_fst.continuousAt.eventually (circleAngular_eq_angle_nhds t)] with p hp hd ha
  exact sphereFrame_coords N t p hp ((circleAngle_smoothAt_of_re_pos t _ hd).mdifferentiableAt (by simp)) ha

private theorem cylinderCoords_left (N : S₂.{u}) (z : CylinderModel) :
    cylinderCoords N z.1 ∘ sphereCylinder N =ᶠ[𝓝 z] id := by
  filter_upwards [continuous_fst.continuousAt.eventually (circleAngle_leftInverse_nhds z.1)]
    with q hq
  change (circleAngle z.1 (Circle.exp q.1), surfacePlane
    (sphereChart N ((sphereChart N).symm (surfacePlane.symm q.2)))) = q
  exact Prod.ext hq (by rw [sphereChart_right_inv, surfacePlane.apply_symm_apply])

private theorem sphereFrame_left (N : S₂.{u}) (z : CylinderModel) :
    (sphereFrame N (sphereCylinder N z)).comp
      (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z) =
      ContinuousLinearMap.id ℝ CylinderModel := by
  have hx := sphereChart_symm_ne N (surfacePlane.symm z.2)
  have hd := cylinderCoords_smoothAt N _ hx z.1
  have h := mfderiv_comp z (hd.mdifferentiableAt (by simp))
    ((sphereCylinder_smooth N).mdifferentiableAt (by simp))
  rw [(cylinderCoords_left N z).mfderiv_eq, mfderiv_id] at h
  have he : sphereFrame N (sphereCylinder N z) =
      mfderiv productModel 𝓘(ℝ, CylinderModel) (cylinderCoords N z.1) (sphereCylinder N z) :=
    (sphereFrame_coords_nhds N _ hx z.1).self_of_nhds
  rw [he]
  exact h.symm

private theorem sphereCylinder_surjAt (N : S₂.{u}) (p : Circle × S₂.{u}) (hp : p.2 ≠ N) :
    sphereCylinder N (cylinderCoords N (Complex.arg (p.1 : ℂ)) p) = p := by
  exact Prod.ext (circleAngle_rightInverse _ _) (by
    change (sphereChart N).symm (surfacePlane.symm (surfacePlane (sphereChart N p.2))) = p.2
    rw [surfacePlane.symm_apply_apply, sphereChart_left_inv N _ hp])

private theorem sphereFrame_injective (N : S₂.{u}) (p : Circle × S₂.{u}) (hp : p.2 ≠ N) :
    Function.Injective (sphereFrame N p) := by
  obtain ⟨z, hz⟩ : ∃ z, sphereCylinder N z = p := ⟨_, sphereCylinder_surjAt N p hp⟩
  subst p
  obtain ⟨e, he⟩ := sphereCylinder_invertible N z
  have hl := sphereFrame_left N z
  rw [← he] at hl
  intro v w h
  obtain ⟨v, rfl⟩ := e.surjective v
  obtain ⟨w, rfl⟩ := e.surjective w
  exact congrArg e ((DFunLike.congr_fun hl v).symm.trans (h.trans (DFunLike.congr_fun hl w)))


private noncomputable def sphereTerm (N : S₂.{u}) (K : Circle × S₂.{u} → Matrix (Fin 3) (Fin 3) ℝ)
    (p : Circle × S₂.{u}) :
    TangentSpace productModel p →L[ℝ] TangentSpace productModel p →L[ℝ] ℝ :=
  (matrixBilin (K p)).bilinearComp (E' := ProductModel) (F' := ProductModel)
    (sphereFrame N p : ProductModel →L[ℝ] CylinderModel) (sphereFrame N p)

private theorem matrixBilin_smul (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixBilin (c • M) = c • matrixBilin M := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [matrixBilin_apply, Matrix.smul_apply, smul_eq_mul, ContinuousLinearMap.smul_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem sphereTerm_smooth (N : S₂.{u}) (K : Circle × S₂.{u} → Matrix (Fin 3) (Fin 3) ℝ)
    (hK : ∀ p, p.2 ≠ N → ∀ i j,
      ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ (fun q ↦ K q i j) p)
    (hzero : ∀ t, K =ᶠ[𝓝 (t, N)] 0) :
    ContMDiff productModel (productModel.prod 𝓘(ℝ, ProductModel →L[ℝ] ProductModel →L[ℝ] ℝ)) ∞
      (fun p : Circle × S₂.{u} ↦ TotalSpace.mk' (ProductModel →L[ℝ] ProductModel →L[ℝ] ℝ)
      (E := fun q : Circle × S₂.{u} ↦ TangentSpace productModel q →L[ℝ]
        TangentSpace productModel q →L[ℝ] Bundle.Trivial (Circle × S₂.{u}) ℝ q)
      p (sphereTerm N K p)) := by
  let T : Circle × S₂.{u} → Type := TangentSpace productModel
  intro p
  by_cases hp : p.2 = N
  · rw [show p = (p.1, N) from Prod.ext rfl hp]
    apply (contMDiff_zeroSection ℝ
      (fun q : Circle × S₂.{u} ↦ T q →L[ℝ] T q →L[ℝ] ℝ) (IB := productModel)
      (F := ProductModel →L[ℝ] ProductModel →L[ℝ] ℝ)).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [hzero p.1] with q hq
    have hk : K q = 0 := hq
    have hm : matrixBilin (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      simp only [matrixBilin_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        ContinuousLinearMap.zero_apply]
    simp only [zeroSection, sphereTerm, hk, hm]
    rfl
  let t := Complex.arg (p.1 : ℂ)
  have ht : Circle.exp t = p.1 := Circle.exp_arg p.1
  have hpair : (Circle.exp t, p.2) = p := Prod.ext ht rfl
  have hD := (cylinderCoords_smoothAt N p.2 hp t)
  rw [hpair] at hD
  let L (q : Circle × S₂.{u}) : ProductModel →L[ℝ] CylinderModel :=
    (sphereFrame N q).comp ((trivializationAt ProductModel T p).symmL ℝ q)
  have hL : ContMDiffAt productModel 𝓘(ℝ, ProductModel →L[ℝ] CylinderModel) ∞ L p := by
    apply (hD.mfderiv_const (m := ∞) (by simp)).congr_of_eventuallyEq
    have he := sphereFrame_coords_nhds N p.2 hp t
    rw [hpair] at he
    filter_upwards [he] with q hq
    unfold L inTangentCoordinates ContinuousLinearMap.inCoordinates
    have hc : (trivializationAt CylinderModel
        (TangentSpace 𝓘(ℝ, CylinderModel)) (cylinderCoords N t p)).continuousLinearMapAt ℝ
          (cylinderCoords N t q) = ContinuousLinearMap.id ℝ CylinderModel := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
        (show cylinderCoords N t q ∈ (chartAt CylinderModel (cylinderCoords N t p)).source from
          mem_univ _)]
      exact TangentBundle.coordChange_model_space _ _ _
    rw [hc, hq]
    rfl
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let row (i : Fin 3) (q : Circle × S₂.{u}) :=
    (cylinderFrame.coord i).toContinuousLinearMap.comp (L q)
  have hrow (i : Fin 3) :
      ContMDiffAt productModel 𝓘(ℝ, ProductModel →L[ℝ] ℝ) ∞ (row i) p :=
    contMDiffAt_const.clm_comp hL
  let c (i j : CoordinateIndex) (q : Circle × S₂.{u}) :=
    ∑ k : Fin 3, ∑ l : Fin 3, K q k l * row k q (coordinateBasis i) * row l q (coordinateBasis j)
  let B (i j : CoordinateIndex) :=
    (coordinateBasis.coord i).toContinuousLinearMap.smulRight
      (coordinateBasis.coord j).toContinuousLinearMap
  have hc (i j : CoordinateIndex) : ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ (c i j) p := by
    apply contMDiffAt_finsetSum
    intro k _
    apply contMDiffAt_finsetSum
    intro l _
    exact ((hK p hp k l).mul ((hrow k).clm_apply contMDiffAt_const)).mul
      ((hrow l).clm_apply contMDiffAt_const)
  have hsum : ContMDiffAt productModel
      𝓘(ℝ, ProductModel →L[ℝ] ProductModel →L[ℝ] ℝ) ∞
      (fun q ↦ ∑ i, ∑ j, c i j q • B i j) p := by
    apply contMDiffAt_finsetSum
    intro i _
    apply contMDiffAt_finsetSum
    intro j _
    exact (hc i j).smul (contMDiffAt_const (c := B i j))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [(trivializationAt ProductModel T p).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt ProductModel T p)] with q hq
  let U : ProductModel →L[ℝ] ProductModel →L[ℝ] ℝ := ∑ i, ∑ j, c i j q • B i j
  let V := ContinuousLinearMap.inCoordinates ProductModel T (ProductModel →L[ℝ] ℝ)
    (fun q ↦ T q →L[ℝ] Bundle.Trivial (Circle × S₂.{u}) ℝ q) p q p q (sphereTerm N K q)
  change V = U
  have hcoord (i j : CoordinateIndex) : V (coordinateBasis i) (coordinateBasis j) =
      U (coordinateBasis i) (coordinateBasis j) := by
    have htr : (trivializationAt ℝ (Bundle.Trivial (Circle × S₂.{u}) ℝ) p).linearMapAt ℝ q =
        LinearMap.id := Bundle.Trivial.linearMapAt_trivialization ℝ (Circle × S₂.{u}) ℝ q
    dsimp only [V]
    rw [inCoordinates_apply_eq₂ hq hq (by simp), htr, LinearMap.id_apply]
    change matrixBilin (K q)
        (sphereFrame N q ((trivializationAt ProductModel T p).symm q (coordinateBasis i)))
        (sphereFrame N q ((trivializationAt ProductModel T p).symm q (coordinateBasis j))) = _
    have hv (v : ProductModel) : L q v =
        sphereFrame N q ((trivializationAt ProductModel T p).symm q v) := by
      change sphereFrame N q ((trivializationAt ProductModel T p).symmL ℝ q v) = _
      rw [Trivialization.symmL_apply _ hq]
    simp only [← hv, matrixBilin_apply, U, B, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    simp [c, row, Module.Basis.coord_apply, Finsupp.single_apply, Finset.sum_ite_eq', eq_comm]
  have he (i : CoordinateIndex) : (V (coordinateBasis i)).toLinearMap =
      (U (coordinateBasis i)).toLinearMap := coordinateBasis.ext (hcoord i)
  have hf : V.toLinearMap = U.toLinearMap := coordinateBasis.ext
    (fun i ↦ ContinuousLinearMap.ext (fun w ↦ DFunLike.congr_fun (he i) w))
  exact ContinuousLinearMap.ext (fun v ↦ DFunLike.congr_fun hf v)

private theorem positiveBilin_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v ≠ 0, 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v : E | B v v < 1} := by
  have hc : Continuous (fun v ↦ B v v) := B.continuous.clm_apply continuous_id
  obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hmn : m ≠ 0 := by
    intro he
    simp [he] at hm
  have hpos := hB m hmn
  apply (NormedSpace.isVonNBounded_ball ℝ E (Real.sqrt (1 / B m m))).subset
  intro v hv
  change B v v < 1 at hv
  rw [Metric.mem_ball, dist_zero_right]
  by_cases he : v = 0
  · simp [he, hpos]
  let w := ‖v‖⁻¹ • v
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr he
  have hw : w ∈ Metric.sphere (0 : E) 1 := by
    simp [w, norm_smul, abs_inv, abs_of_pos hn, hn.ne']
  have hwv : v = ‖v‖ • w := by
    simp [w, smul_smul, hn.ne']
  have hm' := hmin hw
  have hb : B v v = ‖v‖ ^ 2 * B w w := by
    conv_lhs => rw [hwv]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hb] at hv
  have hh : ‖v‖ ^ 2 < 1 / B m m := by
    apply (lt_div_iff₀ hpos).2
    exact (mul_le_mul_of_nonneg_left hm' (sq_nonneg _)).trans_lt hv
  exact (Real.lt_sqrt (norm_nonneg _)).2 hh


private noncomputable def sphereWeight (N : S₂.{u}) (p : Circle × S₂.{u}) : ℝ :=
  sphereExtend N (fun q ↦ 1 - Real.smoothTransition (radiusSq (surfacePlane q.2) - 3)) p

private theorem sphereWeight_eq (N : S₂.{u}) (p : Circle × S₂.{u}) (hp : p.2 ≠ N) :
    sphereWeight N p = 1 - Real.smoothTransition (radiusSq (spherePlane N p.2) - 3) :=
  sphereExtend_eq N _ p hp

private theorem sphereWeight_le (N : S₂.{u}) (p : Circle × S₂.{u}) :
    0 ≤ sphereWeight N p ∧ sphereWeight N p ≤ 1 := by
  by_cases hp : p.2 = N
  · simp [sphereWeight, sphereExtend, hp]
  rw [sphereWeight_eq N p hp]
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem sphereWeight_one (N : S₂.{u}) (p : Circle × S₂.{u}) (hp : p.2 ≠ N)
    (hs : radiusSq (spherePlane N p.2) ≤ 3) : sphereWeight N p = 1 := by
  rw [sphereWeight_eq N p hp, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private theorem sphereWeight_support :
    ∃ K : Set SurfaceModel, IsCompact K ∧ ∀ q : Circle × SurfaceModel, q.2 ∉ K →
      1 - Real.smoothTransition (radiusSq (surfacePlane q.2) - 3) = 0 := by
  refine ⟨surfacePlane.symm '' (Metric.closedBall 0 2 : Set (ℝ × ℝ)),
    (isCompact_closedBall _ _).image surfacePlane.symm.continuous, ?_⟩
  intro q hq
  have hs : 4 ≤ radiusSq (surfacePlane q.2) := by
    apply le_of_not_ge
    intro h
    have hh : ‖surfacePlane q.2‖ ≤ 2 := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      unfold radiusSq at h
      constructor <;> (apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg ((surfacePlane q.2).1),
              sq_nonneg ((surfacePlane q.2).2)])
    exact hq ⟨surfacePlane q.2, by simpa only [Metric.mem_closedBall, dist_zero_right] using hh,
      surfacePlane.symm_apply_apply q.2⟩
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem sphereWeight_smooth (N : S₂.{u}) :
    ContMDiff productModel 𝓘(ℝ, ℝ) ∞ (sphereWeight N) := by
  obtain ⟨K, hK, hzero⟩ := sphereWeight_support
  apply sphereExtend_smooth N ?_ K hK hzero
  exact contMDiff_const.sub (Real.smoothTransition.contDiff.contMDiff.comp
    ((saddleRad_smooth.comp surfacePlane.contDiff).contMDiff.comp contMDiff_snd
      |>.sub contMDiff_const))

private theorem sphereWeight_pole (N : S₂.{u}) (t : Circle) :
    sphereWeight N =ᶠ[𝓝 (t, N)] 0 := by
  obtain ⟨K, hK, hzero⟩ := sphereWeight_support
  exact sphereExtend_eq_zero_nhds N _ K hK hzero t

private noncomputable def otherPole (N : S₂.{u}) : S₂.{u} := (sphereChart N).symm 0

private theorem otherPole_ne (N : S₂.{u}) : otherPole N ≠ N := sphereChart_symm_ne N 0

private theorem spherePlane_otherPole (N : S₂.{u}) : spherePlane N (otherPole N) = 0 := by
  unfold spherePlane otherPole
  rw [sphereChart_right_inv, map_zero]

private theorem sphereWeight_otherPole (N : S₂.{u}) (t : Circle) :
    sphereWeight N =ᶠ[𝓝 (t, otherPole N)] 1 := by
  have hN : {N}ᶜ ∈ 𝓝 (otherPole N) :=
    isClosed_singleton.isOpen_compl.mem_nhds (otherPole_ne N)
  have h := (saddleRad_smooth.continuous.continuousAt.comp
    (spherePlane_smoothAt N _ (otherPole_ne N)).continuousAt)
  have h₀ : (radiusSq ∘ spherePlane N) (otherPole N) < 3 := by
    change radiusSq (spherePlane N (otherPole N)) < 3
    rw [spherePlane_otherPole]
    norm_num [radiusSq]
  have he : ∀ᶠ x in 𝓝 (otherPole N), radiusSq (spherePlane N x) < 3 :=
    h.eventually_lt continuousAt_const h₀
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hN,
    continuous_snd.continuousAt.eventually he] with p hp hs
  exact sphereWeight_one N p hp hs.le

private noncomputable def sphereRawMatrix (N : S₂.{u})
    (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ) (p : Circle × S₂.{u}) :=
  descendCircle G (p.1, spherePlane N p.2)

private theorem sphereRawMatrix_smoothAt (N : S₂.{u})
    (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ) (hG : ContDiff ℝ ∞ G)
    (hper : ∀ p, Function.Periodic (fun t ↦ G (t, p)) (2 * Real.pi))
    (p : Circle × S₂.{u}) (hp : p.2 ≠ N) (i j : Fin 3) :
    ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ (fun q ↦ sphereRawMatrix N G q i j) p := by
  have hij : ContDiff ℝ ∞ (fun z ↦ G z i j) :=
    (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp hG)
  change ContMDiffAt _ _ _ (descendCircle (fun z ↦ G z i j) ∘
    (fun q : Circle × S₂.{u} ↦ (q.1, spherePlane N q.2))) _
  apply (descendCircle_smooth hij (fun x t ↦
    congr_fun (congr_fun (hper x t) i) j)).contMDiffAt.comp p
  exact contMDiff_fst.contMDiffAt.prodMk
    ((spherePlane_smoothAt N p.2 hp).comp p contMDiff_snd.contMDiffAt)

private noncomputable def sphereMetricInner (N : S₂.{u})
    (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ) (p : Circle × S₂.{u}) :
    TangentSpace productModel p →L[ℝ] TangentSpace productModel p →L[ℝ] ℝ :=
  sphereTerm N (fun q ↦ sphereWeight N q • sphereRawMatrix N G q) p +
  sphereTerm (otherPole N) (fun q ↦ (1 - sphereWeight N q) • 1) p

private theorem sphereMetricInner_apply (N : S₂.{u})
    (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ) (p : Circle × S₂.{u})
    (v w : TangentSpace productModel p) :
    sphereMetricInner N G p v w =
      sphereWeight N p * matrixBilin (sphereRawMatrix N G p) (sphereFrame N p v) (sphereFrame N p w) +
      (1 - sphereWeight N p) * matrixBilin 1 (sphereFrame (otherPole N) p v)
        (sphereFrame (otherPole N) p w) := by
  unfold sphereMetricInner
  change sphereTerm N _ p v w + sphereTerm (otherPole N) _ p v w = _
  change matrixBilin (sphereWeight N p • sphereRawMatrix N G p) (sphereFrame N p v)
    (sphereFrame N p w) + matrixBilin ((1 - sphereWeight N p) • 1)
      (sphereFrame (otherPole N) p v) (sphereFrame (otherPole N) p w) = _
  rw [matrixBilin_smul, matrixBilin_smul]
  rfl

private theorem sphereMetricInner_pos (N : S₂.{u})
    (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ z, (G z).PosDef)
    (p : Circle × S₂.{u}) (v : TangentSpace productModel p) (hv : v ≠ 0) :
    0 < sphereMetricInner N G p v v := by
  let w := sphereWeight N p
  have hw := sphereWeight_le N p
  have h₁ : (sphereRawMatrix N G p).PosDef := hG _
  have h₂ : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := Matrix.PosDef.one
  have hn (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosDef) (u : CylinderModel) :
      0 ≤ matrixBilin M u u := by
    by_cases he : u = 0
    · simp [he]
    · exact (matrixBilin_pos M hM u he).le
  have hne (P : S₂.{u}) (hp : p.2 ≠ P) : sphereFrame P p v ≠ 0 := by
    intro he
    exact hv (sphereFrame_injective P p hp (he.trans (map_zero _).symm))
  rw [sphereMetricInner_apply]
  by_cases hpos : 0 < w
  · have hp : p.2 ≠ N := by
      intro hp
      simp [w, sphereWeight, sphereExtend, hp] at hpos
    exact add_pos_of_pos_of_nonneg (mul_pos hpos (matrixBilin_pos _ h₁ _ (hne N hp)))
      (mul_nonneg (sub_nonneg.mpr hw.2) (hn _ h₂ _))
  · have hz : sphereWeight N p = 0 := le_antisymm (le_of_not_gt hpos) hw.1
    have hp : p.2 ≠ otherPole N := by
      intro hp
      have he := (sphereWeight_otherPole N p.1).self_of_nhds
      rw [← show p = (p.1, otherPole N) from Prod.ext rfl hp] at he
      simp [hz] at he
    simpa [hz] using matrixBilin_pos _ h₂ _ (hne (otherPole N) hp)

set_option maxHeartbeats 1000000 in
private noncomputable def sphereMetric (N : S₂.{u}) (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : ContDiff ℝ ∞ G) (hpos : ∀ z, (G z).PosDef)
    (hper : ∀ p, Function.Periodic (fun t ↦ G (t, p)) (2 * Real.pi)) :
    ProductMetric (S := S₂.{u}) where
  inner := sphereMetricInner N G
  symm p v w := by
    have hm : (sphereRawMatrix N G p).PosDef := hpos _
    rw [sphereMetricInner_apply, sphereMetricInner_apply, matrixBilin_symm _ hm.1,
      matrixBilin_symm _ isHermitian_one]
  pos := sphereMetricInner_pos N G hpos
  isVonNBounded p := positiveBilin_bounded (E := ProductModel)
    (sphereMetricInner N G p) (sphereMetricInner_pos N G hpos p)
  contMDiff := by
    letI (q : Circle × S₂.{u}) : ContinuousAdd (TangentSpace productModel q →L[ℝ] ℝ) :=
      (inferInstance : ContinuousAdd (ProductModel →L[ℝ] ℝ))
    apply ContMDiff.add_section (F := ProductModel →L[ℝ] ProductModel →L[ℝ] ℝ)
    · apply sphereTerm_smooth N
      · intro p hp i j
        exact (sphereWeight_smooth N).contMDiffAt.mul (sphereRawMatrix_smoothAt N G hG hper p hp i j)
      · intro t
        filter_upwards [sphereWeight_pole N t] with q hq
        simp [show sphereWeight N q = 0 from hq]
    · apply sphereTerm_smooth (otherPole N)
      · intro p _ i j
        exact (contMDiffAt_const.sub (sphereWeight_smooth N).contMDiffAt).mul
          (contMDiffAt_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j))
      · intro t
        filter_upwards [sphereWeight_otherPole N t] with q hq
        simp [show sphereWeight N q = 1 from hq]

private theorem sphereMetricInner_cylinder (N : S₂.{u})
    (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ)
    (hper : ∀ p, Function.Periodic (fun t ↦ G (t, p)) (2 * Real.pi))
    (z : CylinderModel) (hz : radiusSq z.2 ≤ 3) (v w : CylinderModel) :
    let D := mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z
    sphereMetricInner N G (sphereCylinder N z) (D v) (D w) = matrixBilin (G z) v w := by
  intro D
  have hq : spherePlane N (sphereCylinder N z).2 = z.2 := by
    change surfacePlane (sphereChart N ((sphereChart N).symm (surfacePlane.symm z.2))) = z.2
    rw [sphereChart_right_inv, surfacePlane.apply_symm_apply]
  have hp : (sphereCylinder N z).2 ≠ N := sphereChart_symm_ne N _
  have hc : sphereRawMatrix N G (sphereCylinder N z) = G z := by
    unfold sphereRawMatrix
    rw [hq]
    exact descendCircle_exp G hper z.1 z.2
  have h (v : CylinderModel) : sphereFrame N (sphereCylinder N z) (D v) = v :=
    DFunLike.congr_fun (sphereFrame_left N z) v
  rw [sphereMetricInner_apply, hc, sphereWeight_one N _ hp (by rw [hq]; exact hz)]
  simp only [h]
  ring


private noncomputable def cylinderMetricMatrix (g : ProductMetric (S := S₂.{u}))
    (N : S₂.{u}) (z : CylinderModel) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z
  fun i j ↦ g.inner (sphereCylinder N z) (D (cylinderFrame i)) (D (cylinderFrame j))

private noncomputable def cylinderFormCoeffs (β : OneForm (S := S₂.{u}))
    (N : S₂.{u}) (z : CylinderModel) : Fin 3 → ℝ :=
  let D := mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z
  fun i ↦ β (sphereCylinder N z) (D (cylinderFrame i))

private theorem cylinderMetricMatrix_posDef (g : ProductMetric (S := S₂.{u}))
    (N : S₂.{u}) (z : CylinderModel) : (cylinderMetricMatrix g N z).PosDef := by
  let D : CylinderModel →L[ℝ] ProductModel :=
    mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    change g.inner (sphereCylinder N z) (D (cylinderFrame j)) (D (cylinderFrame i)) =
      g.inner (sphereCylinder N z) (D (cylinderFrame i)) (D (cylinderFrame j))
    exact g.symm _ _ _
  · intro x hx
    let v := cylinderFrame.equivFun.symm x
    have hv : v ≠ 0 := by
      intro he
      exact hx (cylinderFrame.equivFun.symm.injective (he.trans (map_zero _).symm))
    obtain ⟨L, hL⟩ := sphereCylinder_invertible N z
    have hd : D v ≠ 0 := by
      intro he
      change mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z v = 0 at he
      rw [← hL] at he
      exact hv (L.injective (he.trans L.map_zero.symm))
    have he : D v = ∑ i, x i • D (cylinderFrame i) := by
      dsimp only [v]
      rw [Module.Basis.equivFun_symm_apply, map_sum]
      simp only [map_smul]
    let Q : ProductModel →L[ℝ] ProductModel →L[ℝ] ℝ := g.inner (sphereCylinder N z)
    have hpos : 0 < Q (D v) (D v) := g.pos (sphereCylinder N z) (D v) hd
    have hsymm (a b : ProductModel) : Q a b = Q b a := g.symm (sphereCylinder N z) a b
    suffices hq : dotProduct (star x) (cylinderMetricMatrix g N z *ᵥ x) =
        Q (D v) (D v) by
      rw [hq]
      exact hpos
    rw [he]
    simp only [dotProduct, Matrix.mulVec, Pi.star_def, star_trivial, cylinderMetricMatrix,
      map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change x i * (Q (D (cylinderFrame i)) (D (cylinderFrame j)) * x j) = _
    rw [hsymm (D (cylinderFrame j)) (D (cylinderFrame i))]
    ring

private theorem cylinder_transition (N : S₂.{u}) (p : Circle × S₂.{u}) (y : ProductModel)
    (hy : y ∈ (extChartAt productModel p).target) (z : CylinderModel)
    (hz : sphereCylinder N z = (extChartAt productModel p).symm y) :
    ∃ F : ProductModel → CylinderModel, F y = z ∧ ContDiffAt ℝ 2 F y ∧
      ∀ᶠ x in 𝓝 y, ∃ e : sphereCylinder N (F x) = (extChartAt productModel p).symm x,
        mfderiv 𝓘(ℝ, ProductModel) productModel (extChartAt productModel p).symm x =
          (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) (F x)).comp
            (fderiv ℝ F x) ∧ DifferentiableAt ℝ F x := by
  let Φ := (extChartAt productModel p).symm
  let F := cylinderCoords N z.1 ∘ Φ
  have hΦ (x : ProductModel) (hx : x ∈ (extChartAt productModel p).target) :
      ContMDiffAt 𝓘(ℝ, ProductModel) productModel ∞ Φ x :=
    (contMDiffOn_extChartAt_symm _ x hx).contMDiffAt (extChartAt_target_mem_nhds' hx)
  have hF₀ : F y = z := by
    change cylinderCoords N z.1 (Φ y) = z
    rw [← hz]
    exact (cylinderCoords_left N z).self_of_nhds
  let h (c : Circle) := (((c * (Circle.exp z.1)⁻¹ : Circle) : ℂ)).re
  have hh : Continuous h := Complex.continuous_re.comp
    (continuous_subtype_val.comp (continuous_id.mul continuous_const))
  have hh₀ : 0 < h (Φ y).1 := by
    rw [← hz]
    change 0 < (((Circle.exp z.1 * (Circle.exp z.1)⁻¹ : Circle) : ℂ)).re
    rw [mul_inv_cancel]
    norm_num
  have hN : (Φ y).2 ≠ N := by rw [← hz]; exact sphereChart_symm_ne N _
  have hΦ' := (hΦ y hy).continuousAt
  have hnear : ∀ᶠ x in 𝓝 y, (Φ x).2 ≠ N ∧ 0 < h (Φ x).1 := by
    have hmem : ∀ᶠ q : Circle × S₂.{u} in 𝓝 (Φ y), q.2 ≠ N :=
      continuous_snd.continuousAt.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hN)
    exact hΦ'.eventually (hmem.and
      (continuous_fst.continuousAt.eventually (continuousAt_const.eventually_lt hh.continuousAt hh₀)))
  have hRight (q : Circle × S₂.{u}) (hq : q.2 ≠ N) :
      sphereCylinder N (cylinderCoords N z.1 q) = q := by
    exact Prod.ext (circleAngle_rightInverse _ _) (by
      change (sphereChart N).symm (surfacePlane.symm (surfacePlane (sphereChart N q.2))) = q.2
      rw [surfacePlane.symm_apply_apply, sphereChart_left_inv N _ hq])
  have he : sphereCylinder N ∘ F =ᶠ[𝓝 y] Φ := hnear.mono fun x hx ↦ hRight _ hx.1
  have hF (x : ProductModel) (hx : x ∈ (extChartAt productModel p).target)
      (hN : (Φ x).2 ≠ N) (hx' : 0 < h (Φ x).1) :
      ContMDiffAt 𝓘(ℝ, ProductModel) 𝓘(ℝ, CylinderModel) ∞ F x := by
    apply ContMDiffAt.comp x _ (hΦ x hx)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (circleAngle_smoothAt_of_re_pos _ _ hx').prodMap (spherePlane_smoothAt _ _ hN)
  refine ⟨F, hF₀, ((hF y hy hN hh₀).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt, ?_⟩
  filter_upwards [he.eventuallyEq_nhds, hnear, extChartAt_target_mem_nhds' hy]
    with x hx ⟨hxN, hxh⟩ hxΦ
  have hd := (hF x hxΦ hxN hxh).mdifferentiableAt (by simp)
  refine ⟨hx.self_of_nhds, ?_, hd.differentiableAt⟩
  have hc := mfderiv_comp x ((sphereCylinder_smooth N).mdifferentiableAt (by simp)) hd
  rw [hx.mfderiv_eq, mfderiv_eq_fderiv] at hc
  exact hc

private theorem chartFlux_reindex (g : ProductMetric (S := S₂.{u}))
    (β : OneForm (S := S₂.{u})) (p : Circle × S₂.{u}) (x : ProductModel) (i : Fin 3) :
    let σ : Fin 3 ≃ CoordinateIndex := (finSumFinEquiv (m := 1) (n := 2)).symm
    let B := (metricMatrix g p x).submatrix σ σ
    let a := fun j ↦ formCoefficient β p (σ j) x
    (Real.sqrt B.det • (B⁻¹ *ᵥ a)) i = fluxCoefficient g β p (σ i) x := by
  dsimp only
  rw [Matrix.det_submatrix_equiv_self, Matrix.inv_submatrix_equiv]
  unfold fluxCoefficient
  congr 1

set_option maxHeartbeats 1500000 in
private theorem cylinder_divergence_to_charts (g : ProductMetric (S := S₂.{u}))
    (β : OneForm (S := S₂.{u})) (N : S₂.{u}) (p : Circle × S₂.{u}) (y : ProductModel)
    (hy : y ∈ (extChartAt productModel p).target) (z : CylinderModel)
    (hz : sphereCylinder N z = (extChartAt productModel p).symm y)
    (W : Fin 3 → CylinderModel → ℝ)
    (hW : ∀ᶠ x in 𝓝 z, Real.sqrt (cylinderMetricMatrix g N x).det •
      ((cylinderMetricMatrix g N x)⁻¹ *ᵥ cylinderFormCoeffs β N x) = fun i ↦ W i x)
    (hWd : ∀ i, DifferentiableAt ℝ (W i) z)
    (hdiv : ∑ i, fderiv ℝ (W i) z (cylinderFrame i) = 0) :
    ∑ i, fderiv ℝ (fluxCoefficient g β p i) y (coordinateBasis i) = 0 := by
  obtain ⟨F, hFz, hF, he⟩ := cylinder_transition N p y hy z hz
  let σ : Fin 3 ≃ CoordinateIndex := (finSumFinEquiv (m := 1) (n := 2)).symm
  let e := coordinateBasis.reindex σ.symm
  let d := cylinderFrame
  let J := jacobian3 e (fun i x ↦ d.coord i (F x))
  let G := cylinderMetricMatrix g N
  let a := cylinderFormCoeffs β N
  let B := fun x ↦ (J x)ᵀ * G (F x) * J x
  let A := fun x ↦ (J x)ᵀ *ᵥ a (F x)
  have hJ (x : ProductModel) (hx : DifferentiableAt ℝ F x) (i j : Fin 3) :
      J x i j = d.coord i (fderiv ℝ F x (e j)) := by
    exact DFunLike.congr_fun
      (((d.coord i).toContinuousLinearMap.hasFDerivAt.comp x hx.hasFDerivAt).fderiv) _
  have hinv : (J y).det ≠ 0 := by
    obtain ⟨L, hL⟩ := chartInverse_isInvertible p y hy
    obtain ⟨K, hK⟩ := sphereCylinder_invertible N (F y)
    obtain ⟨hq, hh, hd⟩ := he.self_of_nhds
    rw [← hL, ← hK] at hh
    let C : ProductModel ≃L[ℝ] CylinderModel := L.trans K.symm
    have hC : (C : ProductModel →L[ℝ] CylinderModel) = fderiv ℝ F y := by
      apply ContinuousLinearMap.ext
      intro v
      have hev := DFunLike.congr_fun hh v
      change K.symm (L v) = fderiv ℝ F y v
      exact (congrArg (fun a : TangentSpace productModel (sphereCylinder N (F y)) ↦
        K.symm a) hev).trans (K.symm_apply_apply _)
    have hmat : J y = LinearMap.toMatrix e d C.toLinearEquiv.toLinearMap := by
      ext i j
      rw [hJ y hd, LinearMap.toMatrix_apply]
      exact congrArg (d.coord i) (DFunLike.congr_fun hC.symm (e j))
    rw [hmat]
    apply Matrix.det_ne_zero_of_left_inverse
      (B := LinearMap.toMatrix d e C.symm.toLinearEquiv.toLinearMap)
    rw [← LinearMap.toMatrix_comp]
    simp
  have hcalc := divergence_pullback e d F G a hF
    (.of_forall fun x ↦ cylinderMetricMatrix_posDef g N (F x)) hinv W
    (hF.continuousAt.eventually (hFz.symm ▸ hW))
    (by simpa only [hFz] using hWd) (by simpa only [hFz] using hdiv)
  have hcoef (i : Fin 3) : fluxCoefficient g β p (σ i) =ᶠ[𝓝 y]
      (fun x ↦ (Real.sqrt (B x).det • ((B x)⁻¹ *ᵥ A x)) i) := by
    filter_upwards [he] with x ⟨hx, hD, hd⟩
    let D : CylinderModel →L[ℝ] ProductModel :=
      mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) (F x)
    have hvec (j : Fin 3) : coordinateVector p x (σ j) = ∑ k, J x k j • D (d k) := by
      have hb : e j = coordinateBasis (σ j) := by
        simp only [e, Module.Basis.reindex_apply, Equiv.symm_symm]
      unfold coordinateVector
      rw [← hb, hD]
      change D (fderiv ℝ F x (e j)) = _
      simp only [hJ x hd]
      conv_lhs => rw [← d.sum_repr (fderiv ℝ F x (e j))]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact D.map_smul _ _
    have hB : (metricMatrix g p x).submatrix σ σ = B x := by
      ext j k
      change g.inner ((extChartAt productModel p).symm x)
        (coordinateVector p x (σ j)) (coordinateVector p x (σ k)) = _
      rw [hvec, hvec, ← hx]
      let Q : ProductModel →L[ℝ] ProductModel →L[ℝ] ℝ := g.inner (sphereCylinder N (F x))
      change Q _ _ = _
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum, B, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro l _
      change J x m k * (J x l j * G (F x) l m) = (J x l j * G (F x) l m) * J x m k
      ring
    have hA : (fun j ↦ formCoefficient β p (σ j) x) = A x := by
      funext j
      unfold formCoefficient
      rw [hvec, ← hx]
      let Q : ProductModel →L[ℝ] ℝ := β (sphereCylinder N (F x))
      change Q _ = _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, A, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rfl
    rw [← chartFlux_reindex, hB, hA]
  change ∑ i, fderiv ℝ (fun x ↦ (Real.sqrt (B x).det • ((B x)⁻¹ *ᵥ A x)) i) y (e i) = 0 at hcalc
  rw [← σ.sum_comp (fun i ↦ fderiv ℝ (fluxCoefficient g β p i) y (coordinateBasis i))]
  rw [← hcalc]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hcoef i).fderiv_eq]
  have hb : e i = coordinateBasis (σ i) := by
    simp only [e, Module.Basis.reindex_apply, Equiv.symm_symm]
  rw [hb]


private def sphereExterior (N : S₂.{u}) (x : S₂.{u}) : Prop :=
  x = N ∨ 2 < radiusSq (spherePlane N x)

private theorem sphereExterior_nhds (N x : S₂.{u}) (hx : sphereExterior N x) :
    ∀ᶠ y in 𝓝 x, sphereExterior N y := by
  by_cases h : x = N
  · subst x
    let K := (sphereChart N).symm '' (surfacePlane.symm '' (Metric.closedBall 0 2 : Set (ℝ × ℝ)))
    have hK : IsCompact K := ((isCompact_closedBall _ _).image surfacePlane.symm.continuous).image
      (sphereChart_symm_smooth N).continuous
    have hn : N ∉ K := by
      rintro ⟨v, _, hv⟩
      exact sphereChart_symm_ne N v hv
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with q hq
    by_cases hqn : q = N
    · exact Or.inl hqn
    right
    by_contra! hs
    have hnorm : ‖spherePlane N q‖ ≤ 2 := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      unfold radiusSq at hs
      constructor <;> (apply abs_le.mpr; constructor <;> nlinarith)
    exact hq ⟨sphereChart N q, ⟨spherePlane N q,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm,
      surfacePlane.symm_apply_apply _⟩, sphereChart_left_inv N q hqn⟩
  · have he := continuousAt_const.eventually_lt (saddleRad_smooth.continuous.continuousAt.comp
        (spherePlane_smoothAt N x h).continuousAt) (hx.resolve_left h)
    exact he.mono (fun _ hy ↦ Or.inr hy)

private theorem sphereWeight_time (N : S₂.{u}) (c d : Circle) (x : S₂.{u}) :
    sphereWeight N (c, x) = sphereWeight N (d, x) := by rfl

private theorem sphereFrame_cylinder (N P : S₂.{u}) (z : CylinderModel) (v : CylinderModel) :
    sphereFrame N (sphereCylinder P z)
      (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder P) z v) =
    (v.1, mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (spherePlane N) (sphereCylinder P z).2
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ((sphereChart P).symm ∘ surfacePlane.symm) z.2 v.2)) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ((sphereChart P).symm ∘ surfacePlane.symm) z.2 :=
    ((sphereChart_symm_smooth P).comp surfacePlane.symm.contDiff.contMDiff).mdifferentiableAt (by simp)
  have he := mfderiv_prodMap ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (x := z.1) (by simp)) hd
  rw [show (sphereCylinder P) = Prod.map Circle.exp ((sphereChart P).symm ∘ surfacePlane.symm) from rfl, he]
  apply Prod.ext
  · change circleAngular (Circle.exp z.1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp z.1 v.1) = v.1
    rw [circleAngular_point z.1 _ rfl]
    exact DFunLike.congr_fun (circleExp_mfderiv_left_inv z.1) v.1
  · rfl

private theorem sphereMetricInner_exterior (N : S₂.{u})
    (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ)
    (hfar : ∀ z, 2 < radiusSq z.2 → G z = 1) (p : Circle × S₂.{u}) (hp : sphereExterior N p.2)
    (v w : TangentSpace productModel p) :
    sphereMetricInner N G p v w =
      sphereWeight N p * matrixBilin 1 (sphereFrame N p v) (sphereFrame N p w) +
      (1 - sphereWeight N p) * matrixBilin 1 (sphereFrame (otherPole N) p v)
        (sphereFrame (otherPole N) p w) := by
  rw [sphereMetricInner_apply]
  rcases hp with he | hs
  · have h : sphereWeight N p = 0 := by simp [sphereWeight, sphereExtend, he]
    simp only [h, zero_mul]
  · have h : sphereRawMatrix N G p = 1 := hfar _
      (show 2 < radiusSq (spherePlane N p.2) from hs)
    rw [h]

private theorem matrixBilin_one_angular (v : CylinderModel) :
    matrixBilin 1 v (1, 0) = v.1 := by
  rw [matrixBilin_apply]
  have h₀ : (1, (0 : ℝ × ℝ)) = cylinderFrame 0 := (cylinderFrame_eq 0).symm
  rw [h₀]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Matrix.one_apply]
  rw [Fin.sum_univ_three]
  norm_num [show (2 : Fin 3) ≠ 0 by decide]
  have hc := congrArg (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (cylinderFrame.sum_repr v)
  simpa [map_sum, map_smul, Fin.sum_univ_three, cylinderFrame_eq, cylinderBasis] using hc

private theorem globalSaddleForm_exterior_pullback (N P : S₂.{u}) (n : ℕ) (A r : ℝ)
    (hr : 0 < r) (hr' : 5 * r < 1) (z : CylinderModel) (hz : sphereExterior N (sphereCylinder P z).2) :
    (globalSaddleForm N n A r (sphereCylinder P z)).comp
      (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder P) z) =
      ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) := by
  let t := z.1
  let x := (sphereCylinder P z).2
  have ht : sphereCylinder P z = (Circle.exp t, x) := rfl
  have hF := localSaddlePrimitive_smoothAt N n A r t hr hr' x
  have hpert : globalSaddlePerturbation N n A r =ᶠ[𝓝 (Circle.exp t, x)] 0 := by
    filter_upwards [continuous_snd.continuousAt.eventually (sphereExterior_nhds N x hz)] with q hq
    by_cases h : q.2 = N
    · simp [globalSaddlePerturbation, sphereExtend, h]
    · obtain ⟨s, hs⟩ : ∃ s, Circle.exp s = q.1 := ⟨_, Circle.exp_arg q.1⟩
      rw [show q = (Circle.exp s, q.2) from Prod.ext hs.symm rfl,
        globalSaddlePerturbation_eq N n A r s _ h]
      exact saddlePerturbation_far n A r hr hr' _ (hq.resolve_left h)
  have hlocal : localSaddlePrimitive N n A r t ∘ sphereCylinder P =ᶠ[𝓝 z] Prod.fst := by
    filter_upwards [(sphereCylinder_smooth P).continuous.continuousAt.eventually (ht.symm ▸ hpert),
      continuous_fst.continuousAt.eventually (circleAngle_leftInverse_nhds t)] with q hq htq
    change circleAngle t (Circle.exp q.1) = q.1 at htq
    exact (congrArg (fun v : ℝ ↦ circleAngle t (Circle.exp q.1) + v) hq).trans
      (by simpa only [Pi.zero_apply, add_zero] using htq)
  have hc := mfderiv_comp z ((ht.symm ▸ hF).mdifferentiableAt (by simp))
    ((sphereCylinder_smooth P).mdifferentiableAt (by simp))
  rw [hlocal.mfderiv_eq, mfderiv_eq_fderiv] at hc
  have hf := (globalSaddleForm_local N n A r t hr hr' x).self_of_nhds.1
  rw [← ht] at hf
  rw [hf]
  exact hc.symm.trans (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).fderiv

private theorem cylinderMetricEntry_smooth (g : ProductMetric (S := S₂.{u})) (N : S₂.{u})
    (i j : Fin 3) : ContDiff ℝ ∞ (fun z ↦ cylinderMetricMatrix g N z i j) := by
  let D (z : CylinderModel) := mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z
  have hv (v : CylinderModel) : ContMDiff 𝓘(ℝ, CylinderModel) (productModel.tangent) ∞
      (fun z ↦ TotalSpace.mk' ProductModel (sphereCylinder N z) (D z v)) := by
    let V (y : CylinderModel) : TangentBundle 𝓘(ℝ, CylinderModel) CylinderModel := ⟨y, v⟩
    change ContMDiff 𝓘(ℝ, CylinderModel) productModel.tangent ∞
      (tangentMap 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) ∘ V)
    apply ((sphereCylinder_smooth N).contMDiff_tangentMap (m := ∞) (by simp)).comp
    intro z
    unfold V
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have hc (x : CylinderModel) :
        (trivializationAt CylinderModel (TangentSpace 𝓘(ℝ, CylinderModel)) z
          (TotalSpace.mk' CylinderModel x v)).2 = v :=
      congrArg Prod.snd (trivializationAt_model_space_apply
        (I := 𝓘(ℝ, CylinderModel)) (TotalSpace.mk' CylinderModel x v) z)
    exact (contMDiffAt_const (c := v)).congr_of_eventuallyEq (Filter.Eventually.of_forall hc)
  have h : ContMDiff 𝓘(ℝ, CylinderModel) (productModel.prod 𝓘(ℝ, ℝ)) ∞
      (fun z ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial (Circle × S₂.{u}) ℝ)
        (sphereCylinder N z) (cylinderMetricMatrix g N z i j)) := by
    exact ContMDiff.clm_bundle_apply₂ (F₁ := ProductModel) (F₂ := ProductModel)
      (F₃ := ℝ) (E₁ := TangentSpace productModel) (E₂ := TangentSpace productModel)
      (E₃ := Bundle.Trivial (Circle × S₂.{u}) ℝ)
      (b := sphereCylinder N) (ψ := fun z ↦ g.inner (sphereCylinder N z))
      (v := fun z ↦ D z (cylinderFrame i)) (w := fun z ↦ D z (cylinderFrame j))
      (g.contMDiff.comp (sphereCylinder_smooth N)) (hv (cylinderFrame i)) (hv (cylinderFrame j))
  apply ContMDiff.contDiff
  intro z
  have hz := h z
  rw [contMDiffAt_totalSpace] at hz
  exact hz.2

private theorem cylinderMetricMatrix_exterior
    (N P : S₂.{u}) (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ)
    (hG : ContDiff ℝ ∞ G) (hpos : ∀ z, (G z).PosDef)
    (hper : ∀ p, Function.Periodic (fun t ↦ G (t, p)) (2 * Real.pi))
    (hfar : ∀ z, 2 < radiusSq z.2 → G z = 1) (z : CylinderModel)
    (hz : sphereExterior N (sphereCylinder P z).2) :
    let M := cylinderMetricMatrix (sphereMetric N G hG hpos hper) P
    M z = M (0, z.2) ∧ M z *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
  intro M
  have hM (y : CylinderModel) (hy : sphereExterior N (sphereCylinder P y).2) (i j : Fin 3) :
      M y i j =
      sphereWeight N (sphereCylinder P y) * matrixBilin 1
        (sphereFrame N (sphereCylinder P y)
          (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder P) y (cylinderFrame i)))
        (sphereFrame N (sphereCylinder P y)
          (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder P) y (cylinderFrame j))) +
      (1 - sphereWeight N (sphereCylinder P y)) * matrixBilin 1
        (sphereFrame (otherPole N) (sphereCylinder P y)
          (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder P) y (cylinderFrame i)))
        (sphereFrame (otherPole N) (sphereCylinder P y)
          (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder P) y (cylinderFrame j))) :=
    sphereMetricInner_exterior N G hfar _ hy _ _
  constructor
  · ext i j
    rw [hM z hz, hM (0, z.2) hz]
    simp only [sphereFrame_cylinder]
    rfl
  · funext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h0 : (![1,0,0] : Fin 3 → ℝ) 0 = 1 := rfl
    have h1 : (![1,0,0] : Fin 3 → ℝ) 1 = 0 := rfl
    have h2 : (![1,0,0] : Fin 3 → ℝ) 2 = 0 := rfl
    simp only [h0, h1, h2, mul_one, mul_zero, add_zero]
    rw [hM z hz]
    have hf (Q : S₂.{u}) : sphereFrame Q (sphereCylinder P z)
        (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder P) z (cylinderFrame 0)) =
        (1, 0) := by
      rw [sphereFrame_cylinder, cylinderFrame_eq]
      simp only [cylinderBasis, Matrix.cons_val_zero]
      apply Prod.ext
      · rfl
      change ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (spherePlane Q) (sphereCylinder P z).2 :
        SurfaceModel →L[ℝ] (ℝ × ℝ))
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ((sphereChart P).symm ∘ surfacePlane.symm) z.2 :
          (ℝ × ℝ) →L[ℝ] SurfaceModel) 0)) = 0
      rw [(mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ((sphereChart P).symm ∘ surfacePlane.symm) z.2).map_zero]
      exact (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (spherePlane Q) (sphereCylinder P z).2).map_zero
    have hd (j : Fin 3) : (cylinderFrame j).1 = (![1,0,0] : Fin 3 → ℝ) j := by
      rw [cylinderFrame_eq]
      fin_cases j <;> rfl
    rw [hf N, hf (otherPole N), matrixBilin_one_angular, matrixBilin_one_angular]
    simp only [sphereFrame_cylinder, hd]
    ring

private theorem sphereExterior_divergence (N P : S₂.{u})
    (G : CylinderModel → Matrix (Fin 3) (Fin 3) ℝ) (hG : ContDiff ℝ ∞ G)
    (hpos : ∀ z, (G z).PosDef)
    (hper : ∀ p, Function.Periodic (fun t ↦ G (t, p)) (2 * Real.pi))
    (hfar : ∀ z, 2 < radiusSq z.2 → G z = 1) (n : ℕ) (A r : ℝ)
    (hr : 0 < r) (hr' : 5 * r < 1) (p : Circle × S₂.{u}) (y : ProductModel)
    (hy : y ∈ (extChartAt productModel p).target) (z : CylinderModel)
    (hz : sphereCylinder P z = (extChartAt productModel p).symm y)
    (he : sphereExterior N (sphereCylinder P z).2) :
    ∑ i, fderiv ℝ (fluxCoefficient (sphereMetric N G hG hpos hper) (globalSaddleForm N n A r)
      p i) y (coordinateBasis i) = 0 := by
  let g := sphereMetric N G hG hpos hper
  let β := globalSaddleForm N n A r
  let M := cylinderMetricMatrix g P
  let b : ℝ × ℝ → ℝ := fun u ↦ Real.sqrt (M (0, u)).det
  have hb : Differentiable ℝ b := by
    intro u
    have hpre : DifferentiableAt ℝ (fun u : ℝ × ℝ ↦ ((0 : ℝ), u)) u :=
      (differentiableAt_const (c := (0 : ℝ))).prodMk differentiableAt_id
    change DifferentiableAt ℝ (fun u ↦ Real.sqrt (M (0, u)).det) u
    apply DifferentiableAt.sqrt (f := fun u ↦ (M (0, u)).det) _
      (cylinderMetricMatrix_posDef g P (0, u)).det_pos.ne'
    have h (i j : Fin 3) : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ M (0, y) i j) u :=
      ((cylinderMetricEntry_smooth g P i j).differentiable (by simp) _).comp u hpre
    simp only [Matrix.det_fin_three]
    exact (((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))
      |>.sub (((h 0 1).mul (h 1 0)).mul (h 2 2))
      |>.add (((h 0 1).mul (h 1 2)).mul (h 2 0))
      |>.add (((h 0 2).mul (h 1 0)).mul (h 2 1))
      |>.sub (((h 0 2).mul (h 1 1)).mul (h 2 0))
  let W (i : Fin 3) (x : CylinderModel) := ![b x.2, 0, 0] i
  apply cylinder_divergence_to_charts g β P p y hy z hz W
  · have hc := (continuous_snd.comp (sphereCylinder_smooth P).continuous).continuousAt (x := z)
    filter_upwards [hc.eventually (sphereExterior_nhds N _ he)] with x hx
    obtain ⟨hMx, hcol⟩ := cylinderMetricMatrix_exterior N P G hG hpos hper hfar x hx
    have ha : cylinderFormCoeffs β P x = ![1, 0, 0] := by
      funext i
      have hi := DFunLike.congr_fun (globalSaddleForm_exterior_pullback N P n A r hr hr' x hx)
        (cylinderFrame i)
      change cylinderFormCoeffs β P x i = (cylinderFrame i).1 at hi
      rw [hi]
      fin_cases i <;> simp [cylinderFrame_eq, cylinderBasis]
    have hInv : (M x)⁻¹ *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
      conv_lhs => rw [← hcol]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (cylinderMetricMatrix_posDef g P x).det_pos.ne'),
        Matrix.one_mulVec]
    change Real.sqrt (M x).det • ((M x)⁻¹ *ᵥ _) = _
    have hMx' : M x = M (0, x.2) := hMx
    rw [ha, hInv, hMx']
    funext i
    fin_cases i <;> simp [W, b, smul_eq_mul]
  · intro i
    fin_cases i
    · exact (hb z.2).comp z differentiableAt_snd
    · exact differentiableAt_const (c := 0)
    · exact differentiableAt_const (c := 0)
  · rw [Fin.sum_univ_three]
    change fderiv ℝ (b ∘ Prod.snd) z (cylinderFrame 0) +
      fderiv ℝ (fun _ : CylinderModel ↦ (0 : ℝ)) z (cylinderFrame 1) +
      fderiv ℝ (fun _ : CylinderModel ↦ (0 : ℝ)) z (cylinderFrame 2) = 0
    rw [fderiv_comp z (hb _) differentiableAt_snd]
    simp [cylinderFrame_eq, cylinderBasis, fderiv_snd]


private theorem saddleCoeffs_eq (N : S₂.{u}) (n : ℕ) (A r : ℝ) (hr : 0 < r) (hr' : 5 * r < 1)
    (z : CylinderModel) :
    cylinderFormCoeffs (globalSaddleForm N n A r) N z = saddleCovector n A r z := by
  funext i
  have hi := DFunLike.congr_fun (globalSaddleForm_pullback N n A r hr hr' z) (cylinderFrame i)
  change globalSaddleForm N n A r (sphereCylinder N z)
    (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z (cylinderFrame i)) = _ at hi
  rw [cylinderFrame_eq] at hi
  change globalSaddleForm N n A r (sphereCylinder N z)
    (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z (cylinderFrame i)) =
    fderiv ℝ (saddlePotential n A r) z (cylinderBasis i)
  rw [cylinderFrame_eq]
  exact hi

set_option maxHeartbeats 1500000 in
private theorem sphere_metric_with_zero :
    ∃ (g : ProductMetric (S := S₂.{u})) (β : OneForm (S := S₂.{u})) (p : Circle × S₂.{u}),
      IsHarmonic g β ∧ β p = 0 ∧ β ≠ 0 := by
  obtain ⟨n, A, r, G, hn, hr, hr', hG, hpos, hper, hflux, hfar, hzero⟩ := saddleCylinderMetric
  let N : S₂.{u} := ⟨⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere]⟩⟩
  let g := sphereMetric N G hG hpos hper
  let β := globalSaddleForm N n A r
  let z₀ : CylinderModel := (Real.pi / (3 * n), 0)
  let z₁ : CylinderModel := (0, 2, 0)
  refine ⟨g, β, sphereCylinder N z₀, ?_, ?_, ?_⟩
  · have hc := globalSaddleForm_smooth_closed N n A r hr hr'
    refine ⟨hc.1, fun p y hy ↦ ⟨hc.2 p y hy, ?_⟩⟩
    let q := (extChartAt productModel p).symm y
    by_cases hq : q.2 = N
    · have hP : q.2 ≠ otherPole N := by rw [hq]; exact (otherPole_ne N).symm
      let z := cylinderCoords (otherPole N) (Complex.arg (q.1 : ℂ)) q
      have hz : sphereCylinder (otherPole N) z = q := sphereCylinder_surjAt _ _ hP
      apply sphereExterior_divergence N (otherPole N) G hG hpos hper (fun z hz ↦ (hfar z hz).1)
        n A r hr hr' p y hy z hz
      rw [hz]
      exact Or.inl hq
    · let z := cylinderCoords N (Complex.arg (q.1 : ℂ)) q
      have hz : sphereCylinder N z = q := sphereCylinder_surjAt N q hq
      by_cases ho : sphereExterior N q.2
      · apply sphereExterior_divergence N N G hG hpos hper (fun z hz ↦ (hfar z hz).1)
          n A r hr hr' p y hy z hz
        rwa [hz]
      · have hs : radiusSq z.2 ≤ 2 := le_of_not_gt (fun hh ↦ ho (Or.inr hh))
        let W (i : Fin 3) (z : CylinderModel) := saddleVector n A r z i
        apply cylinder_divergence_to_charts g β N p y hy z hz W
        · have hcont : Continuous (fun x : CylinderModel ↦ radiusSq x.2) :=
            saddleRad_smooth.continuous.comp continuous_snd
          filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const (by linarith : radiusSq z.2 < 3)]
            with x hx
          have he : cylinderMetricMatrix g N x = G x := by
            ext i j
            exact (sphereMetricInner_cylinder N G hper x (le_of_lt hx)
              (cylinderFrame i) (cylinderFrame j)).trans (matrixBilin_basis _ i j)
          rw [he, saddleCoeffs_eq N n A r hr hr' x]
          exact hflux x
        · intro i
          have hw : ContDiff ℝ ∞ (W i) :=
            (contDiff_apply ℝ ℝ i).comp (saddleVector_smooth n A r hr (by linarith))
          exact hw.differentiable (by simp) z
        · simpa only [W, cylinderFrame_eq] using saddleVector_divergence n A r hr (by linarith) z
  · obtain ⟨D, hD⟩ := sphereCylinder_invertible N z₀
    have hf : (β (sphereCylinder N z₀)).comp
        (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z₀) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      have h (i : Fin 3) : β (sphereCylinder N z₀)
          (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z₀ (cylinderFrame i)) = 0 :=
        congr_fun ((saddleCoeffs_eq N n A r hr hr' z₀).trans hzero) i
      let L : CylinderModel →L[ℝ] ℝ := (β (sphereCylinder N z₀)).comp
        (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z₀)
      change L v = 0
      conv_lhs => rw [← cylinderFrame.sum_repr v]
      rw [map_sum]
      simp only [map_smul, show ∀ i, L (cylinderFrame i) = 0 from h, smul_zero, Finset.sum_const_zero]
    rw [← hD] at hf
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := D.surjective v
    exact DFunLike.congr_fun hf w
  · intro he
    have hz := (saddleCoeffs_eq N n A r hr hr' z₁).trans (hfar z₁ (by norm_num [z₁, radiusSq])).2
    have hc := congr_fun hz 0
    change cylinderFormCoeffs β N z₁ 0 = _ at hc
    rw [he] at hc
    norm_num [cylinderFormCoeffs] at hc

private theorem euclidean_primitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (e : Module.Basis ι ℝ E) (form : E → E →L[ℝ] ℝ)
    (hform : ContDiff ℝ ∞ form) (s : Set E) (hs : Convex ℝ s) (ho : IsOpen s)
    (hc : ∀ p ∈ s, ∀ i j, fderiv ℝ form p (e i) (e j) = fderiv ℝ form p (e j) (e i)) :
    ∃ f, ∀ p ∈ s, HasFDerivAt f (form p) p := by
  apply hs.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (hform.differentiable (by simp)).differentiableOn
  intro p hp x y
  let D := fderiv ℝ form p
  have h : D.toLinearMap = D.flip.toLinearMap := by
    apply e.ext
    intro i
    change D (e i) = D.flip (e i)
    have hinner : (D (e i)).toLinearMap = (D.flip (e i)).toLinearMap :=
      e.ext (fun j ↦ hc p hp i j)
    exact ContinuousLinearMap.ext fun y ↦ DFunLike.congr_fun hinner y
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfaceModel S]
  [IsManifold (𝓡 2) ∞ S]

private noncomputable def chartCovector (α : OneForm (S := S)) (p : Circle × S)
    (y : ProductModel) : ProductModel →L[ℝ] ℝ :=
  (α ((extChartAt productModel p).symm y)).comp
    (mfderiv 𝓘(ℝ, ProductModel) productModel (extChartAt productModel p).symm y)

private theorem chartCovector_smoothAt (α : OneForm (S := S)) (hα : IsSmooth α)
    (p : Circle × S) (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) :
    ContDiffAt ℝ ∞ (chartCovector α p) y := by
  let X := Circle × S
  let T : X → Type := TangentSpace productModel
  let H (q : X) := T q →L[ℝ] Bundle.Trivial X ℝ q
  let L := ProductModel →L[ℝ] ℝ
  let Φ := (extChartAt productModel p).symm
  let A (q : X) : TotalSpace L H := ⟨q, α q⟩
  let e := trivializationAt L H p
  have hΦ : ContMDiffAt 𝓘(ℝ, ProductModel) productModel ∞ Φ y :=
    (contMDiffOn_extChartAt_symm _ y hy).contMDiffAt (extChartAt_target_mem_nhds' hy)
  have hsrc (z : ProductModel) (hz : z ∈ (extChartAt productModel p).target) :
      Φ z ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) SurfaceModel) p).source := by
    exact (extChartAt_source productModel p) ▸ (extChartAt productModel p).map_target hz
  have hA : ContMDiffAt 𝓘(ℝ, ProductModel) (productModel.prod 𝓘(ℝ, L)) ∞ (A ∘ Φ) y :=
    (hα (Φ y)).comp y hΦ
  have hmem : A (Φ y) ∈ e.source := by
    change _ ∈ (trivializationAt L H p).source
    rw [hom_trivializationAt_source]
    exact ⟨hsrc y hy, by simp⟩
  have hmem' : (A ∘ Φ) y ∈ e.source := hmem
  have htr : ContMDiffAt 𝓘(ℝ, ProductModel) 𝓘(ℝ, L) ∞
      (fun z ↦ (e ((A ∘ Φ) z)).2) y := ((e.contMDiffAt_iff hmem').mp hA).2
  apply htr.contDiffAt.congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds' hy] with z hz
  symm
  change (e (A (Φ z))).2 = chartCovector α p z
  rw [show (e (A (Φ z))).2 =
      ContinuousLinearMap.inCoordinates ProductModel T ℝ (Bundle.Trivial X ℝ)
        p (Φ z) p (Φ z) (α (Φ z)) from congrArg Prod.snd (hom_trivializationAt_apply (RingHom.id ℝ) p (A (Φ z)))]
  unfold ContinuousLinearMap.inCoordinates chartCovector
  change (Bundle.Trivial.trivialization X ℝ).continuousLinearMapAt ℝ (Φ z) ∘SL _ = _
  erw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    TangentBundle.symmL_trivializationAt (hsrc z hz), productModel.range_eq_univ,
    mfderivWithin_univ, (extChartAt productModel p).right_inv hz]

private theorem chartCovector_primitive (α : OneForm (S := S)) (hα : IsSmooth α)
    (hc : ∀ (p : Circle × S) y, y ∈ (extChartAt productModel p).target → ∀ i j,
      fderiv ℝ (formCoefficient α p j) y (coordinateBasis i) =
        fderiv ℝ (formCoefficient α p i) y (coordinateBasis j))
    (p : Circle × S) (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) :
    ∃ f : ProductModel → ℝ, ContDiffAt ℝ 2 f y ∧
      ∀ᶠ z in 𝓝 y, HasFDerivAt f (chartCovector α p z) z := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds' hy)
  let U := Metric.ball y r
  let A := chartCovector α p
  have hA : ContDiffOn ℝ ∞ A U :=
    fun z hz ↦ (chartCovector_smoothAt α hα p z (hball hz)).contDiffWithinAt
  have hsym (z : ProductModel) (hz : z ∈ U) (v w : ProductModel) :
      fderiv ℝ A z v w = fderiv ℝ A z w v := by
    let D := fderiv ℝ A z
    have h (i j : CoordinateIndex) : D (coordinateBasis i) (coordinateBasis j) =
        D (coordinateBasis j) (coordinateBasis i) := by
      have hd : DifferentiableAt ℝ A z :=
        (chartCovector_smoothAt α hα p z (hball hz)).differentiableAt (by simp)
      have hE (k : CoordinateIndex) :
          fderiv ℝ (formCoefficient α p k) z =
          (fderiv ℝ A z).flip (coordinateBasis k) := by
        change fderiv ℝ (fun x ↦ A x (coordinateBasis k)) z = _
        rw [fderiv_clm_apply hd (differentiableAt_const _)]
        simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add]
      simpa only [hE, ContinuousLinearMap.flip_apply] using hc p z (hball hz) i j
    have hD : D.toLinearMap = D.flip.toLinearMap := coordinateBasis.ext fun i ↦ by
      apply ContinuousLinearMap.ext
      intro x
      exact DFunLike.congr_fun (coordinateBasis.ext (fun j ↦ h i j) :
        (D (coordinateBasis i)).toLinearMap = (D.flip (coordinateBasis i)).toLinearMap) x
    exact DFunLike.congr_fun (DFunLike.congr_fun hD v) w
  obtain ⟨f, hf⟩ := (convex_ball y r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (hA.differentiableOn (by simp)) hsym
  have hfd : DifferentiableOn ℝ f U := fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt
  have hf' : ContDiffOn ℝ 2 f U := by
    have h₁ : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
      (hA.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).congr fun z hz ↦ (hf z hz).fderiv
    have h₂ := (contDiffOn_succ_iff_fderiv_of_isOpen (f := f) Metric.isOpen_ball (n := 1)).mpr
      ⟨hfd, by simp, h₁⟩
    convert h₂ using 1 <;> norm_num
  have hn : U ∈ 𝓝 y := Metric.ball_mem_nhds _ hr
  exact ⟨f, (hf' y (Metric.mem_ball_self hr)).contDiffAt hn,
    (show ∀ᶠ z in 𝓝 y, z ∈ U from hn).mono hf⟩

end

private noncomputable def cylinderCovector (α : OneForm (S := S₂.{u})) (N : S₂.{u})
    (z : CylinderModel) : CylinderModel →L[ℝ] ℝ :=
  (α (sphereCylinder N z)).comp (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder N) z)

private theorem cylinderCovector_chart (α : OneForm (S := S₂.{u})) (N : S₂.{u})
    (z : CylinderModel) :
    let p := sphereCylinder N z
    let K := extChartAt productModel p ∘ sphereCylinder N
    ContDiffAt ℝ ∞ K z ∧
      cylinderCovector α N =ᶠ[𝓝 z]
        (fun w ↦ (chartCovector α p (K w)).comp (fderiv ℝ K w)) := by
  let p := sphereCylinder N z
  let e := extChartAt productModel p
  let K := e ∘ sphereCylinder N
  have hs : p ∈ e.source := mem_extChartAt_source _
  have hN : ∀ᶠ w in 𝓝 z, sphereCylinder N w ∈ e.source :=
    (sphereCylinder_smooth N).continuous.continuousAt.eventually
      (extChartAt_source_mem_nhds (I := productModel) p)
  have hK (w : CylinderModel) (hw : sphereCylinder N w ∈ e.source) :
      ContMDiffAt 𝓘(ℝ, CylinderModel) 𝓘(ℝ, ProductModel) ∞ K w := by
    have hm : ContMDiffOn productModel 𝓘(ℝ, ProductModel) ∞ e e.source := by
      change ContMDiffOn productModel 𝓘(ℝ, ProductModel) ∞ (extChartAt productModel p)
        (extChartAt productModel p).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact ((hm _ hw).contMDiffAt (extChartAt_source_mem_nhds' hw)).comp w (sphereCylinder_smooth N w)
  refine ⟨(hK z hs).contDiffAt, ?_⟩
  have he : e.symm ∘ K =ᶠ[𝓝 z] sphereCylinder N := hN.mono fun w hw ↦ e.left_inv hw
  filter_upwards [hN, he.eventuallyEq_nhds] with w hw hew
  have ht := e.map_source hw
  have hd := (mdifferentiableOn_extChartAt_symm (K w) ht).mdifferentiableAt
    (extChartAt_target_mem_nhds' ht)
  have hc := mfderiv_comp w hd ((hK w hw).mdifferentiableAt (by simp))
  rw [hew.mfderiv_eq, mfderiv_eq_fderiv] at hc
  unfold cylinderCovector chartCovector
  rw [show e.symm (K w) = sphereCylinder N w from e.left_inv hw]
  rw [hc]
  rfl

private theorem cylinder_primitive (g : ProductMetric (S := S₂.{u}))
    (α : OneForm (S := S₂.{u})) (hα : IsHarmonic g α) (N : S₂.{u}) :
    ∃ f : CylinderModel → ℝ, ContDiff ℝ ∞ f ∧
      ∀ z, HasFDerivAt f (cylinderCovector α N z) z := by
  let A := cylinderCovector α N
  have hA : ContDiff ℝ ∞ A := by
    rw [contDiff_iff_contDiffAt]
    intro z
    obtain ⟨hK, he⟩ := cylinderCovector_chart α N z
    have hT := (extChartAt productModel (sphereCylinder N z)).map_source
      (mem_extChartAt_source (I := productModel) (sphereCylinder N z))
    let p := sphereCylinder N z
    let K := extChartAt productModel p ∘ sphereCylinder N
    have hC : ContDiffAt ℝ ∞ (chartCovector α p ∘ K) z :=
      (chartCovector_smoothAt α hα.1 p (K z) hT).comp z hK
    exact (hC.clm_comp (hK.fderiv_right (by simp))).congr_of_eventuallyEq he
  obtain ⟨f, hf⟩ := euclidean_primitive cylinderFrame A hA univ convex_univ isOpen_univ (by
    intro z _ i j
    let p := sphereCylinder N z
    let K := extChartAt productModel p ∘ sphereCylinder N
    have ht := (extChartAt productModel p).map_source (mem_extChartAt_source (I := productModel) p)
    obtain ⟨v, hv, hD⟩ := chartCovector_primitive α hα.1 (fun p y hy ↦ (hα.2 p y hy).1) p (K z) ht
    obtain ⟨hK, he⟩ := cylinderCovector_chart α N z
    have hd : A =ᶠ[𝓝 z] fderiv ℝ (v ∘ K) := by
      filter_upwards [he, hK.continuousAt.eventually hD,
        ((hK.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
          (fun _ h ↦ h.differentiableAt one_ne_zero)]
        with w hw hwD hwK
      exact hw.trans (hwD.comp w hwK.hasFDerivAt).fderiv.symm
    rw [hd.fderiv_eq]
    exact ((hv.comp z (hK.of_le (show (2 : ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top))).isSymmSndFDerivAt (by simp [minSmoothness])).eq _ _)
  have hf' (z : CylinderModel) := hf z (mem_univ z)
  refine ⟨f, ?_, hf'⟩
  rw [contDiff_infty_iff_fderiv]
  exact ⟨fun z ↦ (hf' z).differentiableAt, by simpa only [(funext fun z ↦ (hf' z).fderiv)] using hA⟩

private theorem cylinder_derivative_comp (α : OneForm (S := S₂.{u}))
    (N P : S₂.{u}) (f : CylinderModel → ℝ)
    (hf : ∀ z, HasFDerivAt f (cylinderCovector α P z) z)
    (K : CylinderModel → CylinderModel) (z : CylinderModel)
    (hK : DifferentiableAt ℝ K z)
    (he : sphereCylinder P ∘ K =ᶠ[𝓝 z] sphereCylinder N) :
    HasFDerivAt (f ∘ K) (cylinderCovector α N z) z := by
  have h := (hf (K z)).comp z hK.hasFDerivAt
  have hcomp := mfderiv_comp z ((sphereCylinder_smooth P).mdifferentiableAt (by simp))
    hK.mdifferentiableAt
  rw [he.mfderiv_eq, mfderiv_eq_fderiv] at hcomp
  have hp : sphereCylinder P (K z) = sphereCylinder N z := he.self_of_nhds
  have hE : (cylinderCovector α P (K z)).comp (fderiv ℝ K z) = cylinderCovector α N z := by
    unfold cylinderCovector
    rw [← hp, hcomp]
    rfl
  rw [hE] at h
  exact h

private theorem cylinder_primitive_period (α : OneForm (S := S₂.{u}))
    (N : S₂.{u}) (f : CylinderModel → ℝ)
    (hf : ∀ z, HasFDerivAt f (cylinderCovector α N z) z) :
    ∃ k : ℝ, ∀ t x, f (t + 2 * Real.pi, x) = f (t, x) + k := by
  let K : CylinderModel → CylinderModel := fun z ↦ z + (2 * Real.pi, 0)
  have hK (z : CylinderModel) : DifferentiableAt ℝ K z := differentiableAt_id.add_const _
  have he : sphereCylinder N ∘ K = sphereCylinder N := by
    funext z
    apply Prod.ext
    · exact Circle.periodic_exp z.1
    · change (sphereChart N).symm (surfacePlane.symm (z.2 + 0)) = _
      rw [add_zero]
      rfl
  let D : CylinderModel → ℝ := fun z ↦ f (K z) - f z
  have hD (z : CylinderModel) : HasFDerivAt (𝕜 := ℝ) D 0 z := by
    have hd := (cylinder_derivative_comp α N N f hf K z (hK z)
        (Filter.Eventually.of_forall (congrFun he))).sub (hf z)
    rw [sub_self] at hd
    exact hd
  refine ⟨D 0, fun t x ↦ ?_⟩
  have hdiff : Differentiable ℝ D := fun z ↦ (hD z).differentiableAt
  have hz (z : CylinderModel) : fderiv ℝ D z = 0 := (hD z).fderiv
  have hc := is_const_of_fderiv_eq_zero hdiff hz (0 : CylinderModel) (t, x)
  have hd : D (t, x) = D 0 := hc.symm
  change f (t + 2 * Real.pi, x + 0) - f (t, x) = D 0 at hd
  rw [add_zero] at hd
  linarith

private noncomputable def liftSphereCoords (N : S₂.{u}) (q : ℝ × S₂.{u}) : CylinderModel :=
  (q.1, spherePlane N q.2)

set_option maxHeartbeats 1000000 in
private theorem cylinder_primitives_glue (α : OneForm (S := S₂.{u})) (N : S₂.{u})
    (f v : CylinderModel → ℝ)
    (hf : ∀ z, HasFDerivAt f (cylinderCovector α N z) z)
    (hv : ∀ z, HasFDerivAt v (cylinderCovector α (otherPole N) z) z) :
    ∃ a : ℝ, ∀ t x, x ≠ N → x ≠ otherPole N →
      f (t, spherePlane N x) = v (t, spherePlane (otherPole N) x) + a := by
  let P := otherPole N
  let Φ := (sphereChart N).symm ∘ surfacePlane.symm
  let K : CylinderModel → CylinderModel := Prod.map id (spherePlane P ∘ Φ)
  let U : Set CylinderModel := univ ×ˢ ({0}ᶜ : Set (ℝ × ℝ))
  have hU : IsOpen U := isOpen_univ.prod isClosed_singleton.isOpen_compl
  have hRank : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_prod, Module.finrank_self]
    norm_num
  have hconn : IsPreconnected U := isPreconnected_univ.prod
    (isPathConnected_compl_singleton_of_one_lt_rank hRank 0).isConnected.isPreconnected
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ :=
    (sphereChart_symm_smooth N).comp surfacePlane.symm.contDiff.contMDiff
  have he (z : CylinderModel) (hz : z ∈ U) : Φ z.2 ≠ P := by
    intro h
    have hc := congrArg (spherePlane N) h
    change surfacePlane (sphereChart N ((sphereChart N).symm (surfacePlane.symm z.2))) =
      spherePlane N (otherPole N) at hc
    rw [sphereChart_right_inv, surfacePlane.apply_symm_apply, spherePlane_otherPole] at hc
    exact hz.2 hc
  have hK (z : CylinderModel) (hz : z ∈ U) : DifferentiableAt ℝ K z := by
    have hd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (spherePlane P ∘ Φ) z.2 :=
      (spherePlane_smoothAt P _ (he z hz)).comp z.2 (hΦ z.2)
    exact DifferentiableAt.prodMap z (show DifferentiableAt ℝ id z.1 from differentiableAt_id)
      (hd.contDiffAt.differentiableAt (by simp))
  have hcomp (z : CylinderModel) (hz : z ∈ U) :
      sphereCylinder P (K z) = sphereCylinder N z := by
    apply Prod.ext
    · rfl
    change (sphereChart P).symm (surfacePlane.symm (surfacePlane (sphereChart P (Φ z.2)))) =
      Φ z.2
    rw [surfacePlane.symm_apply_apply, sphereChart_left_inv P _ (he z hz)]
  let D : CylinderModel → ℝ := fun z ↦ f z - v (K z)
  have hD (z : CylinderModel) (hz : z ∈ U) : HasFDerivAt (𝕜 := ℝ) D 0 z := by
    have hE : sphereCylinder P ∘ K =ᶠ[𝓝 z] sphereCylinder N :=
      (show ∀ᶠ w in 𝓝 z, w ∈ U from hU.mem_nhds hz).mono hcomp
    have hd := (hf z).sub (cylinder_derivative_comp α N P v hv K z (hK z hz) hE)
    rw [sub_self] at hd
    exact hd
  obtain ⟨a, ha⟩ := hU.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := D) hconn
    (fun z hz ↦ (hD z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hD z hz).fderiv)
  refine ⟨a, fun t x hx hxP ↦ ?_⟩
  have hleft : Φ (spherePlane N x) = x := by
    change (sphereChart N).symm (surfacePlane.symm (surfacePlane (sphereChart N x))) = x
    rw [surfacePlane.symm_apply_apply, sphereChart_left_inv N _ hx]
  have hmem : (t, spherePlane N x) ∈ U := by
    refine ⟨mem_univ _, ?_⟩
    intro h
    rw [mem_singleton_iff, ← spherePlane_otherPole N] at h
    have hx₀ : spherePlane N x = spherePlane N P := h
    have hright : Φ (spherePlane N P) = P := by
      change (sphereChart N).symm (surfacePlane.symm (surfacePlane (sphereChart N P))) = P
      rw [surfacePlane.symm_apply_apply, sphereChart_left_inv N _ (otherPole_ne N)]
    exact hxP (hleft.symm.trans ((congrArg Φ hx₀).trans hright))
  have h := ha (t, spherePlane N x) hmem
  change f (t, spherePlane N x) - v (t, spherePlane P (Φ (spherePlane N x))) = a at h
  rw [hleft] at h
  linarith

private theorem sphere_lift_primitive (g : ProductMetric (S := S₂.{u}))
    (α : OneForm (S := S₂.{u})) (hα : IsHarmonic g α) (N : S₂.{u}) :
    ∃ (F : ℝ × S₂.{u} → ℝ) (k : ℝ) (f v : CylinderModel → ℝ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ v ∧
      (∀ z, HasFDerivAt f (cylinderCovector α N z) z) ∧
      (∀ z, HasFDerivAt v (cylinderCovector α (otherPole N) z) z) ∧
      (∀ q, q.2 ≠ N → F q = f (liftSphereCoords N q)) ∧
      (∀ q, q.2 ≠ otherPole N → F q = v (liftSphereCoords (otherPole N) q)) ∧
      ∀ t x, F (t + 2 * Real.pi, x) = F (t, x) + k := by
  classical
  let P := otherPole N
  obtain ⟨f, hs, hf⟩ := cylinder_primitive g α hα N
  obtain ⟨v, ht, hv⟩ := cylinder_primitive g α hα P
  obtain ⟨a, ha⟩ := cylinder_primitives_glue α N f v hf hv
  let V : CylinderModel → ℝ := fun z ↦ v z + a
  let F (q : ℝ × S₂.{u}) := if q.2 = N then V (liftSphereCoords P q) else f (liftSphereCoords N q)
  have hF (q : ℝ × S₂.{u}) (hq : q.2 ≠ N) : F q = f (liftSphereCoords N q) :=
    if_neg hq
  have hV (q : ℝ × S₂.{u}) (hq : q.2 ≠ P) : F q = V (liftSphereCoords P q) := by
    by_cases h : q.2 = N
    · exact if_pos h
    · exact (hF q h).trans (ha q.1 q.2 h hq)
  have hDV (z : CylinderModel) : HasFDerivAt V (cylinderCovector α P z) z := (hv z).add_const _
  obtain ⟨k, hk⟩ := cylinder_primitive_period α N f hf
  obtain ⟨l, hl⟩ := cylinder_primitive_period α P V hDV
  let x := (sphereChart N).symm (surfacePlane.symm (1, 0))
  have hx : x ≠ N := sphereChart_symm_ne _ _
  have hxP : x ≠ P := by
    intro h
    have he := congrArg (spherePlane N) h
    change surfacePlane (sphereChart N ((sphereChart N).symm (surfacePlane.symm (1, 0)))) =
      spherePlane N (otherPole N) at he
    rw [sphereChart_right_inv, surfacePlane.apply_symm_apply, spherePlane_otherPole] at he
    exact one_ne_zero (congrArg Prod.fst he)
  have hkl : k = l := by
    have h₁ : F (0 + 2 * Real.pi, x) = F (0, x) + k := by
      rw [hF _ hx, hF _ hx]
      exact hk 0 _
    have h₂ : F (0 + 2 * Real.pi, x) = F (0, x) + l := by
      rw [hV _ hxP, hV _ hxP]
      exact hl 0 _
    linarith
  refine ⟨F, k, f, V, hs, ht.add contDiff_const, hf, hDV, hF, hV, fun t x ↦ ?_⟩
  by_cases h : x = N
  · have h' : x ≠ P := h ▸ (otherPole_ne N).symm
    rw [hV _ h', hV _ h', hkl]
    exact hl t _
  · rw [hF _ h, hF _ h]
    exact hk t _

private theorem descend_primitive (g : ProductMetric (S := S₂.{u}))
    (α β : OneForm (S := S₂.{u})) (hα : IsHarmonic g α) (hβ : IsHarmonic g β)
    (N : S₂.{u}) :
    ∃ k l : ℝ, ∀ a b : ℝ, a * k - b * l = 0 →
      ∃ u : Circle × S₂.{u} → ℝ, ContMDiff productModel 𝓘(ℝ, ℝ) ∞ u ∧
        ∀ p, a • α p - b • β p = mfderiv productModel 𝓘(ℝ, ℝ) u p := by
  obtain ⟨F, k, f, v, hfs, hvs, hf, hv, hF, hV, hper⟩ := sphere_lift_primitive g α hα N
  obtain ⟨G, l, j, w, hjs, hws, hj, hw, hG, hW, hper'⟩ := sphere_lift_primitive g β hβ N
  refine ⟨k, l, fun a b hab ↦ ?_⟩
  let H (q : ℝ × S₂.{u}) := a * F q - b * G q
  have hP (x : S₂.{u}) : Function.Periodic (fun t ↦ H (t, x)) (2 * Real.pi) := by
    intro t
    dsimp only [H]
    rw [hper, hper']
    linarith
  let u := descendCircle H
  have hlocal (Q : S₂.{u}) (t : ℝ) (p : Circle × S₂.{u}) :
      u p = H (circleAngle t p.1, p.2) := descendCircle_angle H hP t p
  have hsmoothAt (Q : S₂.{u}) (f₁ f₂ : CylinderModel → ℝ)
      (hs₁ : ContDiff ℝ ∞ f₁) (hs₂ : ContDiff ℝ ∞ f₂)
      (h₁ : ∀ q : ℝ × S₂.{u}, q.2 ≠ Q → F q = f₁ (liftSphereCoords Q q))
      (h₂ : ∀ q : ℝ × S₂.{u}, q.2 ≠ Q → G q = f₂ (liftSphereCoords Q q))
      (p : Circle × S₂.{u}) (hp : p.2 ≠ Q) :
      ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ u p := by
    let t := Complex.arg (p.1 : ℂ)
    have ht : (Circle.exp t, p.2) = p := Prod.ext (Circle.exp_arg p.1) rfl
    have hC := cylinderCoords_smoothAt Q p.2 hp t
    rw [ht] at hC
    have hfg : ContDiff ℝ ∞ (fun z ↦ a * f₁ z - b * f₂ z) :=
      (contDiff_const.mul hs₁).sub (contDiff_const.mul hs₂)
    apply (hfg.contMDiff.contMDiffAt.comp p hC).congr_of_eventuallyEq
    have hn : ∀ᶠ q : Circle × S₂.{u} in 𝓝 p, q.2 ≠ Q :=
      continuous_snd.continuousAt.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hp)
    filter_upwards [hn] with q hq
    rw [hlocal Q t q]
    symm
    change a * f₁ (cylinderCoords Q t q) - b * f₂ (cylinderCoords Q t q) =
      a * F (circleAngle t q.1, q.2) - b * G (circleAngle t q.1, q.2)
    rw [h₁ _ hq, h₂ _ hq]
    rfl
  have hu : ContMDiff productModel 𝓘(ℝ, ℝ) ∞ u := by
    intro p
    by_cases hp : p.2 = N
    · exact hsmoothAt (otherPole N) v w hvs hws hV hW p (hp ▸ (otherPole_ne N).symm)
    · exact hsmoothAt N f j hfs hjs hF hG p hp
  refine ⟨u, hu, fun p ↦ ?_⟩
  have hcalc (Q : S₂.{u}) (f₁ f₂ : CylinderModel → ℝ)
      (hD₁ : ∀ z, HasFDerivAt f₁ (cylinderCovector α Q z) z)
      (hD₂ : ∀ z, HasFDerivAt f₂ (cylinderCovector β Q z) z)
      (h₁ : ∀ q : ℝ × S₂.{u}, q.2 ≠ Q → F q = f₁ (liftSphereCoords Q q))
      (h₂ : ∀ q : ℝ × S₂.{u}, q.2 ≠ Q → G q = f₂ (liftSphereCoords Q q))
      (z : CylinderModel) :
      a • α (sphereCylinder Q z) - b • β (sphereCylinder Q z) =
        mfderiv productModel 𝓘(ℝ, ℝ) u (sphereCylinder Q z) := by
    have he : u ∘ sphereCylinder Q = fun z ↦ a * f₁ z - b * f₂ z := by
      funext z
      let x := (sphereCylinder Q z).2
      have hx : x ≠ Q := sphereChart_symm_ne _ _
      have hc : liftSphereCoords Q (z.1, x) = z := by
        apply Prod.ext
        · rfl
        · change surfacePlane (sphereChart Q ((sphereChart Q).symm (surfacePlane.symm z.2))) = z.2
          rw [sphereChart_right_inv, surfacePlane.apply_symm_apply]
      change descendCircle H (Circle.exp z.1, x) = _
      rw [descendCircle_exp H hP]
      change a * F (z.1, x) - b * G (z.1, x) = _
      rw [h₁ _ hx, h₂ _ hx, hc]
    have hder : HasFDerivAt (fun z ↦ a * f₁ z - b * f₂ z)
        (a • cylinderCovector α Q z - b • cylinderCovector β Q z) z :=
      ((hD₁ z).const_smul a).sub ((hD₂ z).const_smul b)
    have hcomp := mfderiv_comp z (hu.mdifferentiableAt (by simp))
      ((sphereCylinder_smooth Q).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, he, hder.fderiv] at hcomp
    obtain ⟨L, hL⟩ := sphereCylinder_invertible Q z
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := L.surjective y
    rw [← hL] at hcomp
    have hx := DFunLike.congr_fun hcomp x
    change a * α (sphereCylinder Q z) (mfderiv 𝓘(ℝ, CylinderModel) productModel
      (sphereCylinder Q) z x) - b * β (sphereCylinder Q z)
      (mfderiv 𝓘(ℝ, CylinderModel) productModel (sphereCylinder Q) z x) =
      _ at hx
    erw [← hL] at hx
    exact hx
  by_cases hp : p.2 = N
  · have hp' : p.2 ≠ otherPole N := hp ▸ (otherPole_ne N).symm
    let z := cylinderCoords (otherPole N) (Complex.arg (p.1 : ℂ)) p
    have he : sphereCylinder (otherPole N) z = p := sphereCylinder_surjAt _ _ hp'
    rw [← he]
    exact hcalc (otherPole N) v w hv hw hV hW z
  · let z := cylinderCoords N (Complex.arg (p.1 : ℂ)) p
    have he : sphereCylinder N z = p := sphereCylinder_surjAt _ _ hp
    rw [← he]
    exact hcalc N f j hf hj hF hG z

-- Every closed form on the product is determined modulo exact forms by its circle period.
private theorem forms_mod_exact
    (g : ProductMetric (S := S₂.{u})) (α β : OneForm (S := S₂.{u}))
    (hα : IsHarmonic g α) (hβ : IsHarmonic g β) (hne : β ≠ 0)
    (hExact : ∀ (u : Circle × S₂.{u} → ℝ), ContMDiff productModel 𝓘(ℝ, ℝ) ∞ u →
      (∀ p, β p = mfderiv productModel 𝓘(ℝ, ℝ) u p) → β = 0) :
    ∃ (c : ℝ) (u : Circle × S₂.{u} → ℝ), ContMDiff productModel 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ p, α p - c • β p = mfderiv productModel 𝓘(ℝ, ℝ) u p := by
  let N : S₂.{u} := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨k, l, h⟩ := descend_primitive g α β hα hβ N
  have hl : l ≠ 0 := by
    intro hz
    obtain ⟨v, hv, he⟩ := h 0 (-1) (by rw [hz]; ring)
    exact hne (hExact v hv (fun p ↦ by
      apply ContinuousLinearMap.ext
      intro w
      have hh := DFunLike.congr_fun (he p) w
      change (0 : ℝ) * α p w - (-1) * β p w = _ at hh
      linarith))
  obtain ⟨v, hv, he⟩ := h 1 (k / l) (by field_simp; ring)
  exact ⟨k / l, v, hv, fun p ↦ by simpa using he p⟩

-- A local maximum has nonpositive second directional derivatives.
private theorem second_at_local_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  let l (t : ℝ) := x + t • v
  let q := f ∘ l
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa [l] using (hasDerivAt_id t).smul_const v |>.const_add x
  have hl₀ : l 0 = x := by simp [l]
  have hqc : ContDiffAt ℝ 2 q 0 := by
    have hls : ContDiff ℝ 2 l := contDiff_const.add (contDiff_id.smul contDiff_const)
    exact (hl₀.symm ▸ hf).comp 0 hls.contDiffAt
  have hmax : IsLocalMax q 0 := by
    have hc := (hl 0).continuousAt
    rw [← hl₀] at hm
    exact IsLocalMax.comp_continuous hm hc
  have hfd : fderiv ℝ f x = 0 := hm.fderiv_eq_zero
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : deriv q =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ f (l t) v := by
    have hnear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      ((hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by simp)).mono
        (fun _ h ↦ h.differentiableAt one_ne_zero)
    have ht : Filter.Tendsto l (𝓝 0) (𝓝 x) := hl₀ ▸ (hl 0).continuousAt
    filter_upwards [ht.eventually hnear] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have h₂ : HasDerivAt (deriv q) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have hL := (show HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (l 0)
      from hl₀.symm ▸ hD.hasFDerivAt).comp_hasDerivAt 0 (hl 0)
    have hEval := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hL
    exact hEval.congr_of_eventuallyEq he
  by_contra! hh
  have hcv : ContinuousAt (deriv (deriv q)) 0 :=
    (hqc.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num) |>.continuousAt
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv (deriv q) t :=
    continuousAt_const.eventually_lt hcv (h₂.deriv ▸ hh)
  have hqnear : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 q t := hqc.eventually (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hpos.and hqnear).and hmax)
  have hmono : StrictMonoOn (deriv q) (Metric.ball 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_ball _ _)
    · exact fun t ht ↦ (ContDiffAt.derivWithin (m := 1) (hball ht).1.2 (by norm_num)).continuousAt.continuousWithinAt
    · intro t ht
      exact (hball (interior_subset ht)).1.1
  have hmono' : StrictMonoOn q (Set.Icc 0 (r / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      have ht' : t ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        linarith [ht.2]
      exact (hball ht').1.2.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        linarith [ht.2]
      simpa only [hmax.deriv_eq_zero] using hmono (Metric.mem_ball_self hr) ht' ht.1
  have ht : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < r / 2)]
    linarith
  exact (not_lt_of_ge (hball ht).2) (hmono' ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))

open scoped MatrixOrder

private theorem hessian_contract_nonpos {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : I → E) (A : Matrix I I ℝ) (hA : A.PosSemidef)
    (D : E →L[ℝ] E →L[ℝ] ℝ) (hD : ∀ v, D v v ≤ 0) :
    ∑ i, ∑ j, A i j * D (e i) (e j) ≤ 0 := by
  classical
  letI : DecidableEq I := Classical.decEq _
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h (k : I) : (∑ i, ∑ j, (B k i * B k j) * D (e i) (e j)) ≤ 0 := by
    have hk := hD (∑ i, B k i • e i)
    have hswap :
        (∑ i, ∑ j, (B k i * B k j) * D (e i) (e j)) =
          ∑ j, ∑ i, B k j * (B k i * D (e i) (e j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hswap]
    simpa only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Finset.mul_sum] using hk
  calc
    _ = ∑ k, ∑ i, ∑ j, (B k i * B k j) * D (e i) (e j) := by
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_trivial, Finset.sum_mul]
      calc
        _ = ∑ i, ∑ k, ∑ j, (B k i * B k j) * D (e i) (e j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ 0 := Finset.sum_nonpos fun k _ ↦ h k

section
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def partialAlong (v : E) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x v

private noncomputable def ellipticOp (e : I → E) (A : E → Matrix I I ℝ)
    (b : E → I → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  (∑ i, ∑ j, A x i j * partialAlong (e i) (partialAlong (e j) f) x) +
    ∑ i, b x i * partialAlong (e i) f x

private theorem partialAlong_smooth (v : E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (partialAlong v f) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem ellipticOp_nonpos (e : I → E) (A : E → Matrix I I ℝ)
    (b : E → I → ℝ) {f : E → ℝ} {x : E}
    (hA : (A x).PosSemidef) (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) :
    ellipticOp e A b f x ≤ 0 := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₂ (v w : E) : partialAlong v (partialAlong w f) x =
      fderiv ℝ (fderiv ℝ f) x v w := by
    exact DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd.hasFDerivAt).fderiv v
  unfold ellipticOp
  simp only [h₂, show ∀ i, partialAlong (e i) f x = 0 from
    fun i ↦ by simp [partialAlong, hm.fderiv_eq_zero], mul_zero, Finset.sum_const_zero, add_zero]
  exact hessian_contract_nonpos e (A x) hA _ (second_at_local_max hf hm)

private theorem partialAlong_perturb {f w : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hw : DifferentiableAt ℝ w x)
    (m ε : ℝ) (v : E) :
    partialAlong v (fun y ↦ f y - m + ε * w y) x =
      partialAlong v f x + ε * partialAlong v w x := by
  unfold partialAlong
  have h := ((hf.hasFDerivAt.sub_const m).add (hw.hasFDerivAt.const_mul ε)).fderiv
  exact DFunLike.congr_fun h v

private theorem ellipticOp_perturb (e : I → E) (A : E → Matrix I I ℝ)
    (b : E → I → ℝ) {f w : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hw : ContDiffAt ℝ 2 w x) (m ε : ℝ) :
    ellipticOp e A b (fun y ↦ f y - m + ε * w y) x =
      ellipticOp e A b f x + ε * ellipticOp e A b w x := by
  have h₁ (v : E) : partialAlong v (fun y ↦ f y - m + ε * w y) =ᶠ[𝓝 x]
      fun y ↦ partialAlong v f y + ε * partialAlong v w y := by
    filter_upwards [hf.eventually (by norm_num), hw.eventually (by norm_num)] with y hfy hwy
    exact partialAlong_perturb (hfy.differentiableAt (by norm_num))
      (hwy.differentiableAt (by norm_num)) m ε v
  have h₂ (v w' : E) :
      partialAlong v (partialAlong w' (fun y ↦ f y - m + ε * w y)) x =
      partialAlong v (partialAlong w' f) x + ε * partialAlong v (partialAlong w' w) x := by
    change fderiv ℝ (partialAlong w' (fun y ↦ f y - m + ε * w y)) x v = _
    rw [(h₁ w').fderiv_eq]
    change partialAlong v (fun y ↦ partialAlong w' f y + ε * partialAlong w' w y) x = _
    simpa only [sub_zero] using
      partialAlong_perturb ((partialAlong_smooth w' hf).differentiableAt one_ne_zero)
        ((partialAlong_smooth w' hw).differentiableAt one_ne_zero) 0 ε v
  have hmain (a l r : ℝ) : a * (l + ε * r) = a * l + ε * (a * r) := by ring
  simp only [ellipticOp, h₂, (h₁ _).self_of_nhds, hmain, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

end

section
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def annularBarrier (q : E) (R k : ℝ) (x : E) : ℝ :=
  Real.exp (-k * ‖x - q‖ ^ 2) - Real.exp (-k * R ^ 2)

private theorem annularBarrier_smooth (q : E) (R k : ℝ) :
    ContDiff ℝ 2 (annularBarrier q R k) := by
  unfold annularBarrier
  exact ((contDiff_const.mul (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const))).exp).sub contDiff_const

private theorem partialAlong_annularBarrier (q : E) (R k : ℝ) (x v : E) :
    partialAlong v (annularBarrier q R k) x =
      (2 * k * Real.exp (-k * ‖x - q‖ ^ 2)) * (-⟪x - q, v⟫) := by
  have h := (((((hasFDerivAt_id x).sub_const q).norm_sq).const_mul (-k)).exp).sub_const
    (Real.exp (-k * R ^ 2))
  unfold partialAlong
  rw [show fderiv ℝ (annularBarrier q R k) x = _ from h.fderiv]
  simp [innerSL_apply_apply, fderivInnerCLM_apply, inner_sub_left]
  ring

private theorem partialAlong_partialAlong_annularBarrier (q : E) (R k : ℝ) (x v w : E) :
    partialAlong v (partialAlong w (annularBarrier q R k)) x =
      (2 * k * Real.exp (-k * ‖x - q‖ ^ 2)) *
        (2 * k * ⟪x - q, v⟫ * ⟪x - q, w⟫ - ⟪v, w⟫) := by
  have he := ((((hasFDerivAt_id x).sub_const q).norm_sq).const_mul (-k)).exp
  have hi := HasFDerivAt.inner ℝ ((hasFDerivAt_id x).sub_const q) (hasFDerivAt_const w x)
  have h := (he.const_mul (2 * k)).mul hi.neg
  unfold partialAlong
  rw [show (fun y ↦ fderiv ℝ (annularBarrier q R k) y w) =
      (fun y ↦ (2 * k * Real.exp (-k * ‖y - q‖ ^ 2)) * (-⟪y - q, w⟫)) from
        funext (fun y ↦ partialAlong_annularBarrier q R k y w)]
  rw [show fderiv ℝ (fun y ↦ (2 * k * Real.exp (-k * ‖y - q‖ ^ 2)) *
    (-⟪y - q, w⟫)) x = _ from h.fderiv]
  simp [innerSL_apply_apply, fderivInnerCLM_apply, inner_sub_left]
  ring

private theorem ellipticOp_annularBarrier (e : I → E) (A : E → Matrix I I ℝ)
    (b : E → I → ℝ) (q : E) (R k : ℝ) (x : E) :
    let v (i : I) := ⟪x - q, e i⟫
    ellipticOp e A b (annularBarrier q R k) x =
      (2 * k * Real.exp (-k * ‖x - q‖ ^ 2)) *
        (2 * k * (∑ i, ∑ j, A x i j * (v i * v j)) -
          ((∑ i, ∑ j, A x i j * ⟪e i, e j⟫) + ∑ i, b x i * v i)) := by
  dsimp only
  have hmain (a c d t : ℝ) :
      a * ((2 * k * Real.exp (-k * ‖x - q‖ ^ 2)) * (2 * k * c * d - t)) =
        (2 * k * Real.exp (-k * ‖x - q‖ ^ 2)) * (2 * k * (a * (c * d)) - a * t) := by ring
  have hlast (a d : ℝ) :
      a * ((2 * k * Real.exp (-k * ‖x - q‖ ^ 2)) * (-d)) =
        -(2 * k * Real.exp (-k * ‖x - q‖ ^ 2)) * (a * d) := by ring
  simp only [ellipticOp, partialAlong_partialAlong_annularBarrier, partialAlong_annularBarrier,
    hmain, hlast, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

private theorem annularBarrier_subsolution (e : Module.Basis I ℝ E)
    (A : E → Matrix I I ℝ) (b : E → I → ℝ) {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) (q : E) (R : ℝ) (hq : q ∉ K)
    (hA : ∀ x ∈ K, (A x).PosDef)
    (hAc : ∀ i j, ContinuousOn (fun x ↦ A x i j) K)
    (hbc : ∀ i, ContinuousOn (fun x ↦ b x i) K) :
    ∃ k > 0, ∀ x ∈ K, 0 < ellipticOp e A b (annularBarrier q R k) x := by
  let v (x : E) (i : I) := ⟪x - q, e i⟫
  let Q (x : E) := ∑ i, ∑ j, A x i j * (v x i * v x j)
  let P (x : E) := (∑ i, ∑ j, A x i j * ⟪e i, e j⟫) + ∑ i, b x i * v x i
  have hQ (x : E) (hx : x ∈ K) : 0 < Q x := by
    have hv : v x ≠ 0 := by
      intro he
      have h := congrArg (innerSL ℝ (x - q)) (e.sum_repr (x - q))
      have hz (i : I) : ⟪x - q, e i⟫ = 0 := congrFun he i
      simp only [map_sum, map_smul, innerSL_apply_apply, hz, smul_zero, Finset.sum_const_zero] at h
      have hxq : x = q := sub_eq_zero.mp (inner_self_eq_zero.mp h.symm)
      exact hq (hxq ▸ hx)
    have hh := (hA x hx).dotProduct_mulVec_pos hv
    simp only [Pi.star_def, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at hh
    have he : Q x = ∑ i, ∑ j, v x i * (A x i j * v x j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    exact hh
  have hvc (i : I) : Continuous (fun x ↦ v x i) :=
    continuous_inner.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hQc : ContinuousOn Q K :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (hAc i j).mul ((hvc i).continuousOn.mul (hvc j).continuousOn)
  have hPc : ContinuousOn P K :=
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (hAc i j).mul continuousOn_const).add
      (continuousOn_finsetSum _ fun i _ ↦ (hbc i).mul (hvc i).continuousOn)
  obtain ⟨a, ha, ham⟩ := hK.exists_isMaxOn hne (hPc.div hQc fun x hx ↦ (hQ x hx).ne')
  let k := max 1 (P a / Q a + 1)
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨k, hk, fun x hx ↦ ?_⟩
  have hp : P x / Q x ≤ P a / Q a := ham hx
  have hb : P x / Q x < 2 * k := by linarith [le_max_right 1 (P a / Q a + 1)]
  have hh : 0 < 2 * k * Q x - P x :=
    sub_pos.mpr ((div_lt_iff₀ (hQ x hx)).mp hb)
  rw [ellipticOp_annularBarrier]
  exact mul_pos (mul_pos (mul_pos zero_lt_two hk) (Real.exp_pos _)) hh

-- Perturb by the barrier on an annulus inside a ball of strict inequality.
private theorem maximum_tangency_impossible [ProperSpace E]
    (e : Module.Basis I ℝ E) (A : E → Matrix I I ℝ) (b : E → I → ℝ)
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {m : ℝ}
    (hf : ∀ x ∈ Ω, ContDiffAt ℝ 2 f x) (hle : ∀ x ∈ Ω, f x ≤ m)
    (hA : ∀ x ∈ Ω, (A x).PosDef) (hAc : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω)
    (hbc : ∀ i, ContinuousOn (fun x ↦ b x i) Ω)
    (hL : ∀ x ∈ Ω, ellipticOp e A b f x = 0)
    (q p : E) (R : ℝ) (hR : 0 < R) (hp : dist p q = R) (hpm : f p = m)
    (hball : Metric.closedBall q R ⊆ Ω) (hstrict : ∀ x ∈ Metric.ball q R, f x < m) :
    False := by
  let K := Metric.closedBall q R ∩ {x | R / 2 ≤ dist x q}
  have hpK : p ∈ K := ⟨hp.le, by change R / 2 ≤ dist p q; rw [hp]; linarith⟩
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hKΩ : K ⊆ Ω := fun _ hx ↦ hball hx.1
  have hqK : q ∉ K := by
    intro h
    have hh : R / 2 ≤ dist q q := h.2
    rw [dist_self] at hh
    linarith
  obtain ⟨k, hk, hbar⟩ := annularBarrier_subsolution e A b hK ⟨p, hpK⟩ q R hqK
    (fun x hx ↦ hA x (hKΩ hx)) (fun i j ↦ (hAc i j).mono hKΩ)
    (fun i ↦ (hbc i).mono hKΩ)
  let w := annularBarrier q R k
  have hw := annularBarrier_smooth q R k
  have hhalf : Metric.closedBall q (R / 2) ⊆ Metric.ball q R := by
    intro x hx
    have hx' := Metric.mem_closedBall.mp hx
    exact Metric.mem_ball.mpr (by linarith)
  have hhalfΩ : Metric.closedBall q (R / 2) ⊆ Ω :=
    fun _ hx ↦ hball (Metric.ball_subset_closedBall (hhalf hx))
  obtain ⟨a, ha, ham⟩ := (isCompact_closedBall q (R / 2)).exists_isMaxOn
    ⟨q, Metric.mem_closedBall_self (by linarith)⟩
    (fun x hx ↦ (hf x (hhalfΩ hx)).continuousAt.continuousWithinAt)
  let ε := (m - f a) / 2
  have ha' := hstrict a (hhalf ha)
  have hε : 0 < ε := by dsimp [ε]; linarith
  let W (x : E) := f x - m + ε * w x
  have hW (x : E) (hx : x ∈ Ω) : ContDiffAt ℝ 2 W x :=
    ((hf x hx).sub contDiffAt_const).add (contDiffAt_const.mul hw.contDiffAt)
  have hw_le (x : E) : w x ≤ 1 := by
    have h := Real.exp_le_one_iff.mpr (show -k * ‖x - q‖ ^ 2 ≤ 0 by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg _))
    exact (sub_le_self _ (Real.exp_pos _).le).trans h
  have hWhalf (x : E) (hx : dist x q ≤ R / 2) : W x ≤ 0 := by
    have h₁ : f x ≤ f a := ham hx
    have h₂ := mul_le_mul_of_nonneg_left (hw_le x) hε.le
    dsimp only [W]
    rw [mul_one] at h₂
    have h₃ : ε = (m - f a) / 2 := rfl
    linarith
  have hw_out (x : E) (hx : R ≤ dist x q) : w x ≤ 0 := by
    apply sub_nonpos.mpr
    apply Real.exp_le_exp.mpr
    rw [dist_eq_norm] at hx
    have hs : R ^ 2 ≤ ‖x - q‖ ^ 2 := by gcongr
    nlinarith only [mul_nonneg hk.le (sub_nonneg.mpr hs)]
  have hWout (x : E) (hx : x ∈ Ω) (hr : R ≤ dist x q) : W x ≤ 0 :=
    add_nonpos (sub_nonpos.mpr (hle x hx)) (mul_nonpos_of_nonneg_of_nonpos hε.le (hw_out x hr))
  have hWK : ∀ x ∈ K, W x ≤ 0 := by
    by_contra! h
    obtain ⟨x, hx, hpos⟩ := h
    obtain ⟨y, hy, hym⟩ := hK.exists_isMaxOn ⟨p, hpK⟩
      (fun t ht ↦ (hW t (hKΩ ht)).continuousAt.continuousWithinAt)
    have hypos : 0 < W y := hpos.trans_le (hym hx)
    have hr₁ : R / 2 < dist y q := lt_of_not_ge fun hh ↦ (not_le_of_gt hypos) (hWhalf y hh)
    have hr₂ : dist y q < R := lt_of_not_ge fun hh ↦ (not_le_of_gt hypos) (hWout y (hKΩ hy) hh)
    have hloc : IsLocalMax W y := by
      have hd : ContinuousAt (fun t : E ↦ dist t q) y :=
        (continuous_id.dist continuous_const).continuousAt
      filter_upwards [continuousAt_const.eventually_lt hd hr₁,
        hd.eventually_lt continuousAt_const hr₂] with t ht₁ ht₂
      exact hym (show t ∈ K from ⟨ht₂.le, ht₁.le⟩)
    have hneg := ellipticOp_nonpos e A b (hA y (hKΩ hy)).posSemidef (hW y (hKΩ hy)) hloc
    rw [ellipticOp_perturb e A b (hf y (hKΩ hy)) hw.contDiffAt, hL y (hKΩ hy), zero_add] at hneg
    exact (not_lt_of_ge hneg) (mul_pos hε (hbar y hy))
  have hpΩ := hKΩ hpK
  have hwp : w p = 0 := by
    unfold w annularBarrier
    rw [← dist_eq_norm, hp, sub_self]
  have hlocalW : IsLocalMax W p := by
    have hd : ContinuousAt (fun t : E ↦ dist t q) p :=
      (continuous_id.dist continuous_const).continuousAt
    have hr₁ : R / 2 < dist p q := by rw [hp]; linarith
    have hWp : W p = 0 := by simp [W, hpm, hwp]
    filter_upwards [hΩ.mem_nhds hpΩ, continuousAt_const.eventually_lt hd hr₁] with t ht ht'
    rw [hWp]
    by_cases hr : dist t q ≤ R
    · exact hWK t ⟨hr, ht'.le⟩
    · exact hWout t ht (le_of_not_ge hr)
  have hlocalf : IsLocalMax f p := by
    filter_upwards [hΩ.mem_nhds hpΩ] with t ht
    rw [hpm]
    exact hle t ht
  have hW₁ := partialAlong_perturb ((hf p hpΩ).differentiableAt (by norm_num))
    (hw.differentiable (by norm_num) p) m ε (p - q)
  have hzero : ε * partialAlong (p - q) w p = 0 := by
    have h₁ : partialAlong (p - q) W p = 0 := by simp [partialAlong, hlocalW.fderiv_eq_zero]
    have h₂ : partialAlong (p - q) f p = 0 := by simp [partialAlong, hlocalf.fderiv_eq_zero]
    change partialAlong (p - q) W p = _ at hW₁
    simpa only [h₁, h₂, zero_add, eq_comm] using hW₁
  have hp_norm : ‖p - q‖ = R := (dist_eq_norm _ _).symm.trans hp
  rw [show w = annularBarrier q R k from rfl, partialAlong_annularBarrier,
    real_inner_self_eq_norm_sq, hp_norm] at hzero
  have hneg : ε * (2 * k * Real.exp (-k * R ^ 2) * (-R ^ 2)) < 0 := by
    exact mul_neg_of_pos_of_neg hε (mul_neg_of_pos_of_neg (by positivity)
      (neg_neg_of_pos (sq_pos_of_pos hR)))
  exact hneg.ne hzero

private theorem elliptic_maximum_locally_constant [ProperSpace E]
    (e : Module.Basis I ℝ E) (A : E → Matrix I I ℝ) (b : E → I → ℝ)
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {m : ℝ}
    (hf : ∀ x ∈ Ω, ContDiffAt ℝ 2 f x) (hle : ∀ x ∈ Ω, f x ≤ m)
    (hA : ∀ x ∈ Ω, (A x).PosDef) (hAc : ∀ i j, ContinuousOn (fun x ↦ A x i j) Ω)
    (hbc : ∀ i, ContinuousOn (fun x ↦ b x i) Ω)
    (hL : ∀ x ∈ Ω, ellipticOp e A b f x = 0)
    (z : E) (hz : z ∈ Ω) (hzm : f z = m) :
    ∀ᶠ x in 𝓝 z, f x = m := by
  obtain ⟨d, hd, hdΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
  apply Metric.mem_nhds_iff.mpr
  refine ⟨d / 4, by positivity, fun q hq ↦ ?_⟩
  by_contra hqm
  have hq' := Metric.mem_ball.mp hq
  -- A nearest maximum point gives a ball tangent to the maximum set.
  let B := Metric.closedBall z d
  let K := B ∩ f ⁻¹' {m}
  have hB : IsCompact B := isCompact_closedBall _ _
  have hFc : ContinuousOn f B := fun x hx ↦ (hf x (hdΩ hx)).continuousAt.continuousWithinAt
  obtain ⟨C, hC, hCB⟩ := continuousOn_iff_isClosed.mp hFc {m} isClosed_singleton
  have hK : IsCompact K := by
    change IsCompact (B ∩ f ⁻¹' {m})
    rw [inter_comm, hCB, inter_comm]
    exact hB.inter_right hC
  have hzK : z ∈ K := ⟨Metric.mem_closedBall_self hd.le, hzm⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ⟨z, hzK⟩
    (continuous_id.dist continuous_const).continuousOn
  let R := dist p q
  have hpq : p ≠ q := by
    intro he
    exact hqm (he ▸ hp.2)
  have hR : 0 < R := dist_pos.mpr hpq
  have hRle : R ≤ dist q z := by rw [dist_comm q z]; exact hmin hzK
  have hBd : Metric.closedBall q R ⊆ B := by
    intro x hx
    have hdist := Metric.mem_closedBall.mp hx
    exact Metric.mem_closedBall.mpr (by linarith [dist_triangle x q z])
  have hstr (x : E) (hx : x ∈ Metric.ball q R) : f x < m := by
    have hxB := hBd (Metric.ball_subset_closedBall hx)
    have hh := hle x (hdΩ hxB)
    apply lt_of_le_of_ne hh
    intro he
    exact (not_le_of_gt (Metric.mem_ball.mp hx)) (hmin (show x ∈ K from ⟨hxB, he⟩))
  exact maximum_tangency_impossible e A b hΩ hf hle hA hAc hbc hL q p R hR rfl hp.2
    (fun x hx ↦ hdΩ (hBd hx)) hstr

end

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfaceModel S]
  [IsManifold (𝓡 2) ∞ S]

private theorem metricMatrix_entry_smoothAt (g : ProductMetric (S := S)) (p : Circle × S)
    (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) (i j : CoordinateIndex) :
    ContDiffAt ℝ ∞ (fun z ↦ metricMatrix g p z i j) y := by
  let Φ := (extChartAt productModel p).symm
  let D := mfderiv 𝓘(ℝ, ProductModel) productModel Φ
  have hΦ : ContMDiffAt 𝓘(ℝ, ProductModel) productModel ∞ Φ y :=
    (contMDiffOn_extChartAt_symm _ y hy).contMDiffAt (extChartAt_target_mem_nhds' hy)
  have hv (v : ProductModel) : ContMDiffAt 𝓘(ℝ, ProductModel) productModel.tangent ∞
      (fun z ↦ TotalSpace.mk' ProductModel (Φ z) (D z v)) y := by
    let V (z : ProductModel) : TangentBundle 𝓘(ℝ, ProductModel) ProductModel := ⟨z, v⟩
    have hV : ContMDiffAt 𝓘(ℝ, ProductModel) 𝓘(ℝ, ProductModel).tangent ∞ V y := by
      unfold V
      rw [contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, ?_⟩
      have hc (z : ProductModel) :
          (trivializationAt ProductModel (TangentSpace 𝓘(ℝ, ProductModel)) y
            (TotalSpace.mk' ProductModel z v)).2 = v :=
        congrArg Prod.snd (trivializationAt_model_space_apply
          (I := 𝓘(ℝ, ProductModel)) (TotalSpace.mk' ProductModel z v) y)
      exact (contMDiffAt_const (c := v)).congr_of_eventuallyEq (Filter.Eventually.of_forall hc)
    exact ContMDiffAt.clm_apply_of_inCoordinates
      (b₁ := id) (b₂ := Φ) (ϕ := D) (v := fun _ ↦ v)
      (hΦ.mfderiv_const (m := ∞) (by simp)) hV hΦ
  have hh : ContMDiffAt 𝓘(ℝ, ProductModel) (productModel.prod 𝓘(ℝ, ℝ)) ∞
      (fun z ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial (Circle × S) ℝ)
        (Φ z) (metricMatrix g p z i j)) y := by
    exact ContMDiffAt.clm_bundle_apply₂ (F₁ := ProductModel) (F₂ := ProductModel)
      (F₃ := ℝ) (E₁ := TangentSpace productModel) (E₂ := TangentSpace productModel)
      (E₃ := Bundle.Trivial (Circle × S) ℝ)
      (b := Φ) (ψ := fun z ↦ g.inner (Φ z))
      (v := fun z ↦ D z (coordinateBasis i)) (w := fun z ↦ D z (coordinateBasis j))
      ((g.contMDiff (Φ y)).comp y hΦ) (hv (coordinateBasis i)) (hv (coordinateBasis j))
  rw [contMDiffAt_totalSpace] at hh
  exact hh.2.contDiffAt

private noncomputable def chartFluxMatrix (g : ProductMetric (S := S)) (p : Circle × S)
    (y : ProductModel) : Matrix CoordinateIndex CoordinateIndex ℝ :=
  Real.sqrt (metricMatrix g p y).det • (metricMatrix g p y)⁻¹

private theorem chartFluxMatrix_posDef (g : ProductMetric (S := S)) (p : Circle × S)
    (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) :
    (chartFluxMatrix g p y).PosDef :=
  (metricMatrix_posDef g p y hy).inv.smul (Real.sqrt_pos_of_pos (metricMatrix_posDef g p y hy).det_pos)

private theorem chartFluxMatrix_entry_smoothAt (g : ProductMetric (S := S)) (p : Circle × S)
    (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) (i j : CoordinateIndex) :
    ContDiffAt ℝ ∞ (fun z ↦ chartFluxMatrix g p z i j) y := by
  let G := metricMatrix g p
  have hG (i j : CoordinateIndex) : ContDiffAt ℝ ∞ (fun z ↦ G z i j) y :=
    metricMatrix_entry_smoothAt g p y hy i j
  have hdet : ContDiffAt ℝ ∞ (fun z ↦ (G z).det) y := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun k _ ↦ hG (σ k) k)
  have hadj : ContDiffAt ℝ ∞ (fun z ↦ (G z).adjugate i j) y := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    apply contDiffAt_prod
    intro k _
    by_cases h : σ k = j
    · simpa only [Matrix.updateRow_apply, h, if_pos] using
        (contDiffAt_const (c := (Pi.single i 1 : CoordinateIndex → ℝ) k))
    · simpa [Matrix.updateRow_apply, h] using hG (σ k) k
  have hp : (G y).det ≠ 0 := (metricMatrix_posDef g p y hy).det_pos.ne'
  have hinv : ContDiffAt ℝ ∞ (fun z ↦ (G z).det⁻¹) y := hdet.inv hp
  change ContDiffAt ℝ ∞ (fun z ↦ (Real.sqrt (G z).det • (G z)⁻¹) i j) y
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (hdet.sqrt hp).mul (hinv.mul hadj)

private theorem fluxCoefficient_as_sum (g : ProductMetric (S := S)) (α : OneForm (S := S))
    (p : Circle × S) (i : CoordinateIndex) (y : ProductModel) :
    fluxCoefficient g α p i y =
      ∑ j, chartFluxMatrix g p y i j * formCoefficient α p j y := by
  simp only [fluxCoefficient, chartFluxMatrix, Finset.mul_sum, Matrix.smul_apply,
    smul_eq_mul, mul_assoc]

private theorem fluxCoefficient_smoothAt (g : ProductMetric (S := S)) (α : OneForm (S := S))
    (hα : IsSmooth α) (p : Circle × S) (i : CoordinateIndex)
    (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) :
    ContDiffAt ℝ ∞ (fluxCoefficient g α p i) y := by
  rw [show fluxCoefficient g α p i =
    (fun z ↦ ∑ j, chartFluxMatrix g p z i j * formCoefficient α p j z)
    from funext (fluxCoefficient_as_sum g α p i)]
  refine ContDiffAt.sum fun j _ ↦ (chartFluxMatrix_entry_smoothAt g p y hy i j).mul ?_
  exact (chartCovector_smoothAt α hα p y hy).clm_apply contDiffAt_const

private noncomputable def chartFluxDrift (g : ProductMetric (S := S)) (p : Circle × S)
    (y : ProductModel) (j : CoordinateIndex) : ℝ :=
  ∑ i, partialAlong (coordinateBasis i) (fun z ↦ chartFluxMatrix g p z i j) y

private theorem chartFluxDrift_continuousAt (g : ProductMetric (S := S)) (p : Circle × S)
    (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) (j : CoordinateIndex) :
    ContinuousAt (fun z ↦ chartFluxDrift g p z j) y := by
  have h : ContDiffAt ℝ 1 (fun z ↦ chartFluxDrift g p z j) y := by
    unfold chartFluxDrift
    apply ContDiffAt.sum
    intro i _
    have h := chartFluxMatrix_entry_smoothAt g p y hy i j
    exact partialAlong_smooth (coordinateBasis i)
      (h.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  exact h.continuousAt

private theorem chart_primitive_smoothAt (v : Circle × S → ℝ)
    (hv : ContMDiff productModel 𝓘(ℝ, ℝ) ∞ v) (p : Circle × S)
    (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) :
    ContDiffAt ℝ 2 (v ∘ (extChartAt productModel p).symm) y := by
  have h : ContMDiffAt 𝓘(ℝ, ProductModel) productModel ∞ (extChartAt productModel p).symm y :=
    (contMDiffOn_extChartAt_symm (I := productModel) p y hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  exact (((hv _).comp y h).contDiffAt).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

-- Expand the co-closed equation by the product rule in chart coordinates.
private theorem exact_primitive_elliptic (g : ProductMetric (S := S))
    (α β : OneForm (S := S)) (hα : IsHarmonic g α) (hβ : IsHarmonic g β)
    (c : ℝ) (v : Circle × S → ℝ) (hv : ContMDiff productModel 𝓘(ℝ, ℝ) ∞ v)
    (he : ∀ p, α p - c • β p = mfderiv productModel 𝓘(ℝ, ℝ) v p)
    (p : Circle × S) (y : ProductModel) (hy : y ∈ (extChartAt productModel p).target) :
    ellipticOp coordinateBasis (chartFluxMatrix g p) (chartFluxDrift g p)
      (v ∘ (extChartAt productModel p).symm) y = 0 := by
  let f := v ∘ (extChartAt productModel p).symm
  let A := chartFluxMatrix g p
  let e := coordinateBasis
  have hf : ContDiffAt ℝ 2 f y := chart_primitive_smoothAt v hv p y hy
  have hA (i j : CoordinateIndex) : DifferentiableAt ℝ (fun z ↦ A z i j) y :=
    (chartFluxMatrix_entry_smoothAt g p y hy i j).differentiableAt (by simp)
  have hδ (i : CoordinateIndex) :
      (fun z ↦ ∑ j, A z i j * partialAlong (e j) f z) =ᶠ[𝓝 y]
      (fun z ↦ fluxCoefficient g α p i z - c * fluxCoefficient g β p i z) := by
    filter_upwards [extChartAt_target_mem_nhds' hy] with z hz
    have hcoeff (j : CoordinateIndex) : partialAlong (e j) f z =
        formCoefficient α p j z - c * formCoefficient β p j z := by
      change fderiv ℝ (v ∘ (extChartAt productModel p).symm) z (coordinateBasis j) = _
      rw [← exact_formCoefficient v hv p z hz j]
      exact (DFunLike.congr_fun (he ((extChartAt productModel p).symm z))
        (coordinateVector p z j)).symm
    simp only [A, hcoeff, fluxCoefficient_as_sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hd (i : CoordinateIndex) :
      fderiv ℝ (fun z ↦ ∑ j, A z i j * partialAlong (e j) f z) y (e i) =
        fderiv ℝ (fluxCoefficient g α p i) y (e i) -
          c * fderiv ℝ (fluxCoefficient g β p i) y (e i) := by
    rw [(hδ i).fderiv_eq]
    have ha := (fluxCoefficient_smoothAt g α hα.1 p i y hy).differentiableAt (by simp)
    have hb := (fluxCoefficient_smoothAt g β hβ.1 p i y hy).differentiableAt (by simp)
    exact DFunLike.congr_fun (ha.hasFDerivAt.sub (hb.hasFDerivAt.const_mul c)).fderiv (e i)
  have hsum : (∑ i, fderiv ℝ (fun z ↦ ∑ j, A z i j * partialAlong (e j) f z) y (e i)) = 0 := by
    simp only [hd, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i, fderiv ℝ (fluxCoefficient g α p i) y (coordinateBasis i)) -
      c * (∑ i, fderiv ℝ (fluxCoefficient g β p i) y (coordinateBasis i)) = 0
    rw [(hα.2 p y hy).2, (hβ.2 p y hy).2, mul_zero, sub_zero]
  have hprod (i j : CoordinateIndex) :
      fderiv ℝ (fun z ↦ A z i j * partialAlong (e j) f z) y (e i) =
        A y i j * partialAlong (e i) (partialAlong (e j) f) y +
          partialAlong (e i) (fun z ↦ A z i j) y * partialAlong (e j) f y := by
    rw [fderiv_fun_mul (hA i j) ((partialAlong_smooth (e j) hf).differentiableAt one_ne_zero)]
    simp only [partialAlong, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hsum' (i : CoordinateIndex) :
      fderiv ℝ (fun z ↦ ∑ j, A z i j * partialAlong (e j) f z) y (e i) =
        ∑ j, fderiv ℝ (fun z ↦ A z i j * partialAlong (e j) f z) y (e i) := by
    let T (j : CoordinateIndex) (z : ProductModel) := A z i j * partialAlong (e j) f z
    have hT (j : CoordinateIndex) : DifferentiableAt ℝ (T j) y :=
      (hA i j).mul ((partialAlong_smooth (e j) hf).differentiableAt one_ne_zero)
    change fderiv ℝ (fun z ↦ ∑ j, T j z) y (e i) = ∑ j, fderiv ℝ (T j) y (e i)
    rw [fderiv_fun_sum (u := Finset.univ) (fun j _ ↦ hT j), _root_.sum_apply]
  simp only [hsum', hprod, Finset.sum_add_distrib] at hsum
  unfold ellipticOp chartFluxDrift
  change (∑ i, ∑ j, A y i j * partialAlong (e i) (partialAlong (e j) f) y) +
    ∑ j, (∑ i, partialAlong (e i) (fun z ↦ A z i j) y) * partialAlong (e j) f y = 0
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i ↦ partialAlong (e i) (fun z ↦ A z i j) y * partialAlong (e j) f y)]
  exact hsum

end

private theorem partialAlong_comp_linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : F →L[ℝ] E)
    {x : F} {f : E → ℝ} (hf : DifferentiableAt ℝ f (L x)) (v : F) :
    partialAlong v (f ∘ L) x = partialAlong (L v) f (L x) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv v

private theorem ellipticOp_comp_linear {I E F : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F ≃L[ℝ] E) (e : I → F) (A : E → Matrix I I ℝ) (b : E → I → ℝ)
    {x : F} {f : E → ℝ} (hf : ContDiffAt ℝ 2 f (L x)) :
    ellipticOp e (A ∘ L) (b ∘ L) (f ∘ L) x =
      ellipticOp (fun i ↦ L (e i)) A b f (L x) := by
  let ℓ : F →L[ℝ] E := L
  have h₁ (i : I) : partialAlong (e i) (f ∘ L) =ᶠ[𝓝 x]
      partialAlong (L (e i)) f ∘ L := by
    filter_upwards [L.continuous.continuousAt.eventually (hf.eventually (by norm_num))] with t ht
    exact partialAlong_comp_linear ℓ (ht.differentiableAt (by norm_num)) (e i)
  have h₂ (i j : I) : partialAlong (e i) (partialAlong (e j) (f ∘ L)) x =
      partialAlong (L (e i)) (partialAlong (L (e j)) f) (L x) := by
    change fderiv ℝ (partialAlong (e j) (f ∘ L)) x (e i) = _
    rw [(h₁ j).fderiv_eq]
    exact partialAlong_comp_linear ℓ
      ((partialAlong_smooth (L (e j)) hf).differentiableAt one_ne_zero) (e i)
  simp only [ellipticOp, Function.comp_apply, h₂, (h₁ _).self_of_nhds]

-- The maximum set of a co-closed exact primitive is open in every chart.
private theorem harmonic_eq_of_exact_difference
    (g : ProductMetric (S := S₂.{u})) (α β : OneForm (S := S₂.{u}))
    (hα : IsHarmonic g α) (hβ : IsHarmonic g β)
    (c : ℝ) (v : Circle × S₂.{u} → ℝ) (hv : ContMDiff productModel 𝓘(ℝ, ℝ) ∞ v)
    (he : ∀ p, α p - c • β p = mfderiv productModel 𝓘(ℝ, ℝ) v p) :
    ∀ p, α p = c • β p := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
  letI : PreconnectedSpace Sphere :=
    Subtype.preconnectedSpace (isPreconnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 3)) 1)
  letI : PreconnectedSpace S₂.{u} :=
    Homeomorph.ulift.symm.surjective.denseRange.preconnectedSpace Homeomorph.ulift.symm.continuous
  let N : S₂.{u} := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨a, _, ha⟩ := (isCompact_univ (X := Circle × S₂.{u})).exists_isMaxOn
    ⟨(1, N), mem_univ _⟩ hv.continuous.continuousOn
  let K := {p | v p = v a}
  have hKc : IsClosed K := isClosed_eq hv.continuous continuous_const
  have hKo : IsOpen K := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    let E := EuclideanSpace ℝ CoordinateIndex
    let L : E ≃L[ℝ] ProductModel :=
      ((EuclideanSpace.basisFun CoordinateIndex ℝ).toBasis.equivFun.trans
        coordinateBasis.equivFun.symm).toContinuousLinearEquiv
    let e := coordinateBasis.map L.symm.toLinearEquiv
    have he' (i : CoordinateIndex) : L (e i) = coordinateBasis i := by
      simp only [e, Module.Basis.map_apply]
      exact L.apply_symm_apply _
    let C := extChartAt productModel p
    let Ω := L ⁻¹' C.target
    let f₀ := v ∘ C.symm
    let f := f₀ ∘ L
    let J := L.symm ∘ C
    let A := chartFluxMatrix g p ∘ L
    let b := chartFluxDrift g p ∘ L
    have hΩ : IsOpen Ω := (isOpen_extChartAt_target (I := productModel) p).preimage L.continuous
    have hz (x : E) (hx : x ∈ Ω) : ContDiffAt ℝ 2 f₀ (L x) :=
      chart_primitive_smoothAt v hv p (L x) hx
    have hf (x : E) (hx : x ∈ Ω) : ContDiffAt ℝ 2 f x :=
      (hz x hx).comp x L.contDiff.contDiffAt
    have hle (x : E) (_ : x ∈ Ω) : f x ≤ v a := ha (mem_univ _)
    have hA (x : E) (hx : x ∈ Ω) : (A x).PosDef := chartFluxMatrix_posDef g p _ hx
    have hAc (i j : CoordinateIndex) : ContinuousOn (fun x ↦ A x i j) Ω := by
      intro x hx
      exact ((chartFluxMatrix_entry_smoothAt g p _ hx i j).continuousAt.comp
        L.continuous.continuousAt).continuousWithinAt
    have hbc (i : CoordinateIndex) : ContinuousOn (fun x ↦ b x i) Ω := by
      intro x hx
      exact ((chartFluxDrift_continuousAt g p _ hx i).comp
        L.continuous.continuousAt).continuousWithinAt
    have hL (x : E) (hx : x ∈ Ω) : ellipticOp e A b f x = 0 := by
      change ellipticOp e (chartFluxMatrix g p ∘ L) (chartFluxDrift g p ∘ L) (f₀ ∘ L) x = 0
      rw [ellipticOp_comp_linear L e _ _ (hz x hx)]
      simpa only [he'] using exact_primitive_elliptic g α β hα hβ c v hv he p (L x) hx
    have hs : p ∈ C.source := mem_extChartAt_source p
    have hJ : J p ∈ Ω := by
      change L (L.symm (C p)) ∈ C.target
      rw [L.apply_symm_apply]
      exact C.map_source hs
    have hJm : f (J p) = v a := by
      change v (C.symm (L (L.symm (C p)))) = v a
      rw [L.apply_symm_apply, C.left_inv hs]
      exact hp
    have hnear := elliptic_maximum_locally_constant e A b hΩ hf hle hA hAc hbc hL (J p) hJ hJm
    have hJc : ContinuousAt J p := L.symm.continuous.continuousAt.comp (continuousAt_extChartAt p)
    filter_upwards [hJc.eventually hnear, extChartAt_source_mem_nhds (I := productModel) p]
      with q hq hqC
    change v (C.symm (L (L.symm (C q)))) = v a at hq
    rw [L.apply_symm_apply, C.left_inv hqC] at hq
    exact hq
  have hKu : K = univ := IsClopen.eq_univ ⟨hKc, hKo⟩ ⟨a, rfl⟩
  have hconst : v = fun _ ↦ v a := funext fun p ↦
    show p ∈ K from hKu.symm ▸ mem_univ p
  intro p
  have hh := he p
  rw [hconst, mfderiv_const] at hh
  exact sub_eq_zero.mp hh

end OMA.Mo407340

open OMA.Mo407340

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407340.main) := by
  intro hall
  obtain ⟨g, β, p, hβ, hp, hne⟩ := sphere_metric_with_zero
  obtain ⟨α, hα, hnonzero⟩ := hall S₂ g
  have hExact : ∀ (u : Circle × S₂ → ℝ), ContMDiff productModel 𝓘(ℝ, ℝ) ∞ u →
      (∀ p, β p = mfderiv productModel 𝓘(ℝ, ℝ) u p) → β = 0 := by
    intro u hu he
    have hzero : IsHarmonic g (fun _ ↦ 0) := by
      refine ⟨?_, ?_⟩
      · unfold IsSmooth
        exact contMDiff_zeroSection _ _
      · intro b y hy
        have hform (i : CoordinateIndex) :
            formCoefficient (fun _ ↦ 0) b i = (fun _ ↦ 0) := by
          funext z
          exact ContinuousLinearMap.zero_apply (coordinateVector b z i)
        have hflux (i : CoordinateIndex) :
            fluxCoefficient g (fun _ ↦ 0) b i = (fun _ ↦ 0) := by
          funext z
          unfold fluxCoefficient
          simp only [hform, mul_zero, Finset.sum_const_zero]
        simp only [hform, hflux, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply,
          Finset.sum_const_zero, implies_true, and_self]
    funext q
    exact (harmonic_eq_of_exact_difference g β (fun _ ↦ 0) hβ hzero 0 u hu
      (by simpa using he) q).trans (zero_smul ℝ _)
  obtain ⟨c, u, hu, he⟩ := forms_mod_exact g α β hα hβ hne hExact
  exact hnonzero p (by rw [harmonic_eq_of_exact_difference g α β hα hβ c u hu he p,
    hp, smul_zero])
