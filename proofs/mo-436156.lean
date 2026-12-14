import OMAStatements.S_mo_436156

/- Crux (uniform evaluation on spectral cutoffs).
For every radius r > 0, restrictions of polynomials of total degree at most N
have pointwise norm at most K (N+1) times their surface L² norm:
∀ (r : ℝ) (hr : 0 < r), ∃ K : ℝ, 0 < K ∧
  ∀ (N : ℕ) (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ N →
    ∀ x : Sphere r, ‖P.eval (WithLp.ofLp (x : Ambient))‖ ≤
      K * ((N : ℝ) + 1) * ‖polynomialRestriction hr P‖.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise
open OMA.S_mo_436156

noncomputable section

private theorem continuous_dilate {r : ℝ} (hr : 0 < r) : Continuous (dilate hr) := by
  unfold dilate
  exact ((continuous_const (y := r)).smul continuous_subtype_val).subtype_mk _

private theorem surjective_dilate {r : ℝ} (hr : 0 < r) : Function.Surjective (dilate hr) := by
  intro x
  have hx : ‖(x : Ambient)‖ = r := by simpa [Metric.mem_sphere] using x.property
  let y : Sphere 1 := ⟨r⁻¹ • (x : Ambient), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), hx, inv_mul_cancel₀ hr.ne']⟩
  refine ⟨y, Subtype.ext ?_⟩
  change r • (r⁻¹ • (x : Ambient)) = (x : Ambient)
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

private instance surfaceFinite {r : ℝ} (hr : 0 < r) : IsFiniteMeasure (surfaceArea hr) := by
  let μ := (volume : Measure Ambient).toSphere
  letI : IsFiniteMeasure (μ.map (dilate hr)) := μ.isFiniteMeasure_map (dilate hr)
  change IsFiniteMeasure (Real.toNNReal (r^2) • μ.map (dilate hr))
  infer_instance

private instance surfaceOpenPos {r : ℝ} (hr : 0 < r) : (surfaceArea hr).IsOpenPosMeasure := by
  let μ := (volume : Measure Ambient).toSphere
  letI : (μ.map (dilate hr)).IsOpenPosMeasure :=
    (continuous_dilate hr).isOpenPosMeasure_map (surjective_dilate hr)
  change (Real.toNNReal (r^2) • μ.map (dilate hr)).IsOpenPosMeasure
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.coe_ne_zero.mpr (by positivity))

private def sphereIsometry (r : ℝ) (U : Ambient ≃ₗᵢ[ℝ] Ambient) : Sphere r ≃ₜ Sphere r where
  toFun x := ⟨U x.1, by simpa [Metric.mem_sphere] using x.property⟩
  invFun x := ⟨U.symm x.1, by simpa [Metric.mem_sphere] using x.property⟩
  left_inv x := Subtype.ext (U.symm_apply_apply x.1)
  right_inv x := Subtype.ext (U.apply_symm_apply x.1)
  continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem sphereIsometry_transitive {r : ℝ} (x y : Sphere r) :
    ∃ U : Ambient ≃ₗᵢ[ℝ] Ambient, sphereIsometry r U x = y := by
  have h : ‖(x : Ambient)‖ = ‖(y : Ambient)‖ := by
    have hx : ‖(x : Ambient)‖ = r := by simpa [Metric.mem_sphere] using x.property
    have hy : ‖(y : Ambient)‖ = r := by simpa [Metric.mem_sphere] using y.property
    rw [hx, hy]
  exact ⟨_, Subtype.ext (Submodule.reflection_sub h)⟩

private theorem sphereOne_measurePreserving (U : Ambient ≃ₗᵢ[ℝ] Ambient) :
    MeasurePreserving (sphereIsometry 1 U)
      (volume : Measure Ambient).toSphere (volume : Measure Ambient).toSphere := by
  refine ⟨(sphereIsometry 1 U).continuous.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (sphereIsometry 1 U).continuous.measurable hS,
    Measure.toSphere_apply' _ ((sphereIsometry 1 U).continuous.measurable hS),
    Measure.toSphere_apply' _ hS]
  congr 1
  let T : Set Ambient := Ioo (0 : ℝ) 1 • (Subtype.val '' S)
  have hT : MeasurableSet T := by
    let e := homeomorphUnitSphereProd Ambient
    have he : MeasurableEmbedding (Subtype.val ∘ e.symm) :=
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comp
        e.symm.measurableEmbedding
    have hcone : (Subtype.val ∘ e.symm) ''
        (S ×ˢ Iio (⟨1, mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ))) = T := by
      ext z
      constructor
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        exact ⟨t.1, ⟨t.2, ht⟩, x.1, ⟨x, hx, rfl⟩, by
          simp [Function.comp_def, e, homeomorphUnitSphereProd_symm_apply_coe]⟩
      · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨⟨x, ⟨t, ht.1⟩⟩, ⟨hx, ht.2⟩, by
          simp [Function.comp_def, e, homeomorphUnitSphereProd_symm_apply_coe]⟩
    rw [← hcone]
    exact he.measurableSet_image.mpr (hS.prod measurableSet_Iio)
  have hpre : U ⁻¹' T = Ioo (0 : ℝ) 1 •
      (Subtype.val '' ((sphereIsometry 1 U) ⁻¹' S)) := by
    ext z
    constructor
    · rintro ⟨a, ha, _, ⟨x, hx, rfl⟩, he⟩
      refine ⟨a, ha, _, ⟨(sphereIsometry 1 U).symm x, ?_, rfl⟩, ?_⟩
      · simpa using hx
      · change a • U.symm x.1 = z
        change a • x.1 = U z at he
        rw [← U.symm.map_smul, he, U.symm_apply_apply]
    · rintro ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a, ha, _, ⟨sphereIsometry 1 U x, hx, rfl⟩, (U.map_smul a x.1).symm⟩
  rw [← hpre]
  exact U.measurePreserving.measure_preimage hT.nullMeasurableSet

private theorem surface_measurePreserving {r : ℝ} (hr : 0 < r)
    (U : Ambient ≃ₗᵢ[ℝ] Ambient) :
    MeasurePreserving (sphereIsometry r U) (surfaceArea hr) (surfaceArea hr) := by
  refine ⟨(sphereIsometry r U).continuous.measurable, ?_⟩
  unfold surfaceArea
  rw [Measure.map_smul, Measure.map_map (sphereIsometry r U).continuous.measurable
    (continuous_dilate hr).measurable]
  have hc : (sphereIsometry r U) ∘ dilate hr = dilate hr ∘ sphereIsometry 1 U := by
    funext x
    exact Subtype.ext (U.map_smul r x.1)
  rw [hc, ← Measure.map_map (continuous_dilate hr).measurable
    (sphereIsometry 1 U).continuous.measurable, (sphereOne_measurePreserving U).map_eq]

open scoped InnerProductSpace

private theorem continuousLp_norm_sq
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : C(X, ℝ)) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖ ^ 2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℝ) f] with x hx
  change (ContinuousMap.toLp 2 μ ℝ f : Lp ℝ 2 μ) x * (ContinuousMap.toLp 2 μ ℝ f : Lp ℝ 2 μ) x = (f x)^2
  rw [hx, pow_two]

private theorem invariantSubspace_bound
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [NeZero μ]
    (W : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ W]
    (htrans : ∀ x y : X, ∃ g : X ≃ₜ X, g y = x ∧ MeasurePreserving g μ μ ∧
      ∀ (f : C(X, ℝ)), f ∈ W → f.comp (g : C(X, X)) ∈ W)
    (f : C(X, ℝ)) (hf : f ∈ W) (x : X) :
    ‖f x‖ ≤ Real.sqrt ((Module.finrank ℝ W : ℝ) / μ.real univ) *
      ‖ContinuousMap.toLp 2 μ ℝ f‖ := by
  classical
  let T := (ContinuousMap.toLp 2 μ ℝ : C(X, ℝ) →L[ℝ] Lp ℝ 2 μ).toLinearMap.comp W.subtype
  let V := T.range
  have hT : Function.Injective T := (ContinuousMap.toLp_injective μ).comp Subtype.val_injective
  let e : W ≃ₗ[ℝ] V := LinearEquiv.ofInjective T hT
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let repr : V →ₗ[ℝ] C(X, ℝ) := W.subtype.comp e.symm.toLinearMap
  have hrepr (v : V) : ContinuousMap.toLp 2 μ ℝ (repr v) = v.1 := by
    exact congrArg Subtype.val (e.apply_symm_apply v)
  let E (x : X) : V →L[ℝ] ℝ :=
    let l := (ContinuousMap.evalCLM ℝ x).toLinearMap.comp repr
    { toLinearMap := l
      cont := l.continuous_of_finiteDimensional }
  have hE (x : X) (v : V) : E x v = repr v x := rfl
  have hnorm (x y : X) : ‖E x‖ ≤ ‖E y‖ := by
    obtain ⟨g, hxy, hg, hW⟩ := htrans x y
    apply ContinuousLinearMap.opNorm_le_bound (E x) (norm_nonneg (E y))
    intro v
    let w : W := ⟨(repr v).comp (g : C(X, X)), hW _ (e.symm v).2⟩
    have hw : ‖e w‖ = ‖v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖ContinuousMap.toLp 2 μ ℝ (w : C(X, ℝ))‖ ^ 2 = ‖(v : Lp ℝ 2 μ)‖ ^ 2
      rw [← hrepr v, continuousLp_norm_sq, continuousLp_norm_sq]
      exact hg.integral_comp g.measurableEmbedding (fun z => (repr v z)^2)
    have hvw : E x v = E y (e w) := by
      simp only [hE, repr, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
      change repr v x = repr v (g y)
      rw [hxy]
    rw [hvw, ← hw]
    exact (E y).le_opNorm (e w)
  let b := stdOrthonormalBasis ℝ V
  have hb (y : X) : (∑ i, (repr (b i) y)^2) = ‖E y‖^2 := by
    let z := (InnerProductSpace.toDual ℝ V).symm (E y)
    have hz (i : Fin (Module.finrank ℝ V)) : ⟪z, b i⟫_ℝ = repr (b i) y :=
      InnerProductSpace.toDual_symm_apply
    simp_rw [← hz, b.sum_sq_inner_left, z, LinearIsometryEquiv.norm_map]
  have hdiag (y : X) : ‖E y‖ = ‖E x‖ := le_antisymm (hnorm y x) (hnorm x y)
  have htrace : μ.real univ * ‖E x‖^2 = (Module.finrank ℝ V : ℝ) := by
    calc
      _ = ∫ _ : X, ‖E x‖^2 ∂μ := by rw [integral_const, smul_eq_mul]
      _ = ∫ y, ∑ i, (repr (b i) y)^2 ∂μ := by simp_rw [hb, hdiag]
      _ = ∑ i, ∫ y, (repr (b i) y)^2 ∂μ := by
        apply integral_finsetSum
        intro i _
        exact ((repr (b i)).continuous.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      _ = _ := by
        simp_rw [← continuousLp_norm_sq, hrepr]
        change (∑ i, ‖b i‖^2) = _
        simp [show ∀ i, ‖b i‖ = 1 from b.orthonormal.norm_eq_one]
  have heval : ‖E x‖ = Real.sqrt ((Module.finrank ℝ W : ℝ) / μ.real univ) := by
    have hμ : 0 < μ.real univ := measureReal_univ_pos
    rw [← Real.sqrt_sq (norm_nonneg (E x)), e.finrank_eq, ← htrace]
    congr 1
    field_simp
  have hval : E x (e ⟨f, hf⟩) = f x := by simp [hE, repr]
  rw [← hval, ← heval]
  exact (E x).le_opNorm (e ⟨f, hf⟩)

open MvPolynomial

private abbrev SpherePoly := MvPolynomial (Fin 3) ℝ

private def sphereCoord (r : ℝ) (i : Fin 3) : C(Sphere r, ℝ) :=
  ⟨fun x => WithLp.ofLp (x : Ambient) i,
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)⟩

private def restrictPoly (r : ℝ) : SpherePoly →ₐ[ℝ] C(Sphere r, ℝ) :=
  MvPolynomial.aeval (sphereCoord r)

private theorem restrictPoly_apply {r : ℝ} (P : SpherePoly) (x : Sphere r) :
    restrictPoly r P x = P.eval (WithLp.ofLp (x : Ambient)) := by
  simpa [restrictPoly, sphereCoord, MvPolynomial.aeval_eq_eval] using
    (MvPolynomial.comp_aeval_apply (sphereCoord r) (ContinuousMap.evalAlgHom ℝ ℝ x) P)

private theorem restrictPoly_toLp {r : ℝ} (hr : 0 < r) (P : SpherePoly) :
    ContinuousMap.toLp 2 (surfaceArea hr) ℝ (restrictPoly r P) =
      polynomialRestriction hr P := by
  apply Lp.ext
  refine (ContinuousMap.coeFn_toLp (μ := surfaceArea hr) (p := 2) (𝕜 := ℝ) (restrictPoly r P)).trans ?_
  have h : (polynomialRestriction hr P : Sphere r → ℝ) =ᵐ[surfaceArea hr]
      (fun x => P.eval (WithLp.ofLp (x : Ambient))) := by
    unfold polynomialRestriction
    apply MemLp.coeFn_toLp
  refine (h.symm).mono ?_
  exact fun x hx => (restrictPoly_apply P x).trans hx

private def degreePoly (N : ℕ) : Submodule ℝ SpherePoly where
  carrier := { P | P.totalDegree ≤ N }
  zero_mem' := by simp
  add_mem' ha hb := (totalDegree_add ..).trans (max_le ha hb)
  smul_mem' a _ ha := (totalDegree_smul_le a _).trans ha

private def degreeRestriction (r : ℝ) (N : ℕ) : Submodule ℝ C(Sphere r, ℝ) :=
  (degreePoly N).map (restrictPoly r).toLinearMap

private theorem sphere_coord_sq {r : ℝ} :
    (sphereCoord r 2)^2 = (algebraMap ℝ C(Sphere r, ℝ) (r^2)) -
      (sphereCoord r 0)^2 - (sphereCoord r 1)^2 := by
  ext x
  have h : ‖(x : Ambient)‖ = r := by simpa [Metric.mem_sphere] using x.property
  have hs := EuclideanSpace.real_norm_sq_eq (x : Ambient)
  rw [h, Fin.sum_univ_three] at hs
  change (WithLp.ofLp (x : Ambient) 2)^2 = r^2 -
    (WithLp.ofLp (x : Ambient) 0)^2 - (WithLp.ofLp (x : Ambient) 1)^2
  linarith

private def coordMonomial (r : ℝ) (a b c : ℕ) : C(Sphere r, ℝ) :=
  (sphereCoord r 0)^a * (sphereCoord r 1)^b * (sphereCoord r 2)^c

private def degreeGenerators (r : ℝ) (N : ℕ) : Submodule ℝ C(Sphere r, ℝ) :=
  Submodule.span ℝ (range fun i : Fin (N+1) × Fin (N+1) × Fin 2 =>
    coordMonomial r i.1 i.2.1 i.2.2)

private theorem coordMonomial_mem {r : ℝ} {N : ℕ} (a b c : ℕ) (h : a+b+c ≤ N) :
    coordMonomial r a b c ∈ degreeGenerators r N := by
  induction c using Nat.strong_induction_on generalizing a b with
  | h c ih =>
    by_cases hc : c < 2
    · exact Submodule.subset_span ⟨⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩⟩, rfl⟩
    have he : c = (c-2)+2 := by omega
    have hmul : coordMonomial r a b c =
        (r^2) • coordMonomial r a b (c-2) -
          coordMonomial r (a+2) b (c-2) - coordMonomial r a (b+2) (c-2) := by
      unfold coordMonomial
      conv_lhs => rw [he, pow_add, sphere_coord_sq]
      rw [pow_add _ a, pow_add _ b, Algebra.smul_def]
      ring
    rw [hmul]
    exact Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (ih (c-2) (by omega) a b (by omega)))
      (ih (c-2) (by omega) (a+2) b (by omega)))
      (ih (c-2) (by omega) a (b+2) (by omega))

private theorem degreeRestriction_le_generators (r : ℝ) (N : ℕ) :
    degreeRestriction r N ≤ degreeGenerators r N := by
  rintro _ ⟨P, hP, rfl⟩
  change P.totalDegree ≤ N at hP
  change restrictPoly r P ∈ degreeGenerators r N
  rw [P.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd
  have hdeg := (le_totalDegree hd).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hdeg
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [map_mul, map_pow, restrictPoly, aeval_C, aeval_X, ← Algebra.smul_def]
  exact (degreeGenerators r N).smul_mem _ (coordMonomial_mem _ _ _ hdeg)

private instance degreeRestriction_finite (r : ℝ) (N : ℕ) :
    FiniteDimensional ℝ (degreeRestriction r N) := by
  letI : FiniteDimensional ℝ (degreeGenerators r N) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le (degreeRestriction_le_generators r N)

private theorem degreeRestriction_finrank (r : ℝ) (N : ℕ) :
    Module.finrank ℝ (degreeRestriction r N) ≤ (N+1)*(N+1)*2 := by
  letI : FiniteDimensional ℝ (degreeGenerators r N) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  apply (Submodule.finrank_mono (degreeRestriction_le_generators r N)).trans
  unfold degreeGenerators
  simpa [Set.finrank, Nat.mul_assoc] using finrank_range_le_card (R := ℝ)
    (fun i : Fin (N+1) × Fin (N+1) × Fin 2 => coordMonomial r i.1 i.2.1 i.2.2)

private theorem totalDegree_aeval_linear (Q : Fin 3 → SpherePoly)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : SpherePoly) :
    (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, aeval_C,
    MvPolynomial.algebraMap_eq, map_prod]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  have hd' := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd'
  refine le_trans (Finset.sum_le_sum (g := fun i => d i) (fun i _ => ?_)) hd'
  rw [map_pow, aeval_X]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hQ i))

private def rotatePoly (U : Ambient ≃ₗᵢ[ℝ] Ambient) (i : Fin 3) : SpherePoly :=
  ∑ j : Fin 3, C (WithLp.ofLp (U (EuclideanSpace.basisFun (Fin 3) ℝ j)) i) * X j

private theorem totalDegree_rotatePoly (U : Ambient ≃ₗᵢ[ℝ] Ambient) (i : Fin 3) :
    (rotatePoly U i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul ..).trans (by simp)

private theorem eval_rotatePoly (U : Ambient ≃ₗᵢ[ℝ] Ambient) (i : Fin 3) (x : Ambient) :
    (rotatePoly U i).eval (WithLp.ofLp x) = WithLp.ofLp (U x) i := by
  have hx := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  simp_rw [EuclideanSpace.basisFun_repr] at hx
  conv_rhs => rw [← hx, map_sum]
  simp [rotatePoly, map_sum, map_mul, map_smul, mul_comm]

private theorem rotate_mem_degree {r : ℝ} {N : ℕ} (U : Ambient ≃ₗᵢ[ℝ] Ambient)
    (f : C(Sphere r, ℝ)) (hf : f ∈ degreeRestriction r N) :
    f.comp (sphereIsometry r U : C(Sphere r, Sphere r)) ∈ degreeRestriction r N := by
  rcases hf with ⟨P, hP, rfl⟩
  change P.totalDegree ≤ N at hP
  refine ⟨aeval (rotatePoly U) P,
    (totalDegree_aeval_linear _ (totalDegree_rotatePoly U) P).trans hP, ?_⟩
  ext x
  change restrictPoly r (aeval (rotatePoly U) P) x =
    restrictPoly r P (sphereIsometry r U x)
  rw [restrictPoly_apply, restrictPoly_apply]
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  simp only [MvPolynomial.aeval_eq_eval, eval_rotatePoly]
  rfl

/- Each evaluation has the same squared dual norm by rotation invariance.
Integrating that norm gives the dimension of the restricted polynomial space. -/
private theorem degreeRestriction_bound {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (P : SpherePoly), P.totalDegree ≤ N →
      ∀ x : Sphere r, ‖restrictPoly r P x‖ ≤ K * (N+1) * ‖polynomialRestriction hr P‖ := by
  let μ := surfaceArea hr
  haveI : Nonempty (Sphere r) := (NormedSpace.sphere_nonempty.mpr hr.le).coe_sort
  letI : NeZero μ := ⟨fun h => (isOpen_univ.measure_ne_zero μ Set.univ_nonempty) (by simp [h])⟩
  have hμ : 0 < μ.real univ := measureReal_univ_pos
  refine ⟨Real.sqrt (2 / μ.real univ), by positivity, ?_⟩
  intro N P hP x
  have h := invariantSubspace_bound μ (degreeRestriction r N) (fun x y => by
    obtain ⟨U, hU⟩ := sphereIsometry_transitive y x
    exact ⟨sphereIsometry r U, hU, surface_measurePreserving hr U, rotate_mem_degree U⟩)
    (restrictPoly r P) ⟨P, hP, rfl⟩ x
  refine h.trans ?_
  rw [restrictPoly_toLp hr]
  gcongr
  rw [← Real.sqrt_sq (show 0 ≤ (N : ℝ)+1 by positivity), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hf := degreeRestriction_finrank r N
  have hf' : (Module.finrank ℝ (degreeRestriction r N) : ℝ) ≤
      ((N : ℝ)+1)*((N : ℝ)+1)*2 := by exact_mod_cast hf
  calc
    _ ≤ (((N : ℝ)+1)*((N : ℝ)+1)*2) / μ.real univ := by gcongr
    _ = _ := by ring

private def rotationLin (i j : Fin 3) (t : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun x := WithLp.toLp 2 fun k =>
    if k = i then Real.cos t * WithLp.ofLp x i - Real.sin t * WithLp.ofLp x j
    else if k = j then Real.sin t * WithLp.ofLp x i + Real.cos t * WithLp.ofLp x j
    else WithLp.ofLp x k
  map_add' x y := by
    apply WithLp.ofLp_injective
    funext k
    change (if k = i then _ else if k = j then _ else _) = _
    split_ifs <;> simp_all [Pi.add_apply] <;> ring
  map_smul' z x := by
    apply WithLp.ofLp_injective
    funext k
    change (if k = i then _ else if k = j then _ else _) = _
    split_ifs <;> simp_all [Pi.smul_apply, smul_eq_mul] <;> ring

private theorem rotationLin_norm (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (x : Ambient) :
    ‖rotationLin i j t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp_all [rotationLin]
  all_goals
    have h := Real.sin_sq_add_cos_sq t
    first
    | linear_combination ((WithLp.ofLp x 0)^2 + (WithLp.ofLp x 1)^2) * h
    | linear_combination ((WithLp.ofLp x 0)^2 + (WithLp.ofLp x 2)^2) * h
    | linear_combination ((WithLp.ofLp x 1)^2 + (WithLp.ofLp x 2)^2) * h

private def coordinateRotation (i j : Fin 3) (hij : i ≠ j) (t : ℝ) : Ambient ≃ₗᵢ[ℝ] Ambient :=
  let u : Ambient →ₗᵢ[ℝ] Ambient := ⟨rotationLin i j t, rotationLin_norm i j hij t⟩
  LinearIsometryEquiv.ofSurjective u (LinearMap.injective_iff_surjective.mp u.injective)

private def rotationPath (r : ℝ) (i j : Fin 3) (t : ℝ) (k : Fin 3) : C(Sphere r, ℝ) :=
  if k = i then Real.cos t • sphereCoord r i - Real.sin t • sphereCoord r j
  else if k = j then Real.sin t • sphereCoord r i + Real.cos t • sphereCoord r j
  else sphereCoord r k

private def angularCoeff (i j k : Fin 3) : SpherePoly :=
  if k = i then -X j else if k = j then X i else 0

private theorem rotationPath_zero (r : ℝ) (i j k : Fin 3) :
    rotationPath r i j 0 k = sphereCoord r k := by
  unfold rotationPath
  split_ifs with hi hj <;> simp_all

private theorem rotationPath_deriv (r : ℝ) (i j k : Fin 3) :
    HasDerivAt (fun t : ℝ => rotationPath r i j t k) (restrictPoly r (angularCoeff i j k)) 0 := by
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  unfold rotationPath angularCoeff
  split_ifs
  · simpa [restrictPoly, Pi.sub_apply] using (hc.smul_const (sphereCoord r i)).fun_sub (hs.smul_const (sphereCoord r j))
  · simpa [restrictPoly, Pi.add_apply] using (hs.smul_const (sphereCoord r i)).fun_add (hc.smul_const (sphereCoord r j))
  · simpa using hasDerivAt_const (0 : ℝ) (sphereCoord r k)

private theorem eval_path_deriv {r : ℝ} {z : ℝ}
    (a : ℝ → Fin 3 → C(Sphere r, ℝ)) (d : Fin 3 → SpherePoly)
    (ha : a z = sphereCoord r)
    (hd : ∀ k, HasDerivAt (fun t => a t k) (restrictPoly r (d k)) z) (P : SpherePoly) :
    HasDerivAt (fun t => aeval (a t) P) (restrictPoly r (∑ k : Fin 3, d k * pderiv k P)) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [pderiv_C] using hasDerivAt_const z (algebraMap ℝ C(Sphere r, ℝ) c)
  | add P Q hP hQ =>
    simpa [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib] using hP.fun_add hQ
  | mul_X P k hP =>
    have h₁ : ∑ j : Fin 3, d j * pderiv j (P * X k) =
        (∑ j : Fin 3, d j * pderiv j P) * X k + P * d k := by
      simp only [pderiv_mul, mul_add, ← mul_assoc, ← Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      trans d k * P
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          rw [pderiv_X_of_ne (Ne.symm hj), mul_zero]
        · simp
      · ring
    rw [h₁]
    simpa [ha, restrictPoly, aeval_X, Pi.mul_apply] using hP.fun_mul (hd k)

private def angular (i j : Fin 3) (P : SpherePoly) : SpherePoly :=
  X i * pderiv j P - X j * pderiv i P

private theorem angular_sum (i j : Fin 3) (hij : i ≠ j) (P : SpherePoly) :
    (∑ k : Fin 3, angularCoeff i j k * pderiv k P) = angular i j P := by
  calc
    _ = ∑ k : Fin 3,
        ((if k = j then X i * pderiv j P else 0) -
          (if k = i then X j * pderiv i P else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hi : k = i
      · subst k; simp [angularCoeff, hij]
      · by_cases hj : k = j
        · subst k; simp [angularCoeff, hij.symm]
        · simp [angularCoeff, hi, hj]
    _ = _ := by simp [Finset.sum_sub_distrib, angular]

private theorem path_eval (r : ℝ) (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (P : SpherePoly) (x : Sphere r) :
    aeval (rotationPath r i j t) P x =
      restrictPoly r P (sphereIsometry r (coordinateRotation i j hij t) x) := by
  change ContinuousMap.evalAlgHom ℝ ℝ x (aeval (rotationPath r i j t) P) = _
  rw [MvPolynomial.comp_aeval_apply, restrictPoly_apply, ← aeval_eq_eval]
  congr 2
  funext k
  change rotationPath r i j t k x = WithLp.ofLp (coordinateRotation i j hij t x.1) k
  simp only [coordinateRotation, LinearIsometryEquiv.coe_ofSurjective]
  simp only [rotationPath, rotationLin, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp]
  split_ifs <;> rfl

private def sphereIntegral {r : ℝ} (hr : 0 < r) : C(Sphere r, ℝ) →L[ℝ] ℝ :=
  (L1.integralCLM (μ := surfaceArea hr)).comp (ContinuousMap.toLp 1 (surfaceArea hr) ℝ)

private theorem sphereIntegral_apply {r : ℝ} (hr : 0 < r) (f : C(Sphere r, ℝ)) :
    sphereIntegral hr f = ∫ x, f x ∂surfaceArea hr := by
  change L1.integralCLM (ContinuousMap.toLp 1 (surfaceArea hr) ℝ f) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (μ := surfaceArea hr) (p := 1) (𝕜 := ℝ) f)

private theorem angular_integral_zero {r : ℝ} (hr : 0 < r) (i j : Fin 3)
    (hij : i ≠ j) (P : SpherePoly) : sphereIntegral hr (restrictPoly r (angular i j P)) = 0 := by
  have hd := eval_path_deriv (rotationPath r i j) (angularCoeff i j)
    (funext (rotationPath_zero r i j)) (rotationPath_deriv r i j) P
  rw [angular_sum i j hij P] at hd
  have hcomp := (sphereIntegral hr).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hconst : (fun t => sphereIntegral hr (aeval (rotationPath r i j t) P)) =
      fun _ : ℝ => sphereIntegral hr (restrictPoly r P) := by
    funext t
    simp only [sphereIntegral_apply, path_eval r i j hij]
    exact (surface_measurePreserving hr (coordinateRotation i j hij t)).integral_comp
      (sphereIsometry r (coordinateRotation i j hij t)).measurableEmbedding _
  change HasDerivAt (fun t => sphereIntegral hr (aeval (rotationPath r i j t) P)) _ _ at hcomp
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const _ _)


/- The Fischer decomposition uses the squared radius and the polynomial Laplacian. -/
private def radiusSqPoly : SpherePoly := ∑ i : Fin 3, X i ^ 2

private def polyLap : SpherePoly →ₗ[ℝ] SpherePoly :=
  ∑ i : Fin 3, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

private theorem polyLap_apply (P : SpherePoly) :
    polyLap P = ∑ i : Fin 3, pderiv i (pderiv i P) := by
  simp [polyLap, LinearMap.sum_apply]

private theorem radiusSqPoly_ne_zero : radiusSqPoly ≠ 0 := by
  intro h
  have hc := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℝ))) h
  norm_num [radiusSqPoly, Fin.sum_univ_three] at hc

private theorem radiusSqPoly_homogeneous : radiusSqPoly.IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X (R := ℝ) i).pow 2

private theorem polyLap_homogeneous {P : SpherePoly} {n : ℕ} (hP : P.IsHomogeneous n) :
    (polyLap P).IsHomogeneous (n-2) := by
  rw [polyLap_apply, show n - 2 = n - 1 - 1 by omega]
  exact IsHomogeneous.sum _ _ _ fun _ _ => hP.pderiv.pderiv

private theorem polyLap_homogeneous_small {P : SpherePoly} {n : ℕ}
    (hP : P.IsHomogeneous n) (hn : n < 2) : polyLap P = 0 := by
  rw [polyLap_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h := hP.pderiv (i := i)
  rw [show n-1 = 0 by omega, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

private theorem polyLap_radius_mul {P : SpherePoly} {n : ℕ} (hP : P.IsHomogeneous n) :
    polyLap (radiusSqPoly * P) = radiusSqPoly * polyLap P + (4*(n : ℝ)+6) • P := by
  have hE := hP.sum_X_mul_pderiv
  rw [show n • P = (n : ℝ) • P by norm_cast, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    Fin.sum_univ_three] at hE
  simp [polyLap_apply, radiusSqPoly, Fin.sum_univ_three, pderiv_mul, pderiv_pow,
    pderiv_X, Pi.single_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hp (i : Fin 3) : pderiv i (2 : SpherePoly) = 0 := by
    rw [show (2 : SpherePoly) = C (2 : ℝ) from (C_eq_coe_nat (R := ℝ) (σ := Fin 3) 2).symm, pderiv_C]
  simp only [hp, mul_zero, zero_add, add_zero]
  rw [show (C (4 : ℝ) : SpherePoly) = 4 from C_eq_coe_nat (R := ℝ) (σ := Fin 3) 4,
    show (C (6 : ℝ) : SpherePoly) = 6 from C_eq_coe_nat (R := ℝ) (σ := Fin 3) 6,
    ← C_eq_coe_nat (R := ℝ) (σ := Fin 3) n]
  linear_combination 4*hE

private theorem polyLap_radius_injective_aux (n : ℕ) (P : SpherePoly)
    (hP : P.IsHomogeneous n) (c : ℝ) (hc : 0 ≤ c)
    (h : polyLap (radiusSqPoly * P) + c • P = 0) : P = 0 := by
  induction n using Nat.strong_induction_on generalizing P c with
  | h n ih =>
    rw [polyLap_radius_mul hP, add_assoc, ← add_smul] at h
    set d : ℝ := 4*(n:ℝ)+6+c with hd
    have hdpos : 0 < d := by positivity
    have he : d • P = -(radiusSqPoly * polyLap P) := eq_neg_of_add_eq_zero_right h
    by_cases hn : n < 2
    · rw [polyLap_homogeneous_small hP hn, mul_zero, neg_zero] at he
      exact (smul_eq_zero.mp he).resolve_left hdpos.ne'
    let Q : SpherePoly := (-d⁻¹) • polyLap P
    have hQ : Q.IsHomogeneous (n-2) :=
      (homogeneousSubmodule _ _ _).smul_mem _ (polyLap_homogeneous hP)
    have hPQ : P = radiusSqPoly * Q := by
      dsimp [Q]
      rw [mul_smul_comm, neg_smul, ← smul_neg, ← he, smul_smul,
        inv_mul_cancel₀ hdpos.ne', one_smul]
    have hR : polyLap (radiusSqPoly * Q) + d • Q = 0 := by
      have h' := h
      rw [hPQ, ← mul_smul_comm, ← mul_add] at h'
      exact (mul_eq_zero.mp h').resolve_left radiusSqPoly_ne_zero
    rw [hPQ, ih (n-2) (by omega) Q hQ d hdpos.le hR, mul_zero]

private theorem homogeneous_split {n : ℕ} {P : SpherePoly} (hP : P.IsHomogeneous (n+2)) :
    ∃ H Q : SpherePoly, H.IsHomogeneous (n+2) ∧ polyLap H = 0 ∧
      Q.IsHomogeneous n ∧ P = H + radiusSqPoly * Q := by
  let W := homogeneousSubmodule (Fin 3) ℝ n
  letI : FiniteDimensional ℝ W := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) ℝ n)
  let T₀ : W →ₗ[ℝ] SpherePoly :=
    polyLap.comp ((LinearMap.mulLeft ℝ radiusSqPoly).comp W.subtype)
  have hT₀ (Q : W) : T₀ Q ∈ W := by
    change (polyLap (radiusSqPoly * Q.1)).IsHomogeneous n
    have h := polyLap_homogeneous (radiusSqPoly_homogeneous.mul
      (show Q.1.IsHomogeneous n from Q.2))
    simpa using h
  let T : W →ₗ[ℝ] W := T₀.codRestrict W hT₀
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro Q hQ
    apply Subtype.ext
    apply polyLap_radius_injective_aux n Q.1 Q.2 0 le_rfl
    have hh : polyLap (radiusSqPoly * Q.1) = 0 := congrArg Subtype.val hQ
    simpa using hh
  have hDP : polyLap P ∈ W := by
    change (polyLap P).IsHomogeneous n
    have h := polyLap_homogeneous hP
    simpa using h
  obtain ⟨Q, hQ⟩ := LinearMap.injective_iff_surjective.mp hT ⟨polyLap P, hDP⟩
  have hh : polyLap (radiusSqPoly * Q.1) = polyLap P := congrArg Subtype.val hQ
  refine ⟨P - radiusSqPoly * Q.1, Q.1, hP.sub ?_, by rw [map_sub, hh, sub_self], Q.2, by ring⟩
  simpa [Nat.add_comm] using radiusSqPoly_homogeneous.mul (show Q.1.IsHomogeneous n from Q.2)

private def polyPair {r : ℝ} (hr : 0 < r) (P Q : SpherePoly) : ℝ :=
  sphereIntegral hr (restrictPoly r (P*Q))

private theorem polyPair_eq_inner {r : ℝ} (hr : 0 < r) (P Q : SpherePoly) :
    polyPair hr P Q = ⟪polynomialRestriction hr P, polynomialRestriction hr Q⟫_ℝ := by
  rw [polyPair, sphereIntegral_apply, L2.inner_def, ← restrictPoly_toLp hr P,
    ← restrictPoly_toLp hr Q]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (μ := surfaceArea hr) (p := 2) (𝕜 := ℝ) (restrictPoly r P),
    ContinuousMap.coeFn_toLp (μ := surfaceArea hr) (p := 2) (𝕜 := ℝ) (restrictPoly r Q)] with x hx hy
  simp only [map_mul, ContinuousMap.mul_apply, Real.inner_apply, hx, hy]

private theorem angular_skew {r : ℝ} (hr : 0 < r) (i j : Fin 3) (hij : i ≠ j)
    (P Q : SpherePoly) :
    polyPair hr (angular i j P) Q = -polyPair hr P (angular i j Q) := by
  have hprod : angular i j (P*Q) = angular i j P * Q + P * angular i j Q := by
    simp only [angular, pderiv_mul]
    ring
  have h := angular_integral_zero hr i j hij (P*Q)
  rw [hprod, map_add, map_add] at h
  exact eq_neg_of_add_eq_zero_left h

/- The sum of squared rotation derivatives is symmetric on polynomial restrictions. -/
private def angularSqSum (P : SpherePoly) : SpherePoly :=
  angular 0 1 (angular 0 1 P) + angular 0 2 (angular 0 2 P) + angular 1 2 (angular 1 2 P)

private def eulerPoly (P : SpherePoly) : SpherePoly := ∑ i : Fin 3, X i * pderiv i P

private theorem angularSqSum_eq (P : SpherePoly) :
    angularSqSum P = radiusSqPoly * polyLap P - eulerPoly (eulerPoly P) - eulerPoly P := by
  simp [angularSqSum, angular, eulerPoly, radiusSqPoly, polyLap_apply, Fin.sum_univ_three,
    pderiv_mul, pderiv_X, Pi.single_apply]
  ring

private theorem eulerPoly_homogeneous {n : ℕ} {P : SpherePoly} (hP : P.IsHomogeneous n) :
    eulerPoly P = (n : ℝ) • P := by
  simpa only [eulerPoly, Nat.cast_smul_eq_nsmul] using hP.sum_X_mul_pderiv

private theorem eulerPoly_smul (c : ℝ) (P : SpherePoly) :
    eulerPoly (c • P) = c • eulerPoly P := by
  simp only [eulerPoly, Algebra.smul_def, MvPolynomial.algebraMap_eq, pderiv_C_mul, Finset.mul_sum];
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem angularSqSum_harmonic {n : ℕ} {P : SpherePoly} (hP : P.IsHomogeneous n)
    (hΔ : polyLap P = 0) : angularSqSum P = (-(n : ℝ) * ((n : ℝ)+1)) • P := by
  rw [angularSqSum_eq, hΔ, mul_zero]
  conv_lhs => rw [eulerPoly_homogeneous hP, eulerPoly_smul, eulerPoly_homogeneous hP]
  rw [smul_smul, zero_sub, ← neg_smul, ← sub_smul]
  congr 1
  ring

private theorem angularSqSum_symm {r : ℝ} (hr : 0 < r) (P Q : SpherePoly) :
    polyPair hr (angularSqSum P) Q = polyPair hr P (angularSqSum Q) := by
  have h (i j : Fin 3) (hij : i ≠ j) :
      polyPair hr (angular i j (angular i j P)) Q =
        polyPair hr P (angular i j (angular i j Q)) := by
    rw [angular_skew hr i j hij, angular_skew hr i j hij, neg_neg]
  unfold angularSqSum
  unfold polyPair at h ⊢
  simp only [add_mul, mul_add, map_add]
  rw [h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)]

private theorem polynomial_harmonic_orthogonal {r : ℝ} (hr : 0 < r)
    {n m : ℕ} (hnm : n ≠ m) {P Q : SpherePoly} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous m) (hΔP : polyLap P = 0) (hΔQ : polyLap Q = 0) :
    ⟪polynomialRestriction hr P, polynomialRestriction hr Q⟫_ℝ = 0 := by
  have h := angularSqSum_symm hr P Q
  rw [angularSqSum_harmonic hP hΔP, angularSqSum_harmonic hQ hΔQ] at h
  have hsmul₁ (c : ℝ) (P Q : SpherePoly) : polyPair hr (c • P) Q = c * polyPair hr P Q := by
    simp only [polyPair, smul_mul_assoc, map_smul, smul_eq_mul]
  have hsmul₂ (c : ℝ) (P Q : SpherePoly) : polyPair hr P (c • Q) = c * polyPair hr P Q := by
    simp only [polyPair, mul_smul_comm, map_smul, smul_eq_mul]
  rw [hsmul₁, hsmul₂] at h
  have hinj : -(n : ℝ) * ((n : ℝ)+1) ≠ -(m : ℝ) * ((m : ℝ)+1) := by
    have hn : (0 : ℝ) ≤ n := by positivity
    have hm : (0 : ℝ) ≤ m := by positivity
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have hh : (n : ℝ) < m := by exact_mod_cast hlt
      have ht := mul_lt_mul_of_pos_of_nonneg' (show (n : ℝ) < m from hh)
        (show (n : ℝ)+1 ≤ (m : ℝ)+1 by linarith) (by linarith : 0 < (n : ℝ)+1) hm
      intro he
      nlinarith only [ht, he]
    · have hh : (m : ℝ) < n := by exact_mod_cast hgt
      have ht := mul_lt_mul_of_pos_of_nonneg' (show (m : ℝ) < n from hh)
        (show (m : ℝ)+1 ≤ (n : ℝ)+1 by linarith) (by linarith : 0 < (m : ℝ)+1) hn
      intro he
      nlinarith only [ht, he]
  rw [← polyPair_eq_inner]
  exact (mul_eq_zero.mp (show
    (-(n : ℝ) * ((n : ℝ)+1) - (-(m : ℝ) * ((m : ℝ)+1))) * polyPair hr P Q = 0 from by
      rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hinj)

private def polyToLp {r : ℝ} (hr : 0 < r) : SpherePoly →ₗ[ℝ] SphereL2 hr :=
  (ContinuousMap.toLp 2 (surfaceArea hr) ℝ).toLinearMap.comp (restrictPoly r).toLinearMap

private theorem polyToLp_apply {r : ℝ} (hr : 0 < r) (P : SpherePoly) :
    polyToLp hr P = polynomialRestriction hr P := restrictPoly_toLp hr P

private def harmonicPoly (n : ℕ) : Submodule ℝ SpherePoly :=
  homogeneousSubmodule (Fin 3) ℝ n ⊓ polyLap.ker

private theorem harmonicSubspace_eq {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (harmonicSubspace hr n).toSubmodule = (harmonicPoly n).map (polyToLp hr) := by
  let W := (harmonicPoly n).map (polyToLp hr)
  letI : FiniteDimensional ℝ (homogeneousSubmodule (Fin 3) ℝ n) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) ℝ n)
  letI : FiniteDimensional ℝ (harmonicPoly n) :=
    Submodule.finiteDimensional_of_le (show harmonicPoly n ≤ _ from inf_le_left)
  have hgen : { f | ∃ P : SpherePoly, P.IsHomogeneous n ∧
        (∑ i : Fin 3, pderiv i (pderiv i P)) = 0 ∧ polynomialRestriction hr P = f } =
      (W : Set (SphereL2 hr)) := by
    ext f
    change (∃ P : SpherePoly, P.IsHomogeneous n ∧ _ ∧ _) ↔
      ∃ P : SpherePoly, (P.IsHomogeneous n ∧ polyLap P = 0) ∧ polyToLp hr P = f
    simp only [polyLap_apply, polyToLp_apply, and_assoc]
  change (Submodule.span ℝ _).topologicalClosure = W
  rw [hgen, Submodule.span_eq, W.closed_of_finiteDimensional.submodule_topologicalClosure_eq]

private def harm (r : ℝ) (hr : 0 < r) (n : ℕ) : Submodule ℝ (SphereL2 hr) :=
  (harmonicSubspace hr n).toSubmodule

private theorem polyToLp_mem_harm {r : ℝ} (hr : 0 < r) {n : ℕ} {P : SpherePoly}
    (hP : P.IsHomogeneous n) (hΔ : polyLap P = 0) : polyToLp hr P ∈ harm r hr n := by
  change polyToLp hr P ∈ (harmonicSubspace hr n).toSubmodule
  rw [harmonicSubspace_eq]
  exact ⟨P, ⟨hP, hΔ⟩, rfl⟩

private theorem restrict_radiusSqPoly (r : ℝ) :
    restrictPoly r radiusSqPoly = algebraMap ℝ C(Sphere r, ℝ) (r^2) := by
  ext x
  have hx : ‖(x : Ambient)‖ = r := by simpa [Metric.mem_sphere] using x.property
  have h := EuclideanSpace.real_norm_sq_eq (x : Ambient)
  rw [hx] at h
  simpa [radiusSqPoly, restrictPoly_apply, map_sum, map_pow] using h.symm

private theorem homogeneous_mem_iSup {r : ℝ} (hr : 0 < r) (n : ℕ) (P : SpherePoly)
    (hP : P.IsHomogeneous n) :
    polyToLp hr P ∈ ⨆ i, harm r hr i := by
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hn : n < 2
    · exact Submodule.mem_iSup_of_mem n (polyToLp_mem_harm hr hP (polyLap_homogeneous_small hP hn))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    have hP' : P.IsHomogeneous (m+2) := by simpa [Nat.add_comm] using hP
    obtain ⟨H, Q, hH₁, hH₂, hQ, hPQ⟩ := homogeneous_split hP'
    have hmul : polyToLp hr (radiusSqPoly * Q) = r^2 • polyToLp hr Q := by
      change ContinuousMap.toLp 2 (surfaceArea hr) ℝ (restrictPoly r (radiusSqPoly * Q)) = _
      rw [map_mul, restrict_radiusSqPoly, ← Algebra.smul_def, map_smul]
      rfl
    rw [hPQ, map_add, hmul]
    exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem (m+2) (polyToLp_mem_harm hr hH₁ hH₂))
      (Submodule.smul_mem _ _ (ih m (by omega) Q hQ))

private theorem poly_mem_iSup {r : ℝ} (hr : 0 < r) (P : SpherePoly) :
    polyToLp hr P ∈ ⨆ i, harm r hr i := by
  rw [← sum_homogeneousComponent (φ := P), map_sum]
  exact Submodule.sum_mem _ fun i _ => homogeneous_mem_iSup hr i _ (homogeneousComponent_isHomogeneous ..)

private theorem harmonic_total {r : ℝ} (hr : 0 < r) :
    (⨆ i, harm r hr i).topologicalClosure = ⊤ := by
  let A := (restrictPoly r).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have h : ∃ i : Fin 3, WithLp.ofLp (x : Ambient) i ≠ WithLp.ofLp (y : Ambient) i := by
      by_contra! h
      exact hxy (Subtype.ext (WithLp.ofLp_injective 2 (_root_.funext h)))
    obtain ⟨i, hi⟩ := h
    exact ⟨_, ⟨sphereCoord r i, ⟨X i, aeval_X _ _⟩, rfl⟩, hi⟩
  have hd : A.toSubmodule.topologicalClosure = ⊤ :=
    congrArg Subalgebra.toSubmodule
      (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep)
  let T : C(Sphere r, ℝ) →L[ℝ] SphereL2 hr := ContinuousMap.toLp 2 (surfaceArea hr) ℝ
  have hT : DenseRange T := ContinuousMap.toLp_denseRange _ _ ℝ (by norm_num)
  have hm : (A.toSubmodule.map T.toLinearMap).topologicalClosure = ⊤ :=
    hT.topologicalClosure_map_submodule hd
  rw [eq_top_iff, ← hm]
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
  exact poly_mem_iSup hr P


open Filter

/- Choose the first cutoff whose bound reaches half the value being estimated.
The preceding cutoff forces the corresponding residual to account for that value. -/
private theorem cutoff_pointwise {p b A : ℝ} (hp : 2 < p) (hb : 1 < b) (hA : 0 < A)
    (v : ℝ) (a : ℕ → ℝ) (ha : ∀ k, ‖a k‖ ≤ A * b^k) :
    ENNReal.ofReal (‖v‖ ^ p) ≤
      ENNReal.ofReal (4 * (2*A*b)^(p-2)) *
        (ENNReal.ofReal (‖v‖^2) +
          ∑' k : ℕ, ENNReal.ofReal (((b^(p-2))^k) * ‖v-a k‖^2)) := by
  let C := 4 * (2*A*b)^(p-2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp2 : 0 ≤ p-2 := by linarith
  have hpow : ‖v‖ ^ p = ‖v‖^2 * ‖v‖^(p-2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (norm_nonneg v) (by norm_num) hp2]
    congr 1
    push_cast
    ring
  have hb0 : 0 < b := by linarith
  by_cases hv : ‖v‖ ≤ 2*A*b
  · have hb : ‖v‖ ^ p ≤ C * ‖v‖^2 := by
      rw [hpow]
      calc
        _ ≤ ‖v‖^2 * (2*A*b)^(p-2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hv hp2) (sq_nonneg _)
        _ ≤ _ := by
          have hn : 0 ≤ ‖v‖^2 * (2*A*b)^(p-2) := by positivity
          dsimp [C]
          calc
            _ ≤ 4 * (‖v‖^2 * (2*A*b)^(p-2)) :=
              le_mul_of_one_le_left hn (by norm_num)
            _ = _ := by simp only [Real.norm_eq_abs]; ring
    exact (ENNReal.ofReal_le_ofReal hb).trans (by rw [ENNReal.ofReal_mul hC]; gcongr; exact le_self_add)
  have hex : ∃ k : ℕ, ‖v‖ ≤ 2*A*b^k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖v‖ / (2*A)) hb
    exact ⟨k, by nlinarith [(div_lt_iff₀ (by positivity : 0 < 2*A)).mp hk]⟩
  let n := Nat.find hex
  have hn : ‖v‖ ≤ 2*A*b^n := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, pow_zero, mul_one] at hn
    exact hv (hn.trans (by nlinarith))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hl : 2*A*b^k < ‖v‖ := lt_of_not_ge (Nat.find_min hex (by omega : k < n))
  have hu : ‖v‖ ≤ (2*A*b)*b^k := by rw [hk, pow_succ] at hn; convert hn using 1 <;> ring
  have htail : ‖v‖ ≤ 2 * ‖v-a k‖ := by
    have ht := norm_add_le (v-a k) (a k)
    rw [sub_add_cancel] at ht
    linarith [ha k]
  have hrpow : (((2*A*b)*b^k) ^ (p-2)) =
      (2*A*b)^(p-2) * (b^(p-2))^k := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast_mul hb0.le, mul_comm (k : ℝ) (p-2),
      Real.rpow_mul hb0.le, Real.rpow_natCast]
  have hb : ‖v‖ ^ p ≤ C * (b^(p-2))^k * ‖v-a k‖^2 := by
    rw [hpow]
    calc
      _ ≤ (2*‖v-a k‖)^2 * ((2*A*b)*b^k)^(p-2) := by gcongr
      _ = _ := by rw [hrpow]; dsimp [C]; ring
  calc
    _ ≤ ENNReal.ofReal (C * ((b^(p-2))^k * ‖v-a k‖^2)) := by
      apply ENNReal.ofReal_le_ofReal
      rwa [← mul_assoc]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hC]
      gcongr
      exact (ENNReal.le_tsum k).trans le_add_self

private theorem integral_enorm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) = ENNReal.ofReal (‖f‖^2) := by
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have h := lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := (f : X → ℝ)) (μ := μ)
    (q := 2) (by norm_num)
  rw [← h2, ← eLpNorm_eq_eLpNorm' (by norm_num) (by simp)] at h
  simp only [h2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h
  rw [h, ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

private theorem cutoff_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p b A : ℝ} (hp : 2 < p) (hb : 1 < b) (hA : 0 < A)
    (f : Lp ℝ 2 μ) (a : ℕ → Lp ℝ 2 μ)
    (ha : ∀ k, ∀ᵐ x ∂μ, ‖a k x‖ ≤ A * b^k)
    (hs : Summable fun k : ℕ => (b^(p-2))^k * ‖f - a k‖^2) :
    MemLp (⇑f) (ENNReal.ofReal p) μ ∧
    (lpNorm (⇑f) (ENNReal.ofReal p) μ)^p ≤
      4*(2*A*b)^(p-2) * (‖f‖^2 + ∑' k : ℕ, (b^(p-2))^k * ‖f-a k‖^2) := by
  let C := 4 * (2*A*b)^(p-2)
  let q := b^(p-2)
  have hb0 : 0 < b := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hq : 0 ≤ q := Real.rpow_nonneg hb0.le _
  have hp0 : 0 < p := by linarith
  let U (g : Lp ℝ 2 μ) (x : X) := ‖g x‖ₑ ^ (2 : ℕ)
  have hU (g : Lp ℝ 2 μ) : AEMeasurable (U g) μ :=
    (Lp.aestronglyMeasurable g).aemeasurable.enorm.pow_const _
  have hpt : ∀ᵐ x ∂μ, ‖f x‖ₑ ^ p ≤ ENNReal.ofReal C *
      (U f x + ∑' k : ℕ, ENNReal.ofReal (q^k) * U (f-a k) x) := by
    have hcoe : ∀ᵐ x ∂μ, ∀ k, (f-a k) x = f x - a k x := ae_all_iff.mpr (fun k => Lp.coeFn_sub f (a k))
    filter_upwards [ae_all_iff.mpr ha, hcoe] with x hx hx'
    have h := cutoff_pointwise hp hb hA (f x) (fun k => a k x) hx
    simp only [U, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (pow_nonneg hq _), hx']
    exact h
  have hIq (k : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (q^k) * U (f-a k) x) μ :=
    aemeasurable_const.mul (hU _)
  have hI : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ≤
      ENNReal.ofReal (C * (‖f‖^2 + ∑' k : ℕ, q^k * ‖f-a k‖^2)) := by
    apply (lintegral_mono_ae hpt).trans
    have hmeas : AEMeasurable (fun x => U f x + ∑' k : ℕ, ENNReal.ofReal (q^k) * U (f-a k) x) μ :=
      (hU f).add (AEMeasurable.tsum hIq)
    rw [lintegral_const_mul'' _ hmeas,
      lintegral_add_left' (hU f), lintegral_tsum hIq, integral_enorm_sq,
      ENNReal.ofReal_mul hC, ENNReal.ofReal_add (sq_nonneg _) (tsum_nonneg (fun k => by positivity)),
      ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
    gcongr with k
    rw [lintegral_const_mul'' _ (hU _), integral_enorm_sq, ENNReal.ofReal_mul (pow_nonneg hq _)]
  have hnorm : eLpNorm (⇑f) (ENNReal.ofReal p) μ =
      (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1/p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
  have hf : MemLp (⇑f) (ENNReal.ofReal p) μ := by
    refine ⟨Lp.aestronglyMeasurable f, ?_⟩
    rw [hnorm]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hI.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hf, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (by positivity)),
    ← ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg hp0.le, ofReal_lpNorm hf, hnorm, ← ENNReal.rpow_mul]
  have h1 : 1/p*p = 1 := by field_simp
  rwa [h1, ENNReal.rpow_one]


private theorem harmonic_orthogonal {r : ℝ} (hr : 0 < r) (hoff :
    ∀ {n m : ℕ}, n ≠ m → ∀ {P Q : SpherePoly}, P.IsHomogeneous n →
      Q.IsHomogeneous m → polyLap P = 0 → polyLap Q = 0 →
      ⟪polynomialRestriction hr P, polynomialRestriction hr Q⟫_ℝ = 0) :
    OrthogonalFamily ℝ (fun n => harm r hr n) (fun n => (harm r hr n).subtypeₗᵢ) := by
  intro n m hnm x y
  have hx : x.1 ∈ (harmonicSubspace hr n).toSubmodule := x.2
  have hy : y.1 ∈ (harmonicSubspace hr m).toSubmodule := y.2
  rw [harmonicSubspace_eq] at hx hy
  obtain ⟨P, ⟨hP, hΔP⟩, hPx⟩ := hx
  obtain ⟨Q, ⟨hQ, hΔQ⟩, hQy⟩ := hy
  change ⟪x.1, y.1⟫_ℝ = 0
  rw [← hPx, ← hQy, polyToLp_apply, polyToLp_apply]
  exact hoff hnm hP hQ hΔP hΔQ

private def harmProj {r : ℝ} (hr : 0 < r) (f : SphereL2 hr) (n : ℕ) : SphereL2 hr :=
  (harmonicSubspace hr n).toSubmodule.starProjection f

/- The orthogonal harmonic subspaces span the entire surface L² space. -/
private theorem harmonic_projection_data {r : ℝ} (hr : 0 < r)
    (horth : OrthogonalFamily ℝ (fun n => harm r hr n) (fun n => (harm r hr n).subtypeₗᵢ))
    (f : SphereL2 hr) :
    HasSum (fun n => ‖harmProj hr f n‖^2) (‖f‖^2) ∧
    (∀ s : Finset ℕ, ‖∑ n ∈ s, harmProj hr f n‖^2 = ∑ n ∈ s, ‖harmProj hr f n‖^2) ∧
    (∀ s : Finset ℕ, ‖f - ∑ n ∈ s, harmProj hr f n‖^2 =
      ‖f‖^2 - ∑ n ∈ s, ‖harmProj hr f n‖^2) := by
  classical
  letI (n : ℕ) : CompleteSpace (harm r hr n) := (harmonicSubspace hr n).isClosed'.completeSpace_coe
  let H := IsHilbertSum.mkInternal (harm r hr) horth (le_of_eq ((harmonic_total hr).symm))
  let E := H.linearIsometryEquiv
  let v := E f
  have hv (n : ℕ) : (v n : SphereL2 hr) = harmProj hr f n := by
    change _ = (harm r hr n).starProjection f
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (v n).2
    intro w hw
    let u : harm r hr n := ⟨w, hw⟩
    have he : E.symm (lp.single 2 n u) = w := H.linearIsometryEquiv_symm_apply_single u
    have hi : ⟪w, f⟫_ℝ = ⟪u, v n⟫_ℝ := by
      calc
        _ = ⟪E.symm (lp.single 2 n u), E.symm v⟫_ℝ := by rw [he, E.symm_apply_apply]
        _ = ⟪lp.single 2 n u, v⟫_ℝ := E.symm.inner_map_map _ _
        _ = _ := lp.inner_single_left n u v
    have hinner : ⟪w, (v n : SphereL2 hr)⟫_ℝ = ⟪u, v n⟫_ℝ := rfl
    rw [inner_sub_left, real_inner_comm w f, real_inner_comm w (v n : SphereL2 hr), hi, hinner, sub_self]
  have hcoe (n : ℕ) : ‖v n‖ = ‖harmProj hr f n‖ := by
    change ‖(v n : SphereL2 hr)‖ = _
    rw [hv]
  have hV (n : ℕ) : (harm r hr n).subtypeₗᵢ (v n) = harmProj hr f n := hv n
  have hnormv : ‖v‖ = ‖f‖ := E.norm_map _
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hsum := lp.hasSum_norm h2 v
    simpa only [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      hnormv, hcoe] using hsum
  · intro s
    simpa only [hV, hcoe] using (horth.norm_sum (fun n => v n) s)
  · intro s
    have hmap : E.symm (∑ i ∈ s, lp.single 2 i (v i)) = ∑ i ∈ s, harmProj hr f i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (H.linearIsometryEquiv_symm_apply_single (v i)).trans (hv i)
    have hnorm : ‖f - ∑ i ∈ s, harmProj hr f i‖ =
        ‖v - ∑ i ∈ s, lp.single 2 i (v i)‖ := by
      rw [← hmap, ← E.symm_apply_apply f]
      change ‖E.symm v - E.symm _‖ = _
      rw [← map_sub, E.symm.norm_map]
    rw [hnorm]
    have htail := lp.norm_compl_sum_single h2 v s
    simpa only [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, hnormv, hcoe] using htail

/- For each spectral degree, only finitely many dyadic residuals contain it. -/
private theorem dyadic_geom_bound {s : ℝ} (hs : 0 < s) (L n : ℕ) :
    (∑ k ∈ (Finset.range L).filter (fun k => 2^(k+1) ≤ n), ((2 : ℝ)^s)^k) ≤
      ((n : ℝ)+1)^s / ((2 : ℝ)^s-1) := by
  let j := Nat.log 2 (n+1)
  have hq : 1 < (2 : ℝ)^s := Real.one_lt_rpow (by norm_num) hs
  have hle : (Finset.range L).filter (fun k => 2^(k+1) ≤ n) ⊆ Finset.range j := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    have hj := Nat.le_log_of_pow_le (by decide : 1 < 2) (hk.2.trans (Nat.le_succ n))
    exact hj
  calc
    _ ≤ ∑ k ∈ Finset.range j, ((2 : ℝ)^s)^k :=
      Finset.sum_le_sum_of_subset_of_nonneg hle (fun k _ _ => by positivity)
    _ = (((2 : ℝ)^s)^j - 1) / ((2 : ℝ)^s - 1) :=
      (eq_div_iff (sub_ne_zero.mpr hq.ne')).mpr (geom_sum_mul _ j)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have hj := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      have hj' : (2 : ℝ)^j ≤ (n : ℝ)+1 := by exact_mod_cast hj
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ)^j) hj' hs.le
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        mul_comm (j : ℝ) s, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        Real.rpow_natCast] at h
      linarith

private theorem dyadic_tail_bound {s : ℝ} (hs : 0 < s)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hu₀ : Summable u)
    (hu₁ : Summable (fun n : ℕ => ((n : ℝ)+1)^s * u n)) :
    let q := (2 : ℝ)^s
    let tails := fun k : ℕ => q^k * (∑' n : ℕ, if 2^(k+1) ≤ n then u n else 0)
    Summable tails ∧ (∑' k : ℕ, tails k) ≤ (∑' n : ℕ, ((n : ℝ)+1)^s * u n) / (q-1) := by
  dsimp only
  let q := (2 : ℝ)^s
  let F (k n : ℕ) := if 2^(k+1) ≤ n then q^k * u n else 0
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hs
  have hnonneg (k n : ℕ) : 0 ≤ F k n := by
    unfold F
    split_ifs <;> first | exact mul_nonneg (by positivity) (hu n) | exact le_rfl
  have hsum (k : ℕ) : Summable (F k) := by
    apply Summable.of_nonneg_of_le (hnonneg k) _ (hu₀.mul_left (q^k))
    intro n
    change F k n ≤ q^k * u n
    unfold F
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (by positivity) (hu n)
  have htsum (k : ℕ) : q^k * (∑' n : ℕ, if 2^(k+1) ≤ n then u n else 0) = ∑' n, F k n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold F
    split_ifs <;> simp
  change Summable (fun k : ℕ => q^k * (∑' n : ℕ, if 2^(k+1) ≤ n then u n else 0)) ∧
    _ ≤ (∑' n : ℕ, ((n : ℝ)+1)^s * u n) / (q-1)
  rw [show (fun k : ℕ => q^k * (∑' n : ℕ, if 2^(k+1) ≤ n then u n else 0)) =
    (fun k : ℕ => ∑' n, F k n) from funext htsum]
  have hpartial (L : ℕ) :
      ∑ k ∈ Finset.range L, ∑' n, F k n ≤ (∑' n : ℕ, ((n : ℝ)+1)^s * u n) / (q-1) := by
    rw [← Summable.tsum_finsetSum (fun k _ => hsum k), div_eq_mul_inv, ← tsum_mul_right]
    apply Summable.tsum_le_tsum _ (summable_sum fun k _ => hsum k) (hu₁.mul_right _)
    intro n
    calc
      _ = (∑ k ∈ (Finset.range L).filter (fun k => 2^(k+1) ≤ n), q^k) * u n := by
        rw [Finset.sum_mul, Finset.sum_filter]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (dyadic_geom_bound hs L n) (hu n)
        simpa [q, div_eq_mul_inv, mul_right_comm] using h
  have hnn : ∀ k, 0 ≤  ∑' n, F k n := fun k => tsum_nonneg (hnonneg k)
  exact ⟨summable_of_sum_range_le hnn hpartial, Real.tsum_le_of_sum_range_le hnn hpartial⟩

private theorem proj_in_degree {r : ℝ} (hr : 0 < r) (f : SphereL2 hr) {n N : ℕ} (hn : n ≤ N) :
    harmProj hr f n ∈ (degreePoly N).map (polyToLp hr) := by
  have h : harmProj hr f n ∈ (harmonicSubspace hr n).toSubmodule :=
    Submodule.starProjection_apply_mem _ _
  rw [harmonicSubspace_eq] at h
  obtain ⟨P, ⟨hP, _⟩, he⟩ := h
  exact ⟨P, hP.totalDegree_le.trans hn, he⟩

private theorem spectralSum_ae_bound {r : ℝ} (hr : 0 < r) (K : ℝ)
    (hK : ∀ (N : ℕ) (P : SpherePoly), P.totalDegree ≤ N →
      ∀ x : Sphere r, ‖restrictPoly r P x‖ ≤ K * (N+1) * ‖polynomialRestriction hr P‖)
    (f : SphereL2 hr) (s : Finset ℕ) (N : ℕ) (hs : ∀ n ∈ s, n ≤ N) :
    ∀ᵐ x ∂surfaceArea hr, ‖(∑ n ∈ s, harmProj hr f n : SphereL2 hr) x‖ ≤
      K * (N+1) * ‖∑ n ∈ s, harmProj hr f n‖ := by
  have hm : (∑ n ∈ s, harmProj hr f n) ∈ (degreePoly N).map (polyToLp hr) :=
    Submodule.sum_mem _ (fun n hn => proj_in_degree hr f (hs n hn))
  obtain ⟨P, hP, he⟩ := hm
  rw [← he, polyToLp_apply, ← restrictPoly_toLp hr]
  filter_upwards [ContinuousMap.coeFn_toLp (μ := surfaceArea hr) (p := 2) (𝕜 := ℝ)
    (restrictPoly r P)] with x hx
  rw [hx, restrictPoly_toLp hr]
  exact hK N P hP x

private def lowCut {r : ℝ} (hr : 0 < r) (f : SphereL2 hr) (k : ℕ) : SphereL2 hr :=
  ∑ n ∈ Finset.range (2^(k+1)), harmProj hr f n

/- On each dyadic band, the spectral weight offsets the growth of the evaluation norm. -/
private theorem spectralBand_ae_bound {r : ℝ} (hr : 0 < r) {α K S : ℝ}
    (hα : 0 ≤ α) (hK₀ : 0 < K) (hS : 0 ≤ S)
    (hK : ∀ (N : ℕ) (P : SpherePoly), P.totalDegree ≤ N →
      ∀ x : Sphere r, ‖restrictPoly r P x‖ ≤ K * (N+1) * ‖polynomialRestriction hr P‖)
    (f : SphereL2 hr)
    (horth : ∀ s : Finset ℕ, ‖∑ n ∈ s, harmProj hr f n‖^2 = ∑ n ∈ s, ‖harmProj hr f n‖^2)
    (hw : Summable (fun n : ℕ => ((n : ℝ)+1)^(2*α) * ‖harmProj hr f n‖^2))
    (hE : (∑' n : ℕ, ((n : ℝ)+1)^(2*α) * ‖harmProj hr f n‖^2) ≤ S^2)
    (j : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, 2^j ≤ n+1 ∧ n < 2^(j+1)) :
    ∀ᵐ x ∂surfaceArea hr, ‖(∑ n ∈ s, harmProj hr f n : SphereL2 hr) x‖ ≤
      (2*K*S) * ((2 : ℝ)^(1-α))^j := by
  let M : ℝ := (2 : ℝ)^j
  let F : SphereL2 hr := ∑ n ∈ s, harmProj hr f n
  have hM : 0 < M := by positivity
  have hW : M^(2*α) * ‖F‖^2 ≤ S^2 := by
    change M^(2*α) * ‖∑ n ∈ s, harmProj hr f n‖^2 ≤ _
    rw [horth, Finset.mul_sum]
    apply le_trans _ hE
    refine (Finset.sum_le_sum fun n hn => ?_).trans (hw.sum_le_tsum s (fun n hn => by positivity))
    have hn' : M ≤ (n : ℝ)+1 := by
      dsimp [M]
      exact_mod_cast (hs n hn).1
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hM.le hn' (by positivity)) (sq_nonneg _)
  have hF : M^α * ‖F‖ ≤ S := by
    apply (sq_le_sq₀ (by positivity) hS).mp
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hM.le, mul_comm α,
      show ((2 : ℕ) : ℝ) = 2 by norm_num]
    exact hW
  let N : ℕ := 2^(j+1)-1
  have hN : (N:ℝ)+1 = 2*M := by
    have h₂ : N+1 = 2^(j+1) := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
    have h₂' : (N:ℝ)+1 = (2:ℝ)^(j+1) := by exact_mod_cast h₂
    rw [h₂', pow_succ, mul_comm]
  filter_upwards [spectralSum_ae_bound hr K hK f s N
      (fun n hn => by have := (hs n hn).2; dsimp [N]; omega)] with x hx
  change ‖F x‖ ≤ _ at hx ⊢
  refine hx.trans ?_
  rw [hN]
  have hpow : ((2 : ℝ)^(1-α))^j = M / M^α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (1-α), Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_sub hM, Real.rpow_one]
  rw [hpow]
  have hF' : ‖F‖ ≤ S / M^α := (le_div_iff₀ (by positivity)).2 (by rwa [mul_comm])
  calc
    _ ≤ K * (2*M) * (S / M^α) := mul_le_mul_of_nonneg_left hF' (by positivity)
    _ = _ := by ring

private theorem lowCut_ae_bound {r : ℝ} (hr : 0 < r) {α K S : ℝ}
    (hα : 0 ≤ α) (hα₁ : α < 1) (hK₀ : 0 < K) (hS : 0 ≤ S)
    (hK : ∀ (N : ℕ) (P : SpherePoly), P.totalDegree ≤ N →
      ∀ x : Sphere r, ‖restrictPoly r P x‖ ≤ K * (N+1) * ‖polynomialRestriction hr P‖)
    (f : SphereL2 hr)
    (horth : ∀ s : Finset ℕ, ‖∑ n ∈ s, harmProj hr f n‖^2 = ∑ n ∈ s, ‖harmProj hr f n‖^2)
    (hw : Summable (fun n : ℕ => ((n : ℝ)+1)^(2*α) * ‖harmProj hr f n‖^2))
    (hE : (∑' n : ℕ, ((n : ℝ)+1)^(2*α) * ‖harmProj hr f n‖^2) ≤ S^2)
    (k : ℕ) :
    let b := (2 : ℝ)^(1-α)
    ∀ᵐ x ∂surfaceArea hr, ‖lowCut hr f k x‖ ≤ (2*K*S*b/(b-1)) * b^k := by
  let b := (2 : ℝ)^(1-α)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by linarith)
  have hB : ∀ k : ℕ, ∀ᵐ x ∂surfaceArea hr, ‖lowCut hr f k x‖ ≤
      (2*K*S) * (∑ j ∈ Finset.range (k+1), b^j) := by
    intro k
    induction k with
    | zero =>
      simpa [lowCut] using spectralBand_ae_bound hr hα hK₀ hS hK f horth hw hE 0
        (Finset.range 2) (fun n hn => ⟨by omega, Finset.mem_range.mp hn⟩)
    | succ k ih =>
      let s := Finset.Ico (2^(k+1)) (2^(k+1+1))
      have hmem : ∀ n ∈ s, 2^(k+1) ≤ n+1 ∧ n < 2^(k+1+1) := by
        intro n hn
        obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn
        exact ⟨hl.trans (Nat.le_succ _), hu⟩
      have hdecomp : lowCut hr f (k+1) = lowCut hr f k + ∑ n ∈ s, harmProj hr f n := by
        unfold lowCut
        exact (Finset.sum_range_add_sum_Ico _ (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega))).symm
      rw [hdecomp]
      filter_upwards [ih, spectralBand_ae_bound hr hα hK₀ hS hK f horth hw hE (k+1) s hmem,
        Lp.coeFn_add (lowCut hr f k) (∑ n ∈ s, harmProj hr f n)] with x h₁ h₂ h₃
      rw [h₃]
      refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
      change (2*K*S) * (∑ j ∈ Finset.range (k+1), b^j) + (2*K*S) * b^(k+1) =
        (2*K*S) * (∑ j ∈ Finset.range (k+1+1), b^j)
      rw [Finset.sum_range_succ (fun j : ℕ => b^j) (k+1), mul_add]
  filter_upwards [hB k] with x hx
  refine hx.trans ?_
  have hg := (eq_div_iff (sub_ne_zero.mpr hb.ne')).mpr (geom_sum_mul b (k+1))
  rw [hg]
  calc
    _ ≤ (2*K*S) * (b^(k+1)/(b-1)) := by
      gcongr
      exact sub_le_self _ zero_le_one
    _ = _ := by rw [pow_succ]; ring

private def energyFactor (r : ℝ) : ℝ := 2 * max 1 (r^2)

private theorem weighted_energy {r : ℝ} (hr : 0 < r) {α : ℝ} (hα : 0 ≤ α)
    (f : SphereL2 hr) (hf : memSobolev hr α f) :
    Summable (fun n : ℕ => ((n : ℝ)+1)^(2*α) * ‖harmProj hr f n‖^2) ∧
    (∑' n : ℕ, ((n : ℝ)+1)^(2*α) * ‖harmProj hr f n‖^2) ≤
      (Real.sqrt ((energyFactor r)^α) * sobolevNorm hr α f)^2 := by
  have hD : 0 < energyFactor r := by unfold energyFactor; positivity
  have hterm (n : ℕ) : ((n : ℝ)+1)^(2*α) * ‖harmProj hr f n‖^2 ≤
      (energyFactor r)^α * sobolevEnergy hr α f n := by
    let y : ℝ := n
    have hy : 0 ≤ y := Nat.cast_nonneg _
    have ht : 0 ≤ y * (y+1) / r^2 := by positivity
    have hbase : (y+1)^2 ≤ energyFactor r * (1 + y*(y+1)/r^2) := by
      calc
        _ ≤ 2 * (1 + y*(y+1)) := by nlinarith [sq_nonneg y]
        _ ≤ 2 * (max 1 (r^2) + max 1 (r^2) * (y*(y+1)/r^2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add (le_max_left _ _) (by
            calc
              y*(y+1) = r^2 * (y*(y+1)/r^2) := by field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
        _ = _ := by unfold energyFactor; ring
    have h := Real.rpow_le_rpow (sq_nonneg _) hbase hα
    rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_natCast_mul (by positivity : 0 ≤ y+1)] at h
    change (y+1)^(2*α) * ‖harmProj hr f n‖^2 ≤ _
    unfold sobolevEnergy
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hsum := hf.mul_left ((energyFactor r)^α)
  have hw := Summable.of_nonneg_of_le (fun n => by positivity) hterm hsum
  refine ⟨hw, (hw.tsum_le_tsum hterm hsum).trans_eq ?_⟩
  rw [tsum_mul_left, mul_pow, Real.sq_sqrt (by positivity), sobolevNorm,
    Real.sq_sqrt (tsum_nonneg (fun n => by
      unfold sobolevEnergy
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))]

private theorem tail_series {u : ℕ → ℝ} (hu : Summable u) (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then u n else 0) = (∑' n, u n) - ∑ n ∈ Finset.range N, u n := by
  have h := hu.sum_add_tsum_subtype_compl (Finset.range N)
  change _ + (∑' n : ↥((↑(Finset.range N) : Set ℕ)ᶜ), u n) = _ at h
  rw [tsum_subtype] at h
  have he : (fun n : ℕ => if N ≤ n then u n else 0) =
      ((↑(Finset.range N) : Set ℕ)ᶜ).indicator u := by
    ext n
    simp [Set.indicator, Finset.mem_range, not_lt]
  rw [he, ← h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_436156.main := by
  intro r hr p hp
  have horth := harmonic_orthogonal hr (polynomial_harmonic_orthogonal hr)
  rcases hp.eq_or_lt with he | hp'
  · subst p
    have h0 : 1 - 2 / (2 : ℝ) = 0 := by norm_num
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    refine ⟨1, fun f hf => ⟨by simpa only [h2] using Lp.memLp f, ?_⟩⟩
    have hf₂ := (harmonic_projection_data hr horth f).1
    rw [h2, h0, one_mul, ← toReal_eLpNorm (Lp.aestronglyMeasurable f), ← Lp.norm_def,
      sobolevNorm]
    simp only [sobolevEnergy, Real.rpow_eq_pow, Real.rpow_zero, one_mul]
    change ‖f‖ ≤ Real.sqrt (∑' n, ‖harmProj hr f n‖^2)
    rw [hf₂.tsum_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg f)]
  · let α : ℝ := 1 - 2/p
    let b : ℝ := (2 : ℝ)^(1-α)
    let q : ℝ := (2 : ℝ)^(2*α)
    have hp0 : 0 < p := by linarith
    have hα : 0 < α := by
      dsimp [α]
      have : 2 / p < 1 := (div_lt_iff₀ hp0).mpr (by linarith)
      linarith
    have hα₁ : α < 1 := by
      dsimp [α]
      exact sub_lt_self _ (by positivity)
    have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by linarith)
    have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)
    have hbq : b^(p-2) = q := by
      unfold b q
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      dsimp [α]
      field_simp
      <;> ring
    obtain ⟨K, hK₀, hK⟩ := degreeRestriction_bound hr
    let A₀ : ℝ := 2*K*b/(b-1)
    let B : ℝ := 4*(2*A₀*b)^(p-2)*(1+1/(q-1))
    let D : ℝ := Real.sqrt ((energyFactor r)^α)
    have hA₀ : 0 < A₀ := div_pos (by positivity) (by linarith)
    have hB : 0 ≤ B := by
      have : 0 < q-1 := by linarith
      dsimp [B]
      positivity
    refine ⟨B^(1/p)*D, ?_⟩
    intro f hf
    let S : ℝ := D * sobolevNorm hr α f
    have hS : 0 ≤ S := by dsimp [S, D, sobolevNorm]; positivity
    obtain ⟨hu, hfin, htail⟩ := harmonic_projection_data hr horth f
    obtain ⟨hw, hE⟩ := weighted_energy hr hα.le f hf
    have hN : ‖f‖^2 ≤ S^2 := by
      rw [← hu.tsum_eq]
      refine (hu.summable.tsum_le_tsum (fun n => ?_) hw).trans hE
      exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity))
    rcases hS.eq_or_lt with hS₀ | hS'
    · have hf₀ : f = 0 := by
        apply norm_eq_zero.mp
        rw [← hS₀] at hN
        nlinarith [norm_nonneg f]
      subst f
      have hzero := Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (surfaceArea hr)
      have hz : MemLp (⇑(0 : SphereL2 hr)) (ENNReal.ofReal p) (surfaceArea hr) :=
        (MemLp.zero).ae_eq hzero.symm
      refine ⟨hz, ?_⟩
      rw [(lpNorm_eq_zero hz (by positivity)).mpr hzero]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hB _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    · let A := A₀*S
      have hA : 0 < A := mul_pos hA₀ hS'
      have ha (k : ℕ) : ∀ᵐ x ∂surfaceArea hr, ‖lowCut hr f k x‖ ≤ A*b^k := by
        have h := lowCut_ae_bound hr hα.le hα₁ hK₀ hS hK f hfin hw hE k
        have hAeq : 2*K*S*b/(b-1) = A := by dsimp [A, A₀]; ring
        change (∀ᵐ x ∂surfaceArea hr, ‖lowCut hr f k x‖ ≤ (2*K*S*b/(b-1))*b^k) at h
        rwa [hAeq] at h
      have htail' (k : ℕ) : ‖f - lowCut hr f k‖^2 =
          ∑' n : ℕ, if 2^(k+1) ≤ n then ‖harmProj hr f n‖^2 else 0 := by
        rw [tail_series hu.summable, hu.tsum_eq, lowCut, htail]
      obtain ⟨hs, hsum⟩ := dyadic_tail_bound (show 0 < 2*α by positivity)
        (fun n => ‖harmProj hr f n‖^2) (fun n => sq_nonneg _) hu.summable hw
      have hs' : Summable (fun k : ℕ => (b^(p-2))^k * ‖f-lowCut hr f k‖^2) := by
        simpa only [hbq, htail'] using hs
      have hsum' : ‖f‖^2 + (∑' k : ℕ, (b^(p-2))^k * ‖f-lowCut hr f k‖^2) ≤
          S^2*(1+1/(q-1)) := by
        rw [mul_add, mul_one, mul_one_div, hbq]
        simp_rw [htail']
        exact add_le_add hN (hsum.trans (div_le_div_of_nonneg_right hE (by linarith)))
      obtain ⟨hm, hn⟩ := cutoff_integral hp' hb hA f (lowCut hr f) ha hs'
      refine ⟨hm, ?_⟩
      have hn' : (lpNorm (⇑f) (ENNReal.ofReal p) (surfaceArea hr))^p ≤ B*S^p := by
        refine hn.trans ((mul_le_mul_of_nonneg_left hsum' (by positivity)).trans_eq ?_)
        have hAs : 2*A*b = (2*A₀*b)*S := by dsimp [A]; ring
        rw [hAs, Real.mul_rpow (by positivity) hS, ← Real.rpow_natCast]
        have he : S^(p-2) * S^(2:ℝ) = S^p := by rw [← Real.rpow_add hS', sub_add_cancel]
        unfold B
        rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
        linear_combination 4*(2*A₀*b)^(p-2)*(1+1/(q-1)) * he
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg lpNorm_nonneg _) hn' (by positivity : 0 ≤ 1/p)
      rw [Real.mul_rpow hB (Real.rpow_nonneg hS _), ← Real.rpow_mul lpNorm_nonneg,
        ← Real.rpow_mul hS, show p*(1/p) = 1 by field_simp, Real.rpow_one, Real.rpow_one] at hh
      simpa only [S, mul_assoc] using hh
