import OMAStatements.S_mo_333969

/- Crux. For every open subset U of the Euclidean plane with the constant Euclidean
inner product on each tangent fiber, there is a smooth metric-compatible torsion-free
covariant derivative such that, for every pair of smooth tangent fields X and Y on U
and every point a of U, the vector
∇_X ∇_Y Y (a) − ∇_Y ∇_X Y (a) − ∇_[X,Y] Y (a) equals zero. -/

open Bundle Manifold Set Filter ContinuousLinearMap
open scoped ContDiff Topology ENNReal NNReal
open TopologicalSpace Topology
noncomputable section


/- An open embedding gives a single global chart. -/
private class FlatCoordinates (E M : Type*) [TopologicalSpace E] [TopologicalSpace M] where
  coord : M → E
  isOpenEmbedding_coord : IsOpenEmbedding coord

section FlatGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [Nonempty M]
variable [C : FlatCoordinates E M]

local instance : ChartedSpace E M := C.isOpenEmbedding_coord.singletonChartedSpace

local instance : IsManifold 𝓘(ℝ, E) ∞ M := C.isOpenEmbedding_coord.isManifold_singleton

private lemma extChartAt_eq_coord (x z : M) : extChartAt 𝓘(ℝ, E) x z = C.coord z := rfl

private lemma coord_right_inv_eventually (x : M) :
    (fun z ↦ C.coord ((extChartAt 𝓘(ℝ, E) x).symm z)) =ᶠ[𝓝 (C.coord x)] id := by
  filter_upwards [C.isOpenEmbedding_coord.isOpen_range.mem_nhds (mem_range_self x)] with y hy
  exact C.isOpenEmbedding_coord.toOpenPartialHomeomorph_right_inv C.coord hy

private lemma tangent_trivialization_eq [CompleteSpace E] (x z : M) (v : TangentSpace 𝓘(ℝ, E) z) :
    trivializationAt E (TangentSpace 𝓘(ℝ, E)) x (TotalSpace.mk' E z v) = (z, v) := by
  rw [TangentBundle.trivializationAt_apply]
  congr 1
  change fderivWithin ℝ (fun y ↦ C.coord ((extChartAt 𝓘(ℝ, E) z).symm y))
      (range (𝓘(ℝ, E))) (C.coord z) v = v
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, (coord_right_inv_eventually (C := C) z).fderiv_eq, fderiv_id]
  rfl

private lemma flat_mem_chart_source (x z : M) : z ∈ (chartAt E x).source := by
  change z ∈ (C.isOpenEmbedding_coord.toOpenPartialHomeomorph C.coord).source
  simp

private lemma tangent_trivialization_linear_eq_id [CompleteSpace E] (x z : M) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ z =
      (ContinuousLinearMap.id ℝ E) := by
  ext v
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (flat_mem_chart_source (C := C) x z) v]
  exact congrArg Prod.snd (tangent_trivialization_eq (C := C) x z v)

private lemma tangent_trivialization_symm_linear_eq_id [CompleteSpace E] (x z : M) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ z =
      (ContinuousLinearMap.id ℝ E) := by
  ext v
  have h := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_continuousLinearMapAt
      (R := ℝ) (b := z) (flat_mem_chart_source (C := C) x z) v
  rw [tangent_trivialization_linear_eq_id (C := C) x z] at h
  exact h

private lemma tangent_hom_trivialization_snd [CompleteSpace E] (x z : M) (v : E →L[ℝ] E) :
    (trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x
      (TotalSpace.mk' (E →L[ℝ] E) z v)).2 = v := by
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E))
    E (TangentSpace 𝓘(ℝ, E)) x z x z v = v
  unfold ContinuousLinearMap.inCoordinates
  simp only [tangent_trivialization_linear_eq_id, tangent_trivialization_symm_linear_eq_id]
  ext w
  rfl

private lemma tangent_dual_trivialization_linear_eq_id [CompleteSpace E] (x z : M) :
    (trivializationAt (E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x).continuousLinearMapAt ℝ z =
      ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ) := by
  have hb : z ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x).baseSet := by
    simp [hom_trivializationAt, TangentBundle.trivializationAt_baseSet, flat_mem_chart_source]
  ext v w
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb v]
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E))
    ℝ (Bundle.Trivial M ℝ) x z x z v w = v w
  unfold ContinuousLinearMap.inCoordinates
  simp only [tangent_trivialization_symm_linear_eq_id]
  change ((Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ z) (v w) = v w
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

private lemma tangent_bilinear_trivialization_snd [CompleteSpace E] (x z : M) (v : E →L[ℝ] E →L[ℝ] ℝ) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x
      (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) z v)).2 = v := by
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E))
    (E →L[ℝ] ℝ) (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x z x z v = v
  unfold ContinuousLinearMap.inCoordinates
  simp only [tangent_dual_trivialization_linear_eq_id, tangent_trivialization_symm_linear_eq_id]
  ext w₁ w₂
  rfl

private def flatMetric [CompleteSpace E] :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _) where
  inner _ := innerSL ℝ (E := E)
  symm _ _ _ := real_inner_comm _ _
  pos _ _ h := real_inner_self_pos.mpr h
  isVonNBounded _ := (riemannianMetricVectorSpace E).isVonNBounded 0
  contMDiff := by
    intro x
    apply (contMDiffAt_section (IB := 𝓘(ℝ, E)) (n := ∞)
      (F := E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ)
      (s := fun _ ↦ innerSL ℝ (E := E)) x).mpr
    let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ (E := E)
    convert (contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ))
      (n := ∞) (x := x) (c := b)) using 1 <;> first | rfl | exact funext (fun z ↦ tangent_bilinear_trivialization_snd (C := C) x z b)

local instance [CompleteSpace E] : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
  ⟨(flatMetric (C := C)).toRiemannianMetric⟩

local instance [CompleteSpace E] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
  inferInstanceAs (letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨(flatMetric (C := C)).toRiemannianMetric⟩
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _))


local instance [CompleteSpace E] :
    IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
  ⟨(flatMetric (C := C)).inner, (flatMetric (C := C)).contMDiff.continuous, fun _ _ _ ↦ rfl⟩

private lemma tangent_enorm_eq [CompleteSpace E] (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ‖v‖ₑ = ‖(show E from v)‖ₑ := by
  change (↑‖v‖₊ : ℝ≥0∞) = (↑‖(show E from v)‖₊ : ℝ≥0∞)
  apply congrArg (fun z : ℝ≥0 ↦ (z : ℝ≥0∞))
  apply NNReal.eq
  exact (norm_eq_sqrt_real_inner v).trans ((norm_eq_sqrt_real_inner (show E from v)).symm)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev inverseChart (x : M) : E → M := (extChartAt 𝓘(ℝ, E) x).symm

private lemma inverseChart_coord (x : M) : inverseChart (C := C) x (C.coord x) = x :=
  (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)

private lemma inverseChart_eventuallyEq (x z : M) : inverseChart (C := C) x =ᶠ[𝓝 (C.coord z)] inverseChart (C := C) z :=
  Filter.EventuallyEq.rfl

private def coordDerivative (f : M → F) (x : M) : E →L[ℝ] F :=
  fderiv ℝ (f ∘ inverseChart (C := C) x) (C.coord x)

private lemma mdifferentiableAt_iff_coord {f : M → F} {x : M} :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x ↔ DifferentiableAt ℝ (f ∘ inverseChart (C := C) x) (C.coord x) := by
  rw [mdifferentiableAt_iff]
  simp only [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ, extChartAt_model_space_eq_id]
  change ContinuousAt f x ∧ DifferentiableAt ℝ (f ∘ inverseChart (C := C) x) (C.coord x) ↔ _
  refine and_iff_right_of_imp fun h ↦ ?_
  have hsub : ContinuousAt C.coord x := C.isOpenEmbedding_coord.continuous.continuousAt
  have heq : (f ∘ inverseChart (C := C) x) ∘ C.coord =ᶠ[𝓝 x] f := by
    filter_upwards [(coord_right_inv_eventually (C := C) x).comp_tendsto hsub] with z hz
    exact congrArg f (C.isOpenEmbedding_coord.injective hz)
  exact (h.continuousAt.comp hsub).congr heq

private lemma mfderiv_eq_coordDerivative {f : M → F} {x : M}
    (h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x = coordDerivative (C := C) f x := by
  simp only [mfderiv, h, ↓reduceDIte, ↓reduceIte]
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

private lemma contMDiffAt_iff_coord {f : M → F} {x : M} {k : ℕ∞ω} :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) k f x ↔ ContDiffAt ℝ k (f ∘ inverseChart (C := C) x) (C.coord x) := by
  rw [contMDiffAt_iff]
  simp only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, extChartAt_model_space_eq_id]
  change ContinuousAt f x ∧ ContDiffAt ℝ k (f ∘ inverseChart (C := C) x) (C.coord x) ↔ _
  refine and_iff_right_of_imp fun h ↦ ?_
  have hsub : ContinuousAt C.coord x := C.isOpenEmbedding_coord.continuous.continuousAt
  have heq : (f ∘ inverseChart (C := C) x) ∘ C.coord =ᶠ[𝓝 x] f := by
    filter_upwards [(coord_right_inv_eventually (C := C) x).comp_tendsto hsub] with z hz
    exact congrArg f (C.isOpenEmbedding_coord.injective hz)
  exact (h.continuousAt.comp hsub).congr heq

private lemma coordDerivative_eq_fderiv (f : M → F) (x z : M) :
    coordDerivative (C := C) f z = fderiv ℝ (f ∘ inverseChart (C := C) x) (C.coord z) :=
  ((inverseChart_eventuallyEq (C := C) x z).fun_comp f).fderiv_eq.symm

private lemma coordDerivative_comp_inverseChart (f : M → F) (x : M) :
    coordDerivative (C := C) f ∘ inverseChart (C := C) x =ᶠ[𝓝 (C.coord x)] fderiv ℝ (f ∘ inverseChart (C := C) x) := by
  filter_upwards [(coord_right_inv_eventually (C := C) x)] with y hy
  change coordDerivative (C := C) f (inverseChart (C := C) x y) = _
  rw [coordDerivative_eq_fderiv (C := C) f x (inverseChart (C := C) x y)]
  exact congrArg (fderiv ℝ (f ∘ inverseChart (C := C) x)) hy

private lemma tangent_section_differentiableAt [CompleteSpace E]
    {s : (z : M) → TangentSpace 𝓘(ℝ, E) z} {x : M}
    (h : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun z ↦ TotalSpace.mk' E z (s z)) x) :
    DifferentiableAt ℝ (s ∘ inverseChart (C := C) x) (C.coord x) := by
  apply (mdifferentiableAt_iff_coord (C := C)).mp
  have h' := (mdifferentiableAt_section (IB := 𝓘(ℝ, E)) (F := E) (E := TangentSpace 𝓘(ℝ, E)) s).mp h
  simpa only [tangent_trivialization_eq] using h'

private def flatConnection [CompleteSpace E] :
    CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _) where
  toFun s x := coordDerivative (C := C) s x
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s t x hs ht _
      exact ((tangent_section_differentiableAt (C := C) hs).hasFDerivAt.add
        (tangent_section_differentiableAt (C := C) ht).hasFDerivAt).fderiv
    · intro s g x hs hg _
      have hd := (mdifferentiableAt_iff_coord (C := C)).mp hg
      have hd' := tangent_section_differentiableAt (C := C) hs
      change coordDerivative (C := C) (fun z ↦ g z • s z) x =
        g x • coordDerivative (C := C) s x + (show E →L[ℝ] E from (mvfderiv 𝓘(ℝ, E) g x).smulRight (s x))
      have hm : mvfderiv 𝓘(ℝ, E) g x = coordDerivative (C := C) g x := by
        exact mfderiv_eq_coordDerivative (C := C) hg
      rw [hm]
      have h := (hd.hasFDerivAt.smul hd'.hasFDerivAt).fderiv
      change coordDerivative (C := C) (fun z ↦ g z • s z) x =
        (g (inverseChart (C := C) x (C.coord x))) • coordDerivative (C := C) s x +
          (coordDerivative (C := C) g x).smulRight (show E from s (inverseChart (C := C) x (C.coord x))) at h
      rw [inverseChart_coord (C := C)] at h
      exact h

private lemma flatConnection_smooth [CompleteSpace E] :
    (flatConnection (C := C)).ContMDiffCovariantDerivative ∞ := by
  refine ⟨⟨?_⟩⟩
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  intro x
  have hsx : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z ↦ (s z : E)) x := by
    have h := hs x
    rw [contMDiffAt_section (E := TangentSpace 𝓘(ℝ, E))] at h
    simpa only [tangent_trivialization_eq, ENat.coe_top_add_one] using h
  have hd := (contMDiffAt_iff_coord (C := C)).mp hsx
  have hd' : ContDiffAt ℝ ∞ (fderiv ℝ (s ∘ inverseChart (C := C) x)) (C.coord x) :=
    hd.fderiv_right (by simp)
  have h := (contMDiffAt_iff_coord (C := C)).mpr (hd'.congr_of_eventuallyEq (coordDerivative_comp_inverseChart (C := C) s x))
  rw [contMDiffAt_section (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ]
    TangentSpace 𝓘(ℝ, E) z)]
  change ContMDiffAt _ _ _ (fun z ↦ (trivializationAt (E →L[ℝ] E)
    (fun w : M ↦ TangentSpace 𝓘(ℝ, E) w →L[ℝ] TangentSpace 𝓘(ℝ, E) w) x
    (TotalSpace.mk' _ z (coordDerivative (C := C) s z))).2) x
  convert h using 1 <;> first | rfl | exact funext fun z ↦ tangent_hom_trivialization_snd (C := C) x z (coordDerivative (C := C) s z)

private lemma mlieBracket_eq_coord [CompleteSpace E] (X Y : ∀ z : M, TangentSpace 𝓘(ℝ, E) z) (a : M) :
    VectorField.mlieBracket 𝓘(ℝ, E) X Y a =
      coordDerivative (C := C) Y a (X a) - coordDerivative (C := C) X a (Y a) := by
  have hp (V : ∀ z : M, TangentSpace 𝓘(ℝ, E) z) :
      VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (inverseChart (C := C) a) V (range (𝓘(ℝ, E)))
        =ᶠ[𝓝 (C.coord a)] V ∘ inverseChart (C := C) a := by
    filter_upwards [C.isOpenEmbedding_coord.isOpen_range.mem_nhds (mem_range_self a)] with y hy
    obtain ⟨z, rfl⟩ := hy
    have hd := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
      (I := 𝓘(ℝ, E)) (x := a) (y := z) (by rw [extChartAt_source]; exact flat_mem_chart_source (C := C) a z)
    have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a) z =
        ContinuousLinearMap.id ℝ E := mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := z)
    have hid' : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (inverseChart (C := C) a)
        (range (𝓘(ℝ, E))) (C.coord z) = ContinuousLinearMap.id ℝ E := by
      rw [hid] at hd
      ext w
      exact congrArg (fun k : E →L[ℝ] E ↦ k w) hd
    rw [VectorField.mpullbackWithin_apply]
    change (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (inverseChart (C := C) a) (range (𝓘(ℝ, E))) (C.coord z)).inverse
      (V (inverseChart (C := C) a (C.coord z))) = V (inverseChart (C := C) a (C.coord z))
    rw [hid']
    change ((ContinuousLinearMap.id ℝ E).inverse : E →L[ℝ] E) _ = _
    exact congrArg (fun k : E →L[ℝ] E ↦ k (V (inverseChart (C := C) a (C.coord z))))
      (ContinuousLinearMap.inverse_id : (ContinuousLinearMap.id ℝ E).inverse = _)
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply,
    mfderiv_extChartAt_self]
  change (ContinuousLinearMap.id ℝ E).inverse _ = _
  rw [ContinuousLinearMap.inverse_id]
  simp only [ContinuousLinearMap.id_apply, preimage_univ, univ_inter, ModelWithCorners.range_eq_univ]
  erw [VectorField.lieBracketWithin_univ, VectorField.lieBracket]
  simp only [ModelWithCorners.range_eq_univ] at hp
  rw [extChartAt_eq_coord (C := C), (hp X).fderiv_eq, (hp Y).fderiv_eq, (hp X).eq_of_nhds, (hp Y).eq_of_nhds]
  have hi := inverseChart_coord (C := C) a
  exact congrArg₂ (fun v w : E ↦ coordDerivative (C := C) Y a v -
    coordDerivative (C := C) X a w)
    (congrArg (fun z ↦ (X z : E)) hi) (congrArg (fun z ↦ (Y z : E)) hi)

/- In the curvature expression the first derivative terms cancel against the Lie bracket.
The remaining second derivatives agree by symmetry. -/
private lemma flatConnection_zero [CompleteSpace E] (X Y : M → E) (a : M)
    (hX : ContDiffAt ℝ ∞ (X ∘ inverseChart (C := C) a) (C.coord a))
    (hY : ContDiffAt ℝ ∞ (Y ∘ inverseChart (C := C) a) (C.coord a)) :
    coordDerivative (C := C) (fun z ↦ coordDerivative (C := C) Y z (Y z)) a (X a) -
      coordDerivative (C := C) (fun z ↦ coordDerivative (C := C) Y z (X z)) a (Y a) -
      coordDerivative (C := C) Y a (coordDerivative (C := C) Y a (X a) - coordDerivative (C := C) X a (Y a)) = 0 := by
  have hD (Z : M → E) :
      coordDerivative (C := C) (fun z ↦ coordDerivative (C := C) Y z (Z z)) a =
        fderiv ℝ (fun z ↦ fderiv ℝ (Y ∘ inverseChart (C := C) a) z ((Z ∘ inverseChart (C := C) a) z)) (C.coord a) :=
    Filter.EventuallyEq.fderiv_eq ((coordDerivative_comp_inverseChart (C := C) Y a).mono fun z h ↦
      congrArg (fun D : E →L[ℝ] E ↦ D ((Z ∘ inverseChart (C := C) a) z)) h)
  have htwo : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hY' : DifferentiableAt ℝ (fderiv ℝ (Y ∘ inverseChart (C := C) a)) (C.coord a) :=
    (hY.fderiv_right (m := 1) htwo).differentiableAt one_ne_zero
  rw [hD Y, hD X,
    (hY'.hasFDerivAt.clm_apply (hY.differentiableAt (by simp)).hasFDerivAt).fderiv,
    (hY'.hasFDerivAt.clm_apply (hX.differentiableAt (by simp)).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, inverseChart_coord, coordDerivative, map_sub]
  have hs := hY.isSymmSndFDerivAt (by simpa only [minSmoothness_of_isRCLikeNormedField] using htwo)
  rw [hs (X a) (Y a)]
  abel

section Distance

variable [CompleteSpace E]

private lemma flat_path_deriv {a b : ℝ} {γ : ℝ → M} {t : ℝ}
    (h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t =
      fderivWithin ℝ (C.coord ∘ γ) (Icc a b) t := by
  simp only [mfderivWithin, h, ↓reduceIte, ↓reduceDIte, writtenInExtChartAt,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, ModelWithCorners.range_eq_univ, inter_univ, preimage_id]
  rfl

private lemma flat_path_length {a b : ℝ} {γ : ℝ → M}
    (h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) :
    pathELength 𝓘(ℝ, E) γ a b = pathELength 𝓘(ℝ, E) (C.coord ∘ γ) a b := by
  simp only [pathELength_eq_lintegral_mfderivWithin_Icc]
  apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  calc
    _ = ‖(show E from mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1)‖ₑ :=
      tangent_enorm_eq (C := C) (γ t) _
    _ = _ := by
      rw [flat_path_deriv (C := C) (h.mdifferentiableOn one_ne_zero t ht)]
      exact (enorm_tangentSpace_vectorSpace.trans
        (congrArg (fun A : ℝ →L[ℝ] E ↦ ‖A 1‖ₑ) mfderivWithin_eq_fderivWithin)).symm

private lemma flat_edist_le (x y : M) : edist (C.coord x) (C.coord y) ≤ riemannianEDist 𝓘(ℝ, E) x y := by
  by_contra! h
  have h' : riemannianEDist 𝓘(ℝ, E) x y < edist (C.coord x) (C.coord y) := h
  obtain ⟨γ, hx, hy, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt h'
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 C.coord :=
    contMDiff_isOpenEmbedding (I := 𝓘(ℝ, E)) C.isOpenEmbedding_coord
  have hγ' := hc.comp_contMDiffOn hγ
  have hle := riemannianEDist_le_pathELength (I := 𝓘(ℝ, E)) (M := E) hγ'
    (show (C.coord ∘ γ) 0 = C.coord x from congrArg C.coord hx)
    (show (C.coord ∘ γ) 1 = C.coord y from congrArg C.coord hy) zero_le_one
  rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (M := E), ← flat_path_length (C := C) hγ] at hle
  exact (not_lt_of_ge hle) hlen

private def liftPath (x : M) (γ : ℝ → E) (t : ℝ) : M := inverseChart (C := C) x (γ t)

private lemma liftPath_coe (x : M) (γ : ℝ → E) {t : ℝ} (h : γ t ∈ range C.coord) :
    C.coord (liftPath (C := C) x γ t) = γ t :=
  C.isOpenEmbedding_coord.toOpenPartialHomeomorph_right_inv C.coord h

private lemma liftPath_smooth (x : M) {γ : ℝ → E} {s : Set ℝ}
    (h : MapsTo γ s (range C.coord)) (hγ : ContDiffOn ℝ ∞ γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (liftPath (C := C) x γ) s :=
  (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, E)) C.isOpenEmbedding_coord).comp
    (contMDiffOn_iff_contDiffOn.mpr hγ) h

private lemma flat_edist_eq_of_segment (x y : M)
    (hxy : segment ℝ (C.coord x) (C.coord y) ⊆ range C.coord) :
    riemannianEDist 𝓘(ℝ, E) x y = edist (C.coord x) (C.coord y) := by
  apply le_antisymm _ (flat_edist_le (C := C) x y)
  let γ : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap (R := ℝ) (C.coord x) (C.coord y)
  have hm : MapsTo γ (Icc 0 1) (range C.coord) := by
    rw [mapsTo_iff_image_subset, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact hxy
  let η := liftPath (C := C) x γ
  have hη := liftPath_smooth (C := C) x hm γ.contDiff.contDiffOn
  have hc : EqOn (C.coord ∘ η) γ (Icc 0 1) := fun t ht ↦ liftPath_coe (C := C) x γ (hm ht)
  have h₀ : η 0 = x := C.isOpenEmbedding_coord.injective ((hc (show (0 : ℝ) ∈ Icc 0 1 by simp)).trans
    (by simp [γ, ContinuousAffineMap.coe_lineMap_eq]))
  have h₁ : η 1 = y := C.isOpenEmbedding_coord.injective ((hc (show (1 : ℝ) ∈ Icc 0 1 by simp)).trans
    (by simp [γ, ContinuousAffineMap.coe_lineMap_eq]))
  calc
    riemannianEDist 𝓘(ℝ, E) x y ≤ pathELength 𝓘(ℝ, E) η 0 1 :=
      riemannianEDist_le_pathELength (hη.of_le (by simp)) h₀ h₁ zero_le_one
    _ = pathELength 𝓘(ℝ, E) γ 0 1 :=
      (flat_path_length (C := C) (hη.of_le (by simp))).trans (pathELength_congr hc)
    _ = edist (C.coord x) (C.coord y) := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc]
      simp only [mfderivWithin_eq_fderivWithin, enorm_tangentSpace_vectorSpace]
      exact lintegral_fderiv_lineMap_eq_edist

end Distance


open OMA.S_mo_333969

private lemma flat_section_smooth [CompleteSpace E] {s : (z : M) → TangentSpace 𝓘(ℝ, E) z}
    {x : M} (h : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z ↦ TotalSpace.mk' E z (s z)) x) :
    ContDiffAt ℝ ∞ (s ∘ inverseChart (C := C) x) (C.coord x) := by
  apply (contMDiffAt_iff_coord (C := C)).mp
  rw [contMDiffAt_section (E := TangentSpace 𝓘(ℝ, E))] at h
  simpa only [tangent_trivialization_eq] using h

section Curvature

variable {A : Type*} [EMetricSpace A] [Nonempty A]

set_option synthInstance.maxHeartbeats 60000 in
private lemma flat_curvature {n : ℕ} [C : FlatCoordinates (Model n) A] :
    SectionalCurvatureAtLeastNegOne (n := n) (M := A) := by
  refine ⟨flatConnection (C := C), flatConnection_smooth (C := C), ?_, ?_, ?_⟩
  · letI : IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) 1 (Model n)
        (TangentSpace (𝓘(ℝ, Model n)) : A → Type) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) ENat.LEInfty.out
    apply (flatConnection (C := C)).isMetricCompatible_iff.mpr
    intro a X Y Z _ hY hZ
    let g : A → ℝ := fun z ↦ inner ℝ (show Model n from Y z) (show Model n from Z z)
    have hY' := tangent_section_differentiableAt (C := C) hY
    have hZ' := tangent_section_differentiableAt (C := C) hZ
    have hd := HasFDerivAt.inner ℝ hY'.hasFDerivAt hZ'.hasFDerivAt
    have hg : MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) g a :=
      (mdifferentiableAt_iff_coord (C := C)).mpr hd.differentiableAt
    have he := congrArg (fun D : Model n →L[ℝ] ℝ ↦ D (X a)) hd.fderiv
    have hInv : inverseChart (C := C) a (C.coord a) = a := inverseChart_coord (C := C) a
    change coordDerivative (C := C) g a (X a) =
      @inner ℝ (Model n) _ (Y (inverseChart (C := C) a (C.coord a)))
        (coordDerivative (C := C) Z a (X a)) +
      @inner ℝ (Model n) _ (coordDerivative (C := C) Y a (X a))
        (Z (inverseChart (C := C) a (C.coord a))) at he
    erw [hInv] at he
    have hD : (mvfderiv 𝓘(ℝ, Model n) g a : Model n →L[ℝ] ℝ) =
        coordDerivative (C := C) g a := mfderiv_eq_coordDerivative (C := C) hg
    exact (congrArg (fun D : Model n →L[ℝ] ℝ ↦ D (X a)) hD).trans (he.trans (add_comm _ _))
  · exact (flatConnection (C := C)).torsion_eq_zero_iff.mpr
      (fun {X Y a} _ _ ↦ (mlieBracket_eq_coord (C := C) X Y a).symm)
  · intro X Y hX hY a
    have hzero := flatConnection_zero (C := C) X Y a
      (flat_section_smooth (C := C) (hX.contMDiffAt (x := a)))
      (flat_section_smooth (C := C) (hY.contMDiffAt (x := a)))
    change -(_ - _) ≤ @inner ℝ (Model n) _
      (coordDerivative (C := C) (fun z ↦ coordDerivative (C := C) Y z (Y z)) a (X a) -
        coordDerivative (C := C) (fun z ↦ coordDerivative (C := C) Y z (X z)) a (Y a) -
        coordDerivative (C := C) Y a (VectorField.mlieBracket _ X Y a)) (X a)
    rw [mlieBracket_eq_coord (C := C), hzero]
    have hgram : 0 ≤ inner ℝ (X a) (X a) * inner ℝ (Y a) (Y a) -
        inner ℝ (X a) (Y a) ^ 2 := by
      apply sub_nonneg.mpr
      simpa only [pow_two] using real_inner_mul_inner_self_le (X a) (Y a)
    exact (neg_nonpos.mpr hgram).trans_eq (inner_zero_left (𝕜 := ℝ) (X a : Model n)).symm

end Curvature

section Geodesics

variable {A : Type*} [EMetricSpace A] [Nonempty A]
variable {n : ℕ} [C : FlatCoordinates (Model n) A]

private lemma flat_affine_dist (p : A) (v : Model n) (hv : ‖v‖ = 1) (s t : ℝ) :
    dist (C.coord p + s • v) (C.coord p + t • v) = dist s t := by
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs,
    Real.dist_eq]

private def flat_segment
    (hd : ∀ x y : A, edist x y = edist (C.coord x) (C.coord y))
    (p x : A) (v : Model n) (d : ℝ) (hd' : 0 < d) (hv : ‖v‖ = 1)
    (hend : C.coord x = C.coord p + d • v)
    (hrange : MapsTo (fun t : ℝ ↦ C.coord p + t • v) (Icc 0 d) (range C.coord)) :
    GeodesicSegment (n := n) p x := by
  let γ : ℝ → Model n := fun t ↦ C.coord p + t • v
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hdist : (edist p x).toReal = d := by
    rw [hd, edist_dist, ENNReal.toReal_ofReal dist_nonneg, hend]
    simpa [γ, Real.dist_eq, abs_of_pos hd'] using flat_affine_dist p v hv 0 d
  let η := liftPath (C := C) p γ
  have hc : EqOn (C.coord ∘ η) γ (Icc 0 d) :=
    fun t ht ↦ liftPath_coe (C := C) p γ (hrange ht)
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · apply C.isOpenEmbedding_coord.injective
    exact (hc ⟨le_rfl, hd'.le⟩).trans (by simp [γ])
  · rw [hdist]
    apply C.isOpenEmbedding_coord.injective
    exact (hc ⟨hd'.le, le_rfl⟩).trans hend.symm
  · rw [hdist]
    exact liftPath_smooth (C := C) p hrange hγ.contDiffOn
  · rw [hdist]
    intro s t
    change edist (η s) (η t) = edist (s : ℝ) (t : ℝ)
    rw [hd, show C.coord (η s) = γ s from hc s.2, show C.coord (η t) = γ t from hc t.2,
      edist_dist, edist_dist, flat_affine_dist p v hv]

private lemma tangent_cast_eq {p p' : A} (h : p = p')
    (v : TangentSpace 𝓘(ℝ, Model n) p) :
    (h ▸ v : TangentSpace 𝓘(ℝ, Model n) p') = (show Model n from v) := by
  cases h
  rfl

private lemma flat_segment_initialVelocity
    (hd : ∀ x y : A, edist x y = edist (C.coord x) (C.coord y))
    (p x : A) (v : Model n) (d : ℝ) (hd' : 0 < d) (hv : ‖v‖ = 1)
    (hEnd : C.coord x = C.coord p + d • v)
    (hRange : MapsTo (fun t : ℝ ↦ C.coord p + t • v) (Icc 0 d) (range C.coord)) :
    (flat_segment hd p x v d hd' hv hEnd hRange).initialVelocity = v := by
  let g := flat_segment hd p x v d hd' hv hEnd hRange
  let γ : ℝ → Model n := fun t ↦ C.coord p + t • v
  have hdist : (edist p x).toReal = d := by
    rw [hd, edist_dist, ENNReal.toReal_ofReal dist_nonneg, hEnd]
    simpa [γ, Real.dist_eq, abs_of_pos hd'] using flat_affine_dist p v hv 0 d
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd'.le⟩
  have hg := g.smooth.mdifferentiableOn (show (∞ : ℕ∞ω) ≠ 0 by simp) 0
    (by rwa [hdist])
  have hc : EqOn (C.coord ∘ g.path) γ (Icc 0 d) :=
    fun t ht ↦ liftPath_coe (C := C) p γ (hRange ht)
  have hD : HasDerivAt γ v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (C.coord p)
  have hD' := hD.hasFDerivAt.hasFDerivWithinAt.congr hc (hc h0)
  change g.initialVelocity = v
  have hv' := tangent_cast_eq (C := C) g.source
    (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) g.path (Icc 0 (edist p x).toReal) 0 1)
  refine hv'.trans ?_
  rw [flat_path_deriv (C := C) hg, hdist, hD'.fderivWithin (uniqueDiffOn_Icc hd' 0 h0)]
  exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ v

end Geodesics

open Module

/- A square root on the ball would restrict to a continuous choice of sign along the circle.
Traversing the circle switches the sign at the starting point. -/
private lemma noSimplyConnectedCircle {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {B : Set X} (hB : IsOpen B)
    {g : X → ℂ} (hg : Continuous g) (h0 : ∀ x ∈ B, g x ≠ 0)
    (c : ℝ → X) (hc : Continuous c) (hcB : ∀ t, c t ∈ B)
    (hloop : c Real.pi = c 0)
    (hdegree : ∀ t : ℝ, g (c t) = (Complex.exp ((t : ℂ) * Complex.I)) ^ 2) :
    ¬ IsSimplyConnected B := by
  intro h
  obtain ⟨f, hf, hsq⟩ := Complex.exists_continuousOn_pow_eq h hB hg.continuousOn
    (by rintro ⟨x, hx, he⟩; exact h0 x hx he) (n := 2) (by decide)
  let z : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hzn : ∀ t, z t ≠ 0 := fun t ↦ Complex.exp_ne_zero _
  let w : ℝ → ℂ := fun t ↦ f (c t) / z t
  have hw : Continuous w := by
    apply Continuous.div ?_ hz hzn
    exact continuousOn_univ.mp (hf.comp hc.continuousOn (fun t _ ↦ hcB t))
  have hw2 (t : ℝ) : w t = 1 ∨ w t = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    dsimp [w]
    rw [div_pow, hsq (c t), hdegree, div_self (pow_ne_zero 2 (hzn t)), one_pow]
  have he : w Real.pi = -w 0 := by
    simp [w, hloop, z, Complex.exp_pi_mul_I, div_neg]
  have hf' : Continuous (fun t ↦ (w t).re) := Complex.continuous_re.comp hw
  have hzero : (0 : ℝ) ∈ range (fun t ↦ (w t).re) := by
    rcases hw2 0 with h1 | h1
    · apply intermediate_value_univ Real.pi 0 hf'
      simp [he, h1]
    · apply intermediate_value_univ 0 Real.pi hf'
      simp [he, h1]
  obtain ⟨t, ht⟩ := hzero
  rcases hw2 t with h1 | h1 <;> simp [h1] at ht


private abbrev Plane := OMA.S_mo_333969.Model 2

private noncomputable def complexPlane : ℂ ≃ₗᵢ[ℝ] Plane :=
  Complex.orthonormalBasisOneI.repr

private noncomputable def unitDirection : Plane := complexPlane 1

private lemma norm_unitDirection : ‖unitDirection‖ = 1 := by
  simp [unitDirection]

private lemma zero_not_mem_segment_of_not_mem_line {x w : Plane} (hx : x ≠ 0)
    (hw : w ∉ ℝ ∙ x) : (0 : Plane) ∉ segment ℝ x w := by
  rintro ⟨a, b, ha, hb, hab, hs⟩
  have hb' : b ≠ 0 := by
    intro h
    subst b
    simp only [add_zero] at hab
    subst a
    simp [hx] at hs
  have he : b • w = -(a • x) := eq_neg_of_add_eq_zero_right hs
  apply hw
  have hm : b • w ∈ ℝ ∙ x := he ▸ Submodule.neg_mem _ (Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self x))
  simpa [smul_smul, hb'] using Submodule.smul_mem (ℝ ∙ x) b⁻¹ hm

private lemma dense_compl_line {x : Plane} (hx : x ≠ 0) :
    Dense ((ℝ ∙ x : Submodule ℝ Plane) : Set Plane)ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra! h
  have htop := (ℝ ∙ x : Submodule ℝ Plane).eq_top_of_nonempty_interior'
    h
  have hdim := finrank_span_singleton (K := ℝ) hx
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hdim
  omega

/- A two-segment path through a point off both lines avoids the puncture. Taking that
point arbitrarily close to the endpoint gives the Euclidean distance. -/
private lemma punctured_edist {M : Type*} [EMetricSpace M] {coord : M → Plane}
    (hR : range coord = ({0} : Set Plane)ᶜ)
    (hlo : ∀ x y : M, edist (coord x) (coord y) ≤ edist x y)
    (hline : ∀ x y : M, segment ℝ (coord x) (coord y) ⊆ range coord →
      edist x y = edist (coord x) (coord y)) (x y : M) :
    edist x y = edist (coord x) (coord y) := by
  apply le_antisymm _ (hlo x y)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hn (z : M) : coord z ≠ 0 := by
    have hm := mem_range_self (f := coord) z
    simpa [hR] using hm
  have hD := (dense_compl_line (hn x)).inter_of_isOpen_right (dense_compl_line (hn y))
    (ℝ ∙ coord y : Submodule ℝ Plane).closed_of_finiteDimensional.isOpen_compl
  have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨w, ⟨hwx, hwy⟩, hw⟩ := hD.inter_nhds_nonempty
    (Metric.ball_mem_nhds (coord y) (show 0 < (ε : ℝ) / 2 by positivity))
  have hw0 : w ≠ 0 := fun e ↦ hwx (e.symm ▸ Submodule.zero_mem _)
  obtain ⟨z, rfl⟩ : w ∈ range coord := by simpa [hR] using hw0
  have hseg (a b : M) (h : (0 : Plane) ∉ segment ℝ (coord a) (coord b)) :
      segment ℝ (coord a) (coord b) ⊆ range coord := by
    rw [hR]
    intro v hv
    simpa using (fun he : v = 0 ↦ h (he ▸ hv))
  rw [Metric.mem_ball] at hw
  have he : edist (coord z) (coord y) + edist (coord z) (coord y) ≤ ε := by
    rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hε'.le]
    linarith
  calc
    edist x y ≤ edist x z + edist z y := edist_triangle _ _ _
    _ = edist (coord x) (coord z) + edist (coord z) (coord y) := by
      rw [hline x z (hseg _ _ (zero_not_mem_segment_of_not_mem_line (hn x) hwx)),
        hline z y (hseg _ _ (by rw [segment_symm]; exact
          zero_not_mem_segment_of_not_mem_line (hn y) hwy))]
    _ ≤ (edist (coord x) (coord y) + edist (coord y) (coord z)) +
        edist (coord z) (coord y) := add_le_add_left (edist_triangle _ _ _) _
    _ ≤ edist (coord x) (coord y) + ε := by
      rw [add_assoc, edist_comm (coord y) (coord z)]
      exact add_le_add_right he _

private lemma punctured_ball_image {M : Type*} [EMetricSpace M] {coord : M → Plane}
    (hR : range coord = ({0} : Set Plane)ᶜ)
    (hd : ∀ x y : M, edist x y = edist (coord x) (coord y))
    (p : M) {r : ℝ} (hr : 0 < r) :
    coord '' Metric.eball p (ENNReal.ofReal r) =
      Metric.ball (coord p) r ∩ ({0} : Set Plane)ᶜ := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa [Metric.mem_eball, hd, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] using hx,
      hR ▸ mem_range_self x⟩
  · rintro ⟨hz, hn⟩
    obtain ⟨x, rfl⟩ : z ∈ range coord := hR.symm ▸ hn
    exact ⟨x, by simpa [Metric.mem_eball, hd, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] using hz,
      rfl⟩

private lemma far_ball_simplyConnected {p : Plane} {r : ℝ} (hr : 0 < r) (hp : r ≤ ‖p‖) :
    IsSimplyConnected (Metric.ball p r ∩ ({0} : Set Plane)ᶜ) := by
  have he : Metric.ball p r ∩ ({0} : Set Plane)ᶜ = Metric.ball p r := by
    apply inter_eq_left.mpr
    intro x hx
    rintro (rfl : x = 0)
    exact (not_lt_of_ge hp) (by simpa [dist_zero_left] using hx)
  rw [he]
  letI := Metric.contractibleSpace_ball (x := p) hr
  exact inferInstanceAs (SimplyConnectedSpace (Metric.ball p r))

private lemma near_ball_notSimplyConnected {q : Plane} {r a : ℝ}
    (ha : 0 < a) (hq : ‖q‖ = a) (har : 2 * a < r) :
    ¬ IsSimplyConnected (Metric.ball q r ∩ ({0} : Set Plane)ᶜ) := by
  let c : ℝ → Plane := fun t ↦ complexPlane ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ 2)
  let g : Plane → ℂ := fun z ↦ complexPlane.symm z / (a : ℂ)
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc : Continuous c := by
    apply complexPlane.continuous.comp
    fun_prop
  have hg : Continuous g := complexPlane.symm.continuous.div_const _
  have h0 : ∀ z ∈ Metric.ball q r ∩ ({0} : Set Plane)ᶜ, g z ≠ 0 := by
    intro z hz
    apply div_ne_zero _ ha'
    exact fun he ↦ hz.2 (by simpa using congrArg complexPlane he)
  apply noSimplyConnectedCircle (Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl) hg h0 c hc
  · intro t
    have hn : ‖c t‖ = a := by
      simp [c, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, abs_of_pos ha]
    constructor
    · rw [Metric.mem_ball]
      calc
        dist (c t) q ≤ dist (c t) 0 + dist 0 q := dist_triangle _ _ _
        _ < r := by rw [dist_zero_right, dist_zero_left, hn, hq]; linarith
    · simpa only [mem_compl_iff, mem_singleton_iff] using (norm_ne_zero_iff.mp (hn.trans_ne ha.ne'))
  · simp [c, Complex.exp_pi_mul_I]
  · intro t
    simp [g, c, mul_div_cancel_left₀, ha']


section PuncturedPlane

universe u

private abbrev Punctured : Type u := ULift.{u} {z : Plane // z ≠ 0}

local instance : TopologicalSpace Punctured := ULift.topologicalSpace

private def pointAt (z : Plane) (hz : z ≠ 0) : Punctured.{u} :=
  ⟨⟨z, hz⟩⟩

private def puncturedCoord (p : Punctured.{u}) : Plane := p.down.val

local instance : Nonempty Punctured := ⟨pointAt unitDirection (by
  intro h
  have := norm_unitDirection
  rw [h, norm_zero] at this
  norm_num at this)⟩

private lemma puncturedOpenEmbedding : IsOpenEmbedding (@puncturedCoord.{u}) :=
  (isClosed_singleton (x := (0 : Plane))).isOpen_compl.isOpenEmbedding_subtypeVal.comp
    Homeomorph.ulift.isOpenEmbedding

local instance : FlatCoordinates Plane Punctured := ⟨puncturedCoord, puncturedOpenEmbedding⟩

local instance : T3Space Punctured :=
  puncturedOpenEmbedding.isEmbedding.t3Space

local instance puncturedEMetric : EMetricSpace Punctured :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Plane) Punctured

local instance : PseudoEMetricSpace Punctured := puncturedEMetric.toPseudoEMetricSpace

local instance : IsRiemannianManifold 𝓘(ℝ, Plane) Punctured := ⟨fun _ _ ↦ rfl⟩

local instance : SecondCountableTopology Punctured :=
  puncturedOpenEmbedding.isEmbedding.secondCountableTopology

private lemma puncturedRange : range (@puncturedCoord.{u}) = ({0} : Set Plane)ᶜ := by
  ext z
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.down.property, fun hz ↦ ⟨pointAt z hz, rfl⟩⟩

private lemma radial_nonzero {a : ℝ} (ha : 0 < a) : a • unitDirection ≠ 0 := by
  intro h
  have he : ‖a • unitDirection‖ = a := by
    rw [norm_smul, norm_unitDirection, mul_one, Real.norm_eq_abs, abs_of_pos ha]
  rw [h, norm_zero] at he
  linarith

private def radialPoint (a : ℝ) (ha : 0 < a) : Punctured.{u} :=
  pointAt (a • unitDirection) (radial_nonzero ha)

private lemma radial_edist {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ x y : Punctured.{u}, edist x y = edist (puncturedCoord x) (puncturedCoord y)) :
    edist (radialPoint a ha : Punctured.{u}) (radialPoint b hb) =
      ENNReal.ofReal |a - b| := by
  rw [hd, edist_dist, dist_eq_norm]
  change ENNReal.ofReal ‖a • unitDirection - b • unitDirection‖ = _
  rw [← sub_smul, norm_smul, norm_unitDirection, mul_one, Real.norm_eq_abs]

set_option synthInstance.maxHeartbeats 60000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333969.main) := by
  intro h
  obtain ⟨r, hr, h⟩ := h 2 1 (1/4) (by norm_num) (by norm_num)
  let a : ℝ := r / 4
  let b : ℝ := a + 2 * r + 2
  let d : ℝ := 2 * r + 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hd' : 0 < d := by dsimp [d]; positivity
  have he : 0 < b + 2 := by positivity
  have hv : ‖unitDirection‖ = 1 := norm_unitDirection
  have dv : ‖-unitDirection‖ = 1 := by simpa using hv
  have cr := h Punctured (flat_curvature (n := 2) (A := Punctured))
  let p := radialPoint b hb
  let x := radialPoint (b + 2) he
  let y := radialPoint a ha
  have hd (z w : Punctured) : edist z w = edist (puncturedCoord z) (puncturedCoord w) :=
    punctured_edist puncturedRange (fun z w ↦ flat_edist_le (M := Punctured) z w)
      (fun z w hs ↦ flat_edist_eq_of_segment (M := Punctured) z w hs) z w
  have hx : puncturedCoord x = puncturedCoord p + (2 : ℝ) • unitDirection := by
    change (b + 2) • unitDirection = b • unitDirection + (2 : ℝ) • unitDirection
    exact add_smul b 2 unitDirection
  have hy : puncturedCoord y = puncturedCoord p + d • (-unitDirection) := by
    change a • unitDirection = b • unitDirection + d • (-unitDirection)
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, show b - d = a by dsimp [b, d]; ring]
  have hxR : MapsTo (fun t : ℝ ↦ puncturedCoord p + t • unitDirection)
      (Icc 0 2) (range puncturedCoord) := by
    intro t ht
    rw [puncturedRange]
    change b • unitDirection + t • unitDirection ≠ 0
    rw [← add_smul]
    exact radial_nonzero (add_pos_of_pos_of_nonneg hb ht.1)
  have hyR : MapsTo (fun t : ℝ ↦ puncturedCoord p + t • (-unitDirection))
      (Icc 0 d) (range puncturedCoord) := by
    intro t ht
    rw [puncturedRange]
    change b • unitDirection + t • (-unitDirection) ≠ 0
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    apply radial_nonzero
    have := ht.2
    dsimp [b, d] at *
    linarith
  let px := flat_segment hd p x unitDirection 2 (by norm_num) hv hx hxR
  let py := flat_segment hd p y (-unitDirection) d hd' dv hy hyR
  have hpX : ENNReal.ofReal 1 < edist p x := by
    rw [radial_edist hb he hd, show b - (b + 2) = -2 by ring, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  have hpY : ENNReal.ofReal 1 < edist p y := by
    rw [radial_edist hb ha hd, show b - a = d by dsimp [b, d]; ring, abs_of_pos hd']
    exact (ENNReal.ofReal_lt_ofReal_iff hd').mpr (by dsimp [d]; linarith)
  have hangle : Real.pi / 2 + 1/4 <
      InnerProductGeometry.angle px.initialVelocity py.initialVelocity := by
    rw [flat_segment_initialVelocity, flat_segment_initialVelocity]
    have hv0 : unitDirection ≠ 0 := by simpa using radial_nonzero (a := 1) one_pos
    let v : TangentSpace 𝓘(ℝ, Plane) p := unitDirection
    change Real.pi / 2 + 1/4 < InnerProductGeometry.angle v (-v)
    rw [InnerProductGeometry.angle_self_neg_of_nonzero (show v ≠ 0 from hv0)]
    linarith [Real.pi_gt_three]
  have hqy : y ∈ px.path '' Icc 0 (edist p x).toReal ∪ py.path '' Icc 0 (edist p y).toReal :=
    Or.inr ⟨(edist p y).toReal, ⟨ENNReal.toReal_nonneg, le_rfl⟩, py.target⟩
  obtain ⟨f⟩ := cr p x y px py hpX hpY hangle y hqy
  have hpN : r ≤ ‖puncturedCoord p‖ := by
    change r ≤ ‖b • unitDirection‖
    rw [norm_smul, norm_unitDirection, mul_one, Real.norm_eq_abs, abs_of_pos hb]
    dsimp [b]
    linarith
  have hyN : ‖puncturedCoord y‖ = a := by
    change ‖a • unitDirection‖ = a
    rw [norm_smul, norm_unitDirection, mul_one, Real.norm_eq_abs, abs_of_pos ha]
  have ht := puncturedOpenEmbedding.isEmbedding.isSimplyConnected_image
    (s := Metric.eball p (ENNReal.ofReal r))
  rw [punctured_ball_image puncturedRange hd p hr] at ht
  haveI : SimplyConnectedSpace (Metric.eball p (ENNReal.ofReal r)) :=
    ht.mp (far_ball_simplyConnected hr hpN)
  have hq := puncturedOpenEmbedding.isEmbedding.isSimplyConnected_image
    (s := Metric.eball y (ENNReal.ofReal r))
  rw [punctured_ball_image puncturedRange hd y hr] at hq
  exact near_ball_notSimplyConnected ha hyN (by dsimp [a]; linarith)
    (hq.mpr f.toHomotopyEquiv.simplyConnectedSpace)

end PuncturedPlane

end FlatGeometry
