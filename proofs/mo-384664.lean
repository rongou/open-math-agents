import OMAStatements.S_mo_384664

/- Crux. For every smooth diffeomorphism φ of the sphere, every smooth real
function a on the sphere, every three smooth vector fields X, Y, Z on the
sphere, and every p on the sphere, the Lie derivative of a • φ*roundForm
along φ*X on (φ*Y, φ*Z) at p equals a(p) times the Lie derivative of
roundForm along X on (Y, Z) at φ(p), plus the derivative of a at p along
(φ*X)(p) times roundForm at φ(p) on (Y(φ(p)), Z(φ(p))). -/

open scoped Manifold ContDiff RealInnerProductSpace
open OMA.S_mo_384664

private abbrev SphereDiffeomorph := Sphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere

noncomputable section

private theorem derivative_symm_comp (φ : SphereDiffeomorph) (p : Sphere) :
    (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)).comp (mfderiv (𝓡 2) (𝓡 2) φ p) =
      ContinuousLinearMap.id ℝ (Tangent p) := by
  rw [← mfderiv_comp p (φ.symm.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _)]
  have h : (φ.symm : Sphere → Sphere) ∘ (φ : Sphere → Sphere) = id :=
    funext φ.symm_apply_apply
  rw [h, mfderiv_id]

private theorem derivative_comp_symm (φ : SphereDiffeomorph) (p : Sphere) :
    (mfderiv (𝓡 2) (𝓡 2) φ p).comp (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)) =
      ContinuousLinearMap.id ℝ (Tangent (φ p)) := by
  have h := derivative_symm_comp φ.symm (φ p)
  change (mfderiv (𝓡 2) (𝓡 2) φ (φ.symm (φ p))).comp
      (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)) = _ at h
  rw [φ.symm_apply_apply] at h
  exact h

private def pullField (φ : SphereDiffeomorph) : Field →ₗ[ℝ] Field where
  toFun X p := mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) (X (φ p))
  map_add' X Y := funext fun p =>
    (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)).map_add (X (φ p)) (Y (φ p))
  map_smul' c X := funext fun p =>
    (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)).map_smul c (X (φ p))

private theorem pullField_value (φ : SphereDiffeomorph) (X : Field) (p : Sphere) :
    mfderiv (𝓡 2) (𝓡 2) φ p (pullField φ X p) = X (φ p) :=
  DFunLike.congr_fun (derivative_comp_symm φ p) (X (φ p))

private theorem pullField_cancel (φ : SphereDiffeomorph) (X : Field) :
    pullField φ.symm (pullField φ X) = X := by
  funext q
  obtain ⟨p, rfl⟩ := φ.surjective q
  change mfderiv (𝓡 2) (𝓡 2) φ (φ.symm (φ p))
    (pullField φ X (φ.symm (φ p))) = X (φ p)
  rw [φ.symm_apply_apply]
  exact pullField_value φ X p

private theorem smooth_pullField (φ : SphereDiffeomorph) {X : Field} (hX : SmoothField X) :
    SmoothField (pullField φ X) := by
  unfold SmoothField
  have h := ((φ.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hX).comp φ.contMDiff
  convert h using 1
  funext p
  change Bundle.TotalSpace.mk' Model p
      (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) (X (φ p))) =
    Bundle.TotalSpace.mk' Model (φ.symm (φ p))
      (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) (X (φ p)))
  rw [φ.symm_apply_apply]

private theorem pullField_eq_mpullback (φ : SphereDiffeomorph) (X : Field) :
    pullField φ X = VectorField.mpullback (𝓡 2) (𝓡 2) φ X := by
  funext p
  change mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) (X (φ p)) =
    (mfderiv (𝓡 2) (𝓡 2) φ p).inverse (X (φ p))
  rw [ContinuousLinearMap.inverse_eq (derivative_comp_symm φ p) (derivative_symm_comp φ p)]
  rfl

private theorem pullField_bracket (φ : SphereDiffeomorph) {X Y : Field}
    (hX : SmoothField X) (hY : SmoothField Y) (p : Sphere) :
    VectorField.mlieBracket (𝓡 2) (pullField φ X) (pullField φ Y) p =
      pullField φ (VectorField.mlieBracket (𝓡 2) X Y) p := by
  simp only [pullField_eq_mpullback]
  exact (VectorField.mpullback_mlieBracket
    (hX.mdifferentiable (by simp) (φ p)) (hY.mdifferentiable (by simp) (φ p))
    φ.contMDiff.contMDiffAt (by
      simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).symm

private theorem smooth_derivative_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Sphere → E} (ha : ContMDiff (𝓡 2) 𝓘(ℝ, E) ∞ a)
    {X : Field} (hX : SmoothField X) :
    ContMDiff (𝓡 2) 𝓘(ℝ, E) ∞ (fun p => mfderiv (𝓡 2) 𝓘(ℝ, E) a p (X p)) := by
  exact (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp
    ((ha.contMDiff_tangentMap (by simp)).comp hX)

private theorem smooth_round_eval {Y Z : Field} (hY : SmoothField Y) (hZ : SmoothField Z) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p => roundForm p (Y p) (Z p)) := by
  letI : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ ((↑) : Sphere → Ambient) :=
    contMDiff_coe_sphere
  exact (contDiff_inner.contMDiff).comp
    ((smooth_derivative_apply hcoe hY).prodMk_space (smooth_derivative_apply hcoe hZ))

private def weightedPull (φ : SphereDiffeomorph) (a : Sphere → ℝ) : MetricForm :=
  fun p u v => a p * roundForm (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u)
    (mfderiv (𝓡 2) (𝓡 2) φ p v)

private theorem weightedPull_eval (φ : SphereDiffeomorph) (a : Sphere → ℝ) (Y Z : Field) :
    (fun p => weightedPull φ a p (pullField φ Y p) (pullField φ Z p)) =
      fun p => a p * roundForm (φ p) (Y (φ p)) (Z (φ p)) := by
  funext p
  simp only [weightedPull, pullField_value]

private def lieEval (g : MetricForm) (X Y Z : Field) (p : Sphere) : ℝ :=
  (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => g q (Y q) (Z q)) p (X p)) -
    g p (VectorField.mlieBracket (𝓡 2) X Y p) (Z p) -
    g p (Y p) (VectorField.mlieBracket (𝓡 2) X Z p)

private theorem lieEval_weightedPull (φ : SphereDiffeomorph) {a : Sphere → ℝ}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) {X Y Z : Field}
    (hX : SmoothField X) (hY : SmoothField Y) (hZ : SmoothField Z) (p : Sphere) :
    lieEval (weightedPull φ a) (pullField φ X) (pullField φ Y) (pullField φ Z) p =
      a p * lieEval roundForm X Y Z (φ p) +
        (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p (pullField φ X p)) *
          roundForm (φ p) (Y (φ p)) (Z (φ p)) := by
  let b : Sphere → ℝ := fun q => roundForm q (Y q) (Z q)
  have hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b := smooth_round_eval hY hZ
  have ha' := ha.mdifferentiable (by simp) p
  have hb' := hb.mdifferentiable (by simp) (φ p)
  have hφ' := φ.mdifferentiable (by simp) p
  have hd := (ha'.hasMFDerivAt.mul (hb'.comp p hφ').hasMFDerivAt).mfderiv
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => a q * (b ∘ φ) q) p = _ at hd
  rw [mfderiv_comp p hb' hφ'] at hd
  have hprod := congrArg (fun L : Model →L[ℝ] ℝ => L (pullField φ X p)) hd
  change (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
    (fun q => a q * (b ∘ φ) q) p (pullField φ X p)) =
      a p * (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) b (φ p)
        (mfderiv (𝓡 2) (𝓡 2) φ p (pullField φ X p))) +
        b (φ p) * (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p (pullField φ X p)) at hprod
  rw [pullField_value] at hprod
  unfold lieEval
  rw [weightedPull_eval, pullField_bracket φ hX hY, pullField_bracket φ hX hZ]
  change (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
    (fun q => a q * (b ∘ φ) q) p (pullField φ X p)) - _ - _ = _
  rw [hprod]
  simp only [pullField_value, weightedPull]
  have distribute (s d r l u v : ℝ) :
      s * l + r * d - s * u - s * v = s * (l - u - v) + d * r := by ring
  exact distribute (a p) (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p (pullField φ X p)) (b (φ p))
    (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) b (φ p) (X (φ p)))
    (roundForm (φ p) (VectorField.mlieBracket (𝓡 2) X Y (φ p)) (Z (φ p)))
    (roundForm (φ p) (Y (φ p)) (VectorField.mlieBracket (𝓡 2) X Z (φ p)))

private theorem conformalKilling_pullField_iff (φ : SphereDiffeomorph) {a : Sphere → ℝ}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (ha0 : ∀ p, a p ≠ 0) (X : Field) :
    IsConformalKilling (weightedPull φ a) (pullField φ X) ↔ IsConformalKilling roundForm X := by
  let d : Sphere → ℝ := fun p => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p (pullField φ X p)
  constructor
  · rintro ⟨hPX, k, hk, hLie⟩
    have hX : SmoothField X := by
      rw [← pullField_cancel φ X]
      exact smooth_pullField φ.symm hPX
    have hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ d := smooth_derivative_apply ha hPX
    refine ⟨hX, (fun q => (k - d / a) (φ.symm q)), ((hk.sub (hd.div₀ ha ha0)).comp
      φ.symm.contMDiff), ?_⟩
    intro Y Z hY hZ q
    obtain ⟨p, rfl⟩ := φ.surjective q
    have h := hLie (pullField φ Y) (pullField φ Z)
      (smooth_pullField φ hY) (smooth_pullField φ hZ) p
    change lieEval (weightedPull φ a) (pullField φ X) (pullField φ Y) (pullField φ Z) p = _ at h
    rw [lieEval_weightedPull φ ha hX hY hZ] at h
    simp only [weightedPull, pullField_value] at h
    change a p * lieEval roundForm X Y Z (φ p) +
      d p * roundForm (φ p) (Y (φ p)) (Z (φ p)) = _ at h
    change lieEval roundForm X Y Z (φ p) =
      (k (φ.symm (φ p)) - d (φ.symm (φ p)) / a (φ.symm (φ p))) *
        roundForm (φ p) (Y (φ p)) (Z (φ p))
    rw [φ.symm_apply_apply]
    field_simp [ha0 p]
    linear_combination h
  · rintro ⟨hX, k, hk, hLie⟩
    have hPX := smooth_pullField φ hX
    have hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ d := smooth_derivative_apply ha hPX
    refine ⟨hPX, (fun p => k (φ p) + d p / a p), (hk.comp φ.contMDiff).add
      (hd.div₀ ha ha0), ?_⟩
    intro Y Z hY hZ p
    let Y₀ := pullField φ.symm Y
    let Z₀ := pullField φ.symm Z
    have eY : pullField φ Y₀ = Y := pullField_cancel φ.symm Y
    have eZ : pullField φ Z₀ = Z := pullField_cancel φ.symm Z
    have hY₀ : SmoothField Y₀ := smooth_pullField φ.symm hY
    have hZ₀ : SmoothField Z₀ := smooth_pullField φ.symm hZ
    have h := hLie Y₀ Z₀ hY₀ hZ₀ (φ p)
    change lieEval roundForm X Y₀ Z₀ (φ p) = _ at h
    change lieEval (weightedPull φ a) (pullField φ X) Y Z p = _
    rw [← eY, ← eZ, lieEval_weightedPull φ ha hX hY₀ hZ₀, h]
    simp only [weightedPull, pullField_value]
    change a p * (k (φ p) * roundForm (φ p) (Y₀ (φ p)) (Z₀ (φ p))) +
      d p * roundForm (φ p) (Y₀ (φ p)) (Z₀ (φ p)) =
        (k (φ p) + d p / a p) * (a p * roundForm (φ p) (Y₀ (φ p)) (Z₀ (φ p)))
    field_simp [ha0 p]

theorem OMA.solution : type_of% @OMA.S_mo_384664.main := by
  intro hu hr g
  obtain ⟨φ, f, hf, hf_pos, hform⟩ := hu g
  obtain ⟨basis, hLI, hspan⟩ := hr
  let a : Sphere → ℝ := fun p => f p ^ 2
  have heq : (fun p u v => g.inner p u v) = weightedPull φ a :=
    funext fun p => funext fun u => funext fun v => hform p u v
  rw [heq]
  have hck := conformalKilling_pullField_iff φ (hf.pow 2)
    (fun p => pow_ne_zero 2 (ne_of_gt (hf_pos p)))
  have hinv : Function.LeftInverse (pullField φ.symm) (pullField φ) := pullField_cancel φ
  refine ⟨pullField φ ∘ basis, hLI.map' _ (LinearMap.ker_eq_bot.mpr hinv.injective), ?_⟩
  rw [Set.range_comp, ← Submodule.map_span]
  ext X
  change X ∈ Submodule.map (pullField φ) (Submodule.span ℝ (Set.range basis)) ↔
    IsConformalKilling (weightedPull φ a) X
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    change Y ∈ (↑(Submodule.span ℝ (Set.range basis)) : Set Field) at hY
    rw [hspan] at hY
    exact (hck Y).2 hY
  · intro hX
    refine ⟨pullField φ.symm X, ?_, pullField_cancel φ.symm X⟩
    change pullField φ.symm X ∈ (↑(Submodule.span ℝ (Set.range basis)) : Set Field)
    rw [hspan]
    apply (hck _).1
    have hcancel : pullField φ (pullField φ.symm X) = X := pullField_cancel φ.symm X
    rwa [hcancel]
