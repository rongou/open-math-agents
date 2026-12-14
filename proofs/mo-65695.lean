import OMAStatements.S_mo_65695

/-
Crux (uniform distortion on K).
For every finite-dimensional complete real normed model space E, every Hausdorff
connected smooth Lie group G modeled on E, and every nontrivial finite-dimensional
real normed space V, take any θ : G ≃* G, subspace a of LieOf E G, H : a and
subgroups K, A, N, P satisfying IsIwasawa θ a H K A N P. For every smooth
representation ρ : G →* (V ≃L[ℝ] V) such that each G-invariant real linear
subspace of V is zero or all of V, there exists C : ℝ such that for every
k : K and every v, w : V,
  ‖ρ k v‖ * ‖w‖ ≤ C * ‖ρ k w‖ * ‖v‖.
-/

namespace OMA.S_mo_65695

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ E] [CompleteSpace E] [LieGroup 𝓘(ℝ, E) ∞ G]
  [FiniteDimensional ℝ V]

private theorem smoothGroupTopology (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] : IsTopologicalGroup G where
  continuous_mul := (contMDiff_mul (G := G) 𝓘(ℝ, E) ∞).continuous
  continuous_inv := (contMDiff_inv (G := G) 𝓘(ℝ, E) ∞).continuous

private theorem rep_mul_apply (ρ : G →* (V ≃L[ℝ] V)) (g h : G) (v : V) :
    ρ (g * h) v = ρ g (ρ h v) := by
  rw [map_mul]
  rfl

private theorem one_parameter_weight (ρ : G →* (V ≃L[ℝ] V))
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (γ : Multiplicative ℝ →* G)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t ↦ γ (Multiplicative.ofAdd t)))
    (v : V) (c : ℝ)
    (hv : lieDerivative ρ
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ γ (Multiplicative.ofAdd t)) 0) 1) v =
      c • v) :
    ∀ t : ℝ, ρ (γ (Multiplicative.ofAdd t)) v = Real.exp (c * t) • v := by
  let γ₀ : ℝ → G := fun t ↦ γ (Multiplicative.ofAdd t)
  let R : G → (V →L[ℝ] V) := fun g ↦ (ρ g).toContinuousLinearMap
  let f := R ∘ γ₀
  let F : ℝ → V := fun t ↦ f t v
  have hγ₀ : γ₀ 0 = 1 := γ.map_one
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V →L[ℝ] V) ∞ f := hρ.comp hγ
  have hdf : fderiv ℝ f 0 1 =
      lieDerivative ρ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ₀ 0 1) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply_of_eq 0 (hρ.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)) hγ₀ 1
  have hF₀ : HasDerivAt F (c • v) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f 0) 0 :=
      (hf.mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt
    have h := (((ContinuousLinearMap.apply ℝ V v).hasFDerivAt).comp 0 hfd).hasDerivAt
    change HasDerivAt F ((fderiv ℝ f 0 1) v) 0 at h
    rwa [hdf, hv] at h
  have hAdd (s t : ℝ) : F (s + t) = f s (F t) := by
    change ρ (γ (Multiplicative.ofAdd (s + t))) v = ρ (γ (Multiplicative.ofAdd s)) (ρ (γ (Multiplicative.ofAdd t)) v)
    change ρ (γ (Multiplicative.ofAdd s * Multiplicative.ofAdd t)) v = _
    rw [map_mul, map_mul]
    rfl
  have hF (t : ℝ) : HasDerivAt F (c • F t) t := by
    have h : HasDerivAt (fun s : ℝ ↦ f t (F s)) (f t (c • v)) (t - t) := by
      rw [sub_self]
      exact (f t).hasFDerivAt.comp_hasDerivAt 0 hF₀
    have hτ : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h' := h.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ s - t) t hτ
    have heq : (fun s ↦ f t (F (s - t))) = F := by
      funext s
      rw [← hAdd, show t + (s - t) = s by ring]
    simpa only [Function.comp_def, heq, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_one, one_smul, map_smul, F]
      using h'
  let P : ℝ → V := fun t ↦ Real.exp (-(c * t)) • F t
  have hP (t : ℝ) : HasDerivAt P 0 t := by
    have hExp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(c * s)))
        (-(Real.exp (-(c * t)) * c)) t := by
      simpa only [Pi.neg_apply, id_eq, mul_one, mul_neg] using
        (((hasDerivAt_id t).const_mul c).neg).exp
    have h := hExp.smul (hF t)
    change HasDerivAt P _ t at h
    simpa only [smul_smul, neg_smul, neg_add_cancel, add_neg_cancel] using h
  have hPconst (t : ℝ) : P t = P 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hP s).differentiableAt) (fun s ↦ (hP s).deriv) t 0
  intro t
  have hFzero : F 0 = v := by
    change ρ (γ₀ 0) v = v
    rw [hγ₀, map_one]
    rfl
  have hp : Real.exp (-(c * t)) • F t = v := by
    simpa only [P, mul_zero, neg_zero, Real.exp_zero, one_smul, hFzero] using hPconst t
  change F t = Real.exp (c * t) • v
  rw [← hp, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

private theorem mfderiv_rep_left (ρ : G →* (V ≃L[ℝ] V))
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (g : G) (X : LieOf E G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) (fun g ↦ (ρ g).toContinuousLinearMap)
      g (mulInvariantVectorField X g) =
      (ρ g).toContinuousLinearMap.comp (lieDerivative ρ X) := by
  let R : G → (V →L[ℝ] V) := fun h ↦ (ρ h).toContinuousLinearMap
  let L := ContinuousLinearMap.compL ℝ V V V (R g)
  have hL : R ∘ (g * ·) = L ∘ R := by
    funext h
    ext v
    change ρ (g * h) v = ρ g (ρ h v)
    rw [map_mul]
    rfl
  unfold mulInvariantVectorField
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) R g)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) 1) X) = L (lieDerivative ρ X)
  have hl : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) 1 :=
    (contMDiff_const.mul contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
  rw [← mfderiv_comp_apply_of_eq 1 (hρ.mdifferentiableAt (by simp)) hl (mul_one g), hL]
  rw [mfderiv_comp_apply 1 L.hasFDerivAt.differentiableAt.mdifferentiableAt
    (hρ.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
  rfl

private theorem fderiv_lieBracket
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : U → B} {X Y : U → U} {x : U}
    (hf : ContDiffAt ℝ 2 f x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    fderiv ℝ f x (VectorField.lieBracket ℝ X Y x) =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (Y z)) x (X x) -
        fderiv ℝ (fun z ↦ fderiv ℝ f z (X z)) x (Y x) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := (hf.isSymmSndFDerivAt (by simp [minSmoothness])).eq (X x) (Y x)
  rw [(hdf.hasFDerivAt.clm_apply hY.hasFDerivAt).fderiv,
      (hdf.hasFDerivAt.clm_apply hX.hasFDerivAt).fderiv, VectorField.lieBracket_eq, map_sub]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply]
  rw [hs]
  abel

private theorem lieDerivative_lie (ρ : G →* (V ≃L[ℝ] V))
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (X Y : LieOf E G) :
    lieDerivative ρ ⁅X, Y⁆ =
      (lieDerivative ρ X).comp (lieDerivative ρ Y) -
        (lieDerivative ρ Y).comp (lieDerivative ρ X) := by
  let R : G → (V →L[ℝ] V) := fun h ↦ (ρ h).toContinuousLinearMap
  let q := extChartAt 𝓘(ℝ, E) (1 : G)
  let z := q (1 : G)
  let f : E → (V →L[ℝ] V) := R ∘ q.symm
  let φ (Z : LieOf E G) : E → E :=
    VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm
      (mulInvariantVectorField Z) (range 𝓘(ℝ, E))
  have hzn : q.target ∈ 𝓝 z := extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)
  have hz : z ∈ q.target := mem_of_mem_nhds hzn
  have hqz : q.symm z = 1 := q.left_inv (mem_extChartAt_source _)
  have hq : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q.symm q.target :=
    contMDiffOn_extChartAt_symm 1
  have hqt : IsOpen q.target := isOpen_extChartAt_target 1
  have hfOn : ContDiffOn ℝ ∞ f q.target :=
    ((hρ.contMDiffOn (s := univ)).comp hq (Set.mapsTo_univ _ _)).contDiffOn
  have hfAt : ContDiffAt ℝ ∞ f z := hfOn.contDiffAt hzn
  have hφ (Z : LieOf E G) : DifferentiableAt ℝ (φ Z) z := by
    have hZ := (contMDiff_mulInvariantVectorField (I := 𝓘(ℝ, E)) Z).mdifferentiableAt
      (x := (1 : G)) (by simp [minSmoothness])
    have hZ' := hZ.mdifferentiableWithinAt (s := (univ : Set G))
    have h := hZ'.differentiableWithinAt_mpullbackWithin_vectorField
    have h' : DifferentiableWithinAt ℝ (φ Z) univ z := by
      simpa only [φ, q, z, preimage_univ, ModelWithCorners.range_eq_univ, inter_self] using h
    exact h'.differentiableAt univ_mem
  have hφz (Z : LieOf E G) : φ Z z = Z := by
    change (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (range 𝓘(ℝ, E)) z).inverse
      (mulInvariantVectorField Z (q.symm z)) = Z
    have hi := mfderivWithin_extChartAt_symm_inverse_apply
      (I := 𝓘(ℝ, E)) (x := (1 : G)) (mulInvariantVectorField Z 1)
    rw [hqz]
    refine hi.trans ?_
    unfold mulInvariantVectorField
    rw [show ((1 : G) * ·) = id by funext g; simp, mfderiv_id]
    rfl
  have hbracket : ⁅X, Y⁆ = VectorField.lieBracket ℝ (φ X) (φ Y) z := by
    rw [GroupLieAlgebra.bracket_def, ← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_apply]
    rw [mfderiv_extChartAt_self]
    change (ContinuousLinearMap.id ℝ E).inverse (VectorField.lieBracketWithin ℝ (φ X) (φ Y)
      (q.symm ⁻¹' univ ∩ range 𝓘(ℝ, E)) z) = _
    simp [VectorField.lieBracketWithin_univ]
  have hF (Z : LieOf E G) (y : E) (hy : y ∈ q.target) :
      fderiv ℝ f y (φ Z y) = (f y).comp (lieDerivative ρ Z) := by
    rw [← mfderiv_eq_fderiv]
    have hqd := ((hq y hy).mdifferentiableWithinAt (by simp)).mdifferentiableAt (hqt.mem_nhds hy)
    have hRd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) R (q.symm y) :=
      hρ.mdifferentiableAt (by simp)
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) (R ∘ q.symm) y) (φ Z y) = _
    rw [mfderiv_comp_apply y hRd hqd]
    have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) R (q.symm y))
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm y)
        ((mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (range 𝓘(ℝ, E)) y).inverse
          (mulInvariantVectorField Z (q.symm y)))) = _
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, hinv.self_apply_inverse]
    exact mfderiv_rep_left ρ hρ (q.symm y) Z
  have hfz (Z : LieOf E G) : fderiv ℝ f z Z = lieDerivative ρ Z := by
    have h := hF Z z hz
    rw [hφz] at h
    have hf0 : f z = ContinuousLinearMap.id ℝ V := by
      change R (q.symm z) = _
      rw [hqz]
      change (ρ 1).toContinuousLinearMap = _
      rw [map_one]
      rfl
    rwa [hf0, ContinuousLinearMap.id_comp] at h
  have hdiff (Z U : LieOf E G) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y (φ Z y)) z U =
        (lieDerivative ρ U).comp (lieDerivative ρ Z) := by
    let L := (ContinuousLinearMap.compL ℝ V V V).flip (lieDerivative ρ Z)
    have he : (fun y ↦ fderiv ℝ f y (φ Z y)) =ᶠ[𝓝 z] L ∘ f := by
      filter_upwards [hzn] with y hy
      exact hF Z y hy
    rw [he.fderiv_eq]
    have h := (L.hasFDerivAt.comp z
      (hfAt.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h]
    change L (fderiv ℝ f z U) = _
    rw [hfz]
    rfl
  have h₂ : (2 : ℕ∞ω) ≤ ∞ := by first | exact ENat.LEInfty.out | decide
  have h := fderiv_lieBracket (hfAt.of_le h₂) (hφ X) (hφ Y)
  rw [← hbracket, hfz, hφz, hφz, hdiff, hdiff] at h
  exact h

private def scalarOn (ρ : G →* (V ≃L[ℝ] V)) (W : Submodule ℝ V) : Subgroup G where
  carrier := {g | ∃ c : ℝ, c ≠ 0 ∧ ∀ v ∈ W, ρ g v = c • v}
  one_mem' := ⟨1, one_ne_zero, fun v _ ↦ by rw [map_one, one_smul]; rfl⟩
  mul_mem' := by
    rintro g h ⟨c, hc, hg⟩ ⟨d, hd, hh⟩
    refine ⟨d * c, mul_ne_zero hd hc, fun v hv ↦ ?_⟩
    rw [rep_mul_apply, hh v hv, map_smul, hg v hv, smul_smul]
  inv_mem' := by
    rintro g ⟨c, hc, hg⟩
    refine ⟨c⁻¹, inv_ne_zero hc, fun v hv ↦ (ρ g).injective ?_⟩
    rw [← rep_mul_apply, mul_inv_cancel, map_one, map_smul, hg v hv, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
    rfl

private theorem mem_weight_iff {a : Submodule ℝ (LieOf E G)}
    {ρ : G →* (V ≃L[ℝ] V)} {ψ : a →ₗ[ℝ] ℝ} {v : V} :
    v ∈ restrictedWeightSpace a ρ ψ ↔
      ∀ X : a, lieDerivative ρ (X : LieOf E G) v = ψ X • v := by
  change (v ∈ ⨅ X : a, LinearMap.ker
    ((lieDerivative ρ (X : LieOf E G)).toLinearMap - ψ X • LinearMap.id)) ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, ContinuousLinearMap.coe_coe]

private theorem mem_root_iff {a : Submodule ℝ (LieOf E G)}
    {α : a →ₗ[ℝ] ℝ} {Y : LieOf E G} :
    Y ∈ restrictedRootSpace a α ↔
      ∀ X : a, ⁅(X : LieOf E G), Y⁆ = α X • Y := by
  change (Y ∈ ⨅ X : a, LinearMap.ker
    (LieAlgebra.ad ℝ (LieOf E G) (X : LieOf E G) - α X • LinearMap.id)) ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, LieAlgebra.ad_apply]

private theorem derived_root_kills_weight
    (ρ : G →* (V ≃L[ℝ] V))
    (hLie : ∀ X Y : LieOf E G, ∀ v : V,
      lieDerivative ρ ⁅X, Y⁆ v =
        lieDerivative ρ X (lieDerivative ρ Y v) - lieDerivative ρ Y (lieDerivative ρ X v))
    (a : Submodule ℝ (LieOf E G)) (H : a) (χ : a →ₗ[ℝ] ℝ)
    (hHighest : IsHighestRestrictedWeight a H ρ χ)
    (α : a →ₗ[ℝ] ℝ) (hαH : 0 < α H) {Y : LieOf E G}
    (hY : Y ∈ restrictedRootSpace a α) {v : V} (hv : v ∈ restrictedWeightSpace a ρ χ) :
    lieDerivative ρ Y v = 0 := by
  by_contra hne
  have hWeight : lieDerivative ρ Y v ∈ restrictedWeightSpace a ρ (χ + α) := by
    apply mem_weight_iff.mpr
    intro X
    have h := hLie (X : LieOf E G) Y v
    rw [mem_root_iff.mp hY X, map_smul, ContinuousLinearMap.smul_apply,
      mem_weight_iff.mp hv X, map_smul] at h
    rw [LinearMap.add_apply, add_smul]
    exact (eq_add_of_sub_eq h.symm).trans (add_comm _ _)
  have hNotBot : restrictedWeightSpace a ρ (χ + α) ≠ ⊥ := by
    intro he
    exact hne (by simpa only [he, Submodule.mem_bot] using hWeight)
  have hle := hHighest.2 (χ + α) hNotBot H (fun _ _ h ↦ h.le)
  simp only [LinearMap.add_apply] at hle
  linarith

private theorem iwasawa_scalar_factors
    (θ : G ≃* G) (a : Submodule ℝ (LieOf E G)) (H : a) (K A N P : Subgroup G)
    (hIwasawa : IsIwasawa θ a H K A N P)
    (ρ : G →* (V ≃L[ℝ] V))
    (hSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (hLie : ∀ X Y : LieOf E G, ∀ v : V,
      lieDerivative ρ ⁅X, Y⁆ v =
        lieDerivative ρ X (lieDerivative ρ Y v) - lieDerivative ρ Y (lieDerivative ρ X v))
    (χ : a →ₗ[ℝ] ℝ) (hHighest : IsHighestRestrictedWeight a H ρ χ) :
    ∀ g : G, ∃ (k : K) (u : scalarOn ρ (restrictedWeightSpace a ρ χ)), g = (k : G) * (u : G) := by
  rcases hIwasawa with ⟨_, _, _, _, _, _, _, hA, hN, hHomeo, _⟩
  let W := restrictedWeightSpace a ρ χ
  have hA' : A ≤ scalarOn ρ W := by
    rw [hA]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨γ, hγ, hX, ⟨t, rfl⟩⟩
    let X : a := ⟨_, hX⟩
    refine ⟨Real.exp (χ X * t.toAdd), (Real.exp_pos _).ne', fun v hv ↦ ?_⟩
    exact one_parameter_weight ρ hSmooth γ hγ v (χ X) (mem_weight_iff.mp hv X) t.toAdd
  have hN' : N ≤ scalarOn ρ W := by
    rw [hN]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨γ, hγ, ⟨α, _, hα, hroot⟩, ⟨t, rfl⟩⟩
    refine ⟨1, one_ne_zero, fun v hv ↦ ?_⟩
    have hdiff := derived_root_kills_weight ρ hLie a H χ hHighest α hα hroot hv
    have h := one_parameter_weight ρ hSmooth γ hγ v 0 (by rwa [zero_smul]) t.toAdd
    change ρ (γ (Multiplicative.ofAdd t.toAdd)) v = 1 • v
    simpa only [zero_mul, Real.exp_zero] using h
  intro g
  obtain ⟨⟨k, u, n⟩, rfl⟩ := hHomeo.surjective g
  exact ⟨k, ⟨(u : G) * n, (scalarOn ρ W).mul_mem (hA' u.property) (hN' n.property)⟩, mul_assoc _ _ _⟩

private def boundaryTranslate (ρ : G →* (V ≃L[ℝ] V)) (W : Submodule ℝ V) (g : G) :
    Submodule ℝ V :=
  W.map (ρ g).toLinearEquiv.toLinearMap

private theorem translate_mul (ρ : G →* (V ≃L[ℝ] V)) (W : Submodule ℝ V) (g h : G) :
    boundaryTranslate ρ W (g * h) = boundaryTranslate ρ (boundaryTranslate ρ W h) g := by
  unfold boundaryTranslate
  rw [← Submodule.map_comp]
  congr 1
  ext v
  exact rep_mul_apply ρ g h v

private theorem translate_eq_of_coset_eq (ρ : G →* (V ≃L[ℝ] V)) (W : Submodule ℝ V)
    {P : Subgroup G} (hStable : ∀ p : P, boundaryTranslate ρ W p = W)
    {g h : G} (heq : (QuotientGroup.mk g : G ⧸ P) = QuotientGroup.mk h) :
    boundaryTranslate ρ W g = boundaryTranslate ρ W h := by
  let p : P := ⟨g⁻¹ * h, QuotientGroup.eq.mp heq⟩
  have hp : g * (p : G) = h := by simp [p]
  rw [← hp, translate_mul, hStable]

private theorem mem_translate_iff (ρ : G →* (V ≃L[ℝ] V)) (W : Submodule ℝ V)
    (g : G) (v : V) : v ∈ boundaryTranslate ρ W g ↔ ρ g⁻¹ v ∈ W := by
  change (∃ w ∈ W, ρ g w = v) ↔ ρ g⁻¹ v ∈ W
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [← rep_mul_apply, inv_mul_cancel, map_one]
    exact hw
  · intro hv
    refine ⟨ρ g⁻¹ v, hv, ?_⟩
    rw [← rep_mul_apply, mul_inv_cancel, map_one]
    rfl

private theorem rank_from_scalar_factors [Nontrivial V]
    (ρ : G →* (V ≃L[ℝ] V)) (W : Submodule ℝ V) (K : Subgroup G)
    (hFactor : ∀ g : G, ∃ (k : K) (u : scalarOn ρ W), g = (k : G) * (u : G))
    (C : ℝ) (hK : ∀ (k : K) (v w : V),
      ‖ρ k v‖ * ‖w‖ ≤ C * ‖ρ k w‖ * ‖v‖)
    {P : Subgroup G} {D : Set (G ⧸ P)}
    (hSpan : Submodule.span ℝ {v | ∃ r : G, (QuotientGroup.mk r : G ⧸ P) ∈ D ∧
      v ∈ boundaryTranslate ρ W r} = ⊤)
    (g : ℕ → G) (T : V →L[ℝ] V)
    (hT : Tendsto (fun n ↦ normalized ρ (g n)) atTop (𝓝 T)) :
    Module.finrank ℝ W ≤ Module.finrank ℝ (LinearMap.range T.toLinearMap) := by
  have hNorm (u : G) : ‖normalized ρ u‖ = 1 := by
    have hn : ‖(ρ u).toContinuousLinearMap‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      apply hv
      apply (ρ u).injective
      change (ρ u).toContinuousLinearMap v = (ρ u).toContinuousLinearMap 0
      rw [h]
      rfl
    rw [normalized, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  have hTn : ‖T‖ = 1 := tendsto_nhds_unique hT.norm (by simpa only [hNorm] using tendsto_const_nhds)
  have hex : ∃ r : G, ∃ w : W, T (ρ r w) ≠ 0 := by
    by_contra! h
    have hs : Submodule.span ℝ {v | ∃ r : G, (QuotientGroup.mk r : G ⧸ P) ∈ D ∧
        v ∈ boundaryTranslate ρ W r} ≤ LinearMap.ker T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro v ⟨r, _, w, hw, rfl⟩
      exact h r ⟨w, hw⟩
    rw [hSpan, top_le_iff] at hs
    have hl (v : V) : T v = 0 := by
      change v ∈ LinearMap.ker T.toLinearMap
      rw [hs]
      exact Submodule.mem_top
    have hZero : T = 0 := ContinuousLinearMap.ext hl
    simp [hZero] at hTn
  obtain ⟨r, w, hw⟩ := hex
  let L : W →L[ℝ] V := (ρ r).toContinuousLinearMap.comp W.subtypeL
  have hIneq (v : W) (n : ℕ) :
      ‖normalized ρ (g n) (L w)‖ * ‖v‖ ≤ C * ‖normalized ρ (g n) (L v)‖ * ‖w‖ := by
    obtain ⟨k, u, hu⟩ := hFactor (g n * r)
    obtain ⟨c, _, hc⟩ := u.property
    have hEval (z : W) : normalized ρ (g n) (L z) =
        (‖(ρ (g n)).toContinuousLinearMap‖⁻¹ * c) • ρ k z := by
      change ‖(ρ (g n)).toContinuousLinearMap‖⁻¹ • ρ (g n) (ρ r z) = _
      rw [← rep_mul_apply, hu, rep_mul_apply, hc z z.property, map_smul, smul_smul]
    rw [hEval, hEval, norm_smul, norm_smul]
    calc
      _ = ‖‖(ρ (g n)).toContinuousLinearMap‖⁻¹ * c‖ * (‖ρ k w‖ * ‖v‖) := by ring
      _ ≤ ‖‖(ρ (g n)).toContinuousLinearMap‖⁻¹ * c‖ * (C * ‖ρ k v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (hK k w v) (norm_nonneg _)
      _ = _ := by ring
  have hinj : Function.Injective (T.comp L) := by
    apply (LinearMap.ker_eq_bot (f := (T.comp L).toLinearMap)).mp
    apply bot_unique
    intro v hv
    have hv' : T (L v) = 0 := hv
    have hw' : T (L w) ≠ 0 := hw
    have ht (z : W) : Tendsto (fun n ↦ ‖normalized ρ (g n) (L z)‖) atTop
        (𝓝 ‖T (L z)‖) := (((ContinuousLinearMap.apply ℝ V (L z)).continuous.continuousAt).tendsto.comp hT).norm
    have hineq := le_of_tendsto_of_tendsto ((ht w).mul_const ‖v‖)
      (((ht v).const_mul C).mul_const ‖w‖) (Filter.Eventually.of_forall (hIneq v))
    rw [hv', norm_zero, mul_zero, zero_mul] at hineq
    rw [Submodule.mem_bot, ← norm_eq_zero]
    exact le_antisymm (nonpos_of_mul_nonpos_right hineq (norm_pos_iff.mpr hw')) (norm_nonneg _)
  let F : W →ₗ[ℝ] LinearMap.range T.toLinearMap :=
    T.toLinearMap.rangeRestrict.comp L.toLinearMap
  apply LinearMap.finrank_le_finrank_of_injective (f := F)
  intro v v' he
  exact hinj (congrArg Subtype.val he)

private theorem stationary_support_smul [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {P : Subgroup G}
    [MeasurableSpace (G ⧸ P)] [BorelSpace (G ⧸ P)]
    (μ : Measure G) (ν : Measure (G ⧸ P)) [IsProbabilityMeasure ν]
    (hStationary : IsStationary μ ν)
    {k : G} (hk : k ∈ μ.support) {x : G ⧸ P} (hx : x ∈ ν.support) :
    k • x ∈ ν.support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro S hS
  obtain ⟨O, hOS, hO, hkx⟩ := mem_nhds_iff.mp hS
  let act : G × (G ⧸ P) → G ⧸ P := fun p ↦ p.1 • p.2
  have hAct : Continuous act := continuous_smul
  have hpre : act ⁻¹' O ∈ 𝓝 (k, x) := hAct.continuousAt.preimage_mem_nhds (hO.mem_nhds hkx)
  obtain ⟨U, hU, D, hD, hUD⟩ := mem_nhds_prod_iff.mp hpre
  have hpU : 0 < μ U := (Measure.mem_support_iff_forall _).mp hk U hU
  have hpD : 0 < ν D := (Measure.mem_support_iff_forall _).mp hx D hD
  refine lt_of_lt_of_le ?_ (measure_mono hOS)
  rw [← hStationary, Measure.map_apply hAct.measurable hO.measurableSet]
  refine lt_of_lt_of_le ?_ (measure_mono hUD)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (ne_of_gt hpU) (ne_of_gt hpD)

private theorem lieDerivative_adjoint (ρ : G →* (V ≃L[ℝ] V))
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (g : G) (X : LieOf E G) (v : V) :
    lieDerivative ρ (adjoint g X) v = ρ g (lieDerivative ρ X (ρ g⁻¹ v)) := by
  let R : G → (V →L[ℝ] V) := fun h ↦ (ρ h).toContinuousLinearMap
  let c : G → G := fun h ↦ g * h * g⁻¹
  let L : (V →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  let M : (V →L[ℝ] V) →L[ℝ] V :=
    (ρ g).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ V (ρ g⁻¹ v))
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hc₁ : c 1 = 1 := by simp [c]
  have hfun : L ∘ (R ∘ c) = M ∘ R := by
    funext h
    change ρ (g * h * g⁻¹) v = ρ g (ρ h (ρ g⁻¹ v))
    rw [map_mul, map_mul]
    rfl
  have hlin (A : (V →L[ℝ] V) →L[ℝ] V) (z : V →L[ℝ] V) :
      mfderiv 𝓘(ℝ, V →L[ℝ] V) 𝓘(ℝ, V) A z = A := by
    rw [mfderiv_eq_fderiv]
    exact A.hasFDerivAt.fderiv
  have hleft (h : G → (V →L[ℝ] V))
      (hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) h 1)
      (A : (V →L[ℝ] V) →L[ℝ] V) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (A ∘ h) 1 X =
        A (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) h 1 X) := by
    have ha : MDifferentiableAt 𝓘(ℝ, V →L[ℝ] V) 𝓘(ℝ, V) A (h 1) :=
      A.hasFDerivAt.differentiableAt.mdifferentiableAt
    have hc := mfderiv_comp_apply 1 ha hh X
    have he := congrArg (fun T : (V →L[ℝ] V) →L[ℝ] V ↦
      T (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) h 1 X)) (hlin A (h 1))
    exact hc.trans he
  have hderiv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) (R ∘ c) 1 X =
      lieDerivative ρ (adjoint g X) := by
    exact mfderiv_comp_apply_of_eq 1 (hρ.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) hc₁ X
  have h := congrArg (fun f : G → V ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f 1 X) hfun
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (L ∘ (R ∘ c)) 1 X =
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (M ∘ R) 1 X at h
  rw [hleft (R ∘ c) ((hρ.comp hc).mdifferentiableAt (by simp)) L,
    hleft R (hρ.mdifferentiableAt (by simp)) M, hderiv] at h
  exact h

private theorem left_translate_derivative_inverse (g : G) (v : E) :
    mulInvariantVectorField (I := 𝓘(ℝ, E))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : G ↦ g⁻¹ * x) g v) g = v := by
  let a₁ : G → G := fun x ↦ g * x
  let a₂ : G → G := fun x ↦ g⁻¹ * x
  have ha₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) a₁ 1 :=
    (contMDiff_const.mul contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
  have ha₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) a₂ g :=
    (contMDiff_const.mul contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
  have hEq : a₁ ∘ a₂ = id := by
    funext x
    simp [a₁, a₂, mul_assoc]
  have h := mfderiv_comp_apply_of_eq g ha₁ ha₂ (show a₂ g = 1 from inv_mul_cancel _) v
  rw [hEq, mfderiv_id] at h
  exact h.symm

private theorem fderiv_rep_comp (ρ : G →* (V ≃L[ℝ] V))
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (q : E → G) (y : E) (hq : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) q y)
    (X : E) :
    fderiv ℝ ((fun g ↦ (ρ g).toContinuousLinearMap) ∘ q) y X =
      (ρ (q y)).toContinuousLinearMap.comp
        (lieDerivative ρ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((q y)⁻¹ * ·) (q y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q y X))) := by
  let R : G → V →L[ℝ] V := fun g ↦ (ρ g).toContinuousLinearMap
  let Y : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q y X
  let Z : LieOf E G := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((q y)⁻¹ * ·) (q y) Y
  have hRd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) R (q y) :=
    hρ.mdifferentiableAt (by simp)
  have hChain :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) (R ∘ q) y X =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) R (q y) Y :=
    mfderiv_comp_apply y hRd hq X
  have hRight : mulInvariantVectorField (I := 𝓘(ℝ, E)) Z (q y) = Y :=
    left_translate_derivative_inverse (q y) Y
  change fderiv ℝ (R ∘ q) y X = (R (q y)).comp (lieDerivative ρ Z)
  have hModel : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) (R ∘ q) y =
      fderiv ℝ (R ∘ q) y :=
    mfderiv_eq_fderiv
  exact (congrArg (fun L : E →L[ℝ] (V →L[ℝ] V) ↦ L X) hModel).symm.trans
    (hChain.trans ((congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) R (q y)) hRight).symm.trans
      (mfderiv_rep_left ρ hρ (q y) Z)))


set_option maxHeartbeats 400000 in
private theorem infinitesimal_invariant [ConnectedSpace G]
    (ρ : G →* (V ≃L[ℝ] V))
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (S : Submodule ℝ V) (hS : ∀ (X : LieOf E G) (v : S), lieDerivative ρ X v ∈ S) :
    ∀ (g : G) (v : S), ρ g v ∈ S := by
  letI := smoothGroupTopology (E := E) (G := G)
  letI : CompleteSpace S := FiniteDimensional.complete ℝ S
  obtain ⟨S', hSS'⟩ := exists_isCompl S
  let Q : V →L[ℝ] S := (S.projectionOnto S' hSS').toContinuousLinearMap
  let R : G → (V →L[ℝ] V) := fun g ↦ (ρ g).toContinuousLinearMap
  let q := extChartAt 𝓘(ℝ, E) (1 : G)
  let z := q 1
  have hqz : q.symm z = 1 := q.left_inv (mem_extChartAt_source _)
  have hqn : q.target ∈ 𝓝 z := extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) 1
  have hqo : IsOpen q.target := isOpen_extChartAt_target 1
  let f : E → V →L[ℝ] V := R ∘ q.symm
  have hq : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q.symm q.target :=
    contMDiffOn_extChartAt_symm 1
  have hf : ContDiffOn ℝ ∞ f q.target :=
    ((hρ.contMDiffOn (s := univ)).comp hq (Set.mapsTo_univ _ _)).contDiffOn
  let restrict := (ContinuousLinearMap.compL ℝ S V V).flip S.subtypeL
  let project := ContinuousLinearMap.compL ℝ S V S Q
  let D : E → S →L[ℝ] V := restrict ∘ f
  let B : E → S →L[ℝ] S := project ∘ D
  -- Where the projection is invertible, this map parametrizes the translated subspace.
  let F : E → S →L[ℝ] V := fun y ↦ (D y).comp (B y).inverse
  have hD : ContDiffOn ℝ ∞ D q.target := restrict.contDiff.comp_contDiffOn hf
  have hB : ContDiffOn ℝ ∞ B q.target := project.contDiff.comp_contDiffOn hD
  have hDz : D z = S.subtypeL := by
    apply ContinuousLinearMap.ext
    intro v
    change ρ (q.symm z) v = v
    rw [hqz, map_one]
    rfl
  have hBz : B z = ContinuousLinearMap.id ℝ S := by
    apply ContinuousLinearMap.ext
    intro v
    change Q (D z v) = v
    rw [hDz]
    exact Submodule.projectionOnto_apply_of_mem_left hSS' v.property
  have hBn : ∀ᶠ y in 𝓝 z, (B y).IsInvertible := by
    have hc := (hB.contDiffAt hqn).continuousAt
    have hBunit : IsUnit (B z) := by
      rw [hBz]
      exact isUnit_one
    filter_upwards [hc.preimage_mem_nhds ((Units.isOpen (R := S →L[ℝ] S)).mem_nhds hBunit)] with y hy
    obtain ⟨u, hu⟩ := hy
    rw [← hu]
    exact ContinuousLinearMap.IsInvertible.of_inverse (g := ↑(u⁻¹))
      (by exact u.mul_inv) (by exact u.inv_mul)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hqn hBn)
  have hloc (y : E) (hy : y ∈ Metric.ball z ε) : ContDiffAt ℝ ∞ F y := by
    have hD' := hD.contDiffAt (hqo.mem_nhds (hεB hy).1)
    have hB' := hB.contDiffAt (hqo.mem_nhds (hεB hy).1)
    exact hD'.clm_comp (((hεB hy).2.contDiffAt_map_inverse).comp y hB')
  have hconst (y : E) (hy : y ∈ Metric.ball z ε) : fderiv ℝ F y = 0 := by
    have hyq := (hεB hy).1
    let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm y
    let m : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((q.symm y)⁻¹ * ·) (q.symm y)
    have hL (X : E) : fderiv ℝ f y X =
        (f y).comp (lieDerivative ρ (m (L X))) := by
      have hqd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm y :=
        ((hq y hyq).mdifferentiableWithinAt (by simp)).mdifferentiableAt
          (hqo.mem_nhds hyq)
      exact fderiv_rep_comp ρ hρ q.symm y hqd X
    have hd := (hD.contDiffAt (hqo.mem_nhds hyq)).differentiableAt (by simp)
    have hb := (hB.contDiffAt (hqo.mem_nhds hyq)).differentiableAt (by simp)
    have hF := (hloc y hy).differentiableAt (by simp)
    have heq : (fun x ↦ (F x).comp (B x)) =ᶠ[𝓝 y] D := by
      filter_upwards [(Metric.isOpen_ball.mem_nhds hy)] with x hx
      change ((D x).comp (B x).inverse).comp (B x) = D x
      rw [ContinuousLinearMap.comp_assoc, (hεB hx).2.inverse_comp_self, ContinuousLinearMap.comp_id]
    have he := (hF.hasFDerivAt.clm_comp hb.hasFDerivAt).fderiv
    rw [heq.fderiv_eq] at he
    apply ContinuousLinearMap.ext
    intro X
    apply ContinuousLinearMap.ext
    intro v
    let d : S →L[ℝ] S := ((lieDerivative ρ (m (L X))).comp S.subtypeL).codRestrict S (hS _)
    have hd' : fderiv ℝ D y X = (D y).comp d := by
      have h := (restrict.hasFDerivAt.comp y
        ((hf.contDiffAt (hqo.mem_nhds hyq)).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [h, ContinuousLinearMap.comp_apply, hL]
      rfl
    have hb' : fderiv ℝ B y X = (B y).comp d := by
      rw [(project.hasFDerivAt.comp y hd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hd']
      rfl
    have hderiv := congrArg (fun A : E →L[ℝ] (S →L[ℝ] V) ↦ A X) he
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply] at hderiv
    rw [hd', hb'] at hderiv
    have hz : (F y).comp (B y) = D y := by
      change ((D y).comp (B y).inverse).comp (B y) = D y
      rw [ContinuousLinearMap.comp_assoc, (hεB hy).2.inverse_comp_self, ContinuousLinearMap.comp_id]
    have hzero : (fderiv ℝ F y X).comp (B y) = 0 := by
      have haux : (F y).comp ((B y).comp d) = (D y).comp d := by
        rw [← ContinuousLinearMap.comp_assoc, hz]
      rw [haux] at hderiv
      exact (add_eq_left.mp hderiv.symm)
    have hv := congrArg (fun A : S →L[ℝ] V ↦ A ((B y).inverse v)) hzero
    simpa only [ContinuousLinearMap.comp_apply, (hεB hy).2.self_apply_inverse,
      ContinuousLinearMap.zero_apply] using hv
  have hFeq (y : E) (hy : y ∈ Metric.ball z ε) : F y = S.subtypeL := by
    rw [(convex_ball z ε).is_const_of_fderivWithin_eq_zero (fun x hx ↦
      ((hloc x hx).differentiableAt (by simp)).differentiableWithinAt)
      (fun x hx ↦ by
        rw [fderivWithin_eq_fderiv ((Metric.isOpen_ball).uniqueDiffWithinAt hx)
          ((hloc x hx).differentiableAt (by simp))]
        exact hconst x hx) hy (Metric.mem_ball_self hε)]
    simp [F, hDz, hBz]
  have hnear : ∀ᶠ g in 𝓝 (1 : G), ∀ v : S, ρ g v ∈ S := by
    have hqcont : ContinuousAt q (1 : G) := continuousAt_extChartAt (1 : G)
    have h1q : q ⁻¹' Metric.ball z ε ∈ 𝓝 (1 : G) :=
      hqcont.preimage_mem_nhds (Metric.ball_mem_nhds z hε)
    filter_upwards [h1q, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)] with g hg hgq
    intro v
    have hFact : (F (q g)).comp (B (q g)) = D (q g) := by
      change ((D (q g)).comp (B (q g)).inverse).comp (B (q g)) = _
      rw [ContinuousLinearMap.comp_assoc, (hεB hg).2.inverse_comp_self, ContinuousLinearMap.comp_id]
    have h := congrArg (fun L : S →L[ℝ] V ↦ L v) hFact
    rw [hFeq _ hg] at h
    change ((B (q g) v : S) : V) = ρ (q.symm (q g)) v at h
    rw [q.left_inv hgq] at h
    exact h ▸ (B (q g) v).property
  let J : Subgroup G :=
    { carrier := {g | ∀ v : S, ρ g v ∈ S}
      one_mem' := by
        change ∀ v : S, ρ 1 v ∈ S
        intro v
        rw [map_one]
        exact v.property
      mul_mem' := by
        intro g h hg hh
        change ∀ v : S, ρ (g * h) v ∈ S
        intro v
        rw [map_mul]
        exact hg ⟨ρ h v, hh v⟩
      inv_mem' := by
        intro g hg
        change ∀ v : S, ρ g⁻¹ v ∈ S
        intro v
        have hle : S.map (ρ g).toLinearEquiv.toLinearMap ≤ S := by
          rintro _ ⟨w, hw, rfl⟩
          exact hg ⟨w, hw⟩
        have heq := Submodule.eq_of_le_of_finrank_le hle (LinearEquiv.finrank_eq
          (Submodule.equivMapOfInjective _ (ρ g).toLinearEquiv.injective S)).le
        have hv' : (v : V) ∈ S.map (ρ g).toLinearEquiv.toLinearMap := by
          rw [heq]
          exact v.property
        obtain ⟨w, hw, hv⟩ := hv'
        change ρ g w = v at hv
        have he : ρ g⁻¹ (v : V) = w := by
          rw [← hv, ← show ρ (g⁻¹ * g) w = ρ g⁻¹ (ρ g w) by rw [map_mul]; rfl,
            inv_mul_cancel, map_one]
          rfl
        exact he.symm ▸ hw
    }
  have hOpen : IsOpen (J : Set G) := J.isOpen_of_mem_nhds hnear
  have hJ : (J : Set G) = univ :=
    IsClopen.eq_univ ⟨J.isClosed_of_isOpen hOpen, hOpen⟩ ⟨1, J.one_mem⟩
  intro g v
  have hg : g ∈ (J : Set G) := hJ.symm ▸ mem_univ g
  exact hg v

private theorem conj_contMDiff (g : G) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun h : G ↦ g * h * g⁻¹) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

private theorem adjoint_inv_left (g : G) (X : LieOf E G) :
    adjoint g⁻¹ (adjoint g X) = X := by
  let f : G → G := fun h ↦ g * h * g⁻¹
  let b : G → G := fun h ↦ g⁻¹ * h * g⁻¹⁻¹
  have hf : f 1 = 1 := by simp [f]
  have he : b ∘ f = id := by funext h; simp [b, f, mul_assoc]
  have h :=
    mfderiv_comp_apply_of_eq 1 ((conj_contMDiff (E := E) g⁻¹).mdifferentiableAt (by simp))
      ((conj_contMDiff (E := E) g).mdifferentiableAt (by simp)) hf X
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (b ∘ f) 1) X = adjoint g⁻¹ (adjoint g X) at h
  rwa [he, mfderiv_id, ContinuousLinearMap.id_apply, eq_comm] at h

private theorem adjoint_lie (g : G) (X Y : LieOf E G) :
    adjoint g ⁅X, Y⁆ = ⁅adjoint g X, adjoint g Y⁆ := by
  let c : G → G := fun h ↦ g * h * g⁻¹
  let b : G → G := fun h ↦ g⁻¹ * h * g⁻¹⁻¹
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c := conj_contMDiff g
  have hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ b := conj_contMDiff g⁻¹
  have hc1 : c 1 = 1 := by simp [c]
  have hbc : b ∘ c = id := by funext x; simp [b, c, mul_assoc]
  have hcb : c ∘ b = id := by funext x; simp [b, c, mul_assoc]
  have hInv (x : G) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) b (c x))
    · have h := mfderiv_comp (c x) (hc.mdifferentiableAt (by simp))
        (hb.mdifferentiableAt (by simp))
      rw [hcb, mfderiv_id, show b (c x) = x from congrFun hbc x] at h
      exact h.symm
    · have h := mfderiv_comp x (hb.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
      rw [hbc, mfderiv_id] at h
      exact h.symm
  have hp (Z : LieOf E G) : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c
      (mulInvariantVectorField (adjoint g Z)) = mulInvariantVectorField Z := by
    funext x
    rw [VectorField.mpullback, (hInv x).inverse_apply_eq]
    unfold mulInvariantVectorField
    have hx : c ∘ (x * ·) = (c x * ·) ∘ c := by
      funext y
      change g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹)
      simp [mul_assoc]
    have hl : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) 1 :=
      (contMDiff_const.mul contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
    have hlc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c x * ·) 1 :=
      (contMDiff_const.mul contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
    rw [← mfderiv_comp_apply_of_eq 1 (hc.mdifferentiableAt (by simp)) hl (mul_one x),
      hx, mfderiv_comp_apply_of_eq 1 hlc (hc.mdifferentiableAt (by simp)) hc1]
    rfl
  have hd (Z : LieOf E G) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun x : G ↦ (⟨x, mulInvariantVectorField (adjoint g Z) x⟩ : TangentBundle 𝓘(ℝ, E) G))
      (c 1) :=
    (contMDiff_mulInvariantVectorField _).mdifferentiableAt (by simp [minSmoothness])
  have hl := VectorField.mpullback_mlieBracket (hd X) (hd Y) hc.contMDiffAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  rw [hp X, hp Y] at hl
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c 1).inverse
    (VectorField.mlieBracket 𝓘(ℝ, E) (mulInvariantVectorField (adjoint g X))
      (mulInvariantVectorField (adjoint g Y)) (c 1)) =
    VectorField.mlieBracket 𝓘(ℝ, E) (mulInvariantVectorField X) (mulInvariantVectorField Y) 1 at hl
  rw [(hInv 1).inverse_apply_eq, hc1] at hl
  exact hl.symm

private def modelAdjoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E G] (g : G) : E →L[ℝ] E := adjoint (E := E) g

private theorem adjoint_bound [T2Space G]
    (θ : G ≃* G) (a : Submodule ℝ (LieOf E G)) (H : a) (K A N P : Subgroup G)
    (hIwasawa : IsIwasawa θ a H K A N P) :
    ∃ C : ℝ, ∀ k : K, ‖modelAdjoint E (k : G)‖ ≤ C := by
  rcases hIwasawa with ⟨hθ, _, hPos, _, _, _, hK, _, _, _, _⟩
  let dθ : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (θ : G → G) 1
  let L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := killingForm ℝ (LieOf E G)
  let C : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let F : E →L[ℝ] (E →L[ℝ] ℝ) := (C.toLinearMap.comp L).toContinuousLinearMap
  let B (x : E) := -F x (dθ x)
  have hPos' (x : E) (hx : x ≠ 0) : 0 < B x := hPos x hx
  have hAd (k : K) (x : E) : B (adjoint (k : G) x) = B x := by
    have hk := (hK k).mp k.property
    let c : G → G := fun h ↦ (k : G) * h * (k : G)⁻¹
    have hc1 : c 1 = 1 := by simp [c]
    have hf : (θ : G → G) ∘ c = c ∘ (θ : G → G) := by
      funext h
      change θ ((k : G) * h * (k : G)⁻¹) = (k : G) * θ h * (k : G)⁻¹
      rw [map_mul, map_mul, map_inv, hk]
    have hComm : dθ (adjoint (k : G) x) = adjoint (k : G) (dθ x) := by
      have h1 := mfderiv_comp_apply_of_eq 1 (hθ.mdifferentiableAt (by simp))
        ((conj_contMDiff (E := E) (k : G)).mdifferentiableAt (by simp)) hc1 x
      have h2 := mfderiv_comp_apply_of_eq 1
        ((conj_contMDiff (E := E) (k : G)).mdifferentiableAt (by simp))
        (hθ.mdifferentiableAt (by simp)) (map_one θ) x
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((θ : G → G) ∘ c) 1) x = _ at h1
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c ∘ (θ : G → G)) 1) x = _ at h2
      rw [hf] at h1
      exact h1.symm.trans h2
    let e : LieOf E G ≃ₗ⁅ℝ⁆ LieOf E G :=
      { (adjoint (k : G)).toLinearMap with
        invFun := adjoint ((k : G)⁻¹)
        left_inv := adjoint_inv_left (k : G)
        right_inv := fun y ↦ by
          change adjoint (E := E) (k : G) (adjoint ((k : G)⁻¹) y) = y
          simpa only [inv_inv] using adjoint_inv_left ((k : G)⁻¹) y
        map_lie' := fun {x y} ↦ adjoint_lie (k : G) x y }
    change -killingForm ℝ (LieOf E G) (adjoint (k : G) x) (dθ (adjoint (k : G) x)) = _
    rw [hComm]
    change -killingForm ℝ (LieOf E G) (e x) (e (dθ x)) = _
    exact congrArg Neg.neg (LieAlgebra.killingForm_of_equiv_apply e x (dθ x))
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := Metric.sphere (0 : E) 1
  by_cases hS : S.Nonempty
  · have hB : Continuous B := (F.continuous.clm_apply dθ.continuous).neg
    have hScompact : IsCompact S := isCompact_sphere _ _
    obtain ⟨vmin, hvmin, hmin⟩ := hScompact.exists_isMinOn hS hB.continuousOn
    obtain ⟨vmax, hvmax, hmax⟩ := hScompact.exists_isMaxOn hS hB.continuousOn
    have hNorm (v : E) (hv : v ∈ S) : ‖v‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hv
    have hminpos : 0 < B vmin := hPos' vmin (by intro h; simpa [h] using hNorm vmin hvmin)
    have hmaxpos : 0 < B vmax := hPos' vmax (by intro h; simpa [h] using hNorm vmax hvmax)
    have hScale (t : ℝ) (x : E) : B (t • x) = t ^ 2 * B x := by
      simp [B, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hbounds (x : E) : B vmin * ‖x‖ ^ 2 ≤ B x ∧ B x ≤ B vmax * ‖x‖ ^ 2 := by
      by_cases hx : x = 0
      · simp [hx, B]
      let y := ‖x‖⁻¹ • x
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hy : y ∈ S := by
        simp [y, S, Metric.mem_sphere, dist_zero_right, norm_smul, abs_inv,
          abs_of_pos hn, inv_mul_cancel₀ hn.ne']
      have hxy : x = ‖x‖ • y := by simp [y, smul_smul, mul_inv_cancel₀ hn.ne']
      have hL := mul_le_mul_of_nonneg_left (hmin hy) (sq_nonneg ‖x‖)
      have hU := mul_le_mul_of_nonneg_left (hmax hy) (sq_nonneg ‖x‖)
      rw [← hScale _ y, ← hxy] at hL hU
      exact ⟨by simpa only [mul_comm] using hL, by simpa only [mul_comm] using hU⟩
    refine ⟨Real.sqrt (B vmax / B vmin), fun k ↦ (modelAdjoint E (k : G)).opNorm_le_bound (Real.sqrt_nonneg _) ?_⟩
    intro x
    have hpres : B (modelAdjoint E (k : G) x) = B x := hAd k x
    have h := (hbounds (modelAdjoint E (k : G) x)).1.trans (hpres.le.trans (hbounds x).2)
    have h' : ‖modelAdjoint E (k : G) x‖ ^ 2 ≤ (B vmax / B vmin) * ‖x‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hminpos]
      simpa only [mul_comm] using h
    have hsq := Real.sq_sqrt (div_nonneg hmaxpos.le hminpos.le)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, hsq]
    exact h'
  · have hzero (x : E) : x = 0 := by
      by_contra hx
      apply hS
      have hn := norm_pos_iff.mpr hx
      exact ⟨‖x‖⁻¹ • x, by simp [S, Metric.mem_sphere, dist_zero_right, norm_smul, abs_inv,
        abs_of_pos hn, inv_mul_cancel₀ hn.ne']⟩
    exact ⟨0, fun k ↦ (modelAdjoint E (k : G)).opNorm_le_bound le_rfl (fun x ↦ by simp [hzero x])⟩


set_option maxHeartbeats 1200000 in
private theorem distortion_from_adjoint [Nontrivial V]
    (ρ : G →* (V ≃L[ℝ] V))
    (hSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (hIrreducible : ∀ W : Submodule ℝ V,
      (∀ g : G, W.map (ρ g).toLinearEquiv.toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤)
    (hInf : ∀ S : Submodule ℝ V,
      (∀ (X : LieOf E G) (v : S), lieDerivative ρ X v ∈ S) →
      ∀ (g : G) (v : S), ρ g v ∈ S)
    (K : Subgroup G) (M : ℝ) (hM : ∀ k : K, ‖modelAdjoint E (k : G)‖ ≤ M) :
    ∃ C : ℝ, ∀ (k : K) (v w : V), ‖ρ k v‖ * ‖w‖ ≤ C * ‖ρ k w‖ * ‖v‖ := by
  let D : E →L[ℝ] (V →L[ℝ] V) := lieDerivative ρ
  have hpos (u : G) : 0 < ‖(ρ u).toContinuousLinearMap‖ := by
    apply norm_pos_iff.mpr
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    apply (ρ u).injective
    change (ρ u).toContinuousLinearMap v = (ρ u).toContinuousLinearMap 0
    rw [h]
    rfl
  have hNorm (u : G) : ‖normalized ρ u‖ = 1 := by
    rw [normalized, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (hpos u).ne']
  -- A singular limit of normalized operators would have a nonzero invariant kernel.
  have hLower : ∃ c : ℝ, 0 < c ∧ ∀ (k : K) (w : V), c * ‖w‖ ≤ ‖normalized ρ k w‖ := by
    by_contra! h
    have hw (n : ℕ) : ∃ (k : K) (v : V), ‖v‖ = 1 ∧
        ‖normalized ρ k v‖ < 1 / ((n : ℝ) + 1) := by
      let e : ℝ := 1 / ((n : ℝ) + 1)
      obtain ⟨k, v, hv⟩ := h e (by dsimp [e]; positivity)
      have hn : 0 < ‖v‖ := norm_pos_iff.mpr (by rintro rfl; simp at hv)
      refine ⟨k, ‖v‖⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
      · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
        rw [← div_eq_inv_mul, div_lt_iff₀ hn]
        exact hv
    choose k v hv hw using hw
    let R (n : ℕ) : V →L[ℝ] V := normalized ρ (k n : G)
    let A (n : ℕ) : E →L[ℝ] E := modelAdjoint E (k n : G)
    letI : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
    letI : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
    letI : ProperSpace V := FiniteDimensional.proper ℝ V
    let C := Metric.closedBall (0 : V →L[ℝ] V) 1 ×ˢ
      (Metric.closedBall (0 : E →L[ℝ] E) M ×ˢ Metric.closedBall (0 : V) 1)
    have hc : IsCompact C := (isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have hm (n : ℕ) : (R n, A n, v n) ∈ C := by
      refine ⟨?_, ?_, ?_⟩
      · change R n ∈ Metric.closedBall (0 : V →L[ℝ] V) 1
        exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hNorm (k n : G)).le)
      · change A n ∈ Metric.closedBall (0 : E →L[ℝ] E) M
        exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hM (k n))
      · change v n ∈ Metric.closedBall (0 : V) 1
        rw [Metric.mem_closedBall, dist_zero_right, hv]
    obtain ⟨⟨R₀, A₀, v₀⟩, _, s, hs, ht⟩ := hc.tendsto_subseq hm
    have hR : Tendsto (fun n ↦ R (s n)) atTop (𝓝 R₀) := continuous_fst.continuousAt.tendsto.comp ht
    have hA : Tendsto (fun n ↦ A (s n)) atTop (𝓝 A₀) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht
    have hV : Tendsto (fun n ↦ v (s n)) atTop (𝓝 v₀) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp ht
    have hRn : ‖R₀‖ = 1 := tendsto_nhds_unique hR.norm (by simpa only [R, hNorm] using tendsto_const_nhds)
    have hVn : ‖v₀‖ = 1 := tendsto_nhds_unique hV.norm (by simpa only [hv] using tendsto_const_nhds)
    have hRv : R₀ v₀ = 0 := by
      have he : Continuous (fun p : (V →L[ℝ] V) × V ↦ ‖p.1 p.2‖) :=
        (continuous_fst.clm_apply continuous_snd).norm
      have ht' := he.continuousAt.tendsto.comp (hR.prodMk_nhds hV)
      have hZ : Tendsto (fun n ↦ (1 : ℝ) / ((s n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop
      exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' ht' hZ (fun n ↦ (hw (s n)).le))
    have hInter (X : E) (w : V) : D (A₀ X) (R₀ w) = R₀ (D X w) := by
      let f : (V →L[ℝ] V) × (E →L[ℝ] E) → V := fun p ↦ D (p.2 X) (p.1 w)
      let j : (V →L[ℝ] V) × (E →L[ℝ] E) → V := fun p ↦ p.1 (D X w)
      have hf : Continuous f := (D.continuous.comp (continuous_snd.clm_apply continuous_const)).clm_apply
        (continuous_fst.clm_apply continuous_const)
      have hj : Continuous j := continuous_fst.clm_apply continuous_const
      have he (n : ℕ) : f (R (s n), A (s n)) = j (R (s n), A (s n)) := by
        change D (A (s n) X) (‖(ρ (k (s n))).toContinuousLinearMap‖⁻¹ • ρ (k (s n)) w) =
          ‖(ρ (k (s n))).toContinuousLinearMap‖⁻¹ • ρ (k (s n)) (D X w)
        rw [map_smul]
        apply congrArg (fun z : V ↦ ‖(ρ (k (s n))).toContinuousLinearMap‖⁻¹ • z)
        have hE := lieDerivative_adjoint ρ hSmooth (k (s n) : G) X (ρ (k (s n)) w)
        rw [← rep_mul_apply, inv_mul_cancel, map_one] at hE
        exact hE
      have hft : Tendsto (fun n ↦ f (R (s n), A (s n))) atTop (𝓝 (f (R₀, A₀))) :=
        hf.continuousAt.tendsto.comp (hR.prodMk_nhds hA)
      have hjt : Tendsto (fun n ↦ j (R (s n), A (s n))) atTop (𝓝 (j (R₀, A₀))) :=
        hj.continuousAt.tendsto.comp (hR.prodMk_nhds hA)
      simp_rw [he] at hft
      exact tendsto_nhds_unique hft hjt
    let S := LinearMap.ker R₀.toLinearMap
    have hS (X : LieOf E G) (w : S) : lieDerivative ρ X w ∈ S := by
      have hw₀ : R₀ w = 0 := w.property
      change R₀ (D X w) = 0
      have hh := hInter (show E from X) (w : V)
      rw [hw₀, map_zero] at hh
      exact hh.symm
    have hSg (g : G) : S.map (ρ g).toLinearEquiv.toLinearMap ≤ S := by
      rintro _ ⟨w, hw', rfl⟩
      exact hInf S hS g ⟨w, hw'⟩
    rcases hIrreducible S hSg with hbot | htop
    · have hz : v₀ ∈ S := hRv
      rw [hbot, Submodule.mem_bot] at hz
      simp [hz] at hVn
    · have hzero : R₀ = 0 := by
        apply ContinuousLinearMap.ext
        intro w
        exact (show w ∈ S by simp [htop])
      simp [hzero] at hRn
  obtain ⟨c, hc, hlow⟩ := hLower
  refine ⟨c⁻¹, fun k v w ↦ ?_⟩
  have hUpper : ‖normalized ρ k v‖ ≤ ‖v‖ := by
    simpa only [hNorm, one_mul] using (normalized ρ (k : G)).le_opNorm v
  have hW : ‖w‖ ≤ c⁻¹ * ‖normalized ρ k w‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact hlow k w
  have hb := (mul_le_mul_of_nonneg_right hUpper (norm_nonneg w)).trans
    (by simpa only [mul_comm ‖v‖] using mul_le_mul_of_nonneg_right hW (norm_nonneg v))
  have hN (z : V) : ‖normalized ρ k z‖ =
      ‖(ρ k).toContinuousLinearMap‖⁻¹ * ‖ρ k z‖ := by
    change ‖‖(ρ k).toContinuousLinearMap‖⁻¹ • ρ k z‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hN, hN] at hb
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr (hpos k))).mp
  convert hb using 1 <;> ring


private theorem iwasawa_k_distortion [T2Space G] [ConnectedSpace G] [Nontrivial V]
    (θ : G ≃* G) (a : Submodule ℝ (LieOf E G)) (H : a) (K A N P : Subgroup G)
    (hIwasawa : IsIwasawa θ a H K A N P)
    (ρ : G →* (V ≃L[ℝ] V))
    (hSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (hIrreducible : ∀ W : Submodule ℝ V,
      (∀ g : G, W.map (ρ g).toLinearEquiv.toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤) :
    ∃ C : ℝ, ∀ (k : K) (v w : V), ‖ρ k v‖ * ‖w‖ ≤ C * ‖ρ k w‖ * ‖v‖ := by
  obtain ⟨M, hM⟩ := adjoint_bound θ a H K A N P hIwasawa
  exact distortion_from_adjoint ρ hSmooth hIrreducible
    (fun S hS ↦ infinitesimal_invariant ρ hSmooth S hS) K M hM

private theorem dense_adjugate
    (Γ : Subgroup G) (hDense : AdZariskiDense (E := E) Γ)
    (A₀ : V →ₗ[ℝ] V)
    (A₁ : (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) → V →ₗ[ℝ] V) :
    let A : G → V →ₗ[ℝ] V := fun g ↦ A₀ + ∑ i, adjointEntries (E := E) g i • A₁ i
    ∀ (g₀ : G) (w : V) (S : Submodule ℝ V), A g₀ = LinearMap.id →
      (∀ g ∈ Γ, LinearMap.ker (A g) = ⊥ → w ∈ A g '' (S : Set V)) →
      w ∈ S := by
  intro A g₀ w S hzero hΓ
  classical
  let B := Module.finBasis ℝ V
  let U := Module.finBasis ℝ (V ⧸ S)
  let M : G → Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    fun g ↦ LinearMap.toMatrix B B (A g)
  let P : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V))
      (MvPolynomial (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) ℝ) :=
    fun i j ↦ MvPolynomial.C (LinearMap.toMatrix B B A₀ i j) +
      ∑ k, MvPolynomial.X k * MvPolynomial.C (LinearMap.toMatrix B B (A₁ k) i j)
  let ev (g : G) := MvPolynomial.eval (adjointEntries (E := E) g)
  have hC (g : G) (r : ℝ) : ev g (MvPolynomial.C r) = r := MvPolynomial.eval_C _
  have hP (g : G) : (ev g).mapMatrix P = M g := by
    ext i j
    change ev g (P i j) = M g i j
    simp [ev, P, M, A, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
  let Z (g : G) := Matrix.toLin B B (M g).adjugate w
  have hAZ (g : G) : A g (Z g) = (M g).det • w := by
    change A g ((Matrix.toLin B B) (M g).adjugate w) = _
    have h := congrArg (fun N ↦ Matrix.toLin B B N w) (Matrix.mul_adjugate (M g))
    change (Matrix.toLin B B) (M g * (M g).adjugate) w =
      (Matrix.toLin B B) ((M g).det • 1) w at h
    rw [Matrix.toLin_mul B B B] at h
    simpa [M] using h
  have hker (g : G) (hg : (M g).det ≠ 0) : LinearMap.ker (A g) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    have hinj := Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hg)
    intro v v' h
    apply B.repr.injective
    ext i
    have h' : (M g).mulVec (B.repr v) = (M g).mulVec (B.repr v') := by
      simpa only [M, LinearMap.toMatrix_mulVec_repr, h]
    exact congrFun (hinj h') i
  have hZ (g : G) (hg : g ∈ Γ) (hd : (M g).det ≠ 0) : Z g ∈ S := by
    obtain ⟨v, hv, hv'⟩ := hΓ g hg (hker g hd)
    have heq : Z g = (M g).det • v := by
      apply LinearMap.ker_eq_bot.mp (hker g hd)
      rw [hAZ, map_smul, hv']
    rw [heq]
    exact S.smul_mem _ hv
  have hZ₀ : Z g₀ = w := by
    simp [Z, M, hzero, LinearMap.toMatrix_id]
  have hdet₀ : (M g₀).det = 1 := by
    simp [M, hzero, LinearMap.toMatrix_id]
  have hquot : S.mkQ w = 0 := by
    apply U.ext_elem
    intro i
    let f : V →ₗ[ℝ] ℝ := (U.coord i).comp S.mkQ
    let p := P.det * ∑ j, MvPolynomial.C (f (B j)) *
      (P.adjugate.mulVec (fun k ↦ MvPolynomial.C (B.repr w k))) j
    have heval (g : G) : ev g p = (M g).det * f (Z g) := by
      have hAdj (j k) : ev g (P.adjugate j k) = (M g).adjugate j k := by
        have h := ((ev g).map_adjugate P).trans (congrArg Matrix.adjugate (hP g))
        exact congrFun (congrFun h j) k
      have hz (j) : ev g ((P.adjugate.mulVec (fun k ↦ MvPolynomial.C (B.repr w k))) j) =
          B.repr (Z g) j := by
        have h := congrFun (LinearMap.toMatrix_mulVec_repr B B
          (Matrix.toLin B B (M g).adjugate) w) j
        simpa only [Z, LinearMap.toMatrix_toLin, Matrix.mulVec, dotProduct, map_sum, map_mul,
          hC, hAdj] using h
      have hsum : (∑ j, f (B j) * B.repr (Z g) j) = f (Z g) := by
        conv_rhs => rw [← B.sum_repr (Z g)]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      simp only [p, map_mul, (ev g).map_det, hP, map_sum, hC, hz, hsum]
    have hp := hDense p (fun g hg ↦ by
      change ev g p = 0
      rw [heval]
      by_cases hd : (M g).det = 0
      · rw [hd, zero_mul]
      · have hq := (Submodule.Quotient.mk_eq_zero S).mpr (hZ g hg hd)
        have hf : f (Z g) = 0 := by
          change U.coord i (S.mkQ (Z g)) = 0
          rw [show S.mkQ (Z g) = 0 from hq, map_zero]
        rw [hf, mul_zero]) g₀
    change ev g₀ p = 0 at hp
    rw [heval, hdet₀, one_mul, hZ₀] at hp
    change U.coord i (S.mkQ w) = U.coord i 0
    rwa [map_zero]
  exact (Submodule.Quotient.mk_eq_zero S).mp hquot

private theorem dense_kernel_family
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    (Γ : Subgroup G) (hDense : AdZariskiDense (E := E) Γ)
    (F₀ : V →ₗ[ℝ] U)
    (F₁ : (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) → V →ₗ[ℝ] U) :
    let F : G → V →ₗ[ℝ] U := fun g ↦ F₀ + ∑ i, adjointEntries (E := E) g i • F₁ i
    ∀ (S : Submodule ℝ V), (∀ g, Module.finrank ℝ (LinearMap.ker (F g)) =
      Module.finrank ℝ (LinearMap.ker (F 1))) →
      (∀ g ∈ Γ, LinearMap.ker (F g) ≤ S) → ∀ g, LinearMap.ker (F g) ≤ S := by
  classical
  intro F S hdim hΓ g₀ w hw
  let W := LinearMap.ker (F g₀)
  obtain ⟨D, hD⟩ := exists_isCompl W
  have hFker : LinearMap.ker ((F g₀).comp D.subtype) = ⊥ := by
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hx' : (x : V) ∈ W ⊓ D := ⟨hx, x.property⟩
    rw [hD.inf_eq_bot] at hx'
    simpa only [Submodule.mem_bot, Submodule.coe_zero] using hx'
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hFker
  let T : U →ₗ[ℝ] V := D.subtype.comp L
  let Q := W.projection D hD
  have hT (x : V) : T (F g₀ x) = D.projection W hD.symm x := by
    let y := D.projectionOnto W hD.symm x
    have hy : Q x + (y : V) = x :=
      Submodule.projection_add_projection_eq_self hD x
    have hQx : F g₀ (Q x) = 0 :=
      Submodule.projection_apply_mem hD x
    have hFx : F g₀ x = F g₀ (y : V) := by
      nth_rw 1 [← hy]
      rw [map_add, hQx, zero_add]
    rw [hFx]
    exact congrArg (fun f : D →ₗ[ℝ] D ↦ (f y : V)) hL
  let A₀ := Q + T.comp F₀
  let A₁ := fun i ↦ T.comp (F₁ i)
  let A : G → V →ₗ[ℝ] V := fun g ↦ A₀ + ∑ i, adjointEntries (E := E) g i • A₁ i
  have hA (g : G) (x : V) : A g x = Q x + T (F g x) := by
    simp only [A, A₀, A₁, F, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_add, map_sum, map_smul]
    abel
  have hA₀ : A g₀ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [hA, hT]
    exact Submodule.projection_add_projection_eq_self hD x
  apply dense_adjugate Γ hDense A₀ A₁ g₀ w S hA₀
  intro g hg hker
  have hle : (LinearMap.ker (F g)).map (A g) ≤ W := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hA, LinearMap.mem_ker.mp hv, map_zero, add_zero]
    exact Submodule.projection_apply_mem hD v
  have heq : (LinearMap.ker (F g)).map (A g) = W := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [← LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective (A g) (LinearMap.ker_eq_bot.mp hker) (LinearMap.ker (F g))),
      hdim g]
    exact (hdim g₀).le
  obtain ⟨v, hv, hvw⟩ := heq.symm ▸ (show w ∈ W from hw)
  exact ⟨v, hΓ g hg hv, hvw⟩

private theorem dense_weight_translates
    (Γ : Subgroup G) (hDense : AdZariskiDense (E := E) Γ)
    (ρ : G →* (V ≃L[ℝ] V))
    (hSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (a : Submodule ℝ (LieOf E G)) (χ : a →ₗ[ℝ] ℝ)
    (S : Submodule ℝ V) (r : G)
    (hΓ : ∀ g ∈ Γ, boundaryTranslate ρ (restrictedWeightSpace a ρ χ) (g * r) ≤ S) :
    ∀ g, boundaryTranslate ρ (restrictedWeightSpace a ρ χ) g ≤ S := by
  classical
  let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (LieOf E G) := Module.finBasis ℝ E
  let Xr (X : a) := adjoint r (X : LieOf E G)
  let F₀ : V →ₗ[ℝ] (a → V) := LinearMap.pi fun X ↦ -(χ X • LinearMap.id)
  let F₁ : (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) → V →ₗ[ℝ] (a → V) :=
    fun i ↦ LinearMap.pi fun X ↦ B.repr (Xr X) i.2 • (lieDerivative ρ (B i.1)).toLinearMap
  let F (g : G) := F₀ + ∑ i, adjointEntries (E := E) g i • F₁ i
  have hAd (g : G) (Y : LieOf E G) : adjoint g Y =
      ∑ i : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
        (adjointEntries (E := E) g i * B.repr Y i.2) • B i.1 := by
    rw [Fintype.sum_prod_type_right]
    calc
      _ = adjoint g (∑ j, B.repr Y j • B j) := by rw [B.sum_repr]
      _ = ∑ j, ∑ i, (adjointEntries (E := E) g (i, j) * B.repr Y j) • B i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul]
        conv_lhs =>
          rw [← B.sum_repr (adjoint g (B j))]
        simp only [Finset.smul_sum, smul_smul]
        apply Finset.sum_congr rfl
        intro i _
        rw [show adjointEntries (E := E) g (i, j) = B.repr (adjoint g (B j)) i from
          LinearMap.toMatrix_apply B B (adjoint g).toLinearMap i j, mul_comm]
  have hF (g : G) (v : V) (X : a) :
      F g v X = lieDerivative ρ (adjoint g (Xr X)) v - χ X • v := by
    rw [hAd g (Xr X)]
    simp only [F, F₀, F₁, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.pi_apply, LinearMap.neg_apply, LinearMap.id_apply, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_smul, sub_eq_add_neg]
    exact add_comm _ _
  have hmem (g : G) (v : V) : v ∈ LinearMap.ker (F g) ↔
      v ∈ boundaryTranslate ρ (restrictedWeightSpace a ρ χ) (g * r) := by
    rw [LinearMap.mem_ker, mem_translate_iff]
    change F g v = 0 ↔ ρ (g * r)⁻¹ v ∈ ⨅ X : a,
      LinearMap.ker ((lieDerivative ρ (X : LieOf E G)).toLinearMap - χ X • LinearMap.id)
    rw [Submodule.mem_iInf]
    simp only [funext_iff, hF, Pi.zero_apply, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    apply forall_congr'
    intro X
    have he : lieDerivative ρ (adjoint g (Xr X)) v =
        ρ (g * r) (lieDerivative ρ (X : LieOf E G) (ρ (g * r)⁻¹ v)) := by
      simp only [Xr, lieDerivative_adjoint ρ hSmooth, mul_inv_rev, rep_mul_apply]
    rw [he]
    have hCancel : ρ (g * r) (ρ (g * r)⁻¹ v) = v := by
      rw [← rep_mul_apply, mul_inv_cancel, map_one]
      rfl
    change _ ↔ lieDerivative ρ (X : LieOf E G) (ρ (g * r)⁻¹ v) = χ X • ρ (g * r)⁻¹ v
    constructor
    · intro h
      apply (ρ (g * r)).injective
      simpa only [map_smul, hCancel] using h
    · intro h
      rw [h, map_smul, hCancel]
  have heq (g : G) : LinearMap.ker (F g) =
      boundaryTranslate ρ (restrictedWeightSpace a ρ χ) (g * r) :=
    Submodule.ext (hmem g)
  have hdim (g : G) : Module.finrank ℝ (LinearMap.ker (F g)) =
      Module.finrank ℝ (restrictedWeightSpace a ρ χ) := by
    rw [heq]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      (ρ (g * r)).toLinearEquiv.injective (restrictedWeightSpace a ρ χ))).symm
  have h := dense_kernel_family Γ hDense F₀ F₁ S (fun g ↦ (hdim g).trans (hdim 1).symm)
    (fun g hg ↦ (heq g).trans_le (hΓ g hg))
  intro g
  have h' : LinearMap.ker (F (g * r⁻¹)) ≤ S := h (g * r⁻¹)
  rwa [heq, inv_mul_cancel_right] at h'

private theorem boundary_support_spans [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    [LieAlgebra.IsSemisimple ℝ (LieOf E G)] {P : Subgroup G}
    [MeasurableSpace (G ⧸ P)] [BorelSpace (G ⧸ P)]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (hDense : AdZariskiDense (E := E) (Subgroup.closure μ.support))
    (ν : Measure (G ⧸ P)) [IsProbabilityMeasure ν] (hStationary : IsStationary μ ν)
    (ρ : G →* (V ≃L[ℝ] V))
    (hSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun g ↦ (ρ g).toContinuousLinearMap))
    (hIrreducible : ∀ W : Submodule ℝ V,
      (∀ g : G, W.map (ρ g).toLinearEquiv.toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤)
    (a : Submodule ℝ (LieOf E G)) (χ : a →ₗ[ℝ] ℝ)
    (hW : restrictedWeightSpace a ρ χ ≠ ⊥) :
    let W := restrictedWeightSpace a ρ χ
    Submodule.span ℝ {v | ∃ r : G, (QuotientGroup.mk r : G ⧸ P) ∈ ν.support ∧
      v ∈ boundaryTranslate ρ W r} = ⊤ := by
  intro W
  letI := smoothGroupTopology (E := E) (G := G)
  let S := Submodule.span ℝ {v | ∃ r : G, (QuotientGroup.mk r : G ⧸ P) ∈ ν.support ∧
    v ∈ boundaryTranslate ρ W r}
  have hforward (k : G) (hk : k ∈ μ.support) : boundaryTranslate ρ S k ≤ S := by
    rw [boundaryTranslate, Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro v ⟨r, hr, hv⟩
    apply Submodule.subset_span
    refine ⟨k * r, ?_, ?_⟩
    · simpa only [MulAction.Quotient.smul_mk, smul_eq_mul] using
        stationary_support_smul μ ν hStationary hk hr
    · rw [translate_mul]
      exact ⟨v, hv, rfl⟩
  have heq (k : G) (hk : k ∈ μ.support) : boundaryTranslate ρ S k = S := by
    apply Submodule.eq_of_le_of_finrank_le (hforward k hk)
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (ρ k).toLinearEquiv.injective S)).le
  have hone : boundaryTranslate ρ S 1 = S := by
    rw [boundaryTranslate, map_one]
    change S.map (LinearMap.id : V →ₗ[ℝ] V) = S
    exact Submodule.map_id S
  have hΓ (k : G) (hk : k ∈ Subgroup.closure μ.support) : boundaryTranslate ρ S k = S := by
    refine Subgroup.closure_induction (p := fun g _ ↦ boundaryTranslate ρ S g = S)
      heq hone ?_ ?_ hk
    · intro x y _ _ hx hy
      rw [translate_mul, hy, hx]
    · intro x _ hx
      have h := translate_mul ρ S x⁻¹ x
      rwa [hx, inv_mul_cancel, hone, eq_comm] at h
  have hν : ν.support.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    have h := ν.measure_compl_support
    rw [hn, compl_empty, measure_univ] at h
    exact one_ne_zero h
  obtain ⟨x, hx⟩ := hν
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective x
  have hr : boundaryTranslate ρ W r ≤ S :=
    fun v hv ↦ Submodule.subset_span ⟨r, hx, hv⟩
  have hAll : ∀ g, boundaryTranslate ρ W g ≤ S :=
    dense_weight_translates _ hDense ρ hSmooth a χ S r (fun g hg ↦ by
      rw [translate_mul, ← hΓ g hg]
      exact Submodule.map_mono hr)
  have hS : S ≠ ⊥ := by
    intro hS
    apply hW
    apply bot_unique
    intro w hw
    have hv : ρ r w ∈ S := Submodule.subset_span ⟨r, hx, ⟨w, hw, rfl⟩⟩
    rw [hS, Submodule.mem_bot] at hv
    rw [Submodule.mem_bot]
    exact (ρ r).injective (by simpa using hv)
  have hInv (g : G) : boundaryTranslate ρ S g ≤ S := by
    rw [boundaryTranslate, Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro v ⟨u, _, hv⟩
    apply hAll (g * u)
    rw [translate_mul]
    exact ⟨v, hv, rfl⟩
  exact (hIrreducible S hInv).resolve_left hS

private theorem iwasawa_parabolic_closed [T2Space G]
    (θ : G ≃* G) (a : Submodule ℝ (LieOf E G)) (H : a) (K A N P : Subgroup G)
    (hIwasawa : IsIwasawa θ a H K A N P) :
    IsClosed (P : Set G) := by
  letI := smoothGroupTopology (E := E) (G := G)
  rcases hIwasawa with ⟨_, _, _, _, _, _, _, _, _, hHomeo, hPar⟩
  let C : Set (K × A × N) :=
    (fun x ↦ (x.1 : G)) ⁻¹' Subgroup.centralizer (A : Set G)
  have hC : IsClosed C :=
    (Set.isClosed_centralizer (A : Set G)).preimage (continuous_subtype_val.comp continuous_fst)
  have hEq : (P : Set G) = (fun x : K × A × N ↦ (x.1 : G) * (x.2.1 : G) * (x.2.2 : G)) '' C := by
    ext g
    constructor
    · intro hg
      obtain ⟨m, u, n, heq⟩ := (hPar g).mp hg
      exact ⟨(⟨m, m.property.1⟩, u, n), m.property.2, heq.symm⟩
    · rintro ⟨⟨k, u, n⟩, hk, rfl⟩
      exact (hPar _).mpr ⟨⟨k, k.property, hk⟩, u, n, rfl⟩
  rw [hEq]
  exact hHomeo.isClosedMap _ hC

private theorem quotientHausdorff [IsTopologicalGroup G] {P : Subgroup G}
    (hP : IsClosed (P : Set G)) : T2Space (G ⧸ P) := by
  have q : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ P) :=
    QuotientGroup.isOpenQuotientMap_mk
  apply t2_iff_isClosed_diagonal.mpr
  apply (q.prodMap q).isQuotientMap.isCoinducing.isClosed_preimage.mp
  convert hP.preimage (continuous_fst.inv.mul continuous_snd) using 1
  ext p
  exact QuotientGroup.eq

set_option maxHeartbeats 1200000 in
private theorem range_le_of_boundary [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G]
    {P : Subgroup G} (hP : IsClosed (P : Set G))
    [MeasurableSpace (G ⧸ P)] [BorelSpace (G ⧸ P)]
    (ν : Measure (G ⧸ P)) [IsProbabilityMeasure ν]
    (ρ : G →* (V ≃L[ℝ] V))
    (hρ : Continuous (fun g ↦ (ρ g).toContinuousLinearMap))
    (W : Submodule ℝ V) (hStable : ∀ p : P, boundaryTranslate ρ W p = W)
    (hSpan : Submodule.span ℝ {v | ∃ r : G, (QuotientGroup.mk r : G ⧸ P) ∈ ν.support ∧
      v ∈ boundaryTranslate ρ W r} = ⊤)
    (u : ℕ → G) (g : G)
    (hBoundary : ∀ f : BoundedContinuousFunction (G ⧸ P) ℝ,
      Tendsto (fun n ↦ ∫ x, f (u n • x) ∂ν) atTop (𝓝 (f (QuotientGroup.mk g))))
    (T : V →L[ℝ] V) (hT : Tendsto (fun n ↦ normalized ρ (u n)) atTop (𝓝 T)) :
    LinearMap.range T.toLinearMap ≤ boundaryTranslate ρ W g := by
  classical
  letI := quotientHausdorff hP
  have q : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ P) :=
    QuotientGroup.isOpenQuotientMap_mk
  let C : Set ((G ⧸ P) × V) := {z | ∃ r : G, QuotientGroup.mk r = z.1 ∧
    z.2 ∈ boundaryTranslate ρ W r}
  have hC : IsClosed C := by
    apply (q.prodMap IsOpenQuotientMap.id).isQuotientMap.isCoinducing.isClosed_preimage.mp
    have hContinuous : Continuous (fun z : G × V ↦ ρ z.1⁻¹ z.2) :=
      (hρ.comp continuous_fst.inv).clm_apply continuous_snd
    convert W.closed_of_finiteDimensional.preimage hContinuous using 1
    ext ⟨r, v⟩
    change (∃ r' : G, (QuotientGroup.mk r' : G ⧸ P) = QuotientGroup.mk r ∧
      v ∈ boundaryTranslate ρ W r') ↔ ρ r⁻¹ v ∈ W
    rw [← mem_translate_iff]
    constructor
    · rintro ⟨r', heq, hv⟩
      rwa [translate_eq_of_coset_eq ρ W hStable heq] at hv
    · exact fun hv ↦ ⟨r, rfl, hv⟩
  have hle : Submodule.span ℝ {v | ∃ r : G, (QuotientGroup.mk r : G ⧸ P) ∈ ν.support ∧
      v ∈ boundaryTranslate ρ W r} ≤ (boundaryTranslate ρ W g).comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro v ⟨r, hr, hv⟩
    obtain ⟨w, hw, rfl⟩ := hv
    change T (ρ r w) ∈ boundaryTranslate ρ W g
    by_contra hbad
    have hz : (QuotientGroup.mk g, T (ρ r w)) ∈ Cᶜ := by
      rintro ⟨g', heq, hv'⟩
      exact hbad ((translate_eq_of_coset_eq ρ W hStable heq) ▸ hv')
    obtain ⟨U, hU, D, hD, hUD⟩ := mem_nhds_prod_iff.mp (hC.isOpen_compl.mem_nhds hz)
    obtain ⟨U₀, hU₀U, hU₀, hgU₀⟩ := mem_nhds_iff.mp hU
    obtain ⟨U₁, hU₁g, hU₁, hU₁U₀⟩ := exists_mem_nhds_isClosed_subset (hU₀.mem_nhds hgU₀)
    obtain ⟨f, hf₀, hf₁, hf01⟩ :=
      exists_bounded_zero_one_of_closed hU₁ hU₀.isClosed_compl (disjoint_compl_right_iff_subset.mpr hU₁U₀)
    have hf_g : f (QuotientGroup.mk g) = 0 := hf₀ (mem_of_mem_nhds hU₁g)
    have hEval : Continuous (fun z : (V →L[ℝ] V) × G ↦ z.1 (ρ z.2 w)) :=
      continuous_fst.clm_apply ((hρ.comp continuous_snd).clm_apply continuous_const)
    have hEvalD := hEval.continuousAt.preimage_mem_nhds (x := (T, r)) hD
    obtain ⟨S, hS, R, hR, hSR⟩ := mem_nhds_prod_iff.mp hEvalD
    obtain ⟨R₀, hR₀R, hR₀, hrR₀⟩ := mem_nhds_iff.mp hR
    let B : Set (G ⧸ P) := QuotientGroup.mk '' R₀
    have hB : IsOpen B := q.isOpenMap _ hR₀
    have hBpos : 0 < ν B :=
      (Measure.mem_support_iff_forall _).mp hr B (hB.mem_nhds ⟨r, hrR₀, rfl⟩)
    have hpos : 0 < ν.real B := ENNReal.toReal_pos (ne_of_gt hBpos) (measure_ne_top ν B)
    have hInts : ∀ᶠ n in atTop, ν.real B ≤ ∫ x, f (u n • x) ∂ν := by
      filter_upwards [hT.eventually_mem hS] with n hn
      have hOne (x : G ⧸ P) (hx : x ∈ B) : f (u n • x) = 1 := by
        obtain ⟨r', hr', rfl⟩ := hx
        apply hf₁
        intro hU_mem
        have hz' : (u n • QuotientGroup.mk r', normalized ρ (u n) (ρ r' w)) ∈ C :=
          ⟨u n * r', (MulAction.Quotient.smul_mk P (u n) r').symm, by
            refine ⟨‖(ρ (u n)).toContinuousLinearMap‖⁻¹ • w, W.smul_mem _ hw, ?_⟩
            change ρ (u n * r') (‖(ρ (u n)).toContinuousLinearMap‖⁻¹ • w) =
              normalized ρ (u n) (ρ r' w)
            rw [map_smul, rep_mul_apply]
            rfl⟩
        have hpair : (normalized ρ (u n), r') ∈ S ×ˢ R := ⟨hn, hR₀R hr'⟩
        have hvD : normalized ρ (u n) (ρ r' w) ∈ D := hSR hpair
        exact (hUD ⟨hU₀U hU_mem, hvD⟩) hz'
      have hInt : Integrable (fun x ↦ f (u n • x)) ν :=
        (f.compContinuous ⟨(fun x : G ⧸ P ↦ u n • x),
          (continuous_smul : Continuous (fun p : G × (G ⧸ P) ↦ p.1 • p.2)).comp
            (continuous_const.prodMk continuous_id)⟩).integrable ν
      have hInd : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) ν :=
        (integrable_const (1 : ℝ)).indicator hB.measurableSet
      have hcmp := integral_mono hInd hInt (fun x ↦ by
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx, hOne x hx]
        · rw [indicator_of_notMem hx]
          exact (hf01 _).1)
      rw [integral_indicator hB.measurableSet, integral_const,
        measureReal_restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul, mul_one] at hcmp
      exact hcmp
    have hlim := hBoundary f
    rw [hf_g] at hlim
    exact (not_lt_of_ge (ge_of_tendsto hlim hInts)) hpos
  rw [hSpan] at hle
  rintro _ ⟨v, rfl⟩
  exact hle (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V))

end

end OMA.S_mo_65695

open Filter MeasureTheory Set Topology OMA.S_mo_65695
open scoped ContDiff Manifold

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_65695.main := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ θ a H K A N P hIwasawa _
    _ _ μ _ _ hDense ν _ hStationary ξ _ hBoundary _ _ ρ hSmooth hIrreducible
    χ hHighest hStable
  letI := smoothGroupTopology E (G := G)
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI := ChartedSpace.locallyCompactSpace E G
  let W := restrictedWeightSpace a ρ χ
  obtain ⟨C, hK⟩ := iwasawa_k_distortion θ a H K A N P hIwasawa ρ hSmooth hIrreducible
  have hLie (X Y : LieOf E G) (v : V) :
      lieDerivative ρ ⁅X, Y⁆ v =
        lieDerivative ρ X (lieDerivative ρ Y v) - lieDerivative ρ Y (lieDerivative ρ X v) :=
    congrArg (fun f : V →L[ℝ] V ↦ f v) (lieDerivative_lie ρ hSmooth X Y)
  have hFactor := iwasawa_scalar_factors θ a H K A N P hIwasawa ρ hSmooth hLie χ hHighest
  have hSpan := boundary_support_spans μ hDense ν hStationary ρ hSmooth hIrreducible a χ hHighest.1
  have hP := iwasawa_parabolic_closed θ a H K A N P hIwasawa
  filter_upwards [hBoundary] with path hPath
  intro s T hs hT g hg
  have hSubseq (f : BoundedContinuousFunction (G ⧸ P) ℝ) :
      Tendsto (fun j ↦ ∫ x, f (walkProduct path (s j) • x) ∂ν)
        atTop (𝓝 (f (QuotientGroup.mk g))) := by
    rw [hg]
    exact (hPath f).comp hs.tendsto_atTop
  have hle := range_le_of_boundary hP ν ρ hSmooth.continuous W hStable hSpan
    (fun j ↦ walkProduct path (s j)) g hSubseq T hT
  apply Submodule.eq_of_le_of_finrank_le hle
  calc
    Module.finrank ℝ (boundaryTranslate ρ W g) = Module.finrank ℝ W :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
        (ρ g).toLinearEquiv.injective W).symm
    _ ≤ Module.finrank ℝ (LinearMap.range T.toLinearMap) :=
      rank_from_scalar_factors ρ W K hFactor C hK hSpan _ T hT
