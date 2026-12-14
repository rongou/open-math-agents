import OMAStatements.S_mo_257499

/-
Crux. For every finite-dimensional real normed model E and every Hausdorff,
second-countable smooth manifold M modeled on E, for every smooth flat
torsion-free covariant derivative cov on TM and every p : M, there exist an
open set U containing p, a map D : M → E and a family of continuous linear
equivalences A x : T_x M ≃L E for all x : M. At every x ∈ U, D has manifold
derivative A x. For each x ∈ U, write
e for the tangent bundle trivialization centered at x. The map
y ↦ A y ∘ e.symmL y from M to L(E,E) has a manifold derivative B at x
such that for every u : T_x M and z : E,
B u z = A x (cov (extend E (e.symmL x z)) x u).
-/

namespace OMA.Mo257499

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology RightActions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

open OMA.S_mo_257499

private noncomputable abbrev tangentTriv (x : M) :=
  trivializationAt E (TangentSpace (𝓘(ℝ, E)) : M → Type _) x

private def ParallelCoframe (cov : AffineConnection E M)
    (A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E) : Prop :=
  ∀ x : M, ∃ B : TangentSpace (𝓘(ℝ, E)) x →L[ℝ] E →L[ℝ] E,
    HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ (A y).toContinuousLinearMap.comp ((tangentTriv (E := E) x).symmL ℝ y)) x B ∧
    ∀ u : TangentSpace (𝓘(ℝ, E)) x, ∀ z : E,
      B u z = A x (cov (FiberBundle.extend E ((tangentTriv (E := E) x).symmL ℝ x z)) x u)

private theorem coframe_primitive_on_convex [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) (ho : IsOpen s)
    {A : E → E →L[ℝ] E} {B : E → E →L[ℝ] E →L[ℝ] E}
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hB : ∀ x ∈ s, HasFDerivAt A (B x) x)
    (hA : ∀ x ∈ s, ∀ u z, B x u z = A x (Γ x u z))
    (hΓ : ∀ x ∈ s, ∀ u z, Γ x u z = Γ x z u) :
    ∃ D : E → E, ∀ x ∈ s, HasFDerivAt D (A x) x := by
  apply hs.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
  · exact fun x hx ↦ (hB x hx).differentiableAt.differentiableWithinAt
  · intro x hx u z
    rw [(hB x hx).fderiv, hA x hx, hA x hx, hΓ x hx u z]

private def ParallelCoframeOn (cov : AffineConnection E M)
    (A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E) (s : Set M) : Prop :=
  ∀ x ∈ s, ∃ B : TangentSpace (𝓘(ℝ, E)) x →L[ℝ] E →L[ℝ] E,
    HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ (A y).toContinuousLinearMap.comp ((tangentTriv (E := E) x).symmL ℝ y)) x B ∧
    ∀ u : TangentSpace (𝓘(ℝ, E)) x, ∀ z : E,
      B u z = A x (cov (FiberBundle.extend E ((tangentTriv (E := E) x).symmL ℝ x z)) x u)

private theorem eventually_constant_of_hasMFDerivAt_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {s : Set M} (hs : IsOpen s)
    (hf : ∀ y ∈ s, HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, F)) f y 0) {x : M} (hx : x ∈ s) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  let e := chartAt E x
  have hxe : x ∈ e.source := mem_chart_source E x
  have hxt : e x ∈ e.target := e.map_source hxe
  have hnhds : e.target ∩ e.symm ⁻¹' s ∈ 𝓝 (e x) := by
    refine inter_mem (e.open_target.mem_nhds hxt) ?_
    apply (e.symm.continuousAt hxt).eventually
    simpa only [e.left_inv hxe] using (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hderiv (z : E) (hz : z ∈ Metric.ball (e x) r) :
      HasFDerivAt (fun z ↦ f (e.symm z)) (0 : E →L[ℝ] F) z := by
    have hdz := hf (e.symm z) (hball hz).2
    have he : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) e.symm z :=
      mdifferentiableAt_atlas_symm (ChartedSpace.chart_mem_atlas x) (hball hz).1
    have hcomp := hdz.comp z he.hasMFDerivAt
    rw [ContinuousLinearMap.zero_comp] at hcomp
    exact hcomp.hasFDerivAt
  have hcenter : e x ∈ Metric.ball (e x) r := Metric.mem_ball_self hr
  have hconst (z : E) (hz : z ∈ Metric.ball (e x) r) :
      f (e.symm z) = f (e.symm (e x)) := by
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (convex_ball (e x) r).isPreconnected
      (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hderiv u hu).fderiv) hz hcenter
  filter_upwards [e.open_source.mem_nhds hxe,
    (e.continuousAt hxe).eventually (Metric.isOpen_ball.mem_nhds hcenter)] with y hy hy'
  simpa only [e.left_inv hy, e.left_inv hxe] using hconst (e y) hy'


private theorem coframe_change_deriv_zero [CompleteSpace E] (cov : AffineConnection E M)
    {A₁ A₂ : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E}
    {s₁ s₂ : Set M} (hA₁ : ParallelCoframeOn cov A₁ s₁) (hA₂ : ParallelCoframeOn cov A₂ s₂)
    {x : M} (hx₁ : x ∈ s₁) (hx₂ : x ∈ s₂) :
    HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ ((A₂ y).symm.trans (A₁ y)).toContinuousLinearMap) x 0 := by
  let e := tangentTriv (E := E) x
  let H (A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E) (y : M) :=
    (A y).toContinuousLinearMap.comp (e.symmL ℝ y)
  let C (A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E) (y : M) (hy : y ∈ e.baseSet) :=
    (e.continuousLinearEquivAt ℝ y hy).symm.trans (A y)
  have hC (A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E) (y : M) (hy : y ∈ e.baseSet) :
      (C A y hy).toContinuousLinearMap = H A y := by
    ext z
    simp [C, H, e.symm_continuousLinearEquivAt_eq hy]
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let K : (E →L[ℝ] E)ˣ := (C A₂ x hx).toUnit
  have hK : (K : E →L[ℝ] E) = H A₂ x := hC A₂ x hx
  have hKinv : (↑K⁻¹ : E →L[ℝ] E) = (C A₂ x hx).symm := rfl
  have hKinv_apply (v : E) :
      (↑K⁻¹ : E →L[ℝ] E) v = e.continuousLinearMapAt ℝ x ((A₂ x).symm v) := by
    rw [hKinv]
    simp [C, e.coe_continuousLinearEquivAt_eq hx]
  obtain ⟨B₁, hB₁, hB₁val⟩ := hA₁ x hx₁
  obtain ⟨B₂, hB₂, hB₂val⟩ := hA₂ x hx₂
  change HasMFDerivAt _ _ (H A₁) x B₁ at hB₁
  change HasMFDerivAt _ _ (H A₂) x B₂ at hB₂
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) K)
  rw [hK] at hd
  have hd' := hd.hasMFDerivAt.comp x hB₂
  have hp := hB₁.mul' hd'
  have hlocal :
      (fun y ↦ ((A₂ y).symm.trans (A₁ y)).toContinuousLinearMap) =ᶠ[𝓝 x]
          (H A₁ * (Ring.inverse ∘ H A₂)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [Pi.mul_apply]
    change ((A₂ y).symm.trans (A₁ y)).toContinuousLinearMap =
      H A₁ y * Ring.inverse (H A₂ y)
    rw [← hC A₂ y hy, ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
    ext z
    simp [H, C, e.coe_continuousLinearEquivAt_eq hy]
    change (A₂ y).symm z = e.symmL ℝ y (e.continuousLinearMapAt ℝ y ((A₂ y).symm z))
    exact (e.symmL_continuousLinearMapAt hy _).symm
  have hKi : Ring.inverse (H A₂ x) = ↑K⁻¹ := by rw [← hK, Ring.inverse_unit]
  have hzero :
      H A₁ x • ((-(ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) ↑K⁻¹ ↑K⁻¹)).comp B₂) +
        MulOpposite.op ((Ring.inverse ∘ H A₂) x) • B₁ = 0 := by
    ext u z
    change (H A₁ x) (-((↑K⁻¹ : E →L[ℝ] E) (B₂ u ((↑K⁻¹ : E →L[ℝ] E) z)))) +
      B₁ u (Ring.inverse (H A₂ x) z) = 0
    rw [hKi, map_neg, hB₁val, hB₂val, hKinv_apply, hKinv_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change -(A₁ x (e.symmL ℝ x (e.continuousLinearMapAt ℝ x _))) + _ = 0
    rw [e.symmL_continuousLinearMapAt hx, neg_add_cancel]
  exact (hzero ▸ hp).congr_of_eventuallyEq hlocal


private theorem exists_locally_constant_bundle_section
    {M F : Type*} [TopologicalSpace M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] [TopologicalSpace F] [DiscreteTopology F]
    (Z : FiberBundleCore M M F) (hindex : Z.indexAt = id) (x₀ : M) (v₀ : F) :
    ∃ k : M → F, ∀ x : M, ∀ᶠ y in 𝓝 x, Z.coordChange y x y (k y) = k x := by
  have hcov : IsCoveringMap Z.proj :=
    IsCoveringMap.mk Z.proj (fun _ : M ↦ F) (fun x ↦ Z.localTriv (Z.indexAt x)) Z.mem_baseSet_at
  obtain ⟨S, ⟨_, hS⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (.id M) x₀ (⟨x₀, v₀⟩ : Z.TotalSpace) rfl
  have hproj (y : M) : Z.proj (S y) = y := congrFun hS y
  let k : M → F := fun y ↦ (S y).snd
  refine ⟨k, fun x ↦ ?_⟩
  have hx : x ∈ Z.baseSet x := by simpa [hindex] using Z.mem_baseSet_at x
  have hmem : S x ∈ (Z.localTriv x).source := by
    change Z.proj (S x) ∈ Z.baseSet x
    rwa [hproj]
  have hcont : ContinuousAt (fun y ↦ ((Z.localTriv x) (S y)).2) x :=
    ((Z.localTriv x).continuousAt hmem |>.comp S.continuous.continuousAt).snd
  have hlocal : ∀ᶠ y in 𝓝 x, ((Z.localTriv x) (S y)).2 = ((Z.localTriv x) (S x)).2 :=
    hcont.eventually (isOpen_discrete {((Z.localTriv x) (S x)).2} |>.mem_nhds (mem_singleton _))
  filter_upwards [hlocal] with y hy
  change Z.coordChange (Z.indexAt (Z.proj (S y))) x (Z.proj (S y)) (k y) =
    Z.coordChange (Z.indexAt (Z.proj (S x))) x (Z.proj (S x)) (k x) at hy
  rw [hproj, hproj, hindex, id_eq, id_eq, Z.coordChange_self x x hx] at hy
  exact hy


private structure LocalDevelopment (cov : AffineConnection E M) where
  domain : Set M
  isOpen_domain : IsOpen domain
  map : M → E
  coframe : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E
  hasDerivative : ∀ x ∈ domain, HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) map x
    (coframe x).toContinuousLinearMap
  isParallel : ParallelCoframeOn cov coframe domain

private abbrev AffineCoefficients (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E ≃L[ℝ] E) × E

private noncomputable def changeCoefficients {cov : AffineConnection E M}
    (a b : LocalDevelopment cov) (x : M) (k : AffineCoefficients E) :
    AffineCoefficients E :=
  let L := ((b.coframe x).symm.trans (a.coframe x)).trans k.1
  ⟨L, k.1 (a.map x) + k.2 - L (b.map x)⟩

private theorem changeCoefficients_self {cov : AffineConnection E M}
    (a : LocalDevelopment cov) (x : M) (k : AffineCoefficients E) :
    changeCoefficients a a x k = k := by
  apply Prod.ext
  · ext v
    simp [changeCoefficients]
  · simp [changeCoefficients]

private theorem changeCoefficients_comp {cov : AffineConnection E M}
    (a b c : LocalDevelopment cov) (x : M) (k : AffineCoefficients E) :
    changeCoefficients b c x (changeCoefficients a b x k) = changeCoefficients a c x k := by
  apply Prod.ext
  · ext v
    simp [changeCoefficients]
  · simp [changeCoefficients]

private theorem eventually_changeCoefficients [CompleteSpace E] {cov : AffineConnection E M}
    (a b : LocalDevelopment cov) (x : M) (hx : x ∈ a.domain ∩ b.domain)
    (k : AffineCoefficients E) :
    ∀ᶠ y in 𝓝 x, changeCoefficients a b y k = changeCoefficients a b x k := by
  let s := a.domain ∩ b.domain
  let L (y : M) := (b.coframe y).symm.trans (a.coframe y)
  have hL (y : M) (hy : y ∈ s) :
      ∀ᶠ z in 𝓝 y, L z = L y := by
    refine (eventually_constant_of_hasMFDerivAt_zero (a.isOpen_domain.inter b.isOpen_domain)
      (fun u hu ↦ coframe_change_deriv_zero cov a.isParallel b.isParallel hu.1 hu.2) hy).mono ?_
    intro z hz
    exact DFunLike.ext _ _ (fun v ↦ DFunLike.congr_fun hz v)
  let f (y : M) := a.map y - L y (b.map y)
  have hf (y : M) (hy : y ∈ s) :
      HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) f y 0 := by
    have hv := (a.hasDerivative y hy.1).sub
      ((L y).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp y (b.hasDerivative y hy.2))
    have hd : (a.coframe y).toContinuousLinearMap -
        (L y).toContinuousLinearMap.comp (b.coframe y).toContinuousLinearMap = 0 := by
      ext z
      simp [L]
    change HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) _ y
      ((a.coframe y).toContinuousLinearMap - (L y).toContinuousLinearMap.comp
        (b.coframe y).toContinuousLinearMap) at hv
    rw [hd] at hv
    refine hv.congr_of_eventuallyEq ?_
    filter_upwards [hL y hy] with z hz
    simp [f, hz]
  have hconst := eventually_constant_of_hasMFDerivAt_zero
    (a.isOpen_domain.inter b.isOpen_domain) hf hx
  filter_upwards [hL x hx, hconst] with y hy hy'
  apply Prod.ext
  · change (L y).trans k.1 = (L x).trans k.1
    rw [hy]
  · change k.1 (a.map y) + k.2 - k.1 (L y (b.map y)) =
      k.1 (a.map x) + k.2 - k.1 (L x (b.map x))
    have he := congrArg k.1 hy'
    simp only [f, map_sub] at he
    rw [add_sub_right_comm, add_sub_right_comm, he]

private theorem globalize_developments [CompleteSpace E] [SimplyConnectedSpace M]
    {cov : AffineConnection E M} (l : M → LocalDevelopment cov) (hl : ∀ x, x ∈ (l x).domain) :
    ∃ (D : M → E) (A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E),
      (∀ x, HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) D x (A x).toContinuousLinearMap) ∧
      ParallelCoframeOn cov A univ := by
  let G := AffineCoefficients E
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  letI : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let Z : FiberBundleCore M M G :=
    { baseSet := fun x ↦ (l x).domain
      isOpen_baseSet := fun x ↦ (l x).isOpen_domain
      indexAt := id
      mem_baseSet_at := hl
      coordChange := fun i j ↦ changeCoefficients (l i) (l j)
      coordChange_self := fun i x _ k ↦ changeCoefficients_self (l i) x k
      coordChange_comp := fun i j z x _ k ↦ changeCoefficients_comp (l i) (l j) (l z) x k
      continuousOn_coordChange := by
        intro i j p hp
        refine ContinuousAt.continuousWithinAt ?_
        have hq : ∀ᶠ q : M × G in 𝓝 p, q.2 = p.2 :=
          continuous_snd.continuousAt.eventually (isOpen_discrete {p.2} |>.mem_nhds (mem_singleton _))
        have hloc := continuous_fst.continuousAt.eventually
          (eventually_changeCoefficients (l i) (l j) p.1 hp.1 p.2)
        exact continuousAt_const.congr (by
          filter_upwards [hq, hloc] with q hq hloc
          simpa only [hq] using hloc.symm) }
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨k, hk⟩ := exists_locally_constant_bundle_section Z rfl x₀
    (⟨ContinuousLinearEquiv.refl ℝ E, 0⟩ : G)
  let D (y : M) := (k y).1 ((l y).map y) + (k y).2
  let A (y : M) := ((l y).coframe y).trans (k y).1
  have hloc (x : M) : ∀ᶠ y in 𝓝 x, changeCoefficients (l y) (l x) y (k y) = k x := hk x
  refine ⟨D, A, ?_, ?_⟩
  · intro x
    have hd := ((k x).1.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp x
      ((l x).hasDerivative x (hl x))).add
      (hasMFDerivAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (k x).2 x)
    change HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E))
      (fun y ↦ (k x).1 ((l x).map y) + (k x).2) x
      (((k x).1.toContinuousLinearMap.comp ((l x).coframe x).toContinuousLinearMap) +
        (0 : TangentSpace (𝓘(ℝ, E)) x →L[ℝ] E)) at hd
    rw [add_zero] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hloc x] with y hy
    have hlin := congrArg Prod.fst hy
    have htr := congrArg Prod.snd hy
    change (k y).1 ((l y).map y) + (k y).2 = (k x).1 ((l x).map y) + (k x).2
    rw [← hlin, ← htr]
    simp [changeCoefficients]
  · intro x _
    obtain ⟨B, hB, hBval⟩ := (l x).isParallel x (hl x)
    let P : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
      ContinuousLinearMap.compL ℝ E E E (k x).1.toContinuousLinearMap
    have hd := P.hasFDerivAt.hasMFDerivAt.comp x hB
    refine ⟨P.comp B, hd.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [hloc x] with y hy
      have hlin := congrArg Prod.fst hy
      ext z
      change (k y).1 ((l y).coframe y ((tangentTriv (E := E) x).symmL ℝ y z)) =
        (k x).1 ((l x).coframe y ((tangentTriv (E := E) x).symmL ℝ y z))
      rw [← hlin]
      simp [changeCoefficients]
    · intro u z
      simp [A, P, hBval]

section LocalCoframe

open MeasureTheory
open scoped Interval

private abbrev Section (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (x : M) → TangentSpace (𝓘(ℝ, E)) x

private noncomputable abbrev coordinates (p : M) (σ : Section E M) (x : M) : E :=
  (tangentTriv (E := E) p).continuousLinearMapAt ℝ x (σ x)

private theorem coordinates_mdifferentiable {p x : M}
    (hx : x ∈ (tangentTriv (E := E) p).baseSet) {σ : Section E M}
    (hσ : MDiffAt (T% σ) x) :
    MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (coordinates p σ) x := by
  let e := tangentTriv (E := E) p
  have hd := (e.mdifferentiableAt_section_iff (𝓘(ℝ, E)) σ hx).mp hσ
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  change e.continuousLinearMapAt ℝ y (σ y) = (e (TotalSpace.mk' E y (σ y))).2
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy _

private noncomputable def trivialCov (p : M) (σ : Section E M) (x : M) :
    TangentSpace (𝓘(ℝ, E)) x →L[ℝ] TangentSpace (𝓘(ℝ, E)) x :=
  ((tangentTriv (E := E) p).symmL ℝ x).comp (mvfderiv (𝓘(ℝ, E)) (coordinates p σ) x)

private theorem isCovariantDerivativeOn_trivialCov (p : M) :
    IsCovariantDerivativeOn (I := 𝓘(ℝ, E)) (V := TangentSpace (𝓘(ℝ, E))) E (trivialCov (E := E) p) (tangentTriv (E := E) p).baseSet where
  add := by
    intro σ τ x hσ hτ hx
    have heq : coordinates p (σ + τ) = coordinates p σ + coordinates p τ := by
      ext y
      exact map_add _ _ _
    unfold trivialCov
    rw [heq, mvfderiv_add (coordinates_mdifferentiable hx hσ)
      (coordinates_mdifferentiable hx hτ), ContinuousLinearMap.comp_add]
  leibniz := by
    intro σ g x hσ hg hx
    have heq : coordinates p (g • σ) = g • coordinates p σ := by
      ext y
      exact map_smul _ _ _
    unfold trivialCov
    rw [heq, mvfderiv_smul hg (coordinates_mdifferentiable hx hσ)]
    ext u
    simp [coordinates]
    change (d% g x) u • ((tangentTriv (E := E) p).symmL ℝ x
      ((tangentTriv (E := E) p).continuousLinearMapAt ℝ x (σ x))) = _
    rw [(tangentTriv (E := E) p).symmL_continuousLinearMapAt hx]

private noncomputable def connectionCoefficients [FiniteDimensional ℝ E]
    (cov : AffineConnection E M) (p x : M) : E →L[ℝ] E →L[ℝ] E :=
  let e := tangentTriv (E := E) p
  let L : E →L[ℝ] E →L[ℝ] E := (cov.isCovariantDerivativeOn (s := e.baseSet)).difference
    (isCovariantDerivativeOn_trivialCov p) x
  let P := ((ContinuousLinearMap.compL ℝ E E E)
    (show E →L[ℝ] E from e.continuousLinearMapAt ℝ x)).comp
    ((ContinuousLinearMap.compL ℝ E E E).flip (show E →L[ℝ] E from e.symmL ℝ x))
  (P.comp (L.comp (show E →L[ℝ] E from e.symmL ℝ x))).flip

private theorem connectionCoefficients_apply [FiniteDimensional ℝ E]
    (cov : AffineConnection E M) {p x : M} {σ : Section E M}
    (hx : x ∈ (tangentTriv (E := E) p).baseSet) (hσ : MDiffAt (T% σ) x)
    (u : TangentSpace (𝓘(ℝ, E)) x) :
    (tangentTriv (E := E) p).continuousLinearMapAt ℝ x (cov σ x u) =
      mvfderiv (𝓘(ℝ, E)) (coordinates p σ) x u +
        connectionCoefficients cov p x ((tangentTriv (E := E) p).continuousLinearMapAt ℝ x u)
          (coordinates p σ x) := by
  let e := tangentTriv (E := E) p
  change e.continuousLinearMapAt ℝ x (cov σ x u) =
    mvfderiv (𝓘(ℝ, E)) (coordinates p σ) x u +
      e.continuousLinearMapAt ℝ x
        ((IsCovariantDerivativeOn.difference (cov.isCovariantDerivativeOn (s := e.baseSet))
          (isCovariantDerivativeOn_trivialCov p) x
          (e.symmL ℝ x (e.continuousLinearMapAt ℝ x (σ x))))
          (e.symmL ℝ x (e.continuousLinearMapAt ℝ x u)))
  rw [e.symmL_continuousLinearMapAt hx, e.symmL_continuousLinearMapAt hx,
    IsCovariantDerivativeOn.difference_apply _ _ hx hσ]
  rw [sub_apply, map_sub]
  unfold trivialCov
  rw [ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL hx]
  abel


private noncomputable abbrev coordinateField (p : M) (v : E) : Section E M :=
  fun y ↦ (tangentTriv p).symmL ℝ y v

private theorem coordinateField_smooth {p x : M} (hx : x ∈ (tangentTriv (E := E) p).baseSet)
    (v : E) : CMDiffAt ∞ (T% (coordinateField p v)) x := by
  let e := tangentTriv (E := E) p
  apply (e.contMDiffAt_section_iff hx).mpr
  refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  change (e (TotalSpace.mk' E y (e.symmL ℝ y v))).2 = v
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy, e.continuousLinearMapAt_symmL hy]

private theorem cov_smoothAt [FiniteDimensional ℝ E] [T2Space M]
    (cov : AffineConnection E M) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {s : Set M} (hs : IsOpen s) {x : M} (hx : x ∈ s) {σ : Section E M}
    (hσ : ∀ y ∈ s, CMDiffAt ∞ (T% σ) y) :
    ContMDiffAt (𝓘(ℝ, E)) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov σ y)) x := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp
    (hs.mem_nhds hx)
  let τ : Section E M := fun y ↦ f y • σ y
  have hτ : CMDiff ∞ (T% τ) := by
    intro y
    by_cases hy : y ∈ tsupport f
    · exact f.contMDiffAt.smul_section (hσ y (hf hy))
    · apply (contMDiffAt_zeroSection (IB := 𝓘(ℝ, E)) (F := E) (E := TangentSpace (𝓘(ℝ, E))) (x := y)).congr_of_eventuallyEq
      filter_upwards [(@isClosed_closure _ _ (Function.support (f : M → ℝ))).isOpen_compl.mem_nhds hy] with z hz
      have hz0 : f z = 0 := notMem_support.mp (fun hz' ↦ hz (subset_closure hz'))
      simp [τ, hz0, zeroSection]
  have hcov := (CovariantDerivative.ContMDiffCovariantDerivative.contMDiff (cov := cov)
    (k := ∞)).contMDiff (σ := τ) (by simpa using hτ.contMDiffOn)
  have hg := hcov.contMDiffAt (x := x) univ_mem
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [eventually_eventually_nhds.mpr f.eventuallyEq_one, hs.mem_nhds hx] with y hy hys
  congr 1
  exact cov.isCovariantDerivativeOn.congr_of_eventuallyEq
    ((hσ y hys).mdifferentiableAt (by simp)) (hτ.contMDiffAt.mdifferentiableAt (by simp))
    univ_mem (hy.mono fun z hz ↦ by simp [τ, hz])

private theorem connectionCoefficients_coordinateField [FiniteDimensional ℝ E]
    (cov : AffineConnection E M) {p x : M}
    (hx : x ∈ (tangentTriv (E := E) p).baseSet) (u v : E) :
    connectionCoefficients cov p x u v =
      coordinates p (fun y ↦ cov (coordinateField p v) y (coordinateField p u y)) x := by
  let e := tangentTriv (E := E) p
  have ho : coordinates p (coordinateField p v) =ᶠ[𝓝 x] fun _ ↦ v := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact e.continuousLinearMapAt_symmL hy v
  have hzero : mvfderiv (𝓘(ℝ, E)) (coordinates p (coordinateField p v)) x = 0 := by
    rw [mvfderiv, ho.mfderiv_eq]
    exact mfderiv_const
  have h := connectionCoefficients_apply cov hx
    ((coordinateField_smooth hx v).mdifferentiableAt (by simp)) (coordinateField p u x)
  rw [hzero, zero_apply, zero_add, ho.eq_of_nhds] at h
  rw [show e.continuousLinearMapAt ℝ x (coordinateField p u x) = u from
    e.continuousLinearMapAt_symmL hx u] at h
  exact h.symm

private theorem coordinateFields_bracket [CompleteSpace E] {p x : M}
    (hx : x ∈ (tangentTriv (E := E) p).baseSet) (u v : E) :
    VectorField.mlieBracket (𝓘(ℝ, E)) (coordinateField p u) (coordinateField p v) x = 0 := by
  let e := tangentTriv (E := E) p
  let f := extChartAt (𝓘(ℝ, E)) p
  have hn : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  let : IsManifold (𝓘(ℝ, E)) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) hn
  let V (a : E) (y : E) : TangentSpace (𝓘(ℝ, E)) y := a
  have hV (a : E) : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (T% (V a)) (f x) := by
    refine (coordinateField_smooth (p := f x) (x := f x)
      (FiberBundle.mem_baseSet_trivializationAt' _) a).congr_of_eventuallyEq ?_
    filter_upwards with y
    have hh : coordinateField (f x) a y = V a y := by
      change (trivializationAt E (TangentSpace (𝓘(ℝ, E))) (f x)).symmL ℝ y a = a
      rw [TangentBundle.symmL_model_space]
      rfl
    rw [hh]
  have hpull (a : E) : coordinateField p a =ᶠ[𝓝 x]
      VectorField.mpullback (𝓘(ℝ, E)) (𝓘(ℝ, E)) f (V a) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    have hy' : y ∈ (chartAt E p).source := hy
    change e.symmL ℝ y a = (mfderiv% f y).inverse a
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy']
    change e.symmL ℝ y a = (e.continuousLinearMapAt ℝ y).inverse a
    rw [← e.coe_continuousLinearEquivAt_eq' hy, ContinuousLinearMap.inverse_equiv]
    exact congrFun (e.symm_continuousLinearEquivAt_eq hy).symm a
  rw [(hpull u).mlieBracket_vectorField_eq (hpull v),
    ← VectorField.mpullback_mlieBracket (n := ∞) (I' := 𝓘(ℝ, E))
      ((hV u).mdifferentiableAt (by simp)) ((hV v).mdifferentiableAt (by simp))
      (contMDiffAt_extChartAt' hx : CMDiffAt ∞ f x) hn]
  rw [VectorField.mpullback, ← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ]
  simp [VectorField.lieBracket]
  exact map_zero _

private theorem connectionCoefficients_symmetric [FiniteDimensional ℝ E]
    (cov : AffineConnection E M) (hT : cov.torsion = 0) {p x : M}
    (hx : x ∈ (tangentTriv (E := E) p).baseSet) (u v : E) :
    connectionCoefficients cov p x u v = connectionCoefficients cov p x v u := by
  have h := cov.torsion_apply ((coordinateField_smooth hx u).mdifferentiableAt (by simp))
    ((coordinateField_smooth hx v).mdifferentiableAt (by simp))
  rw [hT, coordinateFields_bracket hx u v, sub_zero] at h
  change (0 : TangentSpace (𝓘(ℝ, E)) x) = _ at h
  rw [connectionCoefficients_coordinateField cov hx, connectionCoefficients_coordinateField cov hx]
  apply congrArg ((tangentTriv (E := E) p).continuousLinearMapAt ℝ x)
  exact sub_eq_zero.mp h.symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem connectionCoefficients_smooth [FiniteDimensional ℝ E] [T2Space M]
    (cov : AffineConnection E M) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {p x : M} (hx : x ∈ (tangentTriv (E := E) p).baseSet) :
    CMDiffAt ∞ (connectionCoefficients cov p) x := by
  letI : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let e := tangentTriv (E := E) p
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have h (v : E) : CMDiffAt ∞ (fun y ↦ (connectionCoefficients cov p y).flip v) x := by
    have hh := cov_smoothAt cov e.open_baseSet hx (fun y hy ↦ coordinateField_smooth hy v)
    have hxe : x ∈ eh.baseSet := ⟨hx, hx⟩
    have hh' := (eh.contMDiffAt_section_iff hxe).mp hh
    apply hh'.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    ext u
    exact connectionCoefficients_coordinateField cov hy u v
  let b := Module.finBasis ℝ E
  let C (i : Fin (Module.finrank ℝ E)) : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] E) ((b.coord i).toContinuousLinearMap)
  have hh : CMDiffAt ∞ (fun y ↦ ∑ i, C i ((connectionCoefficients cov p y).flip (b i))) x :=
    contMDiffAt_finsetSum (fun i _ ↦ by
      have hCi : ContDiff ℝ ∞ (C i : (E →L[ℝ] E) → E →L[ℝ] E →L[ℝ] E) :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E)
          (F := E →L[ℝ] E →L[ℝ] E) (n := ∞) (C i)
      exact hCi.comp_contMDiffAt (h (b i)))
  have heq : ∀ y : M, (∑ i, C i ((connectionCoefficients cov p y).flip (b i))) =
      (connectionCoefficients cov p y).flip := by
    intro y
    ext v u
    simp only [sum_apply, C, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.flip_apply, smul_apply, b.coord_apply]
    calc
      _ = connectionCoefficients cov p y u (∑ i, (b.repr v i) • b i) := by
        simp only [map_sum, map_smul]
      _ = _ := by rw [b.sum_repr]
  have hflip := hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ (heq y).symm)
  let L : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ (L : (E →L[ℝ] E →L[ℝ] E) → E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] E)
      (F := E →L[ℝ] E →L[ℝ] E) (n := ∞) L
  have hfun : L ∘ (fun y ↦ (connectionCoefficients cov p y).flip) = connectionCoefficients cov p := by
    funext y
    ext u v
    rfl
  rw [← hfun]
  exact hL.comp_contMDiffAt hflip




private theorem coordinates_cov_coordinateFields_smooth [FiniteDimensional ℝ E] [T2Space M]
    (cov : AffineConnection E M) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {p x : M} (hx : x ∈ (tangentTriv (E := E) p).baseSet) (u v : E) :
    CMDiffAt ∞ (T% (fun y ↦ cov (coordinateField p v) y (coordinateField p u y))) x := by
  let e := tangentTriv (E := E) p
  exact (cov_smoothAt cov e.open_baseSet hx (fun y hy ↦ coordinateField_smooth hy v)).clm_bundle_apply
    (coordinateField_smooth hx u)

set_option synthInstance.maxHeartbeats 100000 in
private theorem coordinate_flat [FiniteDimensional ℝ E] [T2Space M]
    (cov : AffineConnection E M) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hflat : IsFlat cov) {p x : M} (hx : x ∈ (tangentTriv (E := E) p).baseSet)
    {φ : M → E} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hφ : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) φ x
      ((tangentTriv (E := E) p).continuousLinearMapAt ℝ x))
    (hΓ : DifferentiableAt ℝ Γ (φ x))
    (hΓeq : (fun y ↦ Γ (φ y)) =ᶠ[𝓝 x] connectionCoefficients cov p) (u v : E) :
    fderiv ℝ Γ (φ x) u v + Γ (φ x) u * Γ (φ x) v =
      fderiv ℝ Γ (φ x) v u + Γ (φ x) v * Γ (φ x) u := by
  let e := tangentTriv (E := E) p
  let X := coordinateField (E := E) p
  let S (v w : E) : Section E M := fun y ↦ cov (X w) y (X v y)
  have hS (v w : E) : MDiffAt (T% (S v w)) x :=
    (coordinates_cov_coordinateFields_smooth cov hx v w).mdifferentiableAt (by simp)
  have hmap (a : E) : e.continuousLinearMapAt ℝ x (X a x) = a :=
    e.continuousLinearMapAt_symmL hx a
  have hcoeff (a b : E) :
      coordinates p (S a b) =ᶠ[𝓝 x] fun y ↦ Γ (φ y) a b := by
    filter_upwards [e.open_baseSet.mem_nhds hx, hΓeq] with y hy hΓy
    rw [hΓy]
    exact (connectionCoefficients_coordinateField cov hy a b).symm
  have hd (a b c : E) :
      mvfderiv (𝓘(ℝ, E)) (coordinates p (S b c)) x (X a x) =
        fderiv ℝ Γ (φ x) a b c := by
    let L : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
      (ContinuousLinearMap.apply ℝ E c).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) b)
    have hG : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) Γ (φ x)
        (fderiv ℝ Γ (φ x)) := hΓ.hasFDerivAt.hasMFDerivAt
    have hL : HasMFDerivAt (𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) (𝓘(ℝ, E)) L (Γ (φ x)) L :=
      L.hasFDerivAt.hasMFDerivAt
    have h := hL.comp x (hG.comp x hφ)
    have h' := h.congr_of_eventuallyEq (hcoeff b c)
    rw [mvfderiv, h'.mfderiv]
    change L (fderiv ℝ Γ (φ x) (e.continuousLinearMapAt ℝ x (X a x))) = _
    rw [hmap]
    rfl
  have heq (a b c : E) :
      e.continuousLinearMapAt ℝ x (cov (S b c) x (X a x)) =
        fderiv ℝ Γ (φ x) a b c + (Γ (φ x) a * Γ (φ x) b) c := by
    have h := connectionCoefficients_apply cov hx (hS b c) (X a x)
    rw [hd a b c] at h
    change _ = _ + connectionCoefficients cov p x (e.continuousLinearMapAt ℝ x (X a x)) _ at h
    rw [hmap, (hcoeff b c).eq_of_nhds, ← hΓeq.eq_of_nhds] at h
    exact h
  ext w
  have hh := hflat (X u) (X v) (X w) x (coordinateField_smooth hx u)
    (coordinateField_smooth hx v) (coordinateField_smooth hx w)
  rw [coordinateFields_bracket hx u v, map_zero] at hh
  have h' := congrArg (e.continuousLinearMapAt ℝ x) (sub_eq_zero.mp hh)
  change e.continuousLinearMapAt ℝ x (cov (S v w) x (X u x)) =
    e.continuousLinearMapAt ℝ x (cov (S u w) x (X v x)) at h'
  rw [heq, heq] at h'
  exact h'



set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem exists_chart_coefficients [FiniteDimensional ℝ E] [T2Space M]
    (cov : AffineConnection E M) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (p : M) :
    let e := extChartAt (𝓘(ℝ, E)) p
    ∃ (Γ : E → E →L[ℝ] E →L[ℝ] E) (s : Set E), ContDiff ℝ 1 Γ ∧ IsOpen s ∧
      0 ∈ s ∧ ∀ z ∈ s, z + e p ∈ e.target ∧
        Γ z = connectionCoefficients cov p (e.symm (z + e p)) := by
  let e := extChartAt (𝓘(ℝ, E)) p
  let S : Set E := (fun z ↦ z + e p) ⁻¹' e.target
  let G : E → E →L[ℝ] E →L[ℝ] E := fun z ↦ connectionCoefficients cov p (e.symm (z + e p))
  have hS : IsOpen S := (isOpen_extChartAt_target p).preimage (continuous_id.add continuous_const)
  have h0 : (0 : E) ∈ S := by
    change (0 : E) + e p ∈ e.target
    simpa only [zero_add] using mem_extChartAt_target (I := 𝓘(ℝ, E)) p
  have hG (z : E) (hz : z ∈ S) : ContDiffAt ℝ ∞ G z := by
    have ht : z + e p ∈ e.target := hz
    have hq : e.symm (z + e p) ∈ (tangentTriv (E := E) p).baseSet := by
      change e.symm (z + e p) ∈ (chartAt E p).source
      rw [← extChartAt_source (I := 𝓘(ℝ, E))]
      exact e.map_target ht
    have he := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ht)
    have hshift : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fun z ↦ z + e p) z :=
      (contDiffAt_id.add contDiffAt_const).contMDiffAt
    exact ((connectionCoefficients_smooth cov hq).comp z (he.comp z hshift)).contDiffAt
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (0 : E)).mem_iff.mp
    (hS.mem_nhds h0)
  letI : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  letI : IsBoundedSMul ℝ (E →L[ℝ] E →L[ℝ] E) := NormedSpace.toIsBoundedSMul
  let Γ (z : E) := f z • G z
  have hΓ : ContDiff ℝ ∞ Γ := contDiff_iff_contDiffAt.mpr fun z ↦ by
    by_cases hz : z ∈ tsupport f
    · have hfz : ContDiffAt ℝ ∞ (f : E → ℝ) z := f.contMDiffAt.contDiffAt
      exact ContDiffAt.smul (𝕜' := ℝ) (F := E →L[ℝ] E →L[ℝ] E) hfz (hG z (hf hz))
    · have hzero : ContDiffAt ℝ ∞ (fun _ : E ↦ (0 : E →L[ℝ] E →L[ℝ] E)) z :=
        contDiffAt_const
      refine hzero.congr_of_eventuallyEq ?_
      filter_upwards [(@isClosed_closure _ _ (Function.support (f : E → ℝ))).isOpen_compl.mem_nhds hz] with y hy
      have hy0 : f y = 0 := notMem_support.mp (fun hy' ↦ hy (subset_closure hy'))
      change f y • G y = 0
      rw [hy0]
      exact zero_smul ℝ (G y)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (hS.mem_nhds h0) f.eventuallyEq_one)
  refine ⟨Γ, Metric.ball 0 r, hΓ.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (by simp)), Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro z hz
  have hfz : f z = 1 := (hb hz).2
  refine ⟨(hb hz).1, ?_⟩
  change f z • G z = G z
  rw [hfz]
  exact one_smul ℝ (G z)

private theorem parallelCoframeAt_of_coefficients [FiniteDimensional ℝ E]
    (cov : AffineConnection E M) {p q : M}
    (hq : q ∈ (tangentTriv (E := E) p).baseSet)
    {A : (y : M) → TangentSpace (𝓘(ℝ, E)) y ≃L[ℝ] E}
    {F : M → E →L[ℝ] E} {L : E →L[ℝ] E →L[ℝ] E}
    (hF : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E →L[ℝ] E)) F q L)
    (hA : ∀ᶠ y in 𝓝 q, (A y).toContinuousLinearMap =
      (F y).comp ((tangentTriv (E := E) p).continuousLinearMapAt ℝ y))
    (hL : ∀ u : E, L u = F q *
      connectionCoefficients cov p q ((tangentTriv (E := E) p).continuousLinearMapAt ℝ q u)) :
    ∃ B : E →L[ℝ] E →L[ℝ] E,
      HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E →L[ℝ] E))
        (fun y ↦ (A y).toContinuousLinearMap.comp ((tangentTriv (E := E) q).symmL ℝ y)) q B ∧
      ∀ u z : E, B u z =
        A q (cov (FiberBundle.extend E ((tangentTriv (E := E) q).symmL ℝ q z)) q u) := by
  let ep := tangentTriv (E := E) p
  let eq := tangentTriv (E := E) q
  let T (y : M) : E →L[ℝ] E := (eq.coordChangeL ℝ ep y).toContinuousLinearMap
  have hqq : q ∈ eq.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  have hTs : CMDiffAt ∞ T q := contMDiffAt_coordChangeL hqq hq
  let dT : E →L[ℝ] E →L[ℝ] E := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E →L[ℝ] E)) T q
  have hT : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E →L[ℝ] E)) T q dT :=
    (hTs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hTval (z : E) : (fun y ↦ T y z) =ᶠ[𝓝 q] coordinates p (coordinateField q z) := by
    filter_upwards [eq.open_baseSet.mem_nhds hqq, ep.open_baseSet.mem_nhds hq] with y hyq hyp
    change eq.coordChangeL ℝ ep y z = ep.continuousLinearMapAt ℝ y (eq.symmL ℝ y z)
    rw [eq.coordChangeL_apply ep ⟨hyq, hyp⟩, eq.symmL_apply hyq,
      ep.continuousLinearMapAt_apply_of_mem ℝ hyp]
  have hAeq : (fun y ↦ (A y).toContinuousLinearMap.comp (eq.symmL ℝ y)) =ᶠ[𝓝 q] F * T := by
    filter_upwards [hA, eq.open_baseSet.mem_nhds hqq, ep.open_baseSet.mem_nhds hq] with y hy hyq hyp
    rw [hy]
    ext z
    change F y (ep.continuousLinearMapAt ℝ y (eq.symmL ℝ y z)) = F y (T y z)
    congr 1
    change _ = eq.coordChangeL ℝ ep y z
    rw [eq.coordChangeL_apply ep ⟨hyq, hyp⟩, eq.symmL_apply hyq,
      ep.continuousLinearMapAt_apply_of_mem ℝ hyp]
  refine ⟨_, (hF.mul' hT).congr_of_eventuallyEq hAeq, fun u z ↦ ?_⟩
  have hTd : mvfderiv (𝓘(ℝ, E)) (coordinates p (coordinateField q z)) q u =
      dT u z := by
    have h := (ContinuousLinearMap.apply ℝ E z).hasFDerivAt.hasMFDerivAt.comp q hT
    rw [mvfderiv, (h.congr_of_eventuallyEq (hTval z).symm).mfderiv]
    rfl
  have hExt : FiberBundle.extend (E := TangentSpace (𝓘(ℝ, E))) E (eq.symmL ℝ q z) =ᶠ[𝓝 q]
      coordinateField q z := by
    filter_upwards [eq.open_baseSet.mem_nhds hqq] with y hy
    change eq.symm y (eq (TotalSpace.mk' E q (eq.symmL ℝ q z))).2 = eq.symmL ℝ y z
    rw [← eq.continuousLinearMapAt_apply_of_mem ℝ hqq, eq.continuousLinearMapAt_symmL hqq]
    exact (eq.symmL_apply hy z).symm
  have hfield := (coordinateField_smooth hqq z).mdifferentiableAt (by simp)
  have hCovExt := cov.isCovariantDerivativeOn.congr_of_eventuallyEq
    (FiberBundle.mdifferentiableAt_extend (𝓘(ℝ, E)) E (V := TangentSpace (𝓘(ℝ, E))) (eq.symmL ℝ q z)) hfield univ_mem hExt
  have hcov := connectionCoefficients_apply cov hq hfield u
  change F q (dT u z) +
    L u (T q z) = _
  rw [hCovExt]
  change _ = (A q).toContinuousLinearMap (cov (coordinateField q z) q u)
  rw [hA.self_of_nhds, ContinuousLinearMap.comp_apply, hcov, map_add, hL, ← hTd,
    (hTval z).eq_of_nhds]
  rfl

private abbrev Time := Icc (0 : ℝ) 1

private noncomputable abbrev extendPath {R : Type*} [TopologicalSpace R] (f : C(Time, R)) : ℝ → R :=
  f ∘ projIcc 0 1 zero_le_one

private theorem continuous_extendPath {R : Type*} [TopologicalSpace R] (f : C(Time, R)) :
    Continuous (extendPath f) :=
  f.continuous.comp continuous_projIcc

private theorem extendPath_apply {R : Type*} [TopologicalSpace R] (f : C(Time, R))
    (t : Time) : extendPath f t = f t := by simp [extendPath]

private noncomputable def primitivePath {R : Type*} [NormedAddCommGroup R]
    [NormedSpace ℝ R] [CompleteSpace R] (f : C(Time, R)) : C(Time, R) :=
  ⟨fun t ↦ ∫ u in 0..(t : ℝ), extendPath f u,
    continuous_iff_continuousAt.mpr fun _ ↦
      (intervalIntegral.integral_hasDerivAt_right
        ((continuous_extendPath f).intervalIntegrable _ _)
        ((continuous_extendPath f).stronglyMeasurable.stronglyMeasurableAtFilter)
        (continuous_extendPath f).continuousAt).continuousAt.comp continuous_subtype_val.continuousAt⟩

private noncomputable def volterra {R : Type*} [NormedAddCommGroup R]
    [NormedSpace ℝ R] [CompleteSpace R] : C(Time, R) →L[ℝ] C(Time, R) := by
  let L : C(Time, R) →ₗ[ℝ] C(Time, R) :=
    { toFun := primitivePath
      map_add' := by
        intro f g
        ext t
        exact intervalIntegral.integral_add
          ((continuous_extendPath f).intervalIntegrable _ _)
          ((continuous_extendPath g).intervalIntegrable _ _)
      map_smul' := by
        intro r f
        ext t
        exact intervalIntegral.integral_smul r (extendPath f) }
  refine L.mkContinuous 1 (fun f ↦ ?_)
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
  intro t
  change ‖∫ u in 0..(t : ℝ), extendPath f u‖ ≤ ‖f‖
  calc
    _ ≤ ‖f‖ * |(t : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun u _ ↦ f.norm_coe_le_norm (projIcc 0 1 zero_le_one u))
    _ ≤ ‖f‖ := by
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg f) t.property.2

private theorem volterra_apply {R : Type*} [NormedAddCommGroup R]
    [NormedSpace ℝ R] [CompleteSpace R] (f : C(Time, R)) (t : Time) :
    volterra f t = ∫ u in 0..(t : ℝ), extendPath f u := rfl

private theorem volterra_norm_apply_le {R : Type*} [NormedAddCommGroup R]
    [NormedSpace ℝ R] [CompleteSpace R] (f : C(Time, R)) : ‖volterra f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro t
  rw [volterra_apply]
  calc
    _ ≤ ‖f‖ * |(t : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun u _ ↦ f.norm_coe_le_norm (projIcc 0 1 zero_le_one u))
    _ ≤ ‖f‖ := by
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg f) t.property.2

section Solve

variable {R X : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def volterraRightMul : C(Time, R) →L[ℝ] (C(Time, R) →L[ℝ] C(Time, R)) :=
  ((ContinuousLinearMap.compL ℝ C(Time, R) C(Time, R) C(Time, R)) volterra).comp
    (ContinuousLinearMap.mul ℝ C(Time, R)).flip

private theorem volterraRightMul_apply (c f : C(Time, R)) : volterraRightMul c f = volterra (f * c) := rfl

private theorem volterraRightMul_norm_le (c : C(Time, R)) : ‖volterraRightMul c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  rw [volterraRightMul_apply]
  exact (volterra_norm_apply_le _).trans ((norm_mul_le f c).trans_eq (mul_comm _ _))

private noncomputable def radialSolution (c : C(Time, R)) : C(Time, R) :=
  Ring.inverse (1 - volterraRightMul c) 1

private theorem radialSolution_eq (c : C(Time, R)) (hc : ‖c‖ < 1) :
    radialSolution c = 1 + volterra (radialSolution c * c) := by
  have hK : IsUnit (1 - volterraRightMul c) := isUnit_one_sub_of_norm_lt_one (x := volterraRightMul c)
    ((volterraRightMul_norm_le c).trans_lt hc)
  have h := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hK) (1 : C(Time, R))
  change radialSolution c - volterraRightMul c (radialSolution c) = (1 : C(Time, R)) at h
  rw [volterraRightMul_apply] at h
  exact sub_eq_iff_eq_add.mp h

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
private theorem derivative_radialSolution {c : X → C(Time, R)}
    {c' : X →L[ℝ] C(Time, R)} {x : X} (hd : HasFDerivAt c c' x) (hx : ‖c x‖ < 1) :
    ∃ A' : X →L[ℝ] C(Time, R), HasFDerivAt (radialSolution ∘ c) A' x ∧
      ∀ u : X, A' u = volterra (A' u * c x + radialSolution (c x) * c' u) := by
  let K : X → (C(Time, R) →L[ℝ] C(Time, R)) := fun y ↦ 1 - volterraRightMul (c y)
  have hK : IsUnit (K x) := isUnit_one_sub_of_norm_lt_one (x := volterraRightMul (c x))
    ((volterraRightMul_norm_le (c x)).trans_lt hx)
  let KL : X →L[ℝ] (C(Time, R) →L[ℝ] C(Time, R)) := volterraRightMul.comp c'
  have hv : HasFDerivAt (fun z : C(Time, R) ↦ volterraRightMul z) (volterraRightMul (R := R)) (c x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := C(Time, R))
      (F := C(Time, R) →L[ℝ] C(Time, R)) (x := c x) volterraRightMul
  have hcomp : HasFDerivAt (fun y ↦ volterraRightMul (c y)) KL x :=
    HasFDerivAt.comp (G := C(Time, R) →L[ℝ] C(Time, R)) x hv hd
  have hKd := HasFDerivAt.const_sub (𝕜 := ℝ) (E := X) (F := C(Time, R) →L[ℝ] C(Time, R))
    hcomp (1 : C(Time, R) →L[ℝ] C(Time, R))
  have hKi := hasFDerivAt_ringInverse (𝕜 := ℝ) (R := C(Time, R) →L[ℝ] C(Time, R)) hK.unit
  rw [IsUnit.unit_spec] at hKi
  have hInv := HasFDerivAt.comp (𝕜 := ℝ) (E := X)
    (F := C(Time, R) →L[ℝ] C(Time, R)) (G := C(Time, R) →L[ℝ] C(Time, R)) x hKi hKd
  let ev : (C(Time, R) →L[ℝ] C(Time, R)) →L[ℝ] C(Time, R) :=
    ContinuousLinearMap.apply ℝ C(Time, R) (1 : C(Time, R))
  have hev : HasFDerivAt (fun L : C(Time, R) →L[ℝ] C(Time, R) ↦ ev L) ev
      (Ring.inverse (K x)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := C(Time, R) →L[ℝ] C(Time, R))
      (F := C(Time, R)) ev
  have hAd := HasFDerivAt.comp (𝕜 := ℝ) (E := X)
    (F := C(Time, R) →L[ℝ] C(Time, R)) (G := C(Time, R)) x hev hInv
  let a := radialSolution ∘ c
  obtain ⟨A', hA'⟩ : ∃ A' : X →L[ℝ] C(Time, R), HasFDerivAt a A' x := ⟨_, hAd⟩
  refine ⟨A', hA', fun u ↦ ?_⟩
  have heq : a =ᶠ[𝓝 x] fun y ↦ 1 + volterra (a y * c y) := by
    have hh : ∀ᶠ y in 𝓝 x, ‖c y‖ < 1 := hd.continuousAt.norm.eventually (gt_mem_nhds hx)
    exact hh.mono fun y hy ↦ radialSolution_eq (c y) hy
  have hV : HasFDerivAt (fun z : C(Time, R) ↦ volterra z) volterra (a x * c x) :=
    (volterra (R := R)).hasFDerivAt
  have hprod := hA'.mul' hd
  have hsum := (hV.comp x hprod).const_add (1 : C(Time, R))
  have hu := DFunLike.congr_fun (hA'.unique (hsum.congr_of_eventuallyEq heq)) u
  change A' u = volterra (a x * c' u + A' u * c x) at hu
  rw [add_comm] at hu
  exact hu


set_option maxHeartbeats 1200000 in
private theorem radial_sensitivity {Γ : X → X →L[ℝ] R}
    {Γ' : X → X →L[ℝ] X →L[ℝ] R} {x u : X}
    (hΓ : ∀ t : Time, HasFDerivAt Γ (Γ' ((t : ℝ) • x)) ((t : ℝ) • x))
    (hflat : ∀ t : Time,
      Γ' ((t : ℝ) • x) x u + Γ ((t : ℝ) • x) x * Γ ((t : ℝ) • x) u =
        Γ' ((t : ℝ) • x) u x + Γ ((t : ℝ) • x) u * Γ ((t : ℝ) • x) x)
    {c dc : C(Time, R)} (hc : ‖c‖ < 1)
    (hcval : ∀ t : Time, c t = Γ ((t : ℝ) • x) x)
    (hdcval : ∀ t : Time, dc t = Γ ((t : ℝ) • x) u + (t : ℝ) • Γ' ((t : ℝ) • x) u x)
    {a' : C(Time, R)} (ha' : a' = volterra (a' * c + radialSolution c * dc))
    (t : Time) : a' t = (t : ℝ) • (radialSolution c t * Γ ((t : ℝ) • x) u) := by
  let a := radialSolution c
  let p (v : ℝ) : R := 1 + ∫ w in 0..v, extendPath (a * c) w
  have hp (v : Time) : p v = a v := by
    have h := DFunLike.congr_fun (radialSolution_eq c hc) v
    change a v = (1 + volterra (a * c)) v at h
    simpa only [p, ContinuousMap.add_apply, ContinuousMap.one_apply, volterra_apply] using h.symm
  have hp' (v : Time) : HasDerivAt p (p v * Γ ((v : ℝ) • x) x) v := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      ((continuous_extendPath (a * c)).intervalIntegrable 0 v)
      ((continuous_extendPath (a * c)).stronglyMeasurable.stronglyMeasurableAtFilter)
      ((continuous_extendPath (a * c)).continuousAt (x := (v : ℝ)))
    have hd := hi.const_add (1 : R)
    simpa only [p, hp v, extendPath_apply, ContinuousMap.mul_apply, hcval v] using hd
  let q (v : ℝ) : R := v • (p v * Γ (v • x) u)
  have hq' (v : Time) : HasDerivAt q
      (q v * c v + a v * dc v) v := by
    have hg0 : HasDerivAt (fun w : ℝ ↦ w • x) x v := by
      simpa using (hasDerivAt_id (v : ℝ)).smul_const x
    have hg1 := ((hΓ v).comp_hasDerivAt (v : ℝ) hg0).clm_apply (hasDerivAt_const (v : ℝ) u)
    have hg2 := (hasDerivAt_id (v : ℝ)).smul ((hp' v).mul hg1)
    change HasDerivAt (fun w : ℝ ↦ w • (p w * Γ (w • x) u)) _ _
    apply hg2.congr_deriv
    simp only [id_eq, Function.comp_apply, Pi.mul_apply, map_zero, add_zero, one_smul]
    rw [hcval, hdcval, ← hp]
    change (v : ℝ) • ((p v * Γ ((v : ℝ) • x) x) * Γ ((v : ℝ) • x) u +
      p v * Γ' ((v : ℝ) • x) x u) + p v * Γ ((v : ℝ) • x) u =
        ((v : ℝ) • (p v * Γ ((v : ℝ) • x) u)) * Γ ((v : ℝ) • x) x +
          p v * (Γ ((v : ℝ) • x) u + (v : ℝ) • Γ' ((v : ℝ) • x) u x)
    rw [smul_mul_assoc, mul_add, mul_smul_comm, add_left_comm, ← smul_add]
    simp only [mul_assoc, ← mul_add]
    rw [add_comm (Γ ((v : ℝ) • x) x * Γ ((v : ℝ) • x) u), hflat]
    rw [add_comm (Γ' ((v : ℝ) • x) u x), add_comm]
  let b : C(Time, R) :=
    ⟨fun v ↦ q v, continuous_iff_continuousAt.mpr fun v ↦
      (hq' v).continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hb : b = volterra (b * c + a * dc) := by
    ext v
    rw [volterra_apply]
    have hInt : IntervalIntegrable (extendPath (b * c + a * dc)) volume 0 v :=
      (continuous_extendPath (b * c + a * dc)).intervalIntegrable 0 v
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := q) _ hInt]
    · change q v = q v - q 0
      simp [q]
    · intro w hw
      rw [uIcc_of_le v.property.1] at hw
      let w' : Time := ⟨w, hw.1, hw.2.trans v.property.2⟩
      have hh := hq' w'
      rwa [show extendPath (b * c + a * dc) w = q w' * c w' + a w' * dc w' by
        exact extendPath_apply (b * c + a * dc) w']
  have hdiff : a' - b = volterra ((a' - b) * c) := by
    calc
      a' - b = volterra (a' * c + a * dc) - volterra (b * c + a * dc) :=
        congrArg₂ Sub.sub ha' hb
      _ = _ := by rw [← map_sub, add_sub_add_right_eq_sub, sub_mul]
  have hnorm : ‖a' - b‖ ≤ ‖a' - b‖ * ‖c‖ := calc
    _ = ‖volterra ((a' - b) * c)‖ := congrArg norm hdiff
    _ ≤ ‖(a' - b) * c‖ := volterra_norm_apply_le _
    _ ≤ _ := norm_mul_le _ _
  have hz : a' - b = 0 := by
    by_contra hne
    have hpos := norm_pos_iff.mpr hne
    exact (not_le_of_gt (by simpa using mul_lt_mul_of_pos_left hc hpos)) hnorm
  rw [sub_eq_zero.mp hz]
  change q t = _
  simp [q, hp, a]

end Solve

section PathDerivative

variable {X R K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace K] [CompactSpace K]

private noncomputable def pathDerivative (d : C(K, X →L[ℝ] R)) : X →L[ℝ] C(K, R) := by
  let L : X →ₗ[ℝ] C(K, R) :=
    { toFun := fun v ↦ ⟨fun t ↦ d t v, (ContinuousLinearMap.apply ℝ R v).continuous.comp d.continuous⟩
      map_add' := fun u v ↦ by ext t; exact (d t).map_add u v
      map_smul' := fun r v ↦ by ext t; exact (d t).map_smul r v }
  refine L.mkContinuous ‖d‖ fun v ↦ ?_
  refine (ContinuousMap.norm_le (L v) (mul_nonneg (norm_nonneg d) (norm_nonneg v))).2 fun t ↦ ?_
  exact ((d t).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (d.norm_coe_le_norm t) (norm_nonneg v))

private theorem pathDerivative_apply (d : C(K, X →L[ℝ] R)) (v : X) (t : K) :
    pathDerivative d v t = d t v := rfl

private theorem hasFDerivAt_path {s : Set X} (hs : IsOpen s) {x : X} (hx : x ∈ s)
    {f : X → C(K, R)} {d : X → K → X →L[ℝ] R}
    (hdc : ∀ t, ContinuousAt (uncurry d) (x, t))
    (hd : ∀ y ∈ s, ∀ t, HasFDerivAt (fun z ↦ f z t) (d y t) y) :
    ∃ F : X →L[ℝ] C(K, R), HasFDerivAt f F x ∧ ∀ v t, F v t = d x t v := by
  have hc : Continuous (d x) := continuous_iff_continuousAt.mpr fun t ↦
    (hdc t).comp (continuousAt_const.prodMk continuousAt_id)
  let F := pathDerivative (⟨d x, hc⟩ : C(K, X →L[ℝ] R))
  refine ⟨F, HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_), fun v t ↦ rfl⟩
  have hev : ∀ᶠ y in 𝓝 x, ∀ t, ‖d y t - d x t‖ < ε := by
    simpa only [mem_univ, forall_true_left] using
      isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun y t ↦ ‖d y t - d x t‖ < ε)
        (fun t _ ↦ ((hdc t).sub (hc.continuousAt.comp continuous_snd.continuousAt)).norm.eventually
          (gt_mem_nhds (by simpa using hε)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hs.mem_nhds hx) hev)
  have hxball := Metric.mem_ball_self (x := x) hr
  filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2 fun t ↦ ?_
  change ‖f y t - f x t - d x t (y - x)‖ ≤ ε * ‖y - x‖
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz ↦ (hd z (hball hz).1 t).hasFDerivWithinAt)
    (fun z hz ↦ ((hball hz).2 t).le) (convex_ball x r) hxball hy

end PathDerivative

section Coefficients

variable {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

private noncomputable def radialCoefficient (Γ : X → X →L[ℝ] R) (hΓ : Continuous Γ)
    (x : X) : C(Time, R) :=
  ⟨fun t ↦ Γ ((t : ℝ) • x) x,
    (hΓ.comp (continuous_subtype_val.smul continuous_const)).clm_apply continuous_const⟩

private theorem hasFDerivAt_radialCoefficient {Γ : X → X →L[ℝ] R}
    (hΓ : ContDiff ℝ 1 Γ) (x : X) :
    ∃ c' : X →L[ℝ] C(Time, R), HasFDerivAt (radialCoefficient Γ hΓ.continuous) c' x ∧
      ∀ u (t : Time), c' u t = Γ ((t : ℝ) • x) u +
        (t : ℝ) • fderiv ℝ Γ ((t : ℝ) • x) u x := by
  let d (y : X) (t : Time) : X →L[ℝ] R := Γ ((t : ℝ) • y) +
    ((ContinuousLinearMap.apply ℝ R y).comp (fderiv ℝ Γ ((t : ℝ) • y))).comp
      ((t : ℝ) • ContinuousLinearMap.id ℝ X)
  have hdc : Continuous (uncurry d) := by
    have hsm : Continuous (fun z : X × Time ↦ (z.2 : ℝ) • z.1) :=
      (continuous_subtype_val.comp continuous_snd).smul continuous_fst
    exact (hΓ.continuous.comp hsm).add
      ((((ContinuousLinearMap.apply ℝ R).continuous.comp continuous_fst).clm_comp
        ((hΓ.continuous_fderiv one_ne_zero).comp hsm)).clm_comp
          ((continuous_subtype_val.comp continuous_snd).smul continuous_const))
  have hd (y : X) (t : Time) : HasFDerivAt
      (fun z ↦ radialCoefficient Γ hΓ.continuous z t) (d y t) y := by
    have hs : HasFDerivAt (fun z : X ↦ (t : ℝ) • z)
        ((t : ℝ) • ContinuousLinearMap.id ℝ X) y :=
      ((t : ℝ) • ContinuousLinearMap.id ℝ X).hasFDerivAt
    have h := (((hΓ.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp y hs).clm_apply
      (hasFDerivAt_id y)
    convert h using 1
    · rfl
    · ext u
      simp [d]
  obtain ⟨c', hc', hval⟩ := hasFDerivAt_path isOpen_univ (mem_univ x)
    (fun t ↦ hdc.continuousAt) (fun y _ t ↦ hd y t)
  refine ⟨c', hc', fun u t ↦ ?_⟩
  rw [hval]
  simp [d]

end Coefficients


set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
private theorem exists_radial_coframe {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {Γ : E → E →L[ℝ] R} (hΓ : ContDiff ℝ 1 Γ)
    {s : Set E} (hs : IsOpen s) (h0 : (0 : E) ∈ s)
    (hflat : ∀ z ∈ s, ∀ u v : E,
      fderiv ℝ Γ z u v + Γ z u * Γ z v = fderiv ℝ Γ z v u + Γ z v * Γ z u) :
    ∃ r > (0 : ℝ), Metric.ball (0 : E) r ⊆ s ∧
      ∃ (A : E → R) (B : E → E →L[ℝ] R),
        ∀ x ∈ Metric.ball 0 r,
          IsUnit (A x) ∧ HasFDerivAt A (B x) x ∧ ∀ u : E, B x u = A x * Γ x u := by
  let c := radialCoefficient Γ hΓ.continuous
  let last : Time := ⟨1, zero_le_one, le_rfl⟩
  let ev : C(Time, R) →L[ℝ] R := ContinuousMap.evalCLM ℝ last
  let A := (ev : C(Time, R) → R) ∘ radialSolution ∘ c
  have hc (x : E) := hasFDerivAt_radialCoefficient hΓ x
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun x ↦
    (hc x).choose_spec.1.continuousAt
  have hc0 : c 0 = 0 := by
    apply ContinuousMap.ext
    intro t
    simp [c, radialCoefficient]
  have hA0 : A 0 = 1 := by
    have hd := radialSolution_eq (0 : C(Time, R)) (by simp)
    have hd' : radialSolution (0 : C(Time, R)) = 1 := by
      simpa only [mul_zero, map_zero, add_zero] using hd
    change radialSolution (c 0) last = 1
    rw [hc0, hd']
    rfl
  let U := {x : E | ‖c x‖ < 1}
  have hU : IsOpen U := isOpen_lt hcc.norm continuous_const
  have h0U : 0 ∈ U := by change ‖c 0‖ < 1; simp [hc0]
  have hA (x : E) (hx : x ∈ U) : DifferentiableAt ℝ A x := by
    obtain ⟨A', hd, _⟩ := derivative_radialSolution (hc x).choose_spec.1 hx
    exact (ev.hasFDerivAt.comp x hd).differentiableAt
  have hevu : ∀ᶠ x in 𝓝 (0 : E), IsUnit (A x) := by
    have hh : ContinuousAt (fun x ↦ ‖1 - A x‖) (0 : E) :=
      (continuousAt_const.sub (hA 0 h0U).continuousAt).norm
    have hev : ∀ᶠ x in 𝓝 (0 : E), ‖1 - A x‖ < 1 :=
      hh.eventually (gt_mem_nhds (by simp [hA0]))
    filter_upwards [hev] with x hx
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hx
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (hs.mem_nhds h0) (hU.mem_nhds h0U)) hevu)
  refine ⟨r, hr, fun _ hx ↦ (hb hx).1.1, A, fun x ↦ fderiv ℝ A x, fun x hx ↦ ?_⟩
  have htx (t : Time) : (t : ℝ) • x ∈ s := by
    have htx' : (t : ℝ) • x ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg t.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg x) t.property.2).trans_lt (by simpa using hx)
    exact (hb htx').1.1
  obtain ⟨c', hc', hcv⟩ := hc x
  obtain ⟨a', ha', hrec⟩ := derivative_radialSolution hc' (hb hx).1.2
  have hd : HasFDerivAt A (ev.comp a') x :=
    ev.hasFDerivAt.comp x ha'
  refine ⟨(hb hx).2, ?_, fun u ↦ ?_⟩
  · change HasFDerivAt A (fderiv ℝ A x) x
    rw [hd.fderiv]
    exact hd
  change fderiv ℝ A x u = _
  rw [hd.fderiv]
  have h := radial_sensitivity (Γ := Γ) (Γ' := fderiv ℝ Γ)
    (fun _ ↦ (hΓ.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
    (fun t ↦ hflat _ (htx t) x u) (hb hx).1.2 (fun _ ↦ rfl) (hcv u) (hrec u) last
  change a' u last = A x * Γ x u
  simpa [last, A, ev, ContinuousMap.evalCLM_apply] using h

end LocalCoframe

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
private theorem exists_local_development [FiniteDimensional ℝ E] [T2Space M]
    [SecondCountableTopology M] (cov : AffineConnection E M)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hflat : IsFlat cov) (htorsion : cov.torsion = 0) (p : M) :
    ∃ l : LocalDevelopment cov, p ∈ l.domain := by
  classical
  let e := extChartAt (𝓘(ℝ, E)) p
  let ep := tangentTriv (E := E) p
  let φ (q : M) : E := e q - e p
  obtain ⟨Γ, s, hΓ, hs, h0, hΓs⟩ := exists_chart_coefficients cov p
  let V : Set M := e.source ∩ φ ⁻¹' s
  have hbase {q : M} (hq : q ∈ e.source) : q ∈ ep.baseSet := by
    change q ∈ (chartAt E p).source
    rwa [← extChartAt_source (I := 𝓘(ℝ, E))]
  have hφ {q : M} (hq : q ∈ e.source) :
      HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) φ q (ep.continuousLinearMapAt ℝ q) := by
    have h : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) e q (ep.continuousLinearMapAt ℝ q) := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt (hbase hq)]
      exact (mdifferentiableAt_extChartAt (hbase hq)).hasMFDerivAt
    have ht : HasFDerivAt (fun z : E ↦ z - e p) (ContinuousLinearMap.id ℝ E) (e q) :=
      (hasFDerivAt_id (e q)).sub_const (e p)
    have hk : HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) φ q
        ((ContinuousLinearMap.id ℝ E).comp (ep.continuousLinearMapAt ℝ q)) :=
      ht.hasMFDerivAt.comp q h
    simpa only [ContinuousLinearMap.id_comp] using hk
  have hcφ : ContinuousOn φ e.source := (continuousOn_extChartAt p).sub continuousOn_const
  have hV : IsOpen V := hcφ.isOpen_inter_preimage (isOpen_extChartAt_source p) hs
  have hΓφ {q : M} (hq : q ∈ V) : Γ (φ q) = connectionCoefficients cov p q := by
    have h := (hΓs (φ q) hq.2).2
    change Γ (φ q) = connectionCoefficients cov p (e.symm (φ q + e p)) at h
    rw [show φ q + e p = e q from sub_add_cancel _ _, e.left_inv hq.1] at h
    exact h
  have hflat' (z : E) (hz : z ∈ s) (u v : E) :
      fderiv ℝ Γ z u v + Γ z u * Γ z v = fderiv ℝ Γ z v u + Γ z v * Γ z u := by
    let q := e.symm (z + e p)
    have hqt := (hΓs z hz).1
    have hq : q ∈ e.source := e.map_target hqt
    have hqφ : φ q = z := by
      change e (e.symm (z + e p)) - e p = z
      rw [e.right_inv hqt, add_sub_cancel_right]
    have hqV : q ∈ V := ⟨hq, by change φ q ∈ s; rwa [hqφ]⟩
    have hΓeq : (fun y ↦ Γ (φ y)) =ᶠ[𝓝 q] connectionCoefficients cov p :=
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 q, y ∈ V from hV.mem_nhds hqV)
        (fun y hy ↦ hΓφ hy)
    have h := coordinate_flat cov hflat (hbase hq) (hφ hq)
      ((hΓ.differentiable one_ne_zero).differentiableAt) hΓeq u v
    simpa only [hqφ] using h
  have hsymm (z : E) (hz : z ∈ s) (u v : E) : Γ z u v = Γ z v u := by
    rw [(hΓs z hz).2]
    exact connectionCoefficients_symmetric cov htorsion (hbase (e.map_target (hΓs z hz).1)) u v
  obtain ⟨r, hr, hrs, A, B, hAB⟩ := exists_radial_coframe hΓ hs h0 hflat'
  obtain ⟨D, hD⟩ := coframe_primitive_on_convex (convex_ball (0 : E) r) Metric.isOpen_ball
    (fun z hz ↦ (hAB z hz).2.1)
    (fun z hz u v ↦ DFunLike.congr_fun ((hAB z hz).2.2 u) v)
    (fun z hz ↦ hsymm z (hrs hz))
  let U : Set M := e.source ∩ φ ⁻¹' Metric.ball 0 r
  have hU : IsOpen U := hcφ.isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  have hUs {q : M} (hq : q ∈ U) : q ∈ e.source := hq.1
  have hUb {q : M} (hq : q ∈ U) : φ q ∈ Metric.ball 0 r := hq.2
  let C (q : M) : TangentSpace (𝓘(ℝ, E)) q ≃L[ℝ] E :=
    if hq : q ∈ U then
      (ep.continuousLinearEquivAt ℝ q (hbase (hUs hq))).trans
        (ContinuousLinearEquiv.ofUnit ((hAB (φ q) (hUb hq)).1.unit))
    else (tangentTriv (E := E) q).continuousLinearEquivAt ℝ q
      (FiberBundle.mem_baseSet_trivializationAt' q)
  have hC (q : M) (hq : q ∈ U) : (C q).toContinuousLinearMap =
      (A (φ q)).comp (ep.continuousLinearMapAt ℝ q) := by
    unfold C
    rw [dif_pos hq]
    ext u
    change (↑((hAB (φ q) (hUb hq)).1.unit) : E →L[ℝ] E)
      (ep.continuousLinearEquivAt ℝ q (hbase (hUs hq)) u) =
      A (φ q) (ep.continuousLinearMapAt ℝ q u)
    rw [IsUnit.unit_spec, ← ep.coe_continuousLinearEquivAt_eq (hbase (hUs hq))]
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, by
    change e p - e p ∈ Metric.ball 0 r
    rw [sub_self]
    exact Metric.mem_ball_self hr⟩
  refine ⟨⟨U, hU, D ∘ φ, C, ?_, ?_⟩, hpU⟩
  · intro q hq
    rw [hC q hq]
    exact (hD (φ q) hq.2).hasMFDerivAt.comp q (hφ hq.1)
  · intro q hq
    have hF := ((hAB (φ q) hq.2).2.1.hasMFDerivAt.comp q (hφ hq.1))
    refine parallelCoframeAt_of_coefficients cov (hbase hq.1) hF
      (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 q, y ∈ U from hU.mem_nhds hq)
        (fun y hy ↦ hC y hy)) (fun u ↦ ?_)
    change B (φ q) (ep.continuousLinearMapAt ℝ q u) =
      A (φ q) * connectionCoefficients cov p q (ep.continuousLinearMapAt ℝ q u)
    rw [(hAB (φ q) hq.2).2.2, hΓφ ⟨hq.1, hrs hq.2⟩]

private theorem exists_development [FiniteDimensional ℝ E] [T2Space M]
    [SecondCountableTopology M] [SimplyConnectedSpace M] (cov : AffineConnection E M)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hflat : IsFlat cov) (htorsion : cov.torsion = 0) :
    ∃ (D : M → E) (A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E),
      (∀ x, HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) D x (A x).toContinuousLinearMap) ∧
      ParallelCoframe cov A := by
  choose l hl using exists_local_development cov hflat htorsion
  obtain ⟨D, A, hD, hA⟩ := globalize_developments l hl
  exact ⟨D, A, hD, fun x ↦ hA x (mem_univ x)⟩

private theorem extend_in_triv (x : M) (w : TangentSpace (𝓘(ℝ, E)) x) :
    (tangentTriv (E := E) x).symmL ℝ x ((tangentTriv (E := E) x).continuousLinearMapAt ℝ x w) = w :=
  (tangentTriv (E := E) x).symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' x) w

private theorem coframeAlong (cov : AffineConnection E M)
    {A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E} (hA : ParallelCoframe cov A)
    {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, E)) γ t) :
    ∃ B : E →L[ℝ] E,
      HasDerivAt (fun s ↦ (A (γ s)).toContinuousLinearMap.comp
        ((tangentTriv (E := E) (γ t)).symmL ℝ (γ s))) B t ∧
      ∀ w : TangentSpace (𝓘(ℝ, E)) (γ t),
        B ((tangentTriv (E := E) (γ t)).continuousLinearMapAt ℝ (γ t) w) =
          A (γ t) (cov (FiberBundle.extend E w) (γ t) (velocity γ t)) := by
  obtain ⟨B, hB, hBval⟩ := hA (γ t)
  refine ⟨B (velocity γ t), ?_, ?_⟩
  · let L : ℝ →L[ℝ] E →L[ℝ] E :=
      B.comp (mfderiv (𝓘(ℝ)) (𝓘(ℝ, E)) γ t)
    apply (hasFDerivAt_iff_hasDerivAt (f' := L)).mp
    exact (hB.comp t hγ.hasMFDerivAt).hasFDerivAt
  · intro w
    rw [hBval, extend_in_triv]

private theorem mem_triv_eventually {γ : ℝ → M} {t : ℝ}
    (hγ : ContinuousAt γ t) :
    ∀ᶠ s in 𝓝 t, γ s ∈ (tangentTriv (E := E) (γ t)).baseSet :=
  hγ.eventually ((tangentTriv (E := E) (γ t)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' (γ t)))

private theorem parallel_coordinates (cov : AffineConnection E M)
    {A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E} (hA : ParallelCoframe cov A)
    {γ : ℝ → M} {W : (t : ℝ) → TangentSpace (𝓘(ℝ, E)) (γ t)} {t : ℝ}
    (hγ : MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, E)) γ t)
    (hW : ParallelOn cov γ W {t}) :
    HasDerivAt (fun s ↦ A (γ s) (W s)) 0 t := by
  obtain ⟨B, hB, hBval⟩ := coframeAlong cov hA hγ
  have hW' := hW t (mem_singleton t)
  dsimp [ParallelOn] at hW'
  have hprod := hB.clm_apply hW'
  simp only [ContinuousLinearMap.comp_apply, map_neg, hBval,
    extend_in_triv, ContinuousLinearEquiv.coe_coe, add_neg_cancel] at hprod
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [mem_triv_eventually (E := E) hγ.continuousAt] with s hs
  change A (γ s) (W s) =
    A (γ s) ((tangentTriv (E := E) (γ t)).symmL ℝ (γ s)
      ((tangentTriv (E := E) (γ t)).continuousLinearMapAt ℝ (γ s) (W s)))
  rw [(tangentTriv (E := E) (γ t)).symmL_continuousLinearMapAt hs]

private theorem parallel_constant [CompleteSpace E] (cov : AffineConnection E M)
    {A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E} (hA : ParallelCoframe cov A)
    {γ : ℝ → M} {s : Set ℝ} (hγ : ∀ t ∈ s, MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, E)) γ t)
    (c : E) :
    ParallelOn cov γ (fun t ↦ (A (γ t)).symm c) s := by
  intro t ht
  let e := tangentTriv (E := E) (γ t)
  let H : ℝ → E →L[ℝ] E := fun u ↦ (A (γ u)).toContinuousLinearMap.comp (e.symmL ℝ (γ u))
  let C (u : ℝ) (hu : γ u ∈ e.baseSet) : E ≃L[ℝ] E :=
    (e.continuousLinearEquivAt ℝ (γ u) hu).symm.trans (A (γ u))
  have hC (u : ℝ) (hu : γ u ∈ e.baseSet) : (C u hu).toContinuousLinearMap = H u := by
    ext z
    simp [C, H, e.symm_continuousLinearEquivAt_eq hu]
  have ht' : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ t)
  obtain ⟨B, hB, hBval⟩ := coframeAlong cov hA (hγ t ht)
  change HasDerivAt H B t at hB
  let K : (E →L[ℝ] E)ˣ := (C t ht').toUnit
  have hK : (K : E →L[ℝ] E) = H t := hC t ht'
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) K)
  rw [hK] at hd
  have hd' := (hd.comp_hasDerivAt t hB).clm_apply (hasDerivAt_const t c)
  have hvalue (u : ℝ) (hu : γ u ∈ e.baseSet) :
      Ring.inverse (H u) c = e.continuousLinearMapAt ℝ (γ u) ((A (γ u)).symm c) := by
    rw [← hC u hu, ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
    simp [C, e.coe_continuousLinearEquivAt_eq hu]
  have heq : (fun u ↦ e.continuousLinearMapAt ℝ (γ u) ((A (γ u)).symm c))
      =ᶠ[𝓝 t] (fun u ↦ Ring.inverse (H u) c) := by
    filter_upwards [mem_triv_eventually (E := E) (hγ t ht).continuousAt] with u hu
    exact (hvalue u hu).symm
  have hKinverse : (↑K⁻¹ : E →L[ℝ] E) = (C t ht').symm := rfl
  have hKinverse_apply (z : E) :
      (↑K⁻¹ : E →L[ℝ] E) z = e.continuousLinearMapAt ℝ (γ t) ((A (γ t)).symm z) := by
    rw [hKinverse]
    simp [C, e.coe_continuousLinearEquivAt_eq ht']
  change HasDerivAt _ _ t
  convert hd'.congr_of_eventuallyEq heq using 1
  simp only [map_zero, zero_add, add_zero, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.mul_apply, hKinverse_apply, hBval]
  simp
  change e.continuousLinearMapAt ℝ (γ t)
      (cov (FiberBundle.extend E ((A (γ t)).symm c)) (γ t) (velocity γ t)) =
    e.continuousLinearMapAt ℝ (γ t) ((A (γ t)).symm
      (B (e.continuousLinearMapAt ℝ (γ t) ((A (γ t)).symm c))))
  rw [hBval, ContinuousLinearEquiv.symm_apply_apply]

private theorem affine_displacement (cov : AffineConnection E M)
    {D : M → E} {A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E}
    (hD : ∀ x, HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) D x (A x).toContinuousLinearMap)
    (hA : ParallelCoframe cov A) {γ : ℝ → M} (hg : IsGeodesic cov γ) :
    D (γ 1) = D (γ 0) + A (γ 0) (velocity γ 0) := by
  obtain ⟨a, ha, b, hb, hs, hp⟩ := hg
  have hmem : Icc (0 : ℝ) 1 ⊆ Ioo a b := fun _ ht ↦
    ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hγ (t : ℝ) (ht : t ∈ Icc 0 1) :
      MDifferentiableAt (𝓘(ℝ)) (𝓘(ℝ, E)) γ t :=
    ((hs.contMDiffAt (isOpen_Ioo.mem_nhds (hmem ht))).mdifferentiableAt (by simp))
  let v := A (γ 0) (velocity γ 0)
  have hv (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun u ↦ A (γ u) (velocity γ u)) 0 t := by
    apply parallel_coordinates cov hA (hγ t ht)
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact hp t (hmem ht)
  have hvel (t : ℝ) (ht : t ∈ Icc 0 1) : A (γ t) (velocity γ t) = v :=
    constant_of_has_deriv_right_zero
      (fun u hu ↦ (hv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hv u (mem_Icc_of_Ico hu)).hasDerivWithinAt) t ht
  have hpath (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt (fun u ↦ D (γ u)) v t := by
    rw [← hvel t ht]
    let L : ℝ →L[ℝ] E :=
      (A (γ t)).toContinuousLinearMap.comp (mfderiv (𝓘(ℝ)) (𝓘(ℝ, E)) γ t)
    apply (hasFDerivAt_iff_hasDerivAt (f' := L)).mp
    exact ((hD (γ t)).comp t (hγ t ht).hasMFDerivAt).hasFDerivAt
  have hline (t : ℝ) : HasDerivAt (fun u : ℝ ↦ D (γ 0) + u • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add (D (γ 0))
  have h := eq_of_has_deriv_right_eq (a := 0) (b := 1) (f' := fun _ ↦ v)
    (fun t ht ↦ (hpath t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
    (fun t _ ↦ (hline t).hasDerivWithinAt)
    (fun t ht ↦ (hpath t ht).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hline t).continuousAt.continuousWithinAt)
    (by simp) 1 (right_mem_Icc.mpr zero_le_one)
  simpa using h

private theorem eval_initial {A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E}
    {x y : M} {u : TangentSpace (𝓘(ℝ, E)) x} {v : TangentSpace (𝓘(ℝ, E)) y}
    (h : TotalSpace.mk' E x u = TotalSpace.mk' E y v) :
    A x u = A y v :=
  congrArg (fun z : TotalSpace E (TangentSpace (𝓘(ℝ, E)) : M → Type _) ↦ A z.proj z.snd) h

private theorem mk_eq_of_eval {A : (x : M) → TangentSpace (𝓘(ℝ, E)) x ≃L[ℝ] E}
    {x y : M} {u : TangentSpace (𝓘(ℝ, E)) x} {v : TangentSpace (𝓘(ℝ, E)) y}
    (hxy : x = y) (h : A x u = A y v) :
    TotalSpace.mk' E x u = TotalSpace.mk' E y v := by
  subst y
  rw [(A x).injective h]

end OMA.Mo257499

open Bundle Set
open scoped Manifold ContDiff
open OMA.S_mo_257499 OMA.Mo257499

theorem OMA.solution : type_of% @OMA.S_mo_257499.main := by
  intro E _ _ M _ _ _ _ _ _ _ cov _ hflat htorsion p v w _ γ r hγ hsum hthird
  obtain ⟨D, A, hD, hA⟩ := exists_development cov hflat htorsion
  obtain ⟨τ, hτ, hτend⟩ := hsum
  obtain ⟨σ, hσ, hσstart, hσend⟩ := hthird
  have hp : γ 0 = p := congrArg Bundle.TotalSpace.proj hγ.2
  have hτp : τ 0 = p := congrArg Bundle.TotalSpace.proj hτ.2
  have hγd := affine_displacement cov hD hA hγ.1
  have hτd := affine_displacement cov hD hA hτ.1
  have hσd := affine_displacement cov hD hA hσ
  rw [eval_initial (A := A) hγ.2, hp] at hγd
  rw [eval_initial (A := A) hτ.2, hτp, hτend, map_add] at hτd
  have hvel : A (σ 0) (velocity σ 0) = A p w := by
    rw [hσend, congrArg D hσstart, hγd, hτd] at hσd
    have h := add_left_cancel (by simpa [add_assoc] using hσd :
      (D p + A p v) + A p w = (D p + A p v) + A (σ 0) (velocity σ 0))
    exact h.symm
  let W (t : ℝ) := (A (γ t)).symm (A p w)
  refine ⟨W, parallel_constant cov hA ?_ (A p w), ?_, σ, ⟨hσ, ?_⟩, hσend⟩
  · intro t ht
    obtain ⟨a, ha, b, hb, hs, _⟩ := hγ.1
    exact ((hs.contMDiffAt (isOpen_Ioo.mem_nhds
      ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)).mdifferentiableAt (by simp))
  · apply mk_eq_of_eval (A := A) hp
    simp [W]
  · apply mk_eq_of_eval (A := A) hσstart
    simpa [W] using hvel
