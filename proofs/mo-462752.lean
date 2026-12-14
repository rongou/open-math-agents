import OMAStatements.S_mo_462752

/-
Crux. For every n, m, d, k : ℕ, every complex m-dimensional manifold X
with its real smooth structure, every smooth real d-dimensional manifold F,
every holomorphic f : X → UnitDisc n, every real smooth diffeomorphism
τ : UnitDisc n × F ≃ X satisfying ∀ p, f (τ p) = p.1, every open U in
UnitDisc n, every k-form η holomorphic and fiberwise closed on f ⁻¹' U,
and every z ∈ U, there exists a complex-linear L from cubical k-chains on F to
real continuous linear maps ComplexSpace n →L[ℝ] ℂ. For every cubical
k-chain a, L a is the real derivative at z of w ↦ period η (fun y ↦ τ (w,y)) a
in ambient coordinates. If k = 0, then for every a and v : ComplexSpace n,
L a (Complex.I • v) = Complex.I • L a v. For every l : ℕ with k = l + 1
and every v : ComplexSpace n, there exists a complex-linear functional B
on cubical l-chains with ∀ b ∈ degenerateChains l, B b = 0 and ∀ a,
L a (Complex.I • v) - Complex.I • L a v = B (cubicalBoundary l a).
-/

open scoped Manifold ContDiff BigOperators Topology
open Set TopologicalSpace MeasureTheory Filter
open OMA.S_mo_462752

private theorem uniqueDiffOn_unitCube (k : ℕ) : UniqueDiffOn ℝ (unitCube k) := by
  apply uniqueDiffOn_convex (convex_Icc _ _)
  change (interior (unitCube k)).Nonempty
  rw [unitCube, ← Set.pi_univ_Icc, interior_pi_set finite_univ]
  refine ⟨fun _ ↦ 1 / 2, fun i _ ↦ ?_⟩
  simp only [Pi.zero_apply, Pi.one_apply, interior_Icc, mem_Ioo]
  constructor <;> norm_num

private theorem cube_divergence {k : ℕ} (b : Fin (k + 1) → CubeSpace (k + 1) → ℂ)
    (hb : ∀ i, ContDiffOn ℝ 1 (b i) (unitCube (k + 1))) :
    (∫ t in unitCube (k + 1), ∑ i : Fin (k + 1),
        fderivWithin ℝ (b i) (unitCube (k + 1)) t (Pi.single i 1)) =
      ∑ i : Fin (k + 1), ((∫ t in unitCube k, b i (i.insertNth 1 t)) -
        ∫ t in unitCube k, b i (i.insertNth 0 t)) := by
  have hcont (i) :
      ContinuousOn (fun t ↦ fderivWithin ℝ (b i) (unitCube (k + 1)) t (Pi.single i 1))
        (unitCube (k + 1)) :=
    ((hb i).continuousOn_fderivWithin (uniqueDiffOn_unitCube _) le_rfl).clm_apply continuousOn_const
  have h := integral_divergence_of_hasFDerivAt_off_countable'
    (a := (0 : CubeSpace (k + 1))) (b := 1) zero_le_one b
    (fun i ↦ fderivWithin ℝ (b i) (unitCube (k + 1))) ∅ countable_empty
    (fun i ↦ (hb i).continuousOn)
    (fun t ht i ↦ ?_) ((continuousOn_finset_sum _ (fun i _ ↦ hcont i)).integrableOn_compact
      isCompact_Icc)
  · simpa [unitCube, Function.comp_def, Pi.zero_def, Pi.one_def] using h
  · have ht' : unitCube (k + 1) ∈ 𝓝 t := by
      apply mem_interior_iff_mem_nhds.mp
      simpa only [unitCube, ← Set.pi_univ_Icc, interior_pi_set finite_univ, interior_Icc]
        using ht.1
    exact ((hb i).differentiableOn one_ne_zero t (mem_of_mem_nhds ht')).hasFDerivWithinAt.hasFDerivAt ht'

-- Differentiate the cube integral locally in the ambient base coordinates.
private theorem hasFDerivAt_cube_integral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} {s : Set H} (hs : IsOpen s) {z : H} (hz : z ∈ s)
    [ProperSpace H] {g : H × CubeSpace k → ℂ} (hg : ContDiffOn ℝ 1 g (s ×ˢ unitCube k)) :
    HasFDerivAt (fun z ↦ ∫ t in unitCube k, g (z, t))
      (∫ t in unitCube k, (fderivWithin ℝ g (s ×ˢ unitCube k) (z, t)).comp
        (ContinuousLinearMap.inl ℝ H (CubeSpace k))) z := by
  let D : H → CubeSpace k → H →L[ℝ] ℂ := fun y t ↦
    (fderivWithin ℝ g (s ×ˢ unitCube k) (y,t)).comp (ContinuousLinearMap.inl ℝ H _)
  have hD : ContinuousOn (fun p ↦ D p.1 p.2) (s ×ˢ unitCube k) :=
    (hg.continuousOn_fderivWithin (hs.uniqueDiffOn.prod (uniqueDiffOn_unitCube k)) le_rfl).clm_comp
      continuousOn_const
  have hsDiff (y) (hy : y ∈ s) (t) (ht : t ∈ unitCube k) :
      HasFDerivAt (fun y ↦ g (y, t)) (D y t) y := by
    apply HasFDerivWithinAt.hasFDerivAt _ (hs.mem_nhds hy)
    have hslice : HasFDerivAt (fun y : H ↦ (y, t))
        (ContinuousLinearMap.inl ℝ H (CubeSpace k)) y := by
      simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
        ((ContinuousLinearMap.inl ℝ H (CubeSpace k)).hasFDerivAt (x := y).add_const (0,t))
    exact ((hg.differentiableOn one_ne_zero _ ⟨hy, ht⟩).hasFDerivWithinAt.comp y
      hslice.hasFDerivWithinAt
      (fun y hy ↦ by simpa using Set.mk_mem_prod hy ht))
  rcases Metric.mem_nhds_iff.mp (hs.mem_nhds hz) with ⟨ε, hε, hsub⟩
  have hr : 0 < ε / 2 := half_pos hε
  have hsub' : Metric.closedBall z (ε / 2) ⊆ s :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hsub
  have hK : IsCompact (Metric.closedBall z (ε / 2) ×ˢ unitCube k) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hKs : Metric.closedBall z (ε / 2) ×ˢ unitCube k ⊆ s ×ˢ unitCube k :=
    prod_mono hsub' Subset.rfl
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hD.mono hKs)
  have hcont (y) (hy : y ∈ s) : ContinuousOn (fun t ↦ g (y,t)) (unitCube k) :=
    hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨hy, ht⟩)
  have hDcont : ContinuousOn (D z) (unitCube k) :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht ↦ ⟨hz, ht⟩)
  letI : IsFiniteMeasure (volume.restrict (Icc (0 : CubeSpace k) 1)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top.ne)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds _ hr) ?_
    ((hcont z hz).integrableOn_compact isCompact_Icc)
    (hDcont.integrableOn_compact isCompact_Icc).aestronglyMeasurable ?_
    (integrable_const M) ?_
  · filter_upwards [hs.mem_nhds hz] with y hy
    exact ((hcont y hy).integrableOn_compact isCompact_Icc).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (s := unitCube k) (μ := volume) measurableSet_Icc] with t ht
    exact fun y hy ↦ hM (y,t) ⟨Metric.ball_subset_closedBall hy, ht⟩
  · filter_upwards [ae_restrict_mem (s := unitCube k) (μ := volume) measurableSet_Icc] with t ht
    exact fun y hy ↦ hsDiff y (hsub' (Metric.ball_subset_closedBall hy)) t ht

private theorem hasFDerivAt_complex_of_I {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    {g : H → ℂ} {z : H} {L : H →L[ℝ] ℂ} (hg : HasFDerivAt g L z)
    (hI : ∀ v, L (Complex.I • v) = Complex.I • L v) :
    DifferentiableAt ℂ g z := by
  have splitScalar (a : ℂ) (w : H) : a • w = a.re • w + a.im • (Complex.I • w) := calc
    a • w = ((a.re : ℂ) + (a.im : ℂ) * Complex.I) • w := by rw [Complex.re_add_im]
    _ = _ := by
      rw [add_smul, mul_smul]
      exact congrArg₂ (· + ·) (algebraMap_smul ℂ a.re w)
        (algebraMap_smul ℂ a.im (Complex.I • w))
  have hsmul (a : ℂ) (v : H) : L (a • v) = a • L v := by
    rw [splitScalar a v, map_add, map_smul, map_smul, hI]
    calc
      a.re • L v + a.im • (Complex.I • L v) =
          ((a.re : ℂ) + (a.im : ℂ) * Complex.I) • L v := by
        rw [add_smul, mul_smul]
        rfl
      _ = a • L v := by rw [Complex.re_add_im]
  let L' : H →L[ℂ] ℂ := {
    toFun := L
    map_add' := L.map_add
    map_smul' := hsmul
    cont := L.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := L') hg rfl).differentiableAt

private noncomputable def discPoint {n : ℕ} (z : ComplexSpace n) : UnitDisc n := by
  classical
  exact if hz : z ∈ (UnitDisc n : Set (ComplexSpace n)) then ⟨z, hz⟩
    else ⟨0, by simp [UnitDisc]⟩

private theorem discPoint_coe {n : ℕ} (z : UnitDisc n) : discPoint z.val = z := by
  simp [discPoint, z.property]


private theorem discPoint_val {n : ℕ} {w : ComplexSpace n}
    (hw : w ∈ (UnitDisc n : Set (ComplexSpace n))) : (discPoint w).val = w := by
  simp [discPoint, hw]

private theorem extendCube_mem {Y : Type*} {k : ℕ} (g : unitCube k → Y)
    (t : CubeSpace k) (ht : t ∈ unitCube k) : extendCube g t = g ⟨t, ht⟩ := by
  simp [extendCube, ht]

private theorem smooth_extendCube {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace F] [ChartedSpace G F] {k : ℕ}
    (q : SmoothCube (G := G) (F := F) k) :
    ContMDiffOn 𝓘(ℝ, CubeSpace k) 𝓘(ℝ, G) ∞ (extendCube q) (unitCube k) := by
  obtain ⟨g, hg, heq⟩ := q.property
  apply hg.congr
  intro t ht
  exact (extendCube_mem q t ht).trans (heq ⟨t, ht⟩).symm

private def ambientOpen {n : ℕ} (U : Opens (UnitDisc n)) : Set (ComplexSpace n) :=
  Subtype.val '' (U : Set (UnitDisc n))

private theorem isOpen_ambientOpen {n : ℕ} (U : Opens (UnitDisc n)) : IsOpen (ambientOpen U) :=
  (UnitDisc n).isOpen.isOpenMap_subtype_val _ U.isOpen

private theorem ambientOpen_disc {n : ℕ} {U : Opens (UnitDisc n)} {z : ComplexSpace n}
    (hz : z ∈ ambientOpen U) : z ∈ (UnitDisc n : Set (ComplexSpace n)) := by
  obtain ⟨w, _, rfl⟩ := hz
  exact w.property

private theorem discPoint_mem {n : ℕ} {U : Opens (UnitDisc n)} {z : ComplexSpace n}
    (hz : z ∈ ambientOpen U) : discPoint z ∈ (U : Set (UnitDisc n)) := by
  obtain ⟨w, hw, rfl⟩ := hz
  simpa [discPoint_coe] using hw

private theorem smooth_discPoint {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} [NormedSpace 𝕜 (ComplexSpace n)] {S : Set (ComplexSpace n)}
    (hS : S ⊆ (UnitDisc n : Set (ComplexSpace n))) :
    ContMDiffOn 𝓘(𝕜, ComplexSpace n) 𝓘(𝕜, ComplexSpace n) ∞ (discPoint : ComplexSpace n → UnitDisc n) S := by
  intro z hz
  apply (ContMDiffWithinAt.subtypeVal_comp_iff (I := 𝓘(𝕜, ComplexSpace n))
    (I' := 𝓘(𝕜, ComplexSpace n)) (UnitDisc n) discPoint S z).mp
  exact contMDiffWithinAt_id.congr
    (fun y hy ↦ discPoint_val (hS hy)) (discPoint_val (hS hz))

section
variable {n m d l : ℕ} {X F : Type*}
  [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]
  [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin d)) F]

private noncomputable def cubeFamily
    (τ : (UnitDisc n × F) ≃ₘ⟮
      (𝓘(ℝ, ComplexSpace n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, ComplexSpace m)⟯ X)
    (q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) l)
    (p : ComplexSpace n × CubeSpace l) : X :=
  τ (discPoint p.1, extendCube q p.2)

private theorem smooth_cubeFamily
    (τ : (UnitDisc n × F) ≃ₘ⟮
      (𝓘(ℝ, ComplexSpace n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, ComplexSpace m)⟯ X)
    (q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) l)
    (U : Opens (UnitDisc n)) :
    ContMDiffOn 𝓘(ℝ, ComplexSpace n × CubeSpace l) 𝓘(ℝ, ComplexSpace m) ∞
      (cubeFamily τ q) (ambientOpen U ×ˢ unitCube l) := by
  let S := ambientOpen U ×ˢ unitCube l
  have hleft : ContMDiffOn 𝓘(ℝ, ComplexSpace n × CubeSpace l) 𝓘(ℝ, ComplexSpace n) ∞
      (fun p ↦ discPoint p.1) S := (smooth_discPoint (𝕜 := ℝ) (S := ambientOpen U) (fun _ h ↦ ambientOpen_disc h)).comp
    ((ContinuousLinearMap.fst ℝ (ComplexSpace n) (CubeSpace l)).contDiff.contMDiff.contMDiffOn)
    (fun p (h : p ∈ S) ↦ h.1)
  have hright : ContMDiffOn 𝓘(ℝ, ComplexSpace n × CubeSpace l) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun p ↦ extendCube q p.2) S := (smooth_extendCube q).comp
    ((ContinuousLinearMap.snd ℝ (ComplexSpace n) (CubeSpace l)).contDiff.contMDiff.contMDiffOn)
    (fun p (h : p ∈ S) ↦ h.2)
  exact τ.contMDiff_toFun.comp_contMDiffOn (hleft.prodMk hright)

end

private theorem complex_mfderiv_restrict {n m : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (ComplexSpace m) X] [ChartedSpace (ComplexSpace n) Y]
    {f : X → Y} {x : X} (hf : MDifferentiableAt 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace n) f x) :
    HasMFDerivAt 𝓘(ℝ, ComplexSpace m) 𝓘(ℝ, ComplexSpace n) f x
      ((mfderiv 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace n) f x).restrictScalars ℝ) := by
  refine ⟨hf.continuousAt, ?_⟩
  have h := hf.hasMFDerivAt.2
  have hc : HasFDerivWithinAt (𝕜 := ℂ)
      (writtenInExtChartAt 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace n) x f)
      (mfderiv 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace n) f x : ComplexSpace m →L[ℂ] ComplexSpace n)
      (range 𝓘(ℂ, ComplexSpace m)) (extChartAt 𝓘(ℂ, ComplexSpace m) x x) := h
  have hr := (hc.hasFDerivAt (by simp)).restrictScalars ℝ
  exact hr.hasFDerivWithinAt

private theorem exterior_restrict_real {m k : ℕ}
    {β : ComplexSpace m → (ComplexSpace m) [⋀^Fin k]→L[ℂ] ℂ}
    {x : ComplexSpace m} (hβ : DifferentiableAt ℂ β x) (w : Fin (k + 1) → ComplexSpace m) :
    extDeriv (fun y ↦ (β y).restrictScalars ℝ) x w = extDeriv β x w := by
  let R : ((ComplexSpace m) [⋀^Fin k]→L[ℂ] ℂ) →L[ℝ] ((ComplexSpace m) [⋀^Fin k]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  have hrestr : DifferentiableAt ℝ (fun y ↦ (β y).restrictScalars ℝ) x := by
    change DifferentiableAt ℝ (R ∘ β) x
    exact R.differentiableAt.comp x (hβ.restrictScalars ℝ)
  rw [extDeriv_apply hrestr, extDeriv_apply hβ]
  apply Finset.sum_congr rfl
  intro i _
  have h_eval : DifferentiableAt ℂ (fun y ↦ β y (i.removeNth w)) x :=
    hβ.continuousAlternatingMap_apply_const _
  simp only [ContinuousAlternatingMap.coe_restrictScalars]
  rw [h_eval.fderiv_restrictScalars ℝ]
  rfl

section Pullback
variable {E X : Type*} {m k : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]
  [IsManifold 𝓘(ℂ, ComplexSpace m) ω X] [IsManifold 𝓘(ℝ, ComplexSpace m) ∞ X]

private noncomputable def pullbackForm (η : ComplexForm m X k) (g : E → X) (S : Set E)
    (p : E) : E [⋀^Fin k]→L[ℝ] ℂ :=
  ((η (g p)).restrictScalars ℝ).compContinuousLinearMap
    (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, ComplexSpace m) g S p)

private theorem pullbackForm_local
    {η : ComplexForm m X k} {g : E → X} {S : Set E}
    (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ComplexSpace m) ∞ g S)
    (hs : UniqueDiffOn ℝ S) {p : E} (hp : p ∈ S) :
    let e := extChartAt 𝓘(ℝ, ComplexSpace m) (g p)
    let G := e ∘ g
    let β := fun y ↦ (formInChart η (g p) y).restrictScalars ℝ
    ContDiffWithinAt ℝ ∞ G S p ∧
    pullbackForm η g S =ᶠ[𝓝[S] p]
      fun q ↦ (β (G q)).compContinuousLinearMap (fderivWithin ℝ G S q) := by
  dsimp only
  let e := extChartAt 𝓘(ℝ, ComplexSpace m) (g p)
  have he : g p ∈ e.source := mem_extChartAt_source _
  have hevent : ∀ᶠ q in 𝓝[S] p, q ∈ S ∧ g q ∈ e.source :=
    (eventually_mem_nhdsWithin.and
      ((hg p hp).continuousWithinAt.tendsto (extChartAt_source_mem_nhds (I := 𝓘(ℝ, ComplexSpace m)) (g p))))
  refine ⟨contMDiffWithinAt_iff_contDiffWithinAt.mp
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, ComplexSpace m)) (n := ∞)).comp_contMDiffWithinAt p
      (hg p hp)), ?_⟩
  filter_upwards [hevent] with q hq
  have hq' : g q ∈ (extChartAt 𝓘(ℂ, ComplexSpace m) (g p)).source := hq.2
  have htarget : e (g q) ∈ (extChartAt 𝓘(ℂ, ComplexSpace m) (g p)).target :=
    e.map_source hq.2
  have hsymm := mdifferentiableWithinAt_extChartAt_symm
    (I := 𝓘(ℂ, ComplexSpace m)) htarget
  have hsymm' := hsymm.mdifferentiableAt
    (by simp)
  have hqchart : g q ∈ (chartAt (ComplexSpace m) (g p)).source := by
    simpa only [e, extChartAt_source] using hq.2
  have hchart := mdifferentiableAt_extChartAt (I := 𝓘(ℝ, ComplexSpace m)) hqchart
  have hcomp := mfderiv_comp_mfderivWithin q hchart ((hg q hq.1).mdifferentiableWithinAt (by simp))
    ((hs q hq.1).uniqueMDiffWithinAt)
  rw [mfderivWithin_eq_fderivWithin] at hcomp
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓘(ℝ, ComplexSpace m)) hq.2
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  have hrestr := (complex_mfderiv_restrict hsymm').mfderiv
  ext w
  change _ = (formInChart η (g p) (e (g q))) (fun i ↦ fderivWithin ℝ (e ∘ g) S q (w i))
  simp only [formInChart, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change (η (g q)) _ = (η (e.symm (e (g q)))) _
  rw [e.left_inv hq.2]
  congr 1
  funext i
  change _ = ((mfderiv 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace m) e.symm (e (g q))).restrictScalars ℝ)
    (fderivWithin ℝ (e ∘ g) S q (w i))
  change _ = ((mfderiv 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace m)
    (extChartAt 𝓘(ℂ, ComplexSpace m) (g p)).symm (e (g q))).restrictScalars ℝ)
    (fderivWithin ℝ (e ∘ g) S q (w i))
  have hfirst :
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, ComplexSpace m) g S q (w i) =
      mfderiv 𝓘(ℝ, ComplexSpace m) 𝓘(ℝ, ComplexSpace m) e.symm (e (g q))
        (fderivWithin ℝ (e ∘ g) S q (w i)) := by
    let D : E →L[ℝ] ComplexSpace m :=
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, ComplexSpace m) g S q
    let C : ComplexSpace m →L[ℝ] ComplexSpace m := mfderiv 𝓘(ℝ, ComplexSpace m)
      𝓘(ℝ, ComplexSpace m) e (g q)
    let Cinv : ComplexSpace m →L[ℝ] ComplexSpace m := mfderiv 𝓘(ℝ, ComplexSpace m)
      𝓘(ℝ, ComplexSpace m) e.symm (e (g q))
    have hc : fderivWithin ℝ (e ∘ g) S q (w i) = C (D (w i)) :=
      DFunLike.congr_fun hcomp (w i)
    have hi : Cinv (C (D (w i))) = D (w i) := DFunLike.congr_fun hinv (D (w i))
    exact ((congrArg (fun v : ComplexSpace m ↦ Cinv v) hc).trans hi).symm
  exact hfirst.trans (DFunLike.congr_fun hrestr _)

-- Compute the exterior derivative in a real chart, then use the complex exterior derivative of the holomorphic coefficients.
private theorem pullbackForm_differential
    {η : ComplexForm m X k} {g : E → X} {S : Set E}
    (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ComplexSpace m) ∞ g S)
    (hs : UniqueDiffOn ℝ S) {p : E} (hp : p ∈ S) (hpc : p ∈ closure (interior S))
    (hη : AnalyticAt ℂ (formInChart η (g p)) (extChartAt 𝓘(ℂ, ComplexSpace m) (g p) (g p))) :
    DifferentiableWithinAt ℝ (pullbackForm η g S) S p ∧
    ∀ w, extDerivWithin (pullbackForm η g S) S p w =
      extDeriv (formInChart η (g p)) (extChartAt 𝓘(ℂ, ComplexSpace m) (g p) (g p))
        (fun i ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, ComplexSpace m) g S p (w i)) := by
  obtain ⟨hG, heq⟩ := pullbackForm_local hg hs hp (η := η)
  let e := extChartAt 𝓘(ℝ, ComplexSpace m) (g p)
  let G := e ∘ g
  let β := fun y ↦ (formInChart η (g p) y).restrictScalars ℝ
  let R : ((ComplexSpace m) [⋀^Fin k]→L[ℂ] ℂ) →L[ℝ] ((ComplexSpace m) [⋀^Fin k]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  have hβ : DifferentiableAt ℝ β (G p) := by
    change DifferentiableAt ℝ (R ∘ formInChart η (g p)) (G p)
    exact R.differentiableAt.comp _ (hη.differentiableAt.restrictScalars ℝ)
  refine ⟨?_, ?_⟩
  · apply DifferentiableWithinAt.congr_of_eventuallyEq _ heq (heq.self_of_nhdsWithin hp)
    apply DifferentiableWithinAt.continuousAlternatingMapCompContinuousLinearMap
    · exact hβ.comp_differentiableWithinAt _ (hG.differentiableWithinAt (by simp))
    · exact (hG.fderivWithin_right hs (show (1 : ℕ∞ω) + 1 ≤ ∞ by decide) hp).differentiableWithinAt
        one_ne_zero
  · intro w
    rw [heq.extDerivWithin_eq_of_mem hp]
    have hext := extDerivWithin_pullback (t := univ) hβ.differentiableWithinAt hG
      (by rw [minSmoothness_of_isRCLikeNormedField]; decide) hs hpc hp (mapsTo_univ _ _)
    rw [extDerivWithin_univ] at hext
    rw [hext]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hη' : DifferentiableAt ℂ (formInChart η (g p)) (G p) := hη.differentiableAt
    rw [exterior_restrict_real (x := G p) hη']
    have hcomp := mfderiv_comp_mfderivWithin p
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, ComplexSpace m)) (mem_chart_source _ (g p)))
      ((hg p hp).mdifferentiableWithinAt (by simp)) ((hs p hp).uniqueMDiffWithinAt)
    rw [mfderivWithin_eq_fderivWithin, mfderiv_extChartAt_self] at hcomp
    have hvec (u : E) : fderivWithin ℝ G S p u =
        mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, ComplexSpace m) g S p u :=
      DFunLike.congr_fun hcomp u
    exact congrArg _ (funext fun i ↦ hvec (w i))

private theorem pullbackForm_eval_contDiff
    {η : ComplexForm m X k} {g : E → X} {S : Set E}
    (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ComplexSpace m) ∞ g S)
    (hs : UniqueDiffOn ℝ S) {p : E} (hp : p ∈ S)
    (hη : AnalyticAt ℂ (formInChart η (g p)) (extChartAt 𝓘(ℂ, ComplexSpace m) (g p) (g p)))
    (w : Fin k → E) : ContDiffWithinAt ℝ 1 (fun q ↦ pullbackForm η g S q w) S p := by
  obtain ⟨hG, heq⟩ := pullbackForm_local hg hs hp (η := η)
  let e := extChartAt 𝓘(ℝ, ComplexSpace m) (g p)
  let G := e ∘ g
  let β := fun y ↦ (formInChart η (g p) y).restrictScalars ℝ
  let convertCLM : ((ComplexSpace m) [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ComplexSpace m) ℂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapLI.toContinuousLinearMap
  have hβ : ContDiffAt ℝ 1 β (G p) :=
    (ContinuousAlternatingMap.restrictScalarsLI (𝕜 := ℂ) ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp _
      (hη.contDiffAt.restrict_scalars ℝ)
  have hD : ContDiffWithinAt ℝ 1 (fderivWithin ℝ G S) S p :=
    hG.fderivWithin_right hs (show (1 : ℕ∞ω) + 1 ≤ ∞ by decide) hp
  have hpair : ContDiffWithinAt ℝ 1
      (fun q ↦ (β (G q), fun i ↦ fderivWithin ℝ G S q (w i))) S p :=
    (hβ.comp_contDiffWithinAt _ (hG.of_le (by simp))).prodMk
      (contDiffWithinAt_pi.mpr fun i ↦ hD.clm_apply contDiffWithinAt_const)
  have hpoly : ContDiffAt ℝ 1 (fun (x : ((ComplexSpace m) [⋀^Fin k]→L[ℝ] ℂ) × (Fin k → ComplexSpace m)) ↦
      x.1 x.2) (β (G p), fun i ↦ fderivWithin ℝ G S p (w i)) :=
    convertCLM.analyticAt_uncurry_of_multilinear.contDiffAt
  exact (hpoly.comp_contDiffWithinAt p hpair).congr_of_eventuallyEq_of_mem
    (heq.mono fun q h ↦ congrArg (fun a : E [⋀^Fin k]→L[ℝ] ℂ ↦ a w) h) hp

end Pullback

private theorem pullbackForm_comp {E E' X : Type*} {m k : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]
    {η : ComplexForm m X k} {g : E → X} {g' : E' → X} {a : E' → E}
    {T : Set E'} {S : Set E} {p : E'} {L : E' →L[ℝ] E}
    (hp : p ∈ T) (hT : UniqueDiffWithinAt ℝ T p)
    (ha : HasFDerivWithinAt a L T p) (hmap : MapsTo a T S)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ComplexSpace m) g S (a p))
    (heq : EqOn g' (g ∘ a) T) (w : Fin k → E') :
    pullbackForm η g' T p w = pullbackForm η g S (a p) (fun i ↦ L (w i)) := by
  have hcomp := hg.hasMFDerivWithinAt.comp p ha.hasMFDerivWithinAt hmap
  have hder := hcomp.mfderivWithin hT.uniqueMDiffWithinAt
  have hcongr := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, E')) (I' := 𝓘(ℝ, ComplexSpace m)) heq hp
  change ((η (g' p)).restrictScalars ℝ)
      (fun i ↦ mfderivWithin 𝓘(ℝ, E') 𝓘(ℝ, ComplexSpace m) g' T p (w i)) =
    ((η (g (a p))).restrictScalars ℝ)
      (fun i ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, ComplexSpace m) g S (a p) (L (w i)))
  have hx : g' p = g (a p) := heq hp
  rw [hx]
  apply congrArg
  funext i
  exact DFunLike.congr_fun (hcongr.trans hder) (w i)

private def cubeFrame (H : Type*) [Zero H] (k : ℕ) : Fin k → H × CubeSpace k :=
  fun i ↦ (0, Pi.single i 1)

-- The difference of the two lifted base vectors is vertical after multiplying the second by I.
private theorem vertical_defect {n m k : ℕ}
    {L : ComplexSpace m →L[ℂ] ComplexSpace n}
    {β : (ComplexSpace m) [⋀^Fin (k + 1)]→L[ℂ] ℂ}
    (hβ : ∀ w : Fin (k + 1) → ComplexSpace m, (∀ j, L (w j) = 0) → β w = 0)
    (x y : ComplexSpace m) (w : Fin k → ComplexSpace m)
    (hxy : L x = Complex.I • L y) (hw : ∀ j, L (w j) = 0) :
    β (Fin.cons x w) = Complex.I • β (Fin.cons y w) := by
  have hz : β (Fin.cons (x - Complex.I • y) w) = 0 := by
    apply hβ
    refine Fin.cases ?_ hw
    simp [map_sub, hxy]
  have hsub := β.map_vecCons_sub x (Complex.I • y) w
  change β (Fin.cons (x - Complex.I • y) w) =
    β (Fin.cons x w) - β (Fin.cons (Complex.I • y) w) at hsub
  rw [hsub] at hz
  have heq : β (Fin.cons (Complex.I • y) w) = Complex.I • β (Fin.cons y w) := by
    simpa only [Fin.update_cons_zero] using β.map_update_smul (Fin.cons y w) 0 Complex.I y
  exact (sub_eq_zero.mp hz).trans heq

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
  {k : ℕ} {S : Set (H × CubeSpace (k + 1))} {p : H × CubeSpace (k + 1)}
  {A : H × CubeSpace (k + 1) → (H × CubeSpace (k + 1)) [⋀^Fin (k + 1)]→L[ℝ] ℂ}

private noncomputable def faceDefect
    (A : H × CubeSpace (k + 1) → (H × CubeSpace (k + 1)) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
    (v : H) (i : Fin (k + 1)) (p : H × CubeSpace (k + 1)) : ℂ :=
  A p (Fin.cons (Complex.I • v, 0) (i.removeNth (cubeFrame H (k + 1)))) -
    Complex.I • A p (Fin.cons (v, 0) (i.removeNth (cubeFrame H (k + 1))))


-- The exterior derivative expansion turns the base derivative defect into a signed sum of derivatives along the cube coordinates.
private theorem pointwise_defect (hA : DifferentiableWithinAt ℝ A S p)
    (hs : UniqueDiffWithinAt ℝ S p) (v : H)
    (hCR : extDerivWithin A S p (Fin.cons (Complex.I • v, 0) (cubeFrame H (k + 1))) =
      Complex.I • extDerivWithin A S p (Fin.cons (v, 0) (cubeFrame H (k + 1)))) :
    fderivWithin ℝ (fun q ↦ A q (cubeFrame H (k + 1))) S p (Complex.I • v, 0) -
      Complex.I • fderivWithin ℝ (fun q ↦ A q (cubeFrame H (k + 1))) S p (v, 0) =
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
      fderivWithin ℝ (faceDefect A v i) S p (cubeFrame H (k + 1) i) := by
  have h_exp (u : H) : extDerivWithin A S p (Fin.cons (u, 0) (cubeFrame H (k + 1))) =
      fderivWithin ℝ (fun q ↦ A q (cubeFrame H (k + 1))) S p (u, 0) -
        ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val • fderivWithin ℝ
          (fun q ↦ A q (Fin.cons (u, 0) (i.removeNth (cubeFrame H (k + 1))))) S p
          (cubeFrame H (k + 1) i) := by
    rw [extDerivWithin_apply hA hs, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero,
      Fin.val_succ, Fin.cons_succ, Fin.removeNth, Fin.cons_comp_succ_succAbove]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, mul_neg_one, neg_smul]
    change -((-1 : ℤ) ^ i.val • fderivWithin ℝ (fun q ↦ A q
      (Fin.cons (u, 0) (cubeFrame H (k + 1)) ∘ i.succ.succAbove)) S p
      (cubeFrame H (k + 1) i)) = _
    rw [Fin.cons_comp_succ_succAbove]

  rw [h_exp, h_exp] at hCR
  simp only [smul_sub, Finset.smul_sum, smul_comm (Complex.I : ℂ)] at hCR
  have hterm (i : Fin (k + 1)) :
      fderivWithin ℝ (faceDefect A v i) S p (cubeFrame H (k + 1) i) =
      fderivWithin ℝ (fun q ↦ A q (Fin.cons (Complex.I • v, 0)
        (i.removeNth (cubeFrame H (k + 1))))) S p (cubeFrame H (k + 1) i) -
      Complex.I • fderivWithin ℝ (fun q ↦ A q (Fin.cons (v, 0)
        (i.removeNth (cubeFrame H (k + 1))))) S p (cubeFrame H (k + 1) i) := by
    let f := fun q ↦ A q (Fin.cons (Complex.I • v, 0) (i.removeNth (cubeFrame H (k + 1))))
    let g := fun q ↦ A q (Fin.cons (v, 0) (i.removeNth (cubeFrame H (k + 1))))
    have hf : DifferentiableWithinAt ℝ f S p := hA.continuousAlternatingMap_apply_const _
    have hg : DifferentiableWithinAt ℝ g S p := hA.continuousAlternatingMap_apply_const _
    change fderivWithin ℝ (fun q ↦ f q - Complex.I • g q) S p _ =
      fderivWithin ℝ f S p _ - Complex.I • fderivWithin ℝ g S p _
    rw [fderivWithin_fun_sub hs hf (hg.fun_const_smul Complex.I),
      fderivWithin_fun_const_smul hs hg]
    rfl
  simp only [hterm, smul_sub, Finset.sum_sub_distrib]
  simp only [← smul_comm (Complex.I : ℂ), ← Finset.smul_sum] at hCR
  simp only [← smul_comm (Complex.I : ℂ), ← Finset.smul_sum]
  abel_nf at hCR ⊢
  linear_combination hCR

end


private theorem cube_interior_nonempty (k : ℕ) : (interior (unitCube k)).Nonempty := by
  rw [unitCube, ← Set.pi_univ_Icc, interior_pi_set finite_univ]
  refine ⟨fun _ ↦ 1 / 2, fun i _ ↦ ?_⟩
  simp only [Pi.zero_apply, Pi.one_apply, interior_Icc, mem_Ioo]
  constructor <;> norm_num

private theorem prod_cube_mem_closure_interior {H : Type*} [TopologicalSpace H]
    {k : ℕ} {S : Set H} (hS : IsOpen S) {p : H × CubeSpace k}
    (hp : p ∈ S ×ˢ unitCube k) : p ∈ closure (interior (S ×ˢ unitCube k)) := by
  rw [interior_prod_eq, hS.interior_eq, closure_prod_eq]
  refine ⟨subset_closure hp.1, ?_⟩
  have hcl : closure (interior (unitCube k)) = closure (unitCube k) :=
    (convex_Icc (0 : CubeSpace k) 1).closure_interior_eq_closure_of_nonempty_interior (𝕜 := ℝ)
      (cube_interior_nonempty k)
  rw [hcl]
  exact subset_closure hp.2

section
variable {n m d k : ℕ} {X F : Type*}
  [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]
  [IsManifold 𝓘(ℂ, ComplexSpace m) ω X] [IsManifold 𝓘(ℝ, ComplexSpace m) ∞ X]
  [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin d)) F]
  (f : X → UnitDisc n)
  (hf : ContMDiff 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace n) ω f)
  (τ : (UnitDisc n × F) ≃ₘ⟮
    (𝓘(ℝ, ComplexSpace n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, ComplexSpace m)⟯ X)
  (hτ : ∀ p : UnitDisc n × F, f (τ p) = p.1)
  (U : Opens (UnitDisc n))
  (η : ComplexForm m X k)
  (hη : IsHolomorphicFormOn η (f ⁻¹' (U : Set (UnitDisc n))))
  (q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) k)

include f hτ hη in
private theorem cubeFamily_analyticInChart {p : ComplexSpace n × CubeSpace k}
    (hp : p ∈ ambientOpen U ×ˢ unitCube k) :
    AnalyticAt ℂ (formInChart η (cubeFamily τ q p))
      (extChartAt 𝓘(ℂ, ComplexSpace m) (cubeFamily τ q p) (cubeFamily τ q p)) := by
  let x := cubeFamily τ q p
  let e := extChartAt 𝓘(ℂ, ComplexSpace m) x
  have hx : x ∈ e.source := mem_extChartAt_source _
  have hmem : x ∈ f ⁻¹' (U : Set (UnitDisc n)) := by
    change f (τ (discPoint p.1, extendCube q p.2)) ∈ (U : Set (UnitDisc n))
    exact (hτ _).symm ▸ discPoint_mem hp.1
  apply hη x (e x)
  refine ⟨e.map_source hx, ?_⟩
  change e.symm (e x) ∈ f ⁻¹' (U : Set (UnitDisc n))
  rw [e.left_inv hx]
  exact hmem

include hf hτ in
private theorem cubeFamily_mfderiv_base {p : ComplexSpace n × CubeSpace k}
    (hp : p ∈ ambientOpen U ×ˢ unitCube k) :
    let S := ambientOpen U ×ˢ unitCube k
    let g := cubeFamily τ q
    ∀ w : ComplexSpace n × CubeSpace k,
      mfderiv 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace n) f (g p)
        (mfderivWithin 𝓘(ℝ, ComplexSpace n × CubeSpace k) 𝓘(ℝ, ComplexSpace m) g S p w) =
      mfderiv 𝓘(ℂ, ComplexSpace n) 𝓘(ℂ, ComplexSpace n)
        (discPoint : ComplexSpace n → UnitDisc n) p.1 w.1 := by
  dsimp only
  let S := ambientOpen U ×ˢ unitCube k
  let g := cubeFamily τ q
  have hu := ((isOpen_ambientOpen U).uniqueDiffOn.prod (uniqueDiffOn_unitCube k) p hp).uniqueMDiffWithinAt
  have hfR := complex_mfderiv_restrict (hf.mdifferentiableAt (by simp) (x := g p))
  have hd : MDifferentiableAt 𝓘(ℂ, ComplexSpace n) 𝓘(ℂ, ComplexSpace n) discPoint p.1 :=
    (((smooth_discPoint (𝕜 := ℂ) (S := ambientOpen U) (fun _ h ↦ ambientOpen_disc h)) p.1 hp.1).contMDiffAt
      ((isOpen_ambientOpen U).mem_nhds hp.1)).mdifferentiableAt (by simp)
  have hdR := complex_mfderiv_restrict hd
  have hg := (smooth_cubeFamily τ q U p hp).mdifferentiableWithinAt (by simp)
  have hl := (hfR.comp_hasMFDerivWithinAt p hg.hasMFDerivWithinAt).mfderivWithin hu
  have hfst := (ContinuousLinearMap.fst ℝ (ComplexSpace n) (CubeSpace k)).hasFDerivAt (x := p)
  have hr := (hdR.comp_hasMFDerivWithinAt p hfst.hasFDerivWithinAt.hasMFDerivWithinAt).mfderivWithin hu
  have hcomp : f ∘ g = discPoint ∘ Prod.fst := funext fun x ↦ hτ (discPoint x.1, extendCube q x.2)
  intro w
  have hl' := DFunLike.congr_fun hl w
  have hr' := DFunLike.congr_fun hr w
  exact hl'.symm.trans ((congrArg (fun h : (ComplexSpace n × CubeSpace k) → UnitDisc n ↦
    mfderivWithin 𝓘(ℝ, ComplexSpace n × CubeSpace k) 𝓘(ℝ, ComplexSpace n) h S p w) hcomp).trans hr')

include hf hτ hη in
private theorem cubeFamily_exterior_CR
    (hclosed : IsFiberwiseClosed f η (f ⁻¹' (U : Set (UnitDisc n))))
    {p : ComplexSpace n × CubeSpace k} (hp : p ∈ ambientOpen U ×ˢ unitCube k)
    (v : ComplexSpace n) :
    let S := ambientOpen U ×ˢ unitCube k
    let A := pullbackForm η (cubeFamily τ q) S
    extDerivWithin A S p (Fin.cons (Complex.I • v, 0) (cubeFrame (ComplexSpace n) k)) =
      Complex.I • extDerivWithin A S p (Fin.cons (v, 0) (cubeFrame (ComplexSpace n) k)) := by
  dsimp only
  let S := ambientOpen U ×ˢ unitCube k
  let g := cubeFamily τ q
  let D : ComplexSpace n × CubeSpace k →L[ℝ] ComplexSpace m := mfderivWithin 𝓘(ℝ, ComplexSpace n × CubeSpace k) 𝓘(ℝ, ComplexSpace m) g S p
  have hdiff := (pullbackForm_differential (smooth_cubeFamily τ q U)
    ((isOpen_ambientOpen U).uniqueDiffOn.prod (uniqueDiffOn_unitCube k)) hp
    (prod_cube_mem_closure_interior (isOpen_ambientOpen U) hp)
    (cubeFamily_analyticInChart f τ hτ U η hη q hp)).2
  rw [hdiff, hdiff]
  have hgmem : g p ∈ f ⁻¹' (U : Set (UnitDisc n)) := by
    change f (τ (discPoint p.1, extendCube q p.2)) ∈ (U : Set (UnitDisc n))
    exact (hτ _).symm ▸ discPoint_mem hp.1
  have hh (u : ComplexSpace n) :
      (fun i ↦ D (Fin.cons (α := fun _ ↦ ComplexSpace n × CubeSpace k) (u, 0) (cubeFrame (ComplexSpace n) k) i)) =
        Fin.cons (D (u,0)) (fun i ↦ D (cubeFrame (ComplexSpace n) k i)) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  let β := extDeriv (formInChart η (g p)) (extChartAt 𝓘(ℂ, ComplexSpace m) (g p) (g p))
  change β (fun i ↦ D (Fin.cons (α := fun _ ↦ ComplexSpace n × CubeSpace k) (Complex.I • v, 0) (cubeFrame (ComplexSpace n) k) i)) =
    Complex.I • β (fun i ↦ D (Fin.cons (α := fun _ ↦ ComplexSpace n × CubeSpace k) (v, 0) (cubeFrame (ComplexSpace n) k) i))
  rw [hh (Complex.I • v), hh v]
  apply vertical_defect (hclosed (g p) hgmem)
  · have h₁ := cubeFamily_mfderiv_base f hf τ hτ U q hp (Complex.I • v, 0)
    have h₂ := cubeFamily_mfderiv_base f hf τ hτ U q hp (v, 0)
    exact h₁.trans ((map_smul _ _ _).trans (congrArg (Complex.I • ·) h₂.symm))
  · intro i
    exact (cubeFamily_mfderiv_base f hf τ hτ U q hp (cubeFrame (ComplexSpace n) k i)).trans (map_zero _)

end

private noncomputable def insertDirection {k : ℕ} (j : Fin (k + 1)) :
    CubeSpace k →L[ℝ] CubeSpace (k + 1) :=
  ContinuousLinearMap.pi (Fin.insertNth j 0 (fun i ↦ ContinuousLinearMap.proj i))

private theorem insertDirection_apply {k : ℕ} (j : Fin (k + 1)) (u : CubeSpace k) :
    insertDirection j u = j.insertNth 0 u := by
  ext i
  refine Fin.succAboveCases j ?_ (fun a ↦ ?_) i <;> simp [insertDirection]

private theorem insertDirection_single {k : ℕ} (j : Fin (k + 1)) (i : Fin k) :
    insertDirection j (Pi.single i 1) = Pi.single (j.succAbove i) 1 := by
  rw [insertDirection_apply]
  ext a
  refine Fin.succAboveCases j ?_ (fun b ↦ ?_) a
  · rw [Fin.insertNth_apply_same, Pi.single_eq_of_ne (Fin.succAbove_ne j i).symm]
  · rw [Fin.insertNth_apply_succAbove]
    by_cases h : b = i
    · subst b
      simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e ↦ h (Fin.succAbove_right_injective e))]

private theorem hasFDerivAt_faceMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} (j : Fin (k + 1)) (b : Bool) (p : H × CubeSpace k) :
    HasFDerivAt (fun x : H × CubeSpace k ↦ (x.1, j.insertNth (if b then 1 else 0) x.2))
      ((ContinuousLinearMap.fst ℝ H (CubeSpace k)).prod
        ((insertDirection j).comp (ContinuousLinearMap.snd ℝ H (CubeSpace k)))) p := by
  let L : H × CubeSpace k →L[ℝ] H × CubeSpace (k + 1) :=
    (ContinuousLinearMap.fst ℝ H (CubeSpace k)).prod
      ((insertDirection j).comp (ContinuousLinearMap.snd ℝ H (CubeSpace k)))
  have h := L.hasFDerivAt (x := p) |>.add_const (0, j.insertNth (if b then 1 else 0) 0)
  have he : (fun x : H × CubeSpace k ↦ (x.1, j.insertNth (if b then 1 else 0) x.2)) =
      (fun x : H × CubeSpace k ↦ L x + (0, j.insertNth (if b then 1 else 0) 0)) := by
    funext x
    change (x.1, j.insertNth (if b then 1 else 0) x.2) =
      (x.1 + 0, insertDirection j x.2 + j.insertNth (if b then 1 else 0) 0)
    rw [add_zero, insertDirection_apply]
    congr 1
    ext a
    refine Fin.succAboveCases j ?_ (fun i ↦ ?_) a <;> simp
  rw [he]
  exact h

section
variable {n m d l k : ℕ} {X F : Type*}
  [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]
  [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin d)) F]
  (τ : (UnitDisc n × F) ≃ₘ⟮
    (𝓘(ℝ, ComplexSpace n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, ComplexSpace m)⟯ X)
  (U : Opens (UnitDisc n)) (η : ComplexForm m X k)

private theorem integrateCube_eq_family
    (q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) k)
    {z : ComplexSpace n} (hz : z ∈ ambientOpen U) :
    integrateCube η (fun y ↦ τ (discPoint z, q y)) =
      ∫ t in unitCube k, pullbackForm η (cubeFamily τ q) (ambientOpen U ×ˢ unitCube k)
        (z,t) (cubeFrame (ComplexSpace n) k) := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  let a : CubeSpace k → ComplexSpace n × CubeSpace k := fun u ↦ (z, u)
  let L := ContinuousLinearMap.inr ℝ (ComplexSpace n) (CubeSpace k)
  have ha : HasFDerivAt a L t := by
    simpa only [a, L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
      (L.hasFDerivAt (x := t).add_const (z, 0))
  have hm : MapsTo a (unitCube k) (ambientOpen U ×ˢ unitCube k) := fun u hu ↦ ⟨hz, hu⟩
  have heq : EqOn (extendCube (fun y ↦ τ (discPoint z, q y))) (cubeFamily τ q ∘ a) (unitCube k) := by
    intro u hu
    rw [extendCube_mem _ _ hu]
    change _ = τ (discPoint z, extendCube q u)
    rw [extendCube_mem _ _ hu]
  have hg := (smooth_cubeFamily τ q U (a t) (hm ht)).mdifferentiableWithinAt (by simp)
  have h := pullbackForm_comp (η := η) ht (uniqueDiffOn_unitCube k t ht)
    ha.hasFDerivWithinAt hm hg heq (Pi.basisFun ℝ (Fin k))
  change pullbackForm η (extendCube (fun y ↦ τ (discPoint z, q y))) (unitCube k) t
    (Pi.basisFun ℝ (Fin k)) = _
  refine h.trans ?_
  congr 1
  funext i
  simp [L, cubeFrame, Pi.basisFun_apply]


end

section
variable {n m d l : ℕ} {X F : Type*}
  [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]
  [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin d)) F]
  (τ : (UnitDisc n × F) ≃ₘ⟮
    (𝓘(ℝ, ComplexSpace n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, ComplexSpace m)⟯ X)
  (U : Opens (UnitDisc n)) (η : ComplexForm m X (l + 1))

private noncomputable def lowerDefect
    (q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) l)
    (v : ComplexSpace n) (p : ComplexSpace n × CubeSpace l) : ℂ :=
  let A := pullbackForm η (cubeFamily τ q) (ambientOpen U ×ˢ unitCube l)
  A p (Fin.cons (Complex.I • v, 0) (cubeFrame (ComplexSpace n) l)) -
    Complex.I • A p (Fin.cons (v, 0) (cubeFrame (ComplexSpace n) l))

private theorem lowerDefect_face
    (q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) (l + 1))
    (j : Fin (l + 1)) (b : Bool) (v : ComplexSpace n)
    (p : ComplexSpace n × CubeSpace l) (hp : p ∈ ambientOpen U ×ˢ unitCube l) :
    lowerDefect τ U η (cubeFace q j b) v p =
      faceDefect (pullbackForm η (cubeFamily τ q) (ambientOpen U ×ˢ unitCube (l + 1))) v j
        (p.1, j.insertNth (if b then 1 else 0) p.2) := by
  let a : ComplexSpace n × CubeSpace l → ComplexSpace n × CubeSpace (l + 1) :=
    fun x ↦ (x.1, j.insertNth (if b then 1 else 0) x.2)
  have ha := hasFDerivAt_faceMap j b p
  have hm : MapsTo a (ambientOpen U ×ˢ unitCube l) (ambientOpen U ×ˢ unitCube (l + 1)) :=
    fun x hx ↦ ⟨hx.1, (facePoint j b ⟨x.2, hx.2⟩).property⟩
  have heq : EqOn (cubeFamily τ (cubeFace q j b)) (cubeFamily τ q ∘ a)
      (ambientOpen U ×ˢ unitCube l) := by
    intro x hx
    change τ (discPoint x.1, extendCube (cubeFace q j b) x.2) =
      τ (discPoint x.1, extendCube q (a x).2)
    rw [extendCube_mem _ _ hx.2, extendCube_mem _ _ (hm hx).2]
    rfl
  have hT := (isOpen_ambientOpen U).uniqueDiffOn.prod (uniqueDiffOn_unitCube l) p hp
  have hg := (smooth_cubeFamily τ q U (a p) (hm hp)).mdifferentiableWithinAt (by simp)
  have hws (u : ComplexSpace n) :
      pullbackForm η (cubeFamily τ (cubeFace q j b)) (ambientOpen U ×ˢ unitCube l) p
        (Fin.cons (u,0) (cubeFrame (ComplexSpace n) l)) =
      pullbackForm η (cubeFamily τ q) (ambientOpen U ×ˢ unitCube (l + 1)) (a p)
        (Fin.cons (u,0) (j.removeNth (cubeFrame (ComplexSpace n) (l + 1)))) := by
    rw [pullbackForm_comp hp hT ha.hasFDerivWithinAt hm hg heq]
    congr 1
    funext i
    refine Fin.cases ?_ (fun c ↦ ?_) i
    · simp
    · simp [cubeFrame, Fin.removeNth, insertDirection_single]
  exact congrArg₂ (fun x y : ℂ ↦ x - Complex.I • y) (hws (Complex.I • v)) (hws v)

end

section
variable {n m d l : ℕ} {X F : Type*}
  [TopologicalSpace X] [ChartedSpace (ComplexSpace m) X]
  [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin d)) F]
  (τ : (UnitDisc n × F) ≃ₘ⟮
    (𝓘(ℝ, ComplexSpace n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, ComplexSpace m)⟯ X)
  (U : Opens (UnitDisc n)) (η : ComplexForm m X (l + 1))

-- A degenerate cube factors through the map that sets its redundant coordinate to zero.
private theorem lowerDefect_degenerate
    (q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) l)
    (j : Fin l) (hj : ∀ s t : unitCube l, (∀ a : Fin l, a ≠ j → s.val a = t.val a) → q s = q t)
    (v : ComplexSpace n) (p : ComplexSpace n × CubeSpace l)
    (hp : p ∈ ambientOpen U ×ˢ unitCube l) :
    lowerDefect τ U η q v p = 0 := by
  let S := ambientOpen U ×ˢ unitCube l
  let P : CubeSpace l →L[ℝ] CubeSpace l :=
    ContinuousLinearMap.pi fun i ↦ if i = j then 0 else ContinuousLinearMap.proj i
  have hP (t : CubeSpace l) (i : Fin l) : P t i = if i = j then 0 else t i := by
    by_cases h : i = j <;> simp [P, h]
  let a : (ComplexSpace n × CubeSpace l) →L[ℝ] (ComplexSpace n × CubeSpace l) :=
    (ContinuousLinearMap.fst ℝ (ComplexSpace n) (CubeSpace l)).prod
      (P.comp (ContinuousLinearMap.snd ℝ (ComplexSpace n) (CubeSpace l)))
  have hm : MapsTo a S S := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change P x.2 ∈ unitCube l
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rw [hP]
    · split_ifs with h
      · simp
      · exact hx.2.1 i
    · split_ifs with h
      · simp
      · exact hx.2.2 i
  have heq : EqOn (cubeFamily τ q) (cubeFamily τ q ∘ a) S := by
    intro x hx
    change τ (discPoint x.1, extendCube q x.2) = τ (discPoint x.1, extendCube q (P x.2))
    have hpt : P x.2 ∈ unitCube l := (hm hx).2
    rw [extendCube_mem _ _ hx.2, extendCube_mem _ _ hpt]
    exact congrArg (fun y : F ↦ τ (discPoint x.1, y))
      (hj ⟨x.2, hx.2⟩ ⟨P x.2, hpt⟩ (fun i hi ↦ ((hP x.2 i).trans (if_neg hi)).symm))
  have hT := (isOpen_ambientOpen U).uniqueDiffOn.prod (uniqueDiffOn_unitCube l) p hp
  have hg := (smooth_cubeFamily τ q U (a p) (hm hp)).mdifferentiableWithinAt (by simp)
  have hz (u : ComplexSpace n) :
      pullbackForm η (cubeFamily τ q) S p (Fin.cons (u,0) (cubeFrame (ComplexSpace n) l)) = 0 := by
    rw [pullbackForm_comp hp hT a.hasFDerivAt.hasFDerivWithinAt hm hg heq]
    apply ContinuousAlternatingMap.map_coord_zero _ j.succ
    change (0, P (Pi.single j 1)) = 0
    congr 1
    funext i
    rw [hP]
    by_cases hi : i = j
    · simp [hi]
    · simp [hi, Pi.single_eq_of_ne hi]
  calc
    lowerDefect τ U η q v p = 0 - Complex.I • (0 : ℂ) :=
      congrArg₂ (fun x y : ℂ ↦ x - Complex.I • y) (hz (Complex.I • v)) (hz v)
    _ = 0 := by simp

end

private noncomputable def integratedDerivative {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {k : ℕ} (s : Set H) (g : H × CubeSpace k → ℂ) (z : H) :
    H →L[ℝ] ℂ :=
  ∫ t in unitCube k, (fderivWithin ℝ g (s ×ˢ unitCube k) (z,t)).comp
    (ContinuousLinearMap.inl ℝ H (CubeSpace k))

private theorem integratedDerivative_apply {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {k : ℕ} {s : Set H} (hs : IsOpen s) {z : H} (hz : z ∈ s)
    {g : H × CubeSpace k → ℂ} (hg : ContDiffOn ℝ 1 g (s ×ˢ unitCube k)) (v : H) :
    integratedDerivative s g z v =
      ∫ t in unitCube k, fderivWithin ℝ g (s ×ˢ unitCube k) (z,t) (v,0) := by
  have hcont : ContinuousOn (fun t ↦ (fderivWithin ℝ g (s ×ˢ unitCube k) (z,t)).comp
      (ContinuousLinearMap.inl ℝ H (CubeSpace k))) (unitCube k) := by
    apply ContinuousOn.clm_comp _ continuousOn_const
    exact (hg.continuousOn_fderivWithin (hs.uniqueDiffOn.prod (uniqueDiffOn_unitCube k)) le_rfl).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hz, ht⟩)
  exact ContinuousLinearMap.integral_apply (hcont.integrableOn_compact isCompact_Icc) v

private theorem fderivWithin_vertical_slice {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {k : ℕ} {s : Set H} {z : H} (hz : z ∈ s)
    {g : H × CubeSpace k → ℂ} {t : CubeSpace k} (ht : t ∈ unitCube k)
    (hg : DifferentiableWithinAt ℝ g (s ×ˢ unitCube k) (z,t)) (v : CubeSpace k) :
    fderivWithin ℝ (fun u ↦ g (z, u)) (unitCube k) t v =
      fderivWithin ℝ g (s ×ˢ unitCube k) (z,t) (0,v) := by
  have hs : HasFDerivAt (fun u : CubeSpace k ↦ (z,u)) (ContinuousLinearMap.inr ℝ H (CubeSpace k)) t := by
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
      ((ContinuousLinearMap.inr ℝ H (CubeSpace k)).hasFDerivAt (x := t).add_const (z,0))
  have h := hg.hasFDerivWithinAt.comp t hs.hasFDerivWithinAt
    (show MapsTo (fun u ↦ (z,u)) (unitCube k) (s ×ˢ unitCube k) from fun _ hu ↦ ⟨hz, hu⟩)
  have he := DFunLike.congr_fun (h.fderivWithin (uniqueDiffOn_unitCube k t ht)) v
  exact he

private theorem integrated_boundary_defect {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedSpace ℂ H] {k : ℕ} {s : Set H} (hs : IsOpen s) {z : H} (hz : z ∈ s)
    {A : H × CubeSpace (k + 1) → (H × CubeSpace (k + 1)) [⋀^Fin (k + 1)]→L[ℝ] ℂ}
    (hd : ∀ p ∈ s ×ˢ unitCube (k + 1), DifferentiableWithinAt ℝ A (s ×ˢ unitCube (k + 1)) p)
    (hA : ∀ w, ContDiffOn ℝ 1 (fun q ↦ A q w) (s ×ˢ unitCube (k + 1))) (v : H)
    (hCR : ∀ p ∈ s ×ˢ unitCube (k + 1),
      extDerivWithin A (s ×ˢ unitCube (k + 1)) p (Fin.cons (Complex.I • v, 0) (cubeFrame H (k + 1))) =
      Complex.I • extDerivWithin A (s ×ˢ unitCube (k + 1)) p (Fin.cons (v, 0) (cubeFrame H (k + 1)))) :
    integratedDerivative s (fun q ↦ A q (cubeFrame H (k + 1))) z (Complex.I • v) -
      Complex.I • integratedDerivative s (fun q ↦ A q (cubeFrame H (k + 1))) z v =
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
      ((∫ t in unitCube k, faceDefect A v i (z, i.insertNth 1 t)) -
        ∫ t in unitCube k, faceDefect A v i (z, i.insertNth 0 t)) := by
  let S := s ×ˢ unitCube (k + 1)
  let g := fun q ↦ A q (cubeFrame H (k + 1))
  let b := fun (i : Fin (k + 1)) (t : CubeSpace (k + 1)) ↦
    (-1 : ℤ) ^ i.val • faceDefect A v i (z,t)
  have hu := hs.uniqueDiffOn.prod (uniqueDiffOn_unitCube (k + 1))
  have hg : ContDiffOn ℝ 1 g S := hA _
  have hc (u : H) : IntegrableOn (fun t ↦ fderivWithin ℝ g S (z,t) (u,0)) (unitCube (k+1)) :=
    ((hg.continuousOn_fderivWithin hu le_rfl).clm_apply continuousOn_const |>.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hz, ht⟩)).integrableOn_compact
        isCompact_Icc
  have hface (i) : ContDiffOn ℝ 1 (faceDefect A v i) S := by
    unfold faceDefect
    exact (hA _).sub ((hA _).const_smul _)
  have hb (i) : ContDiffOn ℝ 1 (b i) (unitCube (k+1)) := by
    apply ContDiffOn.const_smul
    exact (hface i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨hz, ht⟩)
  change integratedDerivative s g z _ - _ = _
  rw [integratedDerivative_apply hs hz hg, integratedDerivative_apply hs hz hg, ← integral_smul]
  change (∫ t in unitCube (k+1), fderivWithin ℝ g S (z,t) (Complex.I • v,0)) -
    (∫ t in unitCube (k+1), (Complex.I • fun u ↦ fderivWithin ℝ g S (z,u) (v,0)) t) = _
  rw [← integral_sub (hc _) (Integrable.smul Complex.I (hc v))]
  calc
    _ = ∫ t in unitCube (k+1), ∑ i : Fin (k + 1),
        fderivWithin ℝ (b i) (unitCube (k + 1)) t (Pi.single i 1) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      have hzt : (z,t) ∈ s ×ˢ unitCube (k+1) := ⟨hz, ht⟩
      have hpoint := pointwise_defect (hd (z,t) hzt) (hu (z,t) hzt) v (hCR (z,t) hzt)
      change fderivWithin ℝ g S (z,t) (Complex.I • v,0) -
        Complex.I • fderivWithin ℝ g S (z,t) (v,0) = _
      rw [hpoint]
      apply Finset.sum_congr rfl
      intro i _
      have he := fderivWithin_vertical_slice hz ht
        ((hface i).differentiableOn one_ne_zero _ ⟨hz, ht⟩) (Pi.single i 1)
      have hdiff : DifferentiableWithinAt ℝ (fun t ↦ faceDefect A v i (z,t)) (unitCube (k+1)) t :=
        ((hface i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun _ ht ↦ ⟨hz, ht⟩)).differentiableOn one_ne_zero _ ht
      change _ = fderivWithin ℝ (fun t ↦ (-1 : ℤ) ^ i.val • faceDefect A v i (z,t))
        (unitCube (k+1)) t _
      rw [fderivWithin_fun_const_smul (uniqueDiffOn_unitCube _ t ht) hdiff,
        ContinuousLinearMap.smul_apply, he]
      rfl
    _ = _ := by
      rw [cube_divergence b hb]
      apply Finset.sum_congr rfl
      intro i _
      change ((∫ t in unitCube k, (-1 : ℤ)^i.val • faceDefect A v i (z, i.insertNth 1 t)) -
        (∫ t in unitCube k, (-1 : ℤ)^i.val • faceDefect A v i (z, i.insertNth 0 t))) = _
      simp only [← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_sub]
      rw [show (∫ t in unitCube k, (-1 : ℂ)^i.val • faceDefect A v i (z, i.insertNth 1 t)) =
        (-1 : ℂ)^i.val • ∫ t in unitCube k, faceDefect A v i (z, i.insertNth 1 t) from
          integral_smul ((-1 : ℂ)^i.val) (fun t ↦ faceDefect A v i (z, i.insertNth 1 t))]
      rw [show (∫ t in unitCube k, (-1 : ℂ)^i.val • faceDefect A v i (z, i.insertNth 0 t)) =
        (-1 : ℂ)^i.val • ∫ t in unitCube k, faceDefect A v i (z, i.insertNth 0 t) from
          integral_smul ((-1 : ℂ)^i.val) (fun t ↦ faceDefect A v i (z, i.insertNth 0 t))]

private theorem integrated_zero_defect {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedSpace ℂ H] {s : Set H} (hs : IsOpen s) {z : H} (hz : z ∈ s)
    {A : H × CubeSpace 0 → (H × CubeSpace 0) [⋀^Fin 0]→L[ℝ] ℂ}
    (hd : ∀ p ∈ s ×ˢ unitCube 0, DifferentiableWithinAt ℝ A (s ×ˢ unitCube 0) p)
    (hA : ContDiffOn ℝ 1 (fun q ↦ A q (cubeFrame H 0)) (s ×ˢ unitCube 0)) (v : H)
    (hCR : ∀ p ∈ s ×ˢ unitCube 0,
      extDerivWithin A (s ×ˢ unitCube 0) p (Fin.cons (Complex.I • v, 0) (cubeFrame H 0)) =
      Complex.I • extDerivWithin A (s ×ˢ unitCube 0) p (Fin.cons (v, 0) (cubeFrame H 0))) :
    integratedDerivative s (fun q ↦ A q (cubeFrame H 0)) z (Complex.I • v) =
      Complex.I • integratedDerivative s (fun q ↦ A q (cubeFrame H 0)) z v := by
  rw [integratedDerivative_apply hs hz hA, integratedDerivative_apply hs hz hA, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hp : (z,t) ∈ s ×ˢ unitCube 0 := ⟨hz, ht⟩
  have he (u : H) :
      extDerivWithin A (s ×ˢ unitCube 0) (z,t) (Fin.cons (u, 0) (cubeFrame H 0)) =
        fderivWithin ℝ (fun q ↦ A q (cubeFrame H 0)) (s ×ˢ unitCube 0) (z,t) (u, 0) := by
    rw [extDerivWithin_apply (hd _ hp) ((hs.uniqueDiffOn.prod (uniqueDiffOn_unitCube 0)) _ hp)]
    rw [Finset.sum_eq_single (0 : Fin (0+1))]
    · have hrem :
          Fin.removeNth (α := fun _ ↦ H × CubeSpace 0) (0 : Fin 1)
            (Fin.cons (u, 0) (cubeFrame H 0)) = cubeFrame H 0 :=
        funext fun i ↦ Fin.elim0 i
      rw [hrem]
      simp
    · intro i _ hi
      exact (hi (Fin.eq_zero i)).elim
    · simp
  exact (he (Complex.I • v)).symm.trans ((hCR _ hp).trans (congrArg (Complex.I • ·) (he v)))

private def BoundaryDefect {n d : ℕ} {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) F] (k : ℕ) :
    (CubicalChain (EuclideanSpace ℝ (Fin d)) F k →ₗ[ℂ] (ComplexSpace n →L[ℝ] ℂ)) → Prop :=
  match k with
  | 0 => fun L => ∀ a v, L a (Complex.I • v) = Complex.I • L a v
  | l + 1 => fun L => ∀ v,
      ∃ B : CubicalChain (EuclideanSpace ℝ (Fin d)) F l →ₗ[ℂ] ℂ,
        degenerateChains l ≤ LinearMap.ker B ∧
        ∀ a, L a (Complex.I • v) - Complex.I • L a v = B (cubicalBoundary l a)

private theorem boundaryDefect_on_cycles {n d k : ℕ} {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) F]
    {L : CubicalChain (EuclideanSpace ℝ (Fin d)) F k →ₗ[ℂ] (ComplexSpace n →L[ℝ] ℂ)}
    (hL : BoundaryDefect k L) (a : cubicalCycles (EuclideanSpace ℝ (Fin d)) F k) :
    ∀ v, L a.val (Complex.I • v) = Complex.I • L a.val v := by
  cases k with
  | zero => exact hL a.val
  | succ l =>
    intro v
    obtain ⟨B, hB, hv⟩ := hL v
    exact sub_eq_zero.mp ((hv a.val).trans (hB a.property))

private theorem period_boundary_formula
    {n m d k : ℕ} {X F : Type*}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (ComplexSpace m) X]
    [IsManifold 𝓘(ℂ, ComplexSpace m) ω X] [IsManifold 𝓘(ℝ, ComplexSpace m) ∞ X]
    [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) F]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ F]
    (f : X → UnitDisc n) (hf : ContMDiff 𝓘(ℂ, ComplexSpace m) 𝓘(ℂ, ComplexSpace n) ω f)
    (τ : (UnitDisc n × F) ≃ₘ⟮
      (𝓘(ℝ, ComplexSpace n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, ComplexSpace m)⟯ X)
    (hτ : ∀ p : UnitDisc n × F, f (τ p) = p.1)
    (U : Opens (UnitDisc n))
    (η : ComplexForm m X k) (hη : IsHolomorphicFormOn η (f ⁻¹' (U : Set (UnitDisc n))))
    (hclosed : IsFiberwiseClosed f η (f ⁻¹' (U : Set (UnitDisc n))))
    (z : U) :
    ∃ L : CubicalChain (EuclideanSpace ℝ (Fin d)) F k →ₗ[ℂ] (ComplexSpace n →L[ℝ] ℂ),
      (∀ a, HasFDerivAt (fun w : ComplexSpace n ↦ period η (fun y ↦ τ (discPoint w, y)) a)
        (L a) z.val.val) ∧ BoundaryDefect k L := by
  classical
  let s := ambientOpen U
  let x := z.val.val
  have hs := isOpen_ambientOpen U
  have hx : x ∈ s := ⟨z.val, z.property, rfl⟩
  let A := fun q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) k ↦
    pullbackForm η (cubeFamily τ q) (s ×ˢ unitCube k)
  have hA (q) (w : Fin k → ComplexSpace n × CubeSpace k) :
      ContDiffOn ℝ 1 (fun p ↦ A q p w) (s ×ˢ unitCube k) := by
    intro p hp
    exact pullbackForm_eval_contDiff (smooth_cubeFamily τ q U)
      (hs.uniqueDiffOn.prod (uniqueDiffOn_unitCube k)) hp
      (cubeFamily_analyticInChart f τ hτ U η hη q hp) w
  have hAd (q) (p) (hp : p ∈ s ×ˢ unitCube k) :
      DifferentiableWithinAt ℝ (A q) (s ×ˢ unitCube k) p :=
    (pullbackForm_differential (smooth_cubeFamily τ q U)
      (hs.uniqueDiffOn.prod (uniqueDiffOn_unitCube k)) hp (prod_cube_mem_closure_interior hs hp)
      (cubeFamily_analyticInChart f τ hτ U η hη q hp)).1
  let Lq := fun q ↦ integratedDerivative s (fun p ↦ A q p (cubeFrame (ComplexSpace n) k)) x
  let L : CubicalChain (EuclideanSpace ℝ (Fin d)) F k →ₗ[ℂ] (ComplexSpace n →L[ℝ] ℂ) :=
    Finsupp.lift _ ℂ _ Lq
  have hLq (q) : HasFDerivAt (fun w : ComplexSpace n ↦
      integrateCube η (fun t ↦ τ (discPoint w, q t))) (Lq q) x := by
    apply (hasFDerivAt_cube_integral hs hx (hA q _)).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hx] with w hw
    exact integrateCube_eq_family τ U η q hw
  have hLsingle (q) (c : ℂ) : L (Finsupp.single q c) = c • Lq q := by
    simp [L, Finsupp.lift_apply]
  refine ⟨L, ?_, ?_⟩
  · intro a
    induction a using Finsupp.induction_linear with
    | zero =>
      simpa only [map_zero] using (hasFDerivAt_const x (c := (0 : ℂ)))
    | add a b ha hb =>
      rw [map_add]
      exact (ha.add hb).congr_of_eventuallyEq (Eventually.of_forall fun w ↦
        map_add (period η (fun y ↦ τ (discPoint w, y))) a b)
    | single q c =>
      rw [hLsingle]
      exact ((hLq q).const_smul c).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        simp [period, Finsupp.lift_apply, Function.comp_def, smul_eq_mul])
  · have hCR (q) (v : ComplexSpace n) (p) (hp : p ∈ s ×ˢ unitCube k) :
        extDerivWithin (A q) (s ×ˢ unitCube k) p
            (Fin.cons (Complex.I • v,0) (cubeFrame (ComplexSpace n) k)) =
          Complex.I • extDerivWithin (A q) (s ×ˢ unitCube k) p
            (Fin.cons (v,0) (cubeFrame (ComplexSpace n) k)) :=
      cubeFamily_exterior_CR f hf τ hτ U η hη q hclosed hp v
    clear hLq
    cases k with
    | zero =>
      intro a v
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, ContinuousLinearMap.add_apply, smul_add, ha, hb]
      | single q c =>
        rw [hLsingle, ContinuousLinearMap.smul_apply,
          integrated_zero_defect hs hx (hAd q) (hA q _) v (hCR q v),
          ContinuousLinearMap.smul_apply, smul_comm c]
    | succ l =>
      intro v
      let Bq := fun q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) l ↦
        ∫ t in unitCube l, lowerDefect τ U η q v (x,t)
      let B : CubicalChain (EuclideanSpace ℝ (Fin d)) F l →ₗ[ℂ] ℂ :=
        Finsupp.lift ℂ ℂ _ Bq
      have hBsingle (q) (c : ℂ) : B (Finsupp.single q c) = c • Bq q := by
        simp [B, Finsupp.lift_apply]
      refine ⟨B, Submodule.span_le.mpr ?_, ?_⟩
      · rintro _ ⟨q, rfl, j, hj⟩
        change B (Finsupp.single q 1) = 0
        rw [hBsingle, one_smul]
        change (∫ t in unitCube l, lowerDefect τ U η q v (x,t)) = 0
        rw [← integral_zero (G := ℂ) (μ := volume.restrict (unitCube l))]
        exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦
          lowerDefect_degenerate τ U η q j hj v (x,t) ⟨hx, ht⟩
      · have hBface (q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) (l+1))
            (i : Fin (l+1)) (b : Bool) : Bq (cubeFace q i b) =
              ∫ t in unitCube l, faceDefect (A q) v i (x, i.insertNth (if b then 1 else 0) t) :=
          setIntegral_congr_fun measurableSet_Icc fun t ht ↦
            lowerDefect_face τ U η q i b v (x,t) ⟨hx,ht⟩
        have hgen (q : SmoothCube (G := EuclideanSpace ℝ (Fin d)) (F := F) (l+1)) :
            Lq q (Complex.I • v) - Complex.I • Lq q v = B (cubicalBoundary l (Finsupp.single q 1)) := by
          rw [integrated_boundary_defect hs hx (hAd q) (hA q) v (hCR q v)]
          simp only [cubicalBoundary, Finsupp.lift_apply, Finsupp.sum_single_index,
            zero_smul, one_smul, map_sum, map_smul, map_sub, hBsingle, hBface]
          apply Finset.sum_congr rfl
          intro i _
          simp only [← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one]
          rfl
        intro a
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add, ContinuousLinearMap.add_apply, smul_add, ← ha, ← hb]
          abel
        | single q c =>
          have hc : Finsupp.single q c = c • Finsupp.single q (1 : ℂ) := by
            simp
          rw [hLsingle, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
            ← smul_comm c Complex.I, ← smul_sub, hgen, hc, map_smul, map_smul]

-- Every functional on this finite-dimensional space of cohomology classes is evaluation at a cycle.
private theorem exists_eval_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ (Module.Dual ℂ V)) [FiniteDimensional ℂ W]
    (φ : Module.Dual ℂ W) : ∃ a : V, ∀ η : W, η.val a = φ η := by
  let E : V →ₗ[ℂ] Module.Dual ℂ W := W.dualRestrict.comp (Module.Dual.eval ℂ V)
  have hrange : LinearMap.range E = ⊤ := by
    rw [← Submodule.span_eq (LinearMap.range E)]
    apply Submodule.span_eq_top_of_ne_zero
    intro η hη
    have hη' : (η.val : Module.Dual ℂ V) ≠ 0 := fun h ↦ hη (Subtype.ext h)
    obtain ⟨a, ha⟩ : ∃ a : V, η.val a ≠ 0 := by
      by_contra! hall
      exact hη' (LinearMap.ext hall)
    exact ⟨E a, ⟨a, rfl⟩, ha⟩
  obtain ⟨a, ha⟩ : φ ∈ LinearMap.range E := hrange.symm ▸ Submodule.mem_top
  exact ⟨a, fun η ↦ congrArg (fun ψ : Module.Dual ℂ W ↦ ψ η) ha⟩

theorem OMA.solution : type_of% @OMA.S_mo_462752.main := by
  classical
  intro n m d k r X F _ _ _ _ _ _ _ _ _ _ _ _
  intro f _ _ hf _ τ hτ U e he η hη hc c hperiod j z
  let W := cubicalCohomology (EuclideanSpace ℝ (Fin d)) F k
  letI : FiniteDimensional ℂ W := (e z).finiteDimensional_of_finite
  let φ : Module.Dual ℂ W := (e z).coord j
  obtain ⟨a, ha⟩ := exists_eval_eq (V := cubicalCycles (EuclideanSpace ℝ (Fin d)) F k) W φ
  obtain ⟨L, hL, hB⟩ := period_boundary_formula f hf τ hτ U η hη hc z
  have h := hasFDerivAt_complex_of_I (hL a.val) (boundaryDefect_on_cycles hB a)
  let incl : U → ComplexSpace n := fun y ↦ y.val.val
  have hi : MDifferentiable 𝓘(ℂ, ComplexSpace n) 𝓘(ℂ, ComplexSpace n) incl :=
    (contMDiff_subtype_val (I := 𝓘(ℂ, ComplexSpace n)) (U := UnitDisc n) (n := 1)).mdifferentiable
      one_ne_zero |>.comp
      ((contMDiff_subtype_val (I := 𝓘(ℂ, ComplexSpace n)) (U := U) (n := 1)).mdifferentiable
        one_ne_zero)
  apply (h.mdifferentiableAt.comp z (hi z)).congr_of_eventuallyEq
  filter_upwards [he.eventually_eq z] with y hy
  change c j y = period η (fun p ↦ τ (discPoint y.val.val, p)) a.val
  rw [discPoint_coe, hperiod, hy]
  simp [ha, φ, Module.Basis.coord, Finsupp.single_apply, eq_comm]
