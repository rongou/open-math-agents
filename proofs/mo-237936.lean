import OMAStatements.S_mo_237936

/-
Crux (convexTube). For every topological base B, every normal paracompact
space M, every real normed model fiber L, and every real vector bundle E
over B with model fiber L, let h : M → B be any continuous map and a be
any assignment a(x) ∈ E(h(x)) whose total-space map is continuous.
For every open W in the total space containing (h(x), a(x)) for every x,
and every continuous ε : M → ℝ, there exists an assignment of sets
C(x) ⊆ E(h(x)) for all x ∈ M, with all the following properties.
For every x, C(x) is convex. For every x with ε(x) > 0, a(x) ∈ C(x).
For every x and every u ∈ C(x), (h(x), u) ∈ W.
For every assignment u(x) ∈ E(h(x)) and every x with ε(x) > 0 and
u(x) = a(x), if y ↦ (h(y), u(y)) is continuous at x, then u(y) ∈ C(y)
for all y in some neighborhood of x.
For every assignment u(x) ∈ E(h(x)) and every x with ε(x) = 0, if
u(y) = a(y) for every y with ε(y) = 0 and u(y) ∈ C(y) for every y with
ε(y) ≠ 0, then y ↦ (h(y), u(y)) is continuous at x.
-/

open OMA.S_mo_237936 Bundle Set Filter Function TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

private theorem convexTube
    {B M L : Type*} [TopologicalSpace B] [TopologicalSpace M]
    [ParacompactSpace M] [NormalSpace M]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {E : B → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace L E)]
    [FiberBundle L E] [VectorBundle ℝ L E]
    (h : M → B) (hh : Continuous h) (a : ∀ x, E (h x))
    (ha : Continuous (fun x ↦ TotalSpace.mk' L (h x) (a x)))
    (W : Set (TotalSpace L E)) (hW : IsOpen W)
    (haW : ∀ x, TotalSpace.mk' L (h x) (a x) ∈ W)
    (ε : M → ℝ) (hε : Continuous ε) :
    ∃ C : ∀ x, Set (E (h x)),
      (∀ x, Convex ℝ (C x)) ∧
      (∀ x, 0 < ε x → a x ∈ C x) ∧
      (∀ x u, u ∈ C x → TotalSpace.mk' L (h x) u ∈ W) ∧
      (∀ (u : ∀ x, E (h x)) (x : M), 0 < ε x → u x = a x →
        ContinuousAt (fun y ↦ TotalSpace.mk' L (h y) (u y)) x →
        ∀ᶠ y in 𝓝 x, u y ∈ C y) ∧
      (∀ (u : ∀ x, E (h x)) (x : M), ε x = 0 →
        (∀ y, ε y = 0 → u y = a y) →
        (∀ y, ε y ≠ 0 → u y ∈ C y) →
        ContinuousAt (fun y ↦ TotalSpace.mk' L (h y) (u y)) x) := by
  classical
  let e (x : M) := trivializationAt L E (h x)
  let A (x y : M) (u : E (h y)) := e x (TotalSpace.mk' L (h y) u) |>.2
  have hbase (x : M) : h x ∈ (e x).baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hlin (i y : M) (hy : h y ∈ (e i).baseSet) (u : E (h y)) :
      A i y u = (e i).continuousLinearMapAt ℝ (h y) u :=
    ((e i).continuousLinearMapAt_apply_of_mem ℝ hy u).symm
  have hU (x : M) : ∃ (U : Set M) (r : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < r ∧
      (∀ y ∈ U, h y ∈ (e x).baseSet) ∧
      (∀ y ∈ U, ∀ u : E (h y), dist (A x y u) (A x y (a y)) < r →
        TotalSpace.mk' L (h y) u ∈ W) := by
    let z := TotalSpace.mk' L (h x) (a x)
    have hz : z ∈ (e x).source := (e x).mem_source.mpr (hbase x)
    have hmem : (e x).toOpenPartialHomeomorph.symm ⁻¹' W ∈ 𝓝 (h x, A x x (a x)) := by
      have hez : e x z = (h x, A x x (a x)) := (e x).mk_proj_snd hz |>.symm
      rw [← hez]
      have hmem' := hW.mem_nhds (haW x)
      have heq := (e x).left_inv hz
      change (e x).toOpenPartialHomeomorph.symm ((e x).toOpenPartialHomeomorph z) = z at heq
      change W ∈ 𝓝 z at hmem'
      rw [← heq] at hmem'
      exact ((e x).toOpenPartialHomeomorph.continuousAt_symm ((e x).map_source hz)) hmem'
    obtain ⟨P, hPx, Q, hQx, hPQ⟩ := mem_nhds_prod_iff.mp hmem
    obtain ⟨r, hr, hrQ⟩ := Metric.mem_nhds_iff.mp hQx
    have hcoord : ContinuousAt (fun y ↦ A x y (a y)) x :=
      (((e x).toOpenPartialHomeomorph.continuousAt hz).comp (f := fun y ↦ TotalSpace.mk' L (h y) (a y)) ha.continuousAt).snd
    have hnear : {y | h y ∈ P ∧ h y ∈ (e x).baseSet ∧
        dist (A x y (a y)) (A x x (a x)) < r / 2} ∈ 𝓝 x := by
      refine inter_mem (hh.continuousAt hPx) (inter_mem
        (hh.continuousAt ((e x).open_baseSet.mem_nhds (hbase x))) ?_)
      exact hcoord (Metric.ball_mem_nhds _ (half_pos hr))
    refine ⟨interior _, r / 2, isOpen_interior, mem_interior_iff_mem_nhds.mpr hnear,
      half_pos hr, fun y hy ↦ (interior_subset hy).2.1, ?_⟩
    intro y hy u hu
    obtain ⟨hyP, hyE, hyA⟩ := interior_subset hy
    have hz' : TotalSpace.mk' L (h y) u ∈ (e x).source := (e x).mem_source.mpr hyE
    have hpt : (h y, A x y u) ∈ P ×ˢ Q := ⟨hyP, hrQ (lt_of_le_of_lt
      (dist_triangle _ (A x y (a y)) _) (by linarith))⟩
    have hm : (e x).toOpenPartialHomeomorph.symm (h y, A x y u) ∈ W := hPQ hpt
    rw [(e x).mk_proj_snd hz'] at hm
    change (e x).toOpenPartialHomeomorph.symm
      ((e x).toOpenPartialHomeomorph (TotalSpace.mk' L (h y) u)) ∈ W at hm
    rwa [(e x).left_inv hz'] at hm
  choose U r hUo hUx hr hUE hUW using hU
  have hUc : ⋃ i, U i = univ := iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hUx x⟩
  obtain ⟨P, hPo, hPc, hPf, hPU⟩ := precise_refinement U hUo hUc
  obtain ⟨Q, hQc, hQo, hQP⟩ := exists_iUnion_eq_closure_subset hPo hPf.point_finite hPc
  have hQf : LocallyFinite (fun i ↦ closure (Q i)) :=
    hPf.subset hQP
  -- Use closed supports to control which chart constraints can appear near a point.
  let C (y : M) : Set (E (h y)) := {u | ∀ i, y ∈ closure (Q i) →
    dist (A i y u) (A i y (a y)) < min (r i) (ε y)}
  have hcover (y : M) : ∃ i, y ∈ Q i := iUnion_eq_univ_iff.mp hQc y
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    have heq : C y = ⋂ i : {i // y ∈ closure (Q i)},
        (e i).continuousLinearMapAt ℝ (h y) ⁻¹'
          Metric.ball (A i y (a y)) (min (r i) (ε y)) := by
      ext u
      simp only [C, mem_ofPred_eq, mem_iInter, mem_preimage, Metric.mem_ball,
        Subtype.forall]
      exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
        rw [hlin i y (hUE i y (hPU i (hQP i hi))) u]
    rw [heq]
    exact convex_iInter fun i ↦ (convex_ball _ _).linear_preimage
      ((e i).continuousLinearMapAt ℝ (h y)).toLinearMap
  · intro y hy i hi
    rw [dist_self]
    exact lt_min (hr i) hy
  · intro y u hu
    obtain ⟨i, hi⟩ := hcover y
    have hi' := subset_closure hi
    exact hUW i y (hPU i (hQP i hi')) u ((hu i hi').trans_le (min_le_left ..))
  · intro u x hx hu hcu
    have hb : ∀ i, x ∈ closure (Q i) → h x ∈ (e i).baseSet :=
      fun i hi ↦ hUE i x (hPU i (hQP i hi))
    have hsmall : ∀ i, x ∈ closure (Q i) →
        ∀ᶠ y in 𝓝 x, dist (A i y (u y)) (A i y (a y)) < min (r i) (ε y) := by
      intro i hi
      have hc₁ : ContinuousAt (fun y ↦ A i y (u y)) x :=
        (((e i).toOpenPartialHomeomorph.continuousAt ((e i).mem_source.mpr (hb i hi))).comp
          hcu).snd
      have hc₂ : ContinuousAt (fun y ↦ A i y (a y)) x :=
        (((e i).toOpenPartialHomeomorph.continuousAt ((e i).mem_source.mpr (hb i hi))).comp
          ha.continuousAt).snd
      exact (hc₁.dist hc₂).eventually_lt (continuousAt_const.min hε.continuousAt)
        (by simpa only [hu, dist_self] using lt_min (hr i) hx)
    have hfin := hQf.point_finite x
    have hsmall' := (hfin.eventually_all).2 hsmall
    filter_upwards [hQf.eventually_subset (fun _ ↦ isClosed_closure) x, hsmall'] with y hy hy'
    exact fun i hi ↦ hy' i (hy hi)
  · intro u x hx hu hCu
    obtain ⟨i, hi⟩ := hcover x
    have hix : h x ∈ (e i).baseSet := hUE i x (hPU i (hQP i (subset_closure hi)))
    have hsource (v : E (h x)) : TotalSpace.mk' L (h x) v ∈ (e i).source :=
      (e i).mem_source.mpr hix
    have ha' : ContinuousAt (fun y ↦ A i y (a y)) x :=
      (((e i).toOpenPartialHomeomorph.continuousAt (hsource (a x))).comp (f := fun y ↦ TotalSpace.mk' L (h y) (a y)) ha.continuousAt).snd
    have hd : Tendsto (fun y ↦ dist (A i y (u y)) (A i y (a y))) (𝓝 x) (𝓝 0) := by
      have hε₀ : Tendsto ε (𝓝 x) (𝓝 0) := by
        simpa only [hx] using (hε.continuousAt (x := x)).tendsto
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hε₀
      filter_upwards [(hQo i).mem_nhds hi] with y hy
      by_cases hz : ε y = 0
      · simp [hu y hz, hz]
      · exact ((hCu y hz i (subset_closure hy)).trans_le (min_le_right ..)).le
    have hu' : ContinuousAt (fun y ↦ A i y (u y)) x := by
      have hzero : Tendsto (fun y ↦ A i y (u y) - A i y (a y)) (𝓝 x) (𝓝 0) := by
        rw [tendsto_iff_dist_tendsto_zero]
        simpa only [dist_zero_right, dist_eq_norm, sub_zero] using hd
      have hadd := hzero.add ha'.tendsto
      change Tendsto _ _ (𝓝 (A i x (u x)))
      simpa only [sub_add_cancel, zero_add, hu x hx] using hadd
    have hp : ContinuousAt (fun y ↦ (h y, A i y (u y))) x := hh.continuousAt.prodMk hu'
    have hE : ∀ᶠ y in 𝓝 x, h y ∈ (e i).baseSet :=
      hh.continuousAt ((e i).open_baseSet.mem_nhds hix)
    have heq : (fun y ↦ (h y, A i y (u y))) =ᶠ[𝓝 x]
        (fun y ↦ e i (TotalSpace.mk' L (h y) (u y))) := by
      filter_upwards [hE] with y hy
      have hz : TotalSpace.mk' L (h y) (u y) ∈ (e i).source := (e i).mem_source.mpr hy
      exact (e i).mk_proj_snd hz
    have hE' : (fun y ↦ TotalSpace.mk' L (h y) (u y)) ⁻¹' (e i).source ∈ 𝓝 x :=
      hE.mono fun y hy ↦ (e i).mem_source.mpr hy
    exact ((e i).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hE').2
      (hp.congr_of_eventuallyEq heq.symm)

variable {EV EX : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {V X : Type*} [TopologicalSpace V] [TopologicalSpace X]
  [ChartedSpace EV V] [ChartedSpace EX X]

private abbrev JetFiber (p : ContMDiffMap 𝓘(ℝ, EX) 𝓘(ℝ, EV) X V ∞) (x : X) :=
  ((p : X → V) *ᵖ (TangentSpace 𝓘(ℝ, EV) : V → Type _)) x →L[ℝ]
    TangentSpace 𝓘(ℝ, EX) x

variable (p : ContMDiffMap 𝓘(ℝ, EX) 𝓘(ℝ, EV) X V ∞)
  [IsManifold 𝓘(ℝ, EV) ∞ V] [IsManifold 𝓘(ℝ, EX) ∞ X]

private def mkJetAmbient (x : X) (l : EV →L[ℝ] EX) : JetAmbient p := ⟨x, l⟩

private theorem jet_coords {x₀ x : X} (l : EV →L[ℝ] EX)
    (hx : p x ∈ (trivializationAt EV (TangentSpace 𝓘(ℝ, EV)) (p x₀)).baseSet) :
    (trivializationAt (EV →L[ℝ] EX) (JetFiber p) x₀ (mkJetAmbient p x l)).2 =
      inTangentCoordinates 𝓘(ℝ, EV) 𝓘(ℝ, EX) (p : X → V) id (fun _ ↦ l) x₀ x := by
  rw [hom_trivializationAt_apply]
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  have he : (trivializationAt EV
        ((p : X → V) *ᵖ (TangentSpace 𝓘(ℝ, EV) : V → Type _)) x₀).symmL ℝ x =
      (trivializationAt EV (TangentSpace 𝓘(ℝ, EV)) (p x₀)).symmL ℝ (p x) := by
    ext u
    change (((trivializationAt EV (TangentSpace 𝓘(ℝ, EV)) (p x₀)).pullback p).symmL ℝ x) u =
      ((trivializationAt EV (TangentSpace 𝓘(ℝ, EV)) (p x₀)).symmL ℝ (p x)) u
    rw [Trivialization.symmL_apply _ (show x ∈ ((trivializationAt EV
        (TangentSpace 𝓘(ℝ, EV)) (p x₀)).pullback p).baseSet from hx),
      Trivialization.symmL_apply _ hx]
    rw [Trivialization.symm_apply _ (show x ∈ ((trivializationAt EV
      (TangentSpace 𝓘(ℝ, EV)) (p x₀)).pullback p).baseSet from hx)]
    rfl
  simp only [mkJetAmbient, id_eq]
  rw [he]
  rfl

private def dpAt (x : X) : EX →L[ℝ] EV :=
  mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, EV) (p : X → V) x

private def dhAt (h : V → X) (v : V) : EV →L[ℝ] EX :=
  mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EX) h v

-- Project a fiber map to a right inverse using the derivative of the section.
private def jetCorrection (h : V → X) (s : V → EV →L[ℝ] EX) (v : V) :
    EV →L[ℝ] EX :=
  s v + (dhAt h v).comp (ContinuousLinearMap.id ℝ EV - (dpAt p (h v)).comp (s v))

omit [IsManifold 𝓘(ℝ, EV) ∞ V] [IsManifold 𝓘(ℝ, EX) ∞ X] in
private theorem rightInverse_mfderiv {h : V → X} (hsec : ∀ v, p (h v) = v)
    {v : V} (hh : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EX) h v) :
    (dpAt p (h v)).comp (dhAt h v) = ContinuousLinearMap.id ℝ EV := by
  have he : (p : X → V) ∘ h = id := funext hsec
  calc
    _ = mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) ((p : X → V) ∘ h) v :=
      (mfderiv_comp v (p.contMDiff.mdifferentiableAt (by simp)) hh).symm
    _ = _ := by rw [he]; exact mfderiv_id

private theorem correction_rightInverse {h : V → X} (hsec : ∀ v, p (h v) = v)
    {v : V} (hh : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EX) h v) (s : V → EV →L[ℝ] EX) :
    mkJetAmbient p (h v) (jetCorrection p h s v) ∈
      {z | (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, EV) (p : X → V) z.proj).comp z.snd =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EV) (p z.proj))} := by
  change (dpAt p (h v)).comp (jetCorrection p h s v) = ContinuousLinearMap.id ℝ EV
  simp only [jetCorrection, ContinuousLinearMap.comp_add,
    ← ContinuousLinearMap.comp_assoc, rightInverse_mfderiv p hsec hh,
    ContinuousLinearMap.id_comp, add_sub_cancel]

omit [IsManifold 𝓘(ℝ, EV) ∞ V] [IsManifold 𝓘(ℝ, EX) ∞ X] in
private theorem correction_eq {h : V → X} {s : V → EV →L[ℝ] EX} {v : V}
    (hs : (dpAt p (h v)).comp (s v) =
      ContinuousLinearMap.id ℝ EV) : jetCorrection p h s v = s v := by
  simp [jetCorrection, hs]

private theorem smoothCorrection {h : V → X} (hsec : ∀ v, p (h v) = v)
    {U : Set V} (hU : IsOpen U)
    (hh : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EX) ∞ h U)
    {s : V → EV →L[ℝ] EX}
    (hs : ContMDiffOn 𝓘(ℝ, EV) (𝓘(ℝ, EX).prod 𝓘(ℝ, EV →L[ℝ] EX)) ∞
      (fun v ↦ mkJetAmbient p (h v) (s v)) U) :
    ContMDiffOn 𝓘(ℝ, EV) (𝓘(ℝ, EX).prod 𝓘(ℝ, EV →L[ℝ] EX)) ∞
      (fun v ↦ mkJetAmbient p (h v) (jetCorrection p h s v)) U := by
  intro v hv
  have hUn := hU.mem_nhds hv
  have hhv := (hh v hv).contMDiffAt hUn
  have hsv := (hs v hv).contMDiffAt hUn
  let eV := trivializationAt EV (TangentSpace 𝓘(ℝ, EV)) v
  let eX := trivializationAt EX (TangentSpace 𝓘(ℝ, EX)) (h v)
  let e := trivializationAt (EV →L[ℝ] EX) (JetFiber p) (h v)
  have heV : v ∈ eV.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have heX : h v ∈ eX.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hVnear : ∀ᶠ w in 𝓝 v, w ∈ eV.baseSet := eV.open_baseSet.mem_nhds heV
  have hXnear : ∀ᶠ w in 𝓝 v, h w ∈ eX.baseSet :=
    hhv.continuousAt (eX.open_baseSet.mem_nhds heX)
  let S := inTangentCoordinates 𝓘(ℝ, EV) 𝓘(ℝ, EX) id h s v
  let D := inTangentCoordinates 𝓘(ℝ, EV) 𝓘(ℝ, EX) id h (dhAt h) v
  let P := inTangentCoordinates 𝓘(ℝ, EX) 𝓘(ℝ, EV) id (p : X → V) (dpAt p) (h v) ∘ h
  have hS : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, EV →L[ℝ] EX) ∞ S v := by
    have hc := (contMDiffAt_totalSpace.mp hsv).2
    apply hc.congr_of_eventuallyEq
    filter_upwards [hVnear] with w hw
    have hcoord := jet_coords p (x₀ := h v) (x := h w) (s w) (by rwa [hsec v, hsec w])
    change _ = (e (mkJetAmbient p (h w) (s w))).2
    rw [hcoord]
    change inTangentCoordinates _ _ id h s v w = _
    simp only [inTangentCoordinates, id_eq, hsec v]
    change (eX.continuousLinearMapAt ℝ (h w) : EX →L[ℝ] EX).comp
      ((s w).comp (eV.symmL ℝ w)) =
      (eX.continuousLinearMapAt ℝ (h w) : EX →L[ℝ] EX).comp
        ((s w).comp (eV.symmL ℝ (p (h w))))
    rw [hsec w]
  have hD : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, EV →L[ℝ] EX) ∞ D v :=
    hhv.mfderiv_const (by simp)
  have hP : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, EX →L[ℝ] EV) ∞ P v :=
    (p.contMDiff.contMDiffAt.mfderiv_const (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).comp v hhv
  have hId : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, EV →L[ℝ] EV) ∞
      (fun _ ↦ ContinuousLinearMap.id ℝ EV) v := contMDiffAt_const
  have hQ := hS.add (hD.clm_comp (hId.sub (hP.clm_comp hS)))
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_totalSpace.mpr
  refine ⟨hhv, hQ.congr_of_eventuallyEq ?_⟩
  filter_upwards [hVnear, hXnear] with w hw hw'
  change (e (mkJetAmbient p (h w) (jetCorrection p h s w))).2 = _
  rw [jet_coords p _ (by rwa [hsec v, hsec w])]
  let A : EX →L[ℝ] EX := eX.continuousLinearMapAt ℝ (h w)
  let A' : EX →L[ℝ] EX := eX.symmL ℝ (h w)
  let B : EV →L[ℝ] EV := eV.continuousLinearMapAt ℝ w
  let B' : EV →L[ℝ] EV := eV.symmL ℝ w
  have hXcancel (a : EX) : A' (A a) = a := eX.symmL_continuousLinearMapAt hw' a
  have hVcancel (a : EV) : B' (B a) = a := eV.symmL_continuousLinearMapAt hw a
  simp only [S, P, D, inTangentCoordinates, id_eq, Function.comp_apply, Pi.add_apply, hsec v]
  change A.comp ((jetCorrection p h s w).comp (eV.symmL ℝ (p (h w)))) =
    A.comp ((s w).comp B') + (A.comp ((dhAt h w).comp B')).comp
      (ContinuousLinearMap.id ℝ EV -
        ((eV.continuousLinearMapAt ℝ (p (h w)) : EV →L[ℝ] EV).comp
          ((dpAt p (h w)).comp A')).comp (A.comp ((s w).comp B')))
  rw [hsec w]
  ext u
  change A ((s w) (B' u) + dhAt h w (B' u - dpAt p (h w) ((s w) (B' u)))) =
    A ((s w) (B' u)) + A (dhAt h w (B' (u -
      B (dpAt p (h w) (A' (A ((s w) (B' u))))))))
  simp only [hXcancel, map_sub, hVcancel, map_add]
private theorem smoothPullbackSection
    {U : Opens V} (f : ContMDiffMap 𝓘(ℝ, EV) 𝓘(ℝ, EX) U X ∞)
    (s : ∀ x : U, ((f : U → X) *ᵖ (JetFiber p)) x) :
    ContMDiff 𝓘(ℝ, EV) (𝓘(ℝ, EV).prod 𝓘(ℝ, EV →L[ℝ] EX)) ∞
      (fun x : U ↦ TotalSpace.mk' (EV →L[ℝ] EX) x (s x)) ↔
    ContMDiff 𝓘(ℝ, EV) (𝓘(ℝ, EX).prod 𝓘(ℝ, EV →L[ℝ] EX)) ∞
      (fun x : U ↦ mkJetAmbient p (f x) (s x)) := by
  simp only [ContMDiff, contMDiffAt_totalSpace]
  constructor
  · intro H x
    exact ⟨f.contMDiff x, (H x).2⟩
  · intro H x
    exact ⟨contMDiffAt_id, (H x).2⟩

private theorem smoothSectionThrough {h : V → X} (hc : Continuous h) {U : Set V} (hU : IsOpen U)
    (hh : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EX) ∞ h U)
    (hsec : ∀ v, p (h v) = v) {x : V} (hx : x ∈ U) (a : EV →L[ℝ] EX)
    (ha : (dpAt p (h x)).comp a =
      ContinuousLinearMap.id ℝ EV) :
    ∃ (W : Set V) (s : V → EV →L[ℝ] EX), IsOpen W ∧ x ∈ W ∧ s x = a ∧
      ContMDiffOn 𝓘(ℝ, EV) (𝓘(ℝ, EX).prod 𝓘(ℝ, EV →L[ℝ] EX)) ∞
        (fun v ↦ mkJetAmbient p (h v) (s v)) W ∧
      (∀ v ∈ W, (dpAt p (h v)).comp (s v) =
        ContinuousLinearMap.id ℝ EV) := by
  let e := trivializationAt (EV →L[ℝ] EX) (JetFiber p) (h x)
  let b : EV →L[ℝ] EX := (e (mkJetAmbient p (h x) a)).2
  let W := U ∩ h ⁻¹' e.baseSet
  have hxE : h x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hWo : IsOpen W := hU.inter (e.open_baseSet.preimage hc)
  let s (v : V) : EV →L[ℝ] EX := e.symmL ℝ (h v) b
  have hs (v : V) (hv : h v ∈ e.baseSet) :
      (e (mkJetAmbient p (h v) (s v))).2 = b := by
    calc
      _ = e.continuousLinearMapAt ℝ (h v) (s v) :=
        (e.continuousLinearMapAt_apply_of_mem ℝ hv (s v)).symm
      _ = b := e.continuousLinearMapAt_symmL hv b
  have hsx : s x = a := by
    have hba : b = e.continuousLinearMapAt ℝ (h x) a :=
      (e.continuousLinearMapAt_apply_of_mem ℝ hxE a).symm
    change (e.symmL ℝ (h x) b : JetFiber p (h x)) = a
    rw [hba]
    exact e.symmL_continuousLinearMapAt hxE a
  have hsv : ContMDiffOn 𝓘(ℝ, EV) (𝓘(ℝ, EX).prod 𝓘(ℝ, EV →L[ℝ] EX)) ∞
        (fun v ↦ mkJetAmbient p (h v) (s v)) W := by
    rw [e.contMDiffOn_iff (fun _ hv ↦ e.mem_source.mpr hv.2)]
    exact ⟨hh.mono inter_subset_left, contMDiffOn_const.congr (fun v hv ↦ hs v hv.2)⟩
  refine ⟨W, jetCorrection p h s, hWo, ⟨hx, hxE⟩, ?_,
    smoothCorrection p hsec hWo (hh.mono inter_subset_left) hsv, ?_⟩
  · have he : jetCorrection p h s x = s x := correction_eq p (by rwa [hsx])
    exact he.trans hsx
  · intro v hv
    exact correction_rightInverse p hsec
      (((hh v hv.1).contMDiffAt (hU.mem_nhds hv.1)).mdifferentiableAt (by simp)) s

private theorem affineContinuous
    {B M L : Type*} [TopologicalSpace B] [TopologicalSpace M]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {E : B → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace L E)]
    [FiberBundle L E] [VectorBundle ℝ L E]
    {h : M → B} (hh : Continuous h) {a b : ∀ x, E (h x)}
    (ha : Continuous (fun x ↦ TotalSpace.mk' L (h x) (a x)))
    (hb : Continuous (fun x ↦ TotalSpace.mk' L (h x) (b x)))
    {t : M → ℝ} (ht : Continuous t) :
    Continuous (fun x ↦ TotalSpace.mk' L (h x) ((1 - t x) • a x + t x • b x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := trivializationAt L E (h x)
  let A (y : M) := (e (TotalSpace.mk' L (h y) (a y))).2
  let B' (y : M) := (e (TotalSpace.mk' L (h y) (b y))).2
  have hA : ContinuousAt A x := ((FiberBundle.continuousAt_totalSpace L (fun y ↦ TotalSpace.mk' L (h y) (a y))).mp
    ha.continuousAt).2
  have hB : ContinuousAt B' x := ((FiberBundle.continuousAt_totalSpace L (fun y ↦ TotalSpace.mk' L (h y) (b y))).mp
    hb.continuousAt).2
  refine (FiberBundle.continuousAt_totalSpace L _).2 ⟨hh.continuousAt, ?_⟩
  have hcoef : ContinuousAt (fun y ↦ 1 - t y) x :=
    (continuousAt_const (y := (1 : ℝ))).sub ht.continuousAt
  refine ((hcoef.smul hA).add (ht.continuousAt.smul hB)).congr_of_eventuallyEq ?_
  filter_upwards [hh.continuousAt (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' (h x)))] with y hy
  change (e (TotalSpace.mk' L (h y) ((1 - t y) • a y + t y • b y))).2 =
    (1 - t y) • A y + t y • B' y
  simp only [A, B', ← e.continuousLinearMapAt_apply_of_mem ℝ hy, map_add, map_smul]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_237936.main := by
  classical
  intro EV EX EF _ _ _ _ _ _ V X _ _ _ _ _ _ _ hVdim _ _ _ _ _ _ F _ _ _ _ _
    p hp R hR h hh hsection φ hφ hcover hφR K hK hnear hjet hsmooth N hN hφN hNR
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace EV V
  let O : Opens V := ⟨Kᶜ, hK.isOpen_compl⟩
  let : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  let a (v : V) : EV →L[ℝ] EX := (φ v).val.snd
  have haEq (v : V) : mkJetAmbient p (h v) (a v) = (φ v).val := by
    change mkJetAmbient p (h v) (φ v).val.snd = _
    have hv : (φ v).val.proj = h v := hcover v
    rw [← hv]
    rfl
  have ha : Continuous (fun v ↦ mkJetAmbient p (h v) (a v)) := by
    simpa only [haEq, Function.comp_def] using continuous_subtype_val.comp hφ
  let right (v : V) : Set (EV →L[ℝ] EX) :=
    {l | (dpAt p (h v)).comp l =
      ContinuousLinearMap.id ℝ EV}
  have haRight (v : V) : a v ∈ right v := by
    let P : JetAmbient p → Prop := fun z ↦
      (mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, EV) (p : X → V) z.proj).comp z.snd =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EV) (p z.proj))
    change P (mkJetAmbient p (h v) (a v))
    rw [haEq]
    exact (φ v).property
  have hcRight (v : V) : Convex ℝ (right v) := by
    intro l hl m hm c d hc hd hcd
    change (_ : EV →L[ℝ] EV) = _ at hl hm ⊢
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, hl, hm,
      ← add_smul, hcd, one_smul]
  obtain ⟨W, hW, hWN⟩ := isOpen_induced_iff.mp hN
  have hφW (v : V) : mkJetAmbient p (h v) (a v) ∈ W := by
    rw [haEq]
    change φ v ∈ (Subtype.val : FirstJet p → JetAmbient p) ⁻¹' W
    rw [hWN]
    exact hφN (mem_range_self v)
  obtain ⟨ε, hεsupp, hεsmooth, hεnonneg⟩ :=
    hK.isOpen_compl.exists_contMDiff_support_eq (I := 𝓘(ℝ, EV)) (n := (⊤ : ℕ∞))
  have hεnz (v : V) : ε v ≠ 0 ↔ v ∈ O := by
    change v ∈ Function.support ε ↔ v ∈ Kᶜ
    rw [hεsupp]
  have hεzero (v : V) : ε v = 0 ↔ v ∈ K := by
    have hv := not_congr (hεnz v)
    change (¬ ε v ≠ 0) ↔ ¬ v ∉ K at hv
    simpa only [not_not] using hv
  have hεpos (v : O) : 0 < ε v := lt_of_le_of_ne (hεnonneg v) (Ne.symm ((hεnz v).2 v.2))
  obtain ⟨C, hC, haC, hCW, hClocal, hClimit⟩ :=
    convexTube (L := EV →L[ℝ] EX) (E := JetFiber p) h hh a ha W hW hφW ε hεsmooth.continuous
  let hO : ContMDiffMap 𝓘(ℝ, EV) 𝓘(ℝ, EX) O X ∞ :=
    ⟨h ∘ Subtype.val, fun x ↦ contMDiffAt_subtype_iff.mpr
      ((hsmooth x x.2).contMDiffAt (O.isOpen.mem_nhds x.2))⟩
  -- Glue smooth local right inverses inside the convex constraints.
  let T (v : O) : Set (((hO : O → X) *ᵖ (JetFiber p)) v) := C v ∩ right v
  have hT (v : O) : Convex ℝ (T v) := (hC v).inter (hcRight v)
  have hloc (x : O) : ∃ U ∈ 𝓝 x, ∃ s : ∀ v : O, ((hO : O → X) *ᵖ (JetFiber p)) v,
      ContMDiffOn 𝓘(ℝ, EV) (𝓘(ℝ, EV).prod 𝓘(ℝ, EV →L[ℝ] EX)) ∞
        (fun v : O ↦ TotalSpace.mk' (EV →L[ℝ] EX) v (s v)) U ∧
      ∀ y ∈ U, s y ∈ T y := by
    obtain ⟨U, s, hUo, hxU, hsx, hs, hsright⟩ :=
      smoothSectionThrough p hh O.isOpen hsmooth hsection x.2 (a x) (haRight x)
    have hUx : U ∈ 𝓝 (x : V) := hUo.mem_nhds hxU
    have hNear := hClocal s x (hεpos x) hsx ((hs x hxU).contMDiffAt hUx).continuousAt
    let U' : Set V := interior (U ∩ {v | s v ∈ C v})
    have hU'x : U' ∈ 𝓝 (x : V) := interior_mem_nhds.mpr (inter_mem hUx hNear)
    have hU'x' : (Subtype.val : O → V) ⁻¹' U' ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt hU'x
    refine ⟨_, hU'x', fun v ↦ s v, ?_, ?_⟩
    · intro y hy
      have hyU : (y : V) ∈ U := (interior_subset hy).1
      have hamb := contMDiffAt_subtype_iff.mpr ((hs y hyU).contMDiffAt (hUo.mem_nhds hyU))
      apply ContMDiffAt.contMDiffWithinAt
      apply contMDiffAt_totalSpace.mpr
      exact ⟨contMDiffAt_id, (contMDiffAt_totalSpace.mp hamb).2⟩
    · intro y hy
      exact ⟨(interior_subset hy).2, hsright y (interior_subset hy).1⟩
  let (v : O) : AddCommGroup (((hO : O → X) *ᵖ (JetFiber p)) v) :=
    inferInstanceAs (AddCommGroup (JetFiber p (hO v)))
  obtain ⟨b, hb⟩ :=
    exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, EV) (n := (⊤ : ℕ∞))
      ((hO : O → X) *ᵖ (JetFiber p)) T hT hloc
  let d (v : V) : EV →L[ℝ] EX := if hv : v ∈ O then b ⟨v, hv⟩ else a v
  have hdO (v : O) : d v = b v := dif_pos v.2
  have hdK (v : V) (hv : v ∈ K) : d v = a v := dif_neg (by exact not_not_intro hv)
  have hdC (v : V) (hv : v ∈ O) : d v ∈ C v := by
    rw [hdO ⟨v,hv⟩]
    exact (hb ⟨v,hv⟩).1
  have hdRight (v : V) : d v ∈ right v := by
    by_cases hv : v ∈ O
    · rw [hdO ⟨v,hv⟩]
      exact (hb ⟨v,hv⟩).2
    · rw [show d v = a v from dif_neg hv]
      exact haRight v
  have hdSmooth : ContMDiffOn 𝓘(ℝ, EV) (𝓘(ℝ, EX).prod 𝓘(ℝ, EV →L[ℝ] EX)) ∞
      (fun v ↦ mkJetAmbient p (h v) (d v)) Kᶜ := by
    have hbSmooth := (smoothPullbackSection p hO b).1 b.contMDiff
    have hed : (fun v : O ↦ mkJetAmbient p (h v) (d v)) =
        (fun v : O ↦ mkJetAmbient p (hO v) (b v)) := by
      funext v
      exact congrArg (mkJetAmbient p (h v)) (hdO v)
    intro v hv
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (x := (⟨v, hv⟩ : O))).mp
    rw [hed]
    exact hbSmooth _
  -- The radius vanishes on K, so the glued endpoint extends continuously.
  have hd : Continuous (fun v ↦ mkJetAmbient p (h v) (d v)) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    by_cases hv : v ∈ K
    · apply hClimit d v ((hεzero v).mpr hv)
      · intro y hy
        exact hdK y ((hεzero y).mp hy)
      · exact fun y hy ↦ hdC y ((hεnz y).mp hy)
    · exact ((hdSmooth v hv).contMDiffAt (O.isOpen.mem_nhds hv)).continuousAt
  -- Interpolate within the convex sets in each fiber.
  let L (z : unitInterval × V) : EV →L[ℝ] EX :=
    (1 - (z.1 : ℝ)) • a z.2 + (z.1 : ℝ) • d z.2
  have hL (z : unitInterval × V) : L z ∈ right z.2 :=
    hcRight z.2 (haRight z.2) (hdRight z.2) (sub_nonneg.mpr z.1.2.2) z.1.2.1
      (sub_add_cancel _ _)
  let H (z : unitInterval × V) : FirstJet p := ⟨mkJetAmbient p (h z.2) (L z), hL z⟩
  have hHk (t : unitInterval) (v : V) (hv : v ∈ K) : H (t, v) = φ v := by
    apply Subtype.ext
    change mkJetAmbient p (h v) (L (t,v)) = _
    rw [show L (t,v) = a v by
      simp only [L, hdK v hv, ← add_smul, sub_add_cancel, one_smul]]
    exact haEq v
  refine ⟨H, ?_, ?_, fun _ _ ↦ rfl, hHk, ?_, ?_⟩
  · change Continuous (fun z : unitInterval × V ↦
      (⟨mkJetAmbient p (h z.2) (L z), hL z⟩ : FirstJet p))
    apply Continuous.subtype_mk
    exact affineContinuous (L := EV →L[ℝ] EX) (E := JetFiber p) (hh.comp continuous_snd)
      (ha.comp continuous_snd) (hd.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)
  · intro v
    apply Subtype.ext
    simpa [H, L] using haEq v
  · rintro _ ⟨⟨t,v⟩, rfl⟩
    by_cases hv : v ∈ K
    · rw [hHk t v hv]
      exact hφN (mem_range_self v)
    · rw [← hWN]
      exact hCW v _ (hC v (haC v (hεpos ⟨v,hv⟩)) (hdC v hv)
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _))
  · simpa [H, L] using hdSmooth
