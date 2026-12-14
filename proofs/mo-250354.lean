import OMAStatements.S_mo_250354

open Filter Set
open scoped Interval Topology

namespace OMA.S_mo_250354

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem radial_derivative {U : Set E} {P : E → E →L[ℝ] E}
    {D : E → E →L[ℝ] (E →L[ℝ] E)} (hU : IsOpen U)
    (hD : ∀ x ∈ U, HasFDerivAt P (D x) x) (hP : ∀ x ∈ U, P x x = x)
    {y : E} (hy : y ∈ U) (v : E) :
    D y v y + P y v = v := by
  have heq : (fun z => P z z) =ᶠ[𝓝 y] id := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hP z hz
  have h := ((hD y hy).clm_apply (hasFDerivAt_id y)).congr_of_eventuallyEq heq.symm
  have hu := h.unique (hasFDerivAt_id y)
  simpa [add_comm] using congrArg (fun f : E →L[ℝ] E => f v) hu

private theorem coframe_eq {U : Set E} {P : E → E →L[ℝ] E}
    {D : E → E →L[ℝ] (E →L[ℝ] E)} (hU : IsOpen U)
    (hstar : ∀ x ∈ U, ∀ s : ℝ, s ∈ Icc 0 1 → s • x ∈ U)
    (hD : ∀ x ∈ U, HasFDerivAt P (D x) x)
    (hc : ContinuousOn D U) (hP : ∀ x ∈ U, P x x = x)
    {x : E} (hx : x ∈ U) (w : E) :
    P x w = w + correction (torsion D) x w := by
  have hray : MapsTo (fun s : ℝ => s • x) (uIcc 0 1) U := by
    intro s hs
    exact hstar x hx s (by simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)
  have hdiff (s : ℝ) (hs : s ∈ uIcc 0 1) :
      HasDerivAt (fun t : ℝ => t • P (t • x) w)
        (w + s • torsion D (s • x) x w) s := by
    have hr : HasDerivAt (fun t : ℝ => t • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    have hp : HasDerivAt (fun t : ℝ => P (t • x)) (D (s • x) x) s :=
      (hD _ (hray hs)).comp_hasDerivAt s hr
    have he : HasDerivAt (fun t : ℝ => P (t • x) w) (D (s • x) x w) s := by
      simpa using hp.clm_apply (hasDerivAt_const s w)
    have ha : HasDerivAt (fun t : ℝ => t • P (t • x) w)
        (s • D (s • x) x w + P (s • x) w) s := by
      simpa only [Pi.smul_def', id_eq, one_smul] using (hasDerivAt_id s).smul he
    have hrad := radial_derivative hU hD hP (hray hs) w
    have hlin : D (s • x) w (s • x) = s • D (s • x) w x := by simp
    rw [hlin] at hrad
    have hval : P (s • x) w = w - s • D (s • x) w x :=
      eq_sub_of_add_eq' hrad
    convert ha using 1
    rw [torsion, smul_sub, hval]
    abel
  have hDc : ContinuousOn (fun s : ℝ => D (s • x)) (uIcc 0 1) :=
    hc.comp (continuous_id.smul continuous_const).continuousOn hray
  have hT : ContinuousOn (fun s : ℝ => torsion D (s • x) x w) (uIcc 0 1) :=
    ((hDc.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((hDc.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hi : IntervalIntegrable (fun s : ℝ => s • torsion D (s • x) x w)
      MeasureTheory.volume 0 1 :=
    (continuous_id.continuousOn.smul hT).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
    ((intervalIntegrable_const (c := w)).add hi)
  rw [intervalIntegral.integral_add (intervalIntegrable_const (c := w)) hi,
    intervalIntegral.integral_const] at hFTC
  simpa [correction] using hFTC.symm

omit [CompleteSpace E] in
private theorem geodesics_iff {U : Set E} {P : E → E →L[ℝ] E}
    {T : E → E → E → E} (hU : IsOpen U)
    (hrecover : ∀ x ∈ U, ∀ w : E, P x w = w + correction T x w) :
    straightGeodesics U P ↔ torsionCriterion U T := by
  have hlocal (x : E) (hx : x ∈ U) (w : E) :
      (fun t : ℝ => P (x + t • w) w) =ᶠ[𝓝 0]
        (fun t : ℝ => w + correction T (x + t • w) w) := by
    have hcont : ContinuousAt (fun t : ℝ => x + t • w) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have ht : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • w ∈ U :=
      hcont (hU.mem_nhds (by simpa using hx))
    exact ht.mono fun t ht' => hrecover _ ht' w
  constructor
  · intro h x hx w
    obtain ⟨a, ha⟩ := h x hx w
    refine ⟨a, ?_⟩
    have hh := (ha.congr_of_eventuallyEq (hlocal x hx w).symm).sub_const w
    simpa [hrecover x hx w] using hh
  · intro h x hx w
    obtain ⟨a, ha⟩ := h x hx w
    exact ⟨a, (hrecover x hx w).symm ▸
      (ha.const_add w).congr_of_eventuallyEq (hlocal x hx w)⟩

private theorem planeSkew_apply (x w : Plane) :
    planeSkew x w = (0, x.1 * w.2 - x.2 * w.1) := by
  simp [planeSkew, smul_eq_mul]

private theorem planeCoframe_apply (x w : Plane) :
    planeCoframe x w = (w.1, (1 + x.1) * w.2 - x.2 * w.1) := by
  ext <;> simp [planeCoframe, planeSkew_apply, add_mul, add_sub_assoc]

private theorem plane_bijective {x : Plane} (hx : x ∈ halfPlane) :
    Function.Bijective (planeCoframe x) := by
  have hpos : 0 < 1 + x.1 := by
    change -1 < x.1 at hx
    linarith
  constructor
  · intro u v huv
    rw [planeCoframe_apply, planeCoframe_apply, Prod.mk.injEq] at huv
    have hmul : (1 + x.1) * u.2 = (1 + x.1) * v.2 := by
      simpa only [huv.1, sub_left_inj] using huv.2
    exact Prod.ext huv.1 (mul_left_cancel₀ hpos.ne' hmul)
  · intro v
    refine ⟨(v.1, (v.2 + x.2 * v.1) / (1 + x.1)), ?_⟩
    rw [planeCoframe_apply]
    refine Prod.ext rfl ?_
    change (1 + x.1) * ((v.2 + x.2 * v.1) / (1 + x.1)) - x.2 * v.1 = v.2
    rw [mul_comm (1 + x.1), div_mul_cancel₀ _ hpos.ne', add_sub_cancel_right]

end OMA.S_mo_250354


open scoped Manifold ContDiff
open OMA.S_mo_250354


section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) 2 M]
variable {U : Set E} {V : Set M}

private noncomputable def asEquiv (A : E →L[ℝ] E) (h : Function.Bijective A) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2)

private noncomputable def chartIso (p q : M) (h : q ∈ (chartAt E p).source) : E ≃L[ℝ] E :=
  (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).mfderiv h

omit [CompleteSpace E] in
private theorem chartJet {F : E → M} {x : E} {p : M}
    (hf : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 2 F x)
    (hp : F x ∈ (chartAt E p).source) :
    ContDiffAt ℝ 2 ((chartAt E p : M → E) ∘ F) x ∧
      fderiv ℝ ((chartAt E p : M → E) ∘ F) x =
        (chartDifferential (E := E) p (F x)).comp (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) F x : E →L[ℝ] E) := by
  have hc : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 2 (chartAt E p : M → E) (F x) :=
    contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := p) hp
  refine ⟨(hc.comp x hf).contDiffAt, ?_⟩
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp x (hc.mdifferentiableAt (by norm_num)) (hf.mdifferentiableAt (by norm_num))

omit [CompleteSpace E] [IsManifold (𝓘(ℝ, E)) 2 M] in
private theorem local_transport (C : FlatConnectionOn (E := E) V) {F : E → M}
    (hFU : MapsTo F U V) (hc : Continuous (liftMap F hFU)) (hStar : StarConvex ℝ 0 U)
    (h0 : (0 : E) ∈ U) {x z : U} (a : Path x z) :
    (radialGauge C F hFU hc hStar h0 z).symm =
      (radialGauge C F hFU hc hStar h0 x).symm.trans (C.transport (a.map hc)) := by
  let : ContractibleSpace U := hStar.contractibleSpace ⟨0, h0⟩
  have h := (SimplyConnectedSpace.paths_homotopic
    (radialPath hStar h0 z) ((radialPath hStar h0 x).trans a)).map
      (⟨liftMap F hFU, hc⟩ : C(U, V))
  simpa [radialGauge, Path.map_trans, C.transport_trans] using C.transport_homotopic h

private theorem local_differential (C : FlatConnectionOn (E := E) V) {F : E → M}
    (hFU : MapsTo F U V) (hf : ∀ x ∈ U, ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 2 F x)
    (hc : Continuous (liftMap F hFU)) (hOpen : IsOpen U) (hStar : StarConvex ℝ 0 U)
    (h0 : (0 : E) ∈ U) {x : E} (hx : x ∈ U) :
    let p := F x
    let B := C.frame p
    let f := (chartAt E p : M → E) ∘ F
    let J := chartIso p p (C.patch_chart p (C.mem_patch p (hFU hx)))
    let Q := radialGauge C F hFU hc hStar h0 ⟨x, hx⟩
    let A := asEquiv (B (f x)) (C.frame_bijective p p (C.mem_patch p (hFU hx)))
    let K := A.symm.trans (J.symm.trans Q)
    ContDiffAt ℝ 2 f x ∧
      transportedDifferential C F hFU hc hStar h0 =ᶠ[𝓝 x]
        (fun z => K.toContinuousLinearMap.comp ((B (f z)).comp (fderiv ℝ f z))) := by
  dsimp only
  let p := F x
  let B := C.frame p
  let f := (chartAt E p : M → E) ∘ F
  have hp := C.mem_patch p (hFU hx)
  let J := chartIso p p (C.patch_chart p hp)
  let Q := radialGauge C F hFU hc hStar h0 ⟨x, hx⟩
  let A := asEquiv (B (f x)) (C.frame_bijective p p hp)
  let K := A.symm.trans (J.symm.trans Q)
  change ContDiffAt ℝ 2 f x ∧ transportedDifferential C F hFU hc hStar h0 =ᶠ[𝓝 x]
    (fun z => K.toContinuousLinearMap.comp ((B (f z)).comp (fderiv ℝ f z)))
  refine ⟨(chartJet (hf x hx) (C.patch_chart p hp)).1, ?_⟩
  have hn : U ∩ F ⁻¹' C.patch p ∈ 𝓝 x := inter_mem (hOpen.mem_nhds hx)
    ((hf x hx).continuousAt (C.patch_open p |>.mem_nhds hp))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  filter_upwards [Metric.ball_mem_nhds x hr] with z hzb
  have hz : z ∈ U := (hball hzb).1
  have hzpatch := (hball hzb).2
  have hpath : JoinedIn (Metric.ball x r) x z :=
    ((convex_ball x r).isPathConnected ⟨x, hxb⟩).joinedIn x hxb z hzb
  let a : Path (⟨x, hx⟩ : U) ⟨z, hz⟩ :=
    { toFun := fun t => ⟨hpath.somePath t, (hball (hpath.somePath_mem t)).1⟩
      continuous_toFun := hpath.somePath.continuous.subtype_mk _
      source' := Subtype.ext hpath.somePath.source
      target' := Subtype.ext hpath.somePath.target }
  let Qz := radialGauge C F hFU hc hStar h0 ⟨z, hz⟩
  have htr : Qz.symm = Q.symm.trans (C.transport (a.map hc)) :=
    local_transport C hFU hc hStar h0 a
  have hframe := C.transport_frame p (a.map hc)
    (fun t => (hball (hpath.somePath_mem t)).2)
  have hj := (chartJet (hf z hz) (C.patch_chart p hzpatch)).2
  ext w
  rw [transportedDifferential, dif_pos hz]
  change Qz (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) F z w) =
    K (B (f z) (fderiv ℝ f z w))
  rw [hj]
  change Qz (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) F z w) =
    K (B (f z) (chartDifferential p (F z) (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) F z w)))
  have helper (v : E) : Qz v = K (B (f z) (chartDifferential p (F z) v)) := by
    have hv := congrArg (fun e : E ≃L[ℝ] E => e (Qz v)) htr
    change Qz.symm (Qz v) = C.transport (a.map hc) (Q.symm (Qz v)) at hv
    rw [Qz.symm_apply_apply] at hv
    have hh := hframe (Q.symm (Qz v))
    change B (f z) (chartDifferential p (F z) (C.transport (a.map hc) (Q.symm (Qz v)))) =
      B (f x) (chartDifferential p (F x) (Q.symm (Qz v))) at hh
    rw [← hv] at hh
    rw [hh]
    change Qz v = Q (J.symm (A.symm (A (J (Q.symm (Qz v))))))
    simp
  exact helper _


private theorem geometric_jets (C : FlatConnectionOn (E := E) V) {F : E → M}
    (hFU : MapsTo F U V) (hf : ∀ x ∈ U, ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 2 F x)
    (hc : Continuous (liftMap F hFU)) (hOpen : IsOpen U) (hStar : StarConvex ℝ 0 U)
    (h0 : (0 : E) ∈ U) {x : E} (hx : x ∈ U) :
    let P := transportedDifferential C F hFU hc hStar h0
    let D := fderiv ℝ P
    let p := F x
    let B := C.frame p
    let f := (chartAt E p : M → E) ∘ F
    let Q := radialGauge C F hFU hc hStar h0 ⟨x, hx⟩
    let R := (chartIso p p (C.patch_chart p (C.mem_patch p (hFU hx)))).symm.trans Q
    ContDiffAt ℝ 1 P x ∧
      (∀ u v, torsion D x u v = R (connectionTorsion B (f x) (fderiv ℝ f x u) (fderiv ℝ f x v))) ∧
      (∀ w, HasDerivAt (fun t : ℝ => P (x + t • w) w) (R (coordinateAcceleration B f x w)) 0) ∧
      (∀ w, P x w = R (fderiv ℝ f x w)) := by
  let P := transportedDifferential C F hFU hc hStar h0
  let p := F x
  let B := C.frame p
  let f := (chartAt E p : M → E) ∘ F
  let Q := radialGauge C F hFU hc hStar h0 ⟨x, hx⟩
  have hp := C.mem_patch p (hFU hx)
  let J := chartIso p p (C.patch_chart p hp)
  let R := J.symm.trans Q
  let A := asEquiv (B (f x)) (C.frame_bijective p p hp)
  let K := A.symm.trans R
  change ContDiffAt ℝ 1 P x ∧
    (∀ u v, torsion (fderiv ℝ P) x u v =
      R (connectionTorsion B (f x) (fderiv ℝ f x u) (fderiv ℝ f x v))) ∧
    (∀ w, HasDerivAt (fun t : ℝ => P (x + t • w) w) (R (coordinateAcceleration B f x w)) 0) ∧
    (∀ w, P x w = R (fderiv ℝ f x w))
  obtain ⟨hf₂, hloc⟩ := local_differential C hFU hf hc hOpen hStar h0 hx
  change ContDiffAt ℝ 2 f x at hf₂
  change P =ᶠ[𝓝 x] (fun z => K.toContinuousLinearMap.comp ((B (f z)).comp (fderiv ℝ f z))) at hloc
  have hB : ContDiffAt ℝ 1 B (f x) := (C.frame_smooth p p hp).of_le (by norm_num)
  have hf₁ : ContDiffAt ℝ 1 f x := hf₂.of_le (by norm_num)
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf₂.fderiv_right (by norm_num)
  have hP : ContDiffAt ℝ 1 P x :=
    (contDiffAt_const.clm_comp ((hB.comp x hf₁).clm_comp hdf)).congr_of_eventuallyEq hloc
  have hK (v : E) : K (B (f x) v) = R v := by
    change R (A.symm (A v)) = R v
    simp
  have hΓ (u v : E) : B (f x) (christoffel B (f x) u v) = fderiv ℝ B (f x) u v := by
    unfold christoffel
    change A ((A.toContinuousLinearMap).inverse (fderiv ℝ B (f x) u v)) = _
    rw [ContinuousLinearMap.inverse_equiv]
    exact A.apply_symm_apply _
  have hjet (u v : E) : fderiv ℝ P x u v =
      K (fderiv ℝ B (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) +
        B (f x) (fderiv ℝ (fderiv ℝ f) x u v)) := by
    have hB' := hB.differentiableAt_one.hasFDerivAt.comp x hf₁.differentiableAt_one.hasFDerivAt
    have hf' := hdf.differentiableAt_one.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have hh := K.toContinuousLinearMap.hasFDerivAt.comp x (hB'.clm_apply hf')
    have hh' := (hP.differentiableAt_one.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
    have heq : (fun z => P z v) =ᶠ[𝓝 x] (fun z => K (B (f z) (fderiv ℝ f z v))) :=
      hloc.mono fun z hz => congrArg (fun L : E →L[ℝ] E => L v) hz
    have he := (hh'.congr_of_eventuallyEq heq.symm).unique hh
    simpa [ContinuousLinearMap.comp_apply, Function.comp_def, add_comm] using
      congrArg (fun L : E →L[ℝ] E => L u) he
  have hsymm := hf₂.isSymmSndFDerivAt (by norm_num [minSmoothness])
  refine ⟨hP, ?_, ?_, ?_⟩
  · intro u v
    rw [torsion, hjet, hjet, ← map_sub, hsymm.eq u v]
    rw [← hΓ, ← hΓ, add_sub_add_right_eq_sub, ← map_sub, hK]
    rfl
  · intro w
    have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hP' := hP.differentiableAt_one.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have hP'' : HasFDerivAt (fun z => P z w) ((fderiv ℝ P x).flip w) (x + (0 : ℝ) • w) := by
      simpa using hP'
    have h := hP''.comp_hasDerivAt 0 hline
    have hv : fderiv ℝ P x w w = R (coordinateAcceleration B f x w) := by
      rw [hjet, coordinateAcceleration, ← hΓ, ← map_add, hK, add_comm]
    convert h using 1 <;> simp [Function.comp_def, hv]
  · intro w
    exact (congrArg (fun L : E →L[ℝ] E => L w) hloc.eq_of_nhds).trans (hK _)

omit [CompleteSpace E] in
private theorem inverse_chartIso (p q : M) (h : q ∈ (chartAt E p).source) :
    (chartDifferential (E := E) p q).inverse = (chartIso p q h).symm.toContinuousLinearMap := by
  exact ContinuousLinearMap.inverse_equiv (chartIso p q h)

end Geometry

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem frame_christoffel {B : E → E →L[ℝ] E} {x : E}
    (hB : Function.Bijective (B x)) (u v : E) :
    B x (christoffel B x u v) = fderiv ℝ B x u v := by
  let A := asEquiv (B x) hB
  change A (A.toContinuousLinearMap.inverse (fderiv ℝ B x u v)) = _
  rw [ContinuousLinearMap.inverse_equiv]
  exact A.apply_symm_apply _

private theorem frame_covariantDerivative {B : E → E →L[ℝ] E} {Y : E → E} {x : E}
    (hb : Function.Bijective (B x)) (hB : DifferentiableAt ℝ B x)
    (hY : DifferentiableAt ℝ Y x) (u : E) :
    B x (covariantDerivative B Y x u) = fderiv ℝ (fun z => B z (Y z)) x u := by
  rw [covariantDerivative, map_add, frame_christoffel hb,
    (hB.hasFDerivAt.clm_apply hY.hasFDerivAt).fderiv]
  rfl

private theorem curvature_zero {B : E → E →L[ℝ] E} {x : E}
    (hb : ∀ᶠ y in 𝓝 x, Function.Bijective (B y)) (hB : ContDiffAt ℝ 2 B x) (u v w : E) :
    coordinateCurvature B x u v w = 0 := by
  let A := asEquiv (B x) hb.self_of_nhds
  have hdiffB : DifferentiableAt ℝ B x := (hB.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).differentiableAt_one
  have hD := (hB.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hInv := (contDiffAt_map_inverse (n := 1) A).differentiableAt_one.comp x hdiffB
  have hG (v : E) : DifferentiableAt ℝ (fun z => christoffel B z v w) x :=
    hInv.clm_apply ((hD.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w))
  have hjet (u v : E) :
      B x (covariantDerivative B (fun z => christoffel B z v w) x u) =
        fderiv ℝ (fderiv ℝ B) x u v w := by
    rw [frame_covariantDerivative hb.self_of_nhds hdiffB (hG v)]
    have he : (fun z => B z (christoffel B z v w)) =ᶠ[𝓝 x] fun z => fderiv ℝ B z v w :=
      hb.mono fun _ hz => frame_christoffel hz v w
    rw [he.fderiv_eq]
    rw [((hD.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
      (hasFDerivAt_const w x)).fderiv]
    simp
  apply hb.self_of_nhds.1
  rw [coordinateCurvature, map_sub, map_zero, hjet, hjet]
  rw [(hB.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq u v, sub_self]

end Curvature

private theorem plane_derivative (x : Plane) : HasFDerivAt planeCoframe planeSkew x :=
  planeSkew.hasFDerivAt.const_add _

private theorem plane_open : IsOpen halfPlane :=
  isOpen_lt continuous_const continuous_fst

private theorem plane_flat (x : Plane) (hx : x ∈ halfPlane) (u v w : Plane) :
    coordinateCurvature planeCoframe x u v w = 0 := by
  have hn : ∀ᶠ y in 𝓝 x, y ∈ halfPlane := plane_open.mem_nhds hx
  exact curvature_zero (hn.mono fun _ h => plane_bijective h)
    (contDiff_const.add planeSkew.contDiff).contDiffAt u v w

private theorem plane_zero : (0 : Plane) ∈ halfPlane := by
  norm_num [halfPlane]

private theorem plane_star : StarConvex ℝ 0 halfPlane := by
  rw [starConvex_zero_iff]
  intro x hx s hs₀ hs₁
  change -1 < x.1 at hx
  change -1 < s * x.1
  by_cases h : 0 ≤ x.1
  · exact lt_of_lt_of_le (by norm_num) (mul_nonneg hs₀ h)
  · have hmul := mul_le_mul_of_nonpos_right hs₁ (le_of_not_ge h)
    rw [one_mul] at hmul
    exact lt_of_lt_of_le hx hmul

private theorem plane_radial (x : Plane) : planeCoframe x x = x := by
  rw [planeCoframe_apply]
  exact Prod.ext rfl (by dsimp; ring)

private theorem plane_chart (p : Plane) : (chartAt Plane p : Plane → Plane) = id := by
  rw [chartAt_self_eq]
  rfl

private theorem plane_chart_diff (p q : Plane) :
    chartDifferential p q = ContinuousLinearMap.id ℝ Plane := by
  simp [chartDifferential, plane_chart]

private noncomputable def planeFrame (x : halfPlane) : Plane ≃L[ℝ] Plane :=
  asEquiv (planeCoframe x) (plane_bijective x.property)

private noncomputable def planeConnection : FlatConnectionOn (E := Plane) halfPlane where
  transport {p q} _ := (planeFrame p).trans (planeFrame q).symm
  transport_refl p := by ext v <;> simp
  transport_trans a b := by ext v <;> simp
  transport_homotopic _ := rfl
  patch _ := halfPlane
  patch_open _ := plane_open
  mem_patch _ h := h
  patch_chart p := by simp [chartAt_self_eq]
  frame _ := planeCoframe
  frame_smooth p q _ :=
    (contDiff_const.add planeSkew.contDiff).contDiffAt
  frame_bijective _ _ h := plane_bijective h
  transport_frame := by
    intro c p q a _ v
    simp only [plane_chart, id_eq, plane_chart_diff, ContinuousLinearMap.id_apply]
    change planeFrame q ((planeFrame q).symm (planeFrame p v)) = planeFrame p v
    exact (planeFrame q).apply_symm_apply _

private theorem plane_lift : Continuous (liftMap (id : Plane → Plane) (mapsTo_id halfPlane)) :=
  continuous_id

private theorem plane_exp : IsExponential planeConnection id (mapsTo_id halfPlane)
    plane_lift plane_star plane_zero := by
  intro x
  simp only [mfderiv_id]
  change (x : Plane) = (planeFrame x).symm (planeFrame ⟨0, plane_zero⟩ x)
  apply (planeFrame x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change planeCoframe x x = planeCoframe 0 x
  rw [plane_radial]
  simp [planeCoframe]

private theorem plane_geometry : GeometricStraight (U := halfPlane) planeConnection id := by
  intro x hx w
  refine ⟨0, ?_⟩
  have hi : fderiv ℝ (id : Plane → Plane) = fun _ => ContinuousLinearMap.id ℝ Plane :=
    funext fun x => fderiv_id
  have h : planeSkew w w = 0 := by simp [planeSkew_apply, mul_comm]
  simp [planeConnection, plane_chart, coordinateAcceleration, hi, christoffel,
    (plane_derivative x).fderiv, h]

private theorem plane_torsion : connectionTorsion planeCoframe 0 (1, 0) (0, 1) = (0, 2) := by
  have hz : planeCoframe (0 : Plane) = ContinuousLinearMap.id ℝ Plane := by
    simp [planeCoframe]
  norm_num [connectionTorsion, christoffel, (plane_derivative 0).fderiv, hz, planeSkew_apply]

private theorem plane_geodesic_ray {v : Plane} (hv : v ∈ halfPlane) :
    PlaneGeodesic v (fun t : ℝ => t • v) := by
  refine ⟨zero_smul _ _, fun t ht => plane_star.smul_mem hv ht.1 ht.2, ?_⟩
  intro t ht
  refine ⟨v, by simpa using (hasDerivAt_id t).smul_const v, ?_⟩
  rw [planeCoframe]
  change v + planeSkew (t • v) v = v
  rw [map_smul, smul_apply]
  simp [planeSkew_apply, mul_comm]

private theorem plane_geodesic_unique {v : Plane} {γ : ℝ → Plane}
    (h : PlaneGeodesic v γ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t = t • v := by
  obtain ⟨h0, hdom, hvel⟩ := h
  have hfirst (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => (γ s).1) v.1 s := by
    obtain ⟨u, hu, hP⟩ := hvel s hs
    have he : u.1 = v.1 := by
      simpa only [planeCoframe_apply] using congrArg Prod.fst hP
    exact he ▸ hu.fst
  have hray (s : ℝ) : HasDerivAt (fun s => s * v.1) v.1 s := by
    simpa using (hasDerivAt_id s).mul_const v.1
  have hcoord (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (γ s).1 = s * v.1 := by
    apply eq_of_derivWithin_eq
      (fun s hs => (hfirst s hs).differentiableAt.differentiableWithinAt)
      (fun s _ => (hray s).differentiableAt.differentiableWithinAt) _ _ s hs
    · intro r hr
      have hI : r ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hr
      have hd := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) r hI
      rw [(hfirst r hI).hasDerivWithinAt.derivWithin hd, (hray r).hasDerivWithinAt.derivWithin hd]
    · simp [h0]
  let g := fun s : ℝ => ((γ s).2 - s * v.2) / (1 + s * v.1)
  have hden (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 + s * v.1 := by
    have hh : -1 < (γ s).1 := hdom hs
    rw [hcoord s hs] at hh
    linarith
  have hdiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt g 0 s := by
    obtain ⟨u, hu, hP⟩ := hvel s hs
    rw [planeCoframe_apply, Prod.mk.injEq, hcoord s hs] at hP
    have hz : HasDerivAt (fun s => s * v.2) v.2 s := by
      simpa using (hasDerivAt_id s).mul_const v.2
    have hb := ((hray s).const_add 1)
    have hu₂ : HasDerivAt (fun r => (γ r).2) u.2 s := hu.snd
    have hsub : HasDerivAt (fun r => (γ r).2 - r * v.2) (u.2 - v.2) s := hu₂.sub hz
    have hh := hsub.div hb (hden s hs).ne'
    have hnum :
        (u.2 - v.2) * (1 + s * v.1) - ((γ s).2 - s * v.2) * v.1 = 0 := by
      have hp := hP.2
      rw [hP.1] at hp
      linear_combination hp
    rw [hnum, zero_div] at hh
    exact hh
  have hg : g t = 0 := by
    apply eq_of_derivWithin_eq (g := fun _ => 0)
      (fun s hs => (hdiff s hs).differentiableAt.differentiableWithinAt)
      (fun s _ => (hasDerivAt_const s (0 : ℝ)).differentiableAt.differentiableWithinAt) _ _ t ht
    · intro s hs
      have hI : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
      have hd := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) s hI
      simp [(hdiff s hI).hasDerivWithinAt.derivWithin hd]
    · simp [g, h0]
  exact Prod.ext (hcoord t ht) (sub_eq_zero.mp ((div_eq_zero_iff.mp hg).resolve_right (hden t ht).ne'))

theorem OMA.solution : type_of% @OMA.S_mo_250354.main := by
  constructor
  · intro E _ _ _ M _ _ _ U V C F hFU hf hc hOpen hStar h0 hExp
    dsimp only
    let P := transportedDifferential C F hFU hc hStar h0
    let D := fderiv ℝ P
    have hJ x hx := geometric_jets C hFU hf hc hOpen hStar h0 (x := x) hx
    have hP (x : E) (hx : x ∈ U) : ContDiffAt ℝ 1 P x := (hJ x hx).1
    have hD (x : E) (hx : x ∈ U) : HasFDerivAt P (D x) x :=
      (hP x hx).differentiableAt_one.hasFDerivAt
    have hDc : ContinuousOn D U := fun x hx =>
      ((hP x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    have hrad (x : E) (hx : x ∈ U) : P x x = x := by
      change transportedDifferential C F hFU hc hStar h0 x x = x
      rw [transportedDifferential, dif_pos hx]
      have he := hExp ⟨x, hx⟩
      change (radialGauge C F hFU hc hStar h0 ⟨x, hx⟩)
        (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) F x x) = x
      rw [he]
      exact ContinuousLinearEquiv.symm_apply_apply _ _
    have hrec (x : E) (hx : x ∈ U) (w : E) : P x w = w + correction (torsion D) x w :=
      coframe_eq hOpen (fun _ hx _ hs => hStar.smul_mem hx hs.1 hs.2) hD hDc hrad hx w
    refine ⟨hD, hDc, ?_, ?_, hrec, ?_⟩
    · intro x hx u v
      rw [inverse_chartIso (F x) (F x) (C.patch_chart _ (C.mem_patch _ (hFU hx)))]
      exact (hJ x hx).2.1 u v
    · intro x hx w
      rw [inverse_chartIso (F x) (F x) (C.patch_chart _ (C.mem_patch _ (hFU hx)))]
      exact (hJ x hx).2.2.1 w
    · apply Iff.trans _ (geodesics_iff hOpen hrec)
      constructor
      · intro h x hx w
        let J := chartIso (F x) (F x) (C.patch_chart _ (C.mem_patch _ (hFU hx)))
        let R := J.symm.trans (radialGauge C F hFU hc hStar h0 ⟨x, hx⟩)
        obtain ⟨a, ha⟩ := h x hx w
        have hh := (hJ x hx).2.2.1 w
        change coordinateAcceleration _ _ x w = _ at ha
        change HasDerivAt (fun t : ℝ => P (x + t • w) w)
          (R (coordinateAcceleration _ _ x w)) 0 at hh
        refine ⟨a, ?_⟩
        have hv : P x w = R (fderiv ℝ (chartAt E (F x) ∘ F) x w) :=
          (hJ x hx).2.2.2 w
        rw [ha, map_smul, ← hv] at hh
        exact hh
      · intro h x hx w
        let J := chartIso (F x) (F x) (C.patch_chart _ (C.mem_patch _ (hFU hx)))
        let R := J.symm.trans (radialGauge C F hFU hc hStar h0 ⟨x, hx⟩)
        obtain ⟨a, ha⟩ := h x hx w
        have he := ((hJ x hx).2.2.1 w).unique ha
        change R (coordinateAcceleration _ _ x w) = a • P x w at he
        refine ⟨a, R.injective ?_⟩
        rw [map_smul]
        exact he.trans (congrArg (fun v : E => a • v) ((hJ x hx).2.2.2 w))
  · exact ⟨planeConnection, plane_lift, plane_star, plane_zero, fun _ => rfl, plane_flat, plane_exp,
      plane_geometry, plane_torsion, fun _ => plane_geodesic_ray,
      fun _ _ => plane_geodesic_unique⟩
