import OMAStatements.S_mo_301894

/- Crux: For every smooth real one-form α on T = ℂ² / (ℤ + iℤ)² and
   every pair u, v ∈ ℂ² of constant real tangent vectors, the integral
   over x ∈ T of (dα)ₓ(u,v) against the finite translation-invariant Haar
   measure on T equals zero. -/

open Set Filter MeasureTheory OMA.S_mo_301894
open scoped Topology ContDiff

namespace OMA.Mo301894

noncomputable section

private abbrev V := Model 2
private abbrev C := AddCircle (1 : ℝ)
private abbrev BaseT := Fin 2 → C × C

universe u

private abbrev T := ULift.{u} BaseT

private def qBase (z : V) : BaseT := fun i ↦ ((↑(z i).re : C), (↑(z i).im : C))

private def q (z : V) : T.{u} := ULift.up (qBase z)

private theorem q_sub (x y : V) : q.{u} (x - y) = q.{u} x - q.{u} y := by
  apply ULift.down_injective
  change _ = (_ : BaseT)
  ext i <;> simp [q, qBase]

private theorem q_add (x y : V) : q.{u} (x + y) = q.{u} x + q.{u} y := by
  apply ULift.down_injective
  change _ = (_ : BaseT)
  ext i <;> simp [q, qBase]

private theorem q_zero : q.{u} 0 = 0 := by
  apply ULift.down_injective
  change _ = (_ : BaseT)
  ext i <;> simp [q, qBase]

private theorem intCoordinates {z : V} (hz : q.{u} z = 0) (i : Fin 2) :
    (∃ m : ℤ, (m : ℝ) = (z i).re) ∧ (∃ m : ℤ, (m : ℝ) = (z i).im) := by
  have h := congrFun (congrArg ULift.down hz) i
  have hr := congrArg Prod.fst h
  have hi := congrArg Prod.snd h
  constructor
  · simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hr
  · simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi

private theorem int_small {m : ℤ} (hm : |(m : ℝ)| < 1) : (m : ℝ) = 0 := by
  have h : |m| < 1 := by exact_mod_cast hm
  have hb := abs_lt.mp h
  have hm0 : m = 0 := by omega
  simp [hm0]

private theorem small_lattice {z : V} (h : ‖z‖ < 1) (hz : q.{u} z = 0) : z = 0 := by
  funext i
  apply Complex.ext
  · change (z i).re = 0
    obtain ⟨m, hm⟩ := (intCoordinates hz i).1
    have hs := (Complex.abs_re_le_norm (z i)).trans_lt ((norm_le_pi_norm z i).trans_lt h)
    rw [← hm] at hs ⊢
    simpa using int_small hs
  · change (z i).im = 0
    obtain ⟨m, hm⟩ := (intCoordinates hz i).2
    have hs := (Complex.abs_im_le_norm (z i)).trans_lt ((norm_le_pi_norm z i).trans_lt h)
    rw [← hm] at hs ⊢
    simpa using int_small hs

private theorem locally_shift {X : Type*} [TopologicalSpace X] {f g : X → V} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hq : ∀ᶠ y in 𝓝 x, q.{u} (f y) = q.{u} (g y)) :
    f =ᶠ[𝓝 x] fun y ↦ g y + (f x - g x) := by
  have hqx := hq.self_of_nhds
  have hc : ContinuousAt (fun y ↦ f y - g y) x := hf.sub hg
  have he : ∀ᶠ y in 𝓝 x, ‖(f y - g y) - (f x - g x)‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hc.eventually (Metric.ball_mem_nhds (f x - g x) zero_lt_one)
  filter_upwards [hq, he] with y hy hs
  have hz : q.{u} ((f y - g y) - (f x - g x)) = 0 := by
    simp [q_sub, hy, hqx]
  have hshift := sub_eq_zero.mp (small_lattice hs hz)
  rw [← hshift]
  abel

private def circleMap : ℝ → C := fun x ↦ ↑x

private theorem circle_openQuotient : IsOpenQuotientMap circleMap :=
  QuotientAddGroup.isOpenQuotientMap_mk

private def complexCoordinates : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph

private theorem q_surj : Function.Surjective q.{u} := by
  intro z
  choose x hx using fun i ↦ circle_openQuotient.surjective (z.down i).1
  choose y hy using fun i ↦ circle_openQuotient.surjective (z.down i).2
  refine ⟨fun i ↦ (x i : ℂ) + (y i : ℂ) * Complex.I, ?_⟩
  apply ULift.down_injective
  funext i
  exact Prod.ext (by simpa [q, qBase, circleMap, Complex.add_re, Complex.mul_re] using hx i)
    (by simpa [q, qBase, circleMap, Complex.add_im, Complex.mul_im] using hy i)

private theorem q_cont : Continuous q.{u} := by
  refine continuous_uliftUp.comp (show Continuous qBase from ?_)
  exact continuous_pi fun i ↦
    (circle_openQuotient.continuous.comp (Complex.continuous_re.comp (continuous_apply i))).prodMk
    (circle_openQuotient.continuous.comp (Complex.continuous_im.comp (continuous_apply i)))

private theorem q_open : IsOpenMap q.{u} := by
  let h := Homeomorph.piCongrRight (fun _ : Fin 2 ↦ complexCoordinates)
  have ho := circle_openQuotient.isOpenMap.prodMap circle_openQuotient.isOpenMap
  refine Homeomorph.ulift.symm.isOpenMap.comp (show IsOpenMap qBase from ?_)
  exact (IsOpenMap.piMap (fun _ : Fin 2 ↦ ho)
    (Filter.Eventually.of_forall fun _ ↦ circle_openQuotient.surjective.prodMap
      circle_openQuotient.surjective)).comp h.isOpenMap

private def lift (x : T.{u}) : V := (q_surj x).choose

private theorem q_lift (x : T.{u}) : q.{u} (lift x) = x := (q_surj x).choose_spec

private def localBall (x : T.{u}) : Set V := Metric.ball (lift x) (1 / 4)

private theorem q_inj (x : T.{u}) : InjOn q.{u} (localBall x) := by
  intro u hu v hv hq
  have h : ‖u - v‖ < 1 := by
    rw [← dist_eq_norm]
    have hu' : dist u (lift x) < 1 / 4 := hu
    have hv' : dist v (lift x) < 1 / 4 := hv
    have ht := dist_triangle u (lift x) v
    rw [dist_comm (lift x) v] at ht
    linarith
  have h0 : q.{u} (u - v) = 0 := by rw [q_sub, hq, sub_self]
  exact sub_eq_zero.mp (small_lattice h h0)

private def coveringChart (x : T.{u}) : OpenPartialHomeomorph T.{u} V :=
  (OpenPartialHomeomorph.ofContinuousOpen ((q_inj x).toPartialEquiv q.{u} (localBall x))
    q_cont.continuousOn q_open Metric.isOpen_ball).symm

private theorem chart_inv (x : T.{u}) (z : V) : (coveringChart x).symm z = q.{u} z := rfl

private theorem chart_covers (x : T.{u}) : x ∈ (coveringChart x).source := by
  change x ∈ q.{u} '' localBall x
  exact ⟨lift x, Metric.mem_ball_self (by norm_num), q_lift x⟩

private theorem chart_q {x : T.{u}} {z : T.{u}} (hz : z ∈ (coveringChart x).source) :
    q.{u} (coveringChart x z) = z :=
  (coveringChart x).left_inv hz

private theorem chart_shift {i j : T.{u}} {z : V} (hz : z ∈ changeDomain (coveringChart i)
    (coveringChart j)) :
    (fun w ↦ coveringChart j (q.{u} w)) =ᶠ[𝓝 z]
      fun w ↦ w + (coveringChart j (q.{u} z) - z) := by
  have hs : q.{u} z ∈ (coveringChart j).source := hz.2
  refine locally_shift
    ((coveringChart j).continuousOn.continuousAt ((coveringChart j).open_source.mem_nhds hs)
      |>.comp q_cont.continuousAt)
    continuousAt_id ?_
  filter_upwards [q_cont.continuousAt.eventually ((coveringChart j).open_source.mem_nhds hs)]
    with w hw using chart_q hw

private theorem chart_deriv {i j : T.{u}} {z : V} (hz : z ∈ changeDomain (coveringChart i)
    (coveringChart j)) :
    fderiv ℝ (coveringChart j ∘ (coveringChart i).symm) z = ContinuousLinearMap.id ℝ V := by
  exact (((hasFDerivAt_id z).add_const (coveringChart j (q.{u} z) - z)).congr_of_eventuallyEq
    (chart_shift hz)).fderiv

private def atlas : SmoothAtlas 2 T.{u} where
  chart := coveringChart
  covers := chart_covers
  smoothChange := by
    intro i j z hz
    have hs : ContDiff ℝ ∞ (fun w : V ↦ w + (coveringChart j (q.{u} z) - z)) :=
      contDiff_id.add contDiff_const
    exact (hs.contDiffAt.congr_of_eventuallyEq (chart_shift hz)).contDiffWithinAt

private def e : V := ![1, 0]

private def shear (t : ℂ) (z : V) : V := z + (t * (z 1).im) • e

private def unshear (t : ℂ) (z : V) : V := z - (t * (z 1).im) • e

private theorem shear_add (t : ℂ) (z w : V) :
    shear t (z + w) = shear t z + shear t w := by
  simp only [shear, Pi.add_apply, Complex.add_im, Complex.ofReal_add, mul_add, add_smul]
  abel

private theorem shear_unshear (t : ℂ) (z : V) : shear t (unshear t z) = z := by
  unfold shear unshear
  have he : (z - (t * (z 1).im) • e) 1 = z 1 := by simp [e]
  rw [he, sub_add_cancel]

private theorem unshear_shear (t : ℂ) (z : V) : unshear t (shear t z) = z := by
  unfold shear unshear
  have he : (z + (t * (z 1).im) • e) 1 = z 1 := by simp [e]
  rw [he, add_sub_cancel_right]

private theorem contDiff_correction :
    ContDiff ℝ ∞ (fun p : ℂ × V ↦ (p.1 * (p.2 1).im) • e) := by
  let L : V →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.proj 1))
  exact (contDiff_fst.mul (L.contDiff.comp contDiff_snd)).smul contDiff_const

private theorem contDiff_shear : ContDiff ℝ ∞ (fun p : ℂ × V ↦ shear p.1 p.2) :=
  contDiff_snd.add contDiff_correction

private theorem contDiff_unshear : ContDiff ℝ ∞ (fun p : ℂ × V ↦ unshear p.1 p.2) :=
  contDiff_snd.sub contDiff_correction

private def shearHomeo : (ℂ × V) ≃ₜ (ℂ × V) where
  toFun p := (p.1, shear p.1 p.2)
  invFun p := (p.1, unshear p.1 p.2)
  left_inv p := Prod.ext rfl (unshear_shear _ _)
  right_inv p := Prod.ext rfl (shear_unshear _ _)
  continuous_toFun := continuous_fst.prodMk contDiff_shear.continuous
  continuous_invFun := continuous_fst.prodMk contDiff_unshear.continuous

private theorem unitDisc_open : IsOpen unitDisc := Metric.isOpen_ball

private def twistedChart (p : ℂ × T.{u}) : OpenPartialHomeomorph (ℂ × T.{u}) (ℂ × V) :=
  ((OpenPartialHomeomorph.ofSet unitDisc unitDisc_open).prod (coveringChart p.2)).trans
    shearHomeo.toOpenPartialHomeomorph

private theorem twisted_source (p : ℂ × T.{u}) :
    (twistedChart p).source = unitDisc ×ˢ (coveringChart p.2).source := by
  simp [twistedChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source]

private theorem twisted_apply (p x : ℂ × T.{u}) :
    twistedChart p x = (x.1, shear x.1 (coveringChart p.2 x.2)) := rfl

private theorem twisted_inv (p : ℂ × T.{u}) (s : ℂ × V) :
    (twistedChart p).symm s = (s.1, q.{u} (unshear s.1 s.2)) := rfl

private theorem product_apply (i : T.{u}) (p : ℂ × T.{u}) :
    productChart atlas.{u} i p = (p.1, coveringChart i p.2) := rfl

private theorem product_inv (i : T.{u}) (p : ℂ × V) :
    (productChart atlas.{u} i).symm p = (p.1, q.{u} p.2) := rfl

private theorem product_source (i : T.{u}) :
    (productChart atlas.{u} i).source = univ ×ˢ (coveringChart i).source := rfl

private theorem section_shift {X : Type*} [TopologicalSpace X] {f : X → V} {x : X}
    (hf : ContinuousAt f x) {i : T.{u}} (hx : q.{u} (f x) ∈ (coveringChart i).source) :
    (fun y ↦ coveringChart i (q.{u} (f y))) =ᶠ[𝓝 x]
      fun y ↦ f y + (coveringChart i (q.{u} (f x)) - f x) := by
  have hc : ContinuousAt (fun y ↦ q.{u} (f y)) x := q_cont.continuousAt.comp hf
  have hc' : ContinuousAt (coveringChart i) (q.{u} (f x)) :=
    (coveringChart i).continuousOn.continuousAt ((coveringChart i).open_source.mem_nhds hx)
  refine locally_shift (hc'.comp (f := fun y : X ↦ q.{u} (f y)) hc) hf ?_
  filter_upwards [hc.eventually ((coveringChart i).open_source.mem_nhds hx)] with y hy
  exact chart_q hy

private theorem twisted_change (i j : ℂ × T.{u}) :
    ContDiffOn ℂ ∞ (twistedChart j ∘ (twistedChart i).symm)
      (changeDomain (twistedChart i) (twistedChart j)) := by
  intro p hp
  have hm : (twistedChart i).symm p ∈ (twistedChart j).source := hp.2
  rw [twisted_source, twisted_inv] at hm
  have h := section_shift contDiff_unshear.continuous.continuousAt hm.2
  let d := coveringChart j.2 (q.{u} (unshear p.1 p.2)) - unshear p.1 p.2
  have hs : ContDiff ℂ ∞ (fun x : ℂ × V ↦ (x.1, x.2 + (d + (x.1 * (d 1).im) • e))) := by
    fun_prop
  apply (hs.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [h] with x hx
  simp only [Function.comp_apply, twisted_apply, twisted_inv]
  change coveringChart j.2 (q.{u} (unshear x.1 x.2)) = unshear x.1 x.2 + d at hx
  rw [hx, shear_add, shear_unshear]
  rfl

private theorem from_product (i : T.{u}) (j : ℂ × T.{u}) :
    ContDiffOn ℝ ∞ (twistedChart j ∘ (productChart atlas.{u} i).symm)
      (changeDomain (productChart atlas.{u} i) (twistedChart j)) := by
  intro p hp
  have hm : (productChart atlas.{u} i).symm p ∈ (twistedChart j).source := hp.2
  rw [twisted_source, product_inv] at hm
  have h := section_shift continuous_snd.continuousAt hm.2
  let d := coveringChart j.2 (q.{u} p.2) - p.2
  have hs : ContDiff ℝ ∞ (fun x : ℂ × V ↦ (x.1, shear x.1 (x.2 + d))) :=
    contDiff_fst.prodMk (contDiff_shear.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)))
  apply (hs.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [h] with x hx
  simp only [Function.comp_apply, twisted_apply, product_inv]
  change coveringChart j.2 (q.{u} x.2) = x.2 + d at hx
  rw [hx]

private theorem to_product (i : T.{u}) (j : ℂ × T.{u}) :
    ContDiffOn ℝ ∞ (productChart atlas.{u} i ∘ (twistedChart j).symm)
      (changeDomain (twistedChart j) (productChart atlas.{u} i)) := by
  intro p hp
  have hm : (twistedChart j).symm p ∈ (productChart atlas.{u} i).source := hp.2
  rw [product_source, twisted_inv] at hm
  have h := section_shift contDiff_unshear.continuous.continuousAt hm.2
  let d := coveringChart i (q.{u} (unshear p.1 p.2)) - unshear p.1 p.2
  have hs : ContDiff ℝ ∞ (fun x : ℂ × V ↦ (x.1, unshear x.1 x.2 + d)) :=
    contDiff_fst.prodMk (contDiff_unshear.add contDiff_const)
  apply (hs.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [h] with x hx
  exact Prod.ext rfl hx

private def family : AnalyticFamily atlas.{u} where
  chart := twistedChart
  covers := by
    intro p hp
    rw [twisted_source]
    exact ⟨hp, chart_covers p.2⟩
  overDisc := by
    intro i p hp
    rw [twisted_source] at hp
    exact hp.1
  overBase _ _ _ := rfl
  holomorphicChange := twisted_change
  smoothFromProduct := from_product
  smoothToProduct := to_product

private def unshearCLM (t : ℂ) : V →L[ℝ] V where
  toFun := unshear t
  map_add' z w := by
    simp only [unshear, Pi.add_apply, Complex.add_im, Complex.ofReal_add, mul_add, add_smul]
    abel
  map_smul' r z := by
    ext i
    simp [unshear, Pi.smul_apply, Complex.real_smul, Complex.mul_im, Complex.mul_re]
    ring
  cont := contDiff_unshear.continuous.comp (continuous_const.prodMk continuous_id)

private theorem fiber_deriv {p : ℂ × T.{u}} {i : T.{u}} {t : ℂ} {z : V}
    (hz : ((family.{u}.chart p).symm (t, z)).2 ∈ (atlas.{u}.chart i).source) :
    fderiv ℝ (fun w ↦ atlas.{u}.chart i ((family.{u}.chart p).symm (t, w)).2) z = unshearCLM t := by
  change q.{u} (unshear t z) ∈ (coveringChart i).source at hz
  have h := section_shift (unshearCLM t).continuous.continuousAt hz
  exact (((unshearCLM t).hasFDerivAt.add_const _).congr_of_eventuallyEq h).fderiv

private abbrev Alt (k : ℕ) := ContinuousAlternatingMap ℝ V ℝ (Fin k)

private def xCoord (i : Fin 2) : V →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj i)

private def yCoord (i : Fin 2) : V →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj i)

private def oneForm (l : V →L[ℝ] ℝ) : Alt 1 :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) l

private theorem oneForm_eval (l : V →L[ℝ] ℝ) (v : Fin 1 → V) :
    oneForm l v = l (v 0) := rfl

private def primitive : V →L[ℝ] Alt 1 :=
  (xCoord 0).smulRight (oneForm (yCoord 0)) + (xCoord 1).smulRight (oneForm (yCoord 1))

private def pairing (u : V) : V →L[ℝ] ℝ := xCoord 0 u • yCoord 0 + xCoord 1 u • yCoord 1

private theorem pairing_eval (u v : V) :
    pairing u v = (u 0).re * (v 0).im + (u 1).re * (v 1).im := rfl

private theorem primitive_eval (u : V) (v : Fin 1 → V) :
    primitive u v = pairing u (v 0) := rfl

private def firstPairing (v : V) : V →L[ℝ] ℝ := yCoord 0 v • xCoord 0 + yCoord 1 v • xCoord 1

private theorem firstPairing_eval (u v : V) : firstPairing v u = pairing u v := by
  change (v 0).im * (u 0).re + (v 1).im * (u 1).re = pairing u v
  rw [pairing_eval]
  ring

private theorem extDeriv_one_eval {f : V → Alt 1} {z : V} (hf : DifferentiableAt ℝ f z)
    (v : Fin 2 → V) :
    extDeriv f z v =
      fderiv ℝ (fun w ↦ f w ![v 1]) z (v 0) -
        fderiv ℝ (fun w ↦ f w ![v 0]) z (v 1) := by
  rw [extDeriv_apply hf, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth v = ![v 1] := by funext j; fin_cases j; rfl
  have h₁ : (1 : Fin 2).removeNth v = ![v 0] := by funext j; fin_cases j; rfl
  rw [h₀, h₁]
  simp [sub_eq_add_neg]

private theorem primitive_extDeriv (z : V) (v : Fin 2 → V) :
    extDeriv primitive z v = pairing (v 0) (v 1) - pairing (v 1) (v 0) := by
  rw [extDeriv_one_eval (primitive.differentiableAt)]
  have h (u : V) : (fun w ↦ primitive w ![u]) = firstPairing u := by
    funext w
    exact (primitive_eval w ![u]).trans (firstPairing_eval w u).symm
  rw [h, h, (firstPairing _).fderiv, (firstPairing _).fderiv,
    firstPairing_eval, firstPairing_eval]

private def constantForm : Alt 2 := extDeriv primitive 0

private theorem constantForm_eval (v : Fin 2 → V) :
    constantForm v = pairing (v 0) (v 1) - pairing (v 1) (v 0) :=
  primitive_extDeriv 0 v

private theorem comp_id {k : ℕ} (h : Alt k) :
    h.compContinuousLinearMap (ContinuousLinearMap.id ℝ V) = h := by
  ext v
  rfl

private def omega₀ : Form atlas.{u} univ 2 where
  coeff := fun _ _ ↦ constantForm
  smooth := fun _ ↦ contDiff_const.contDiffOn
  compatible := by
    intro i j z _ hz
    change constantForm = constantForm.compContinuousLinearMap
      (fderiv ℝ (coveringChart j ∘ (coveringChart i).symm) z)
    rw [chart_deriv hz, comp_id]

private theorem central_kahler : IsKahler family.{u} 0 omega₀.{u} := by
  constructor
  · intro i z hz
    change extDeriv (fun _ : V ↦ constantForm) z = 0
    ext v
    rw [extDeriv_apply (differentiableAt_const constantForm)]
    simp
  · intro p i z hz hs
    dsimp only
    rw [fiber_deriv hs]
    have hh : unshearCLM 0 = ContinuousLinearMap.id ℝ V := by
      ext1 v
      change unshear 0 v = v
      simp [unshear]
    rw [hh]
    change (∀ v : Fin 2 → V, (constantForm.compContinuousLinearMap (ContinuousLinearMap.id ℝ V))
      (fun j ↦ Complex.I • v j) =
      (constantForm.compContinuousLinearMap (ContinuousLinearMap.id ℝ V)) v) ∧
      ∀ v : V, v ≠ 0 → 0 < (constantForm.compContinuousLinearMap (ContinuousLinearMap.id ℝ V))
        ![v, Complex.I • v]
    rw [comp_id]
    constructor
    · intro v
      simp only [constantForm_eval, pairing_eval, Pi.smul_apply, smul_eq_mul,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    · intro v hv
      simp only [constantForm_eval, pairing_eval, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      have hne : (v 0).re ≠ 0 ∨ (v 0).im ≠ 0 ∨ (v 1).re ≠ 0 ∨ (v 1).im ≠ 0 := by
        by_contra! h
        apply hv
        funext j
        fin_cases j
        · exact Complex.ext h.1 h.2.1
        · exact Complex.ext h.2.2.1 h.2.2.2
      rcases hne with h | h | h | h <;>
        nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 0).re, sq_nonneg (v 0).im,
          sq_nonneg (v 1).re, sq_nonneg (v 1).im]

private def chartOpen (i : T.{u}) : Set T.{u} := (coveringChart i).source

private def localPrimitive (i : T.{u}) : Form atlas.{u} (chartOpen i) 1 where
  coeff := fun _ z ↦ primitive (coveringChart i (q.{u} z))
  smooth := by
    intro a z hz
    have h := chart_shift (i := a) (j := i) hz
    have hc : ContDiff ℝ ∞ (fun w ↦ primitive (w + (coveringChart i (q.{u} z) - z))) :=
      primitive.contDiff.comp (contDiff_id.add contDiff_const)
    exact (hc.contDiffAt.congr_of_eventuallyEq (h.fun_comp primitive)).contDiffWithinAt
  compatible := by
    intro a b z _ hz
    have h : q.{u} (coveringChart b (q.{u} z)) = q.{u} z := chart_q hz.2
    change primitive (coveringChart i (q.{u} z)) =
      (primitive (coveringChart i (q.{u} (coveringChart b (q.{u} z))))).compContinuousLinearMap
        (fderiv ℝ (coveringChart b ∘ (coveringChart a).symm) z)
    rw [chart_deriv hz, h, comp_id]

private theorem localPrimitive_ext (i a : T.{u}) {z : V}
    (hz : z ∈ chartDomain atlas.{u} (chartOpen i) a) :
    extDeriv ((localPrimitive i).coeff a) z = omega₀.{u}.coeff a z := by
  have H := chart_shift (i := a) (j := i) hz
  have h := (primitive.hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const (coveringChart i (q.{u} z) - z))).congr_of_eventuallyEq
    (H.fun_comp primitive)
  change extDeriv (fun w ↦ primitive (coveringChart i (q.{u} w))) z = extDeriv primitive 0
  have hh : fderiv ℝ (fun w ↦ primitive (coveringChart i (q.{u} w))) z = primitive := by
    simpa [Function.comp_def] using h.fderiv
  simp [extDeriv, hh, primitive.fderiv]

private def transitionPotential (i j x : T.{u}) : ℝ :=
  pairing (coveringChart j x - coveringChart i x) (coveringChart i x)

private theorem potential_shift {i j a : T.{u}} {z : V}
    (hz : z ∈ chartDomain atlas.{u} (chartOpen i ∩ chartOpen j) a) :
    (transitionPotential i j ∘ (atlas.{u}.chart a).symm) =ᶠ[𝓝 z]
      fun w ↦ pairing (coveringChart j (q.{u} z) - coveringChart i (q.{u} z))
        (w + (coveringChart i (q.{u} z) - z)) := by
  have hi := chart_shift (i := a) (j := i) ⟨hz.1, hz.2.1⟩
  have hj := chart_shift (i := a) (j := j) ⟨hz.1, hz.2.2⟩
  filter_upwards [hi, hj] with w hwi hwj
  change pairing (coveringChart j (q.{u} w) - coveringChart i (q.{u} w)) (coveringChart i (q.{u} w)) = _
  rw [hwi, hwj]
  congr 1
  abel

private theorem potential_cocycle (i j k x : T.{u})
    (hi : x ∈ chartOpen i) (hj : x ∈ chartOpen j) (hk : x ∈ chartOpen k) :
    ∃ m : ℤ, transitionPotential i j x + transitionPotential j k x -
      transitionPotential i k x = (m : ℝ) := by
  let a := coveringChart i x
  let b := coveringChart j x
  let c := coveringChart k x
  have hab : q.{u} (b - a) = 0 := by rw [q_sub, chart_q hj, chart_q hi, sub_self]
  have hbc : q.{u} (c - b) = 0 := by rw [q_sub, chart_q hk, chart_q hj, sub_self]
  obtain ⟨m, hm⟩ := (intCoordinates hbc 0).1
  obtain ⟨n, hn⟩ := (intCoordinates hab 0).2
  obtain ⟨p, hp⟩ := (intCoordinates hbc 1).1
  obtain ⟨s, hs⟩ := (intCoordinates hab 1).2
  refine ⟨m * n + p * s, ?_⟩
  change pairing (b - a) a + pairing (c - b) b - pairing (c - a) a = _
  calc
    _ = pairing (c - b) (b - a) := by
      simp only [pairing_eval, Pi.sub_apply, Complex.sub_re, Complex.sub_im]
      ring
    _ = _ := by simp only [pairing_eval, ← hm, ← hn, ← hp, ← hs, Int.cast_add, Int.cast_mul]

private theorem central_integral : IsIntegral omega₀.{u} := by
  refine ⟨chartOpen, localPrimitive, transitionPotential, ?_, ?_, ?_, ?_, potential_cocycle⟩
  · intro i
    exact ⟨(coveringChart i).open_source, chart_covers i⟩
  · intro i a z hz
    exact localPrimitive_ext i a hz
  · intro i j a z hz
    have h := potential_shift hz
    have hc : ContDiff ℝ ∞ (fun w ↦ pairing (coveringChart j (q.{u} z) - coveringChart i (q.{u} z))
        (w + (coveringChart i (q.{u} z) - z))) :=
      (pairing _).contDiff.comp (contDiff_id.add contDiff_const)
    exact (hc.contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt
  · intro i j a z hz
    let d := coveringChart j (q.{u} z) - coveringChart i (q.{u} z)
    have h := ((pairing d).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (coveringChart i (q.{u} z) - z))).congr_of_eventuallyEq
      (potential_shift hz)
    have hh : fderiv ℝ (transitionPotential i j ∘ (atlas.{u}.chart a).symm) z = pairing d := by
      simpa using h.fderiv
    rw [hh]
    change primitive (coveringChart j (q.{u} z)) - primitive (coveringChart i (q.{u} z)) = oneForm (pairing d)
    rw [← map_sub]
    ext v
    rfl

local instance : MeasurableSpace T.{u} := borel T.{u}

local instance : BorelSpace T.{u} := ⟨rfl⟩

private def torusMeasure : Measure T.{u} := Measure.addHaar

private local instance : (torusMeasure.{u}).IsAddHaarMeasure := by
  unfold torusMeasure
  infer_instance

private theorem torusMeasure_pos : 0 < ((torusMeasure.{u}) univ).toReal :=
  ENNReal.toReal_pos
    (ne_of_gt (isOpen_univ.measure_pos (torusMeasure.{u}) (Set.univ_nonempty)))
    (measure_ne_top _ _)

private theorem torus_integrable {f : T.{u} → ℝ} (hf : Continuous f) :
    Integrable f (torusMeasure.{u}) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem derivative_mean (a : V) (g d : T.{u} → ℝ)
    (hg : Continuous g) (hd : Continuous d)
    (h : ∀ (x : T.{u}) (s : ℝ),
      HasDerivAt (fun b : ℝ ↦ g (x + q.{u} (b • a))) (d (x + q.{u} (s • a))) s) :
    ∫ x, d x ∂(torusMeasure.{u}) = 0 := by
  let f (x : T.{u}) (s : ℝ) := d (x + q.{u} (s • a))
  have hf : Continuous (Function.uncurry f) := by
    exact hd.comp (continuous_fst.add (q_cont.comp (continuous_snd.smul continuous_const)))
  have hcomp :
      Integrable (Function.uncurry f) ((torusMeasure.{u}).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hh : IntegrableOn (Function.uncurry f) (univ ×ˢ Icc (0 : ℝ) 1)
        ((torusMeasure.{u}).prod volume) :=
      hf.continuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)
    have hi := hh.mono_set (Set.prod_mono_right Ioc_subset_Icc_self)
    simpa [IntegrableOn, ← Measure.prod_restrict] using hi
  have hswap := integral_integral_swap hcomp
  have hin (x : T.{u}) : (∫ s in (0 : ℝ)..1, f x s) = g (x + q.{u} a) - g x := by
    have hd' : Continuous (f x) :=
      hd.comp (continuous_const.add (q_cont.comp (continuous_id.smul continuous_const)))
    simpa [q_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ g (x + q.{u} (s • a))) (fun s _ ↦ h x s) (hd'.intervalIntegrable 0 1)
  simp only [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hswap
  have hleft : (∫ x, (∫ s in (0 : ℝ)..1, f x s) ∂(torusMeasure.{u})) = 0 := by
    calc
      _ = ∫ x, (g (x + q.{u} a) - g x) ∂(torusMeasure.{u}) := integral_congr_ae (ae_of_all _ hin)
      _ = 0 := by
        have hi : Integrable (fun x : T.{u} ↦ g (x + q.{u} a)) (torusMeasure.{u}) :=
          torus_integrable (hg.comp (continuous_id.add continuous_const))
        rw [integral_sub hi (torus_integrable hg), integral_add_right_eq_self g (q.{u} a), sub_self]
  have hright (s : ℝ) : (∫ x, f x s ∂(torusMeasure.{u})) = ∫ x, d x ∂(torusMeasure.{u}) :=
    integral_add_right_eq_self d _
  rw [hleft] at hswap
  have heq :
      (∫ s in (0 : ℝ)..1, ∫ x, f x s ∂(torusMeasure.{u})) =
        ∫ _ in (0 : ℝ)..1, (∫ x, d x ∂(torusMeasure.{u})) :=
    intervalIntegral.integral_congr fun s _ ↦ hright s
  rw [heq, intervalIntegral.integral_const] at hswap
  simpa using hswap.symm

private def valueAt {k : ℕ} (η : Form atlas.{u} univ k) (x : T.{u}) : Alt k :=
  η.coeff x (coveringChart x x)

private theorem valueAt_target {k : ℕ} (η : Form atlas.{u} univ k) {i : T.{u}} {z : V}
    (hz : z ∈ (coveringChart i).target) : valueAt η (q.{u} z) = η.coeff i z := by
  have hchange : z ∈ changeDomain (coveringChart i) (coveringChart (q.{u} z)) :=
    ⟨hz, chart_covers (q.{u} z)⟩
  have h := η.compatible i (q.{u} z) z ⟨hz, mem_univ _⟩ hchange
  change η.coeff i z = (valueAt η (q.{u} z)).compContinuousLinearMap
    (fderiv ℝ (coveringChart (q.{u} z) ∘ (coveringChart i).symm) z) at h
  rwa [chart_deriv hchange, comp_id, eq_comm] at h

private theorem valueAt_source {k : ℕ} (η : Form atlas.{u} univ k) {i x : T.{u}}
    (hx : x ∈ (coveringChart i).source) : valueAt η x = η.coeff i (coveringChart i x) := by
  have h := valueAt_target η ((coveringChart i).map_source hx)
  rwa [chart_q hx] at h

private theorem valueAt_local {k : ℕ} (η : Form atlas.{u} univ k) {i : T.{u}} {z : V}
    (hz : q.{u} z ∈ (coveringChart i).source) :
    (valueAt η ∘ q.{u}) =ᶠ[𝓝 z]
      fun w ↦ η.coeff i (w + (coveringChart i (q.{u} z) - z)) := by
  have he := section_shift (f := id) continuousAt_id hz
  filter_upwards [he, q_cont.continuousAt.eventually ((coveringChart i).open_source.mem_nhds hz)]
    with w hw hqw
  change valueAt η (q.{u} w) = _
  change coveringChart i (q.{u} w) = w + (coveringChart i (q.{u} z) - z) at hw
  rw [valueAt_source η hqw, hw]

private theorem coeff_smooth_at {k : ℕ} (η : Form atlas.{u} univ k) {i : T.{u}} {z : V}
    (hz : z ∈ (coveringChart i).target) : ContDiffAt ℝ ∞ (η.coeff i) z := by
  apply (η.smooth i z ⟨hz, mem_univ _⟩).contDiffAt
  exact Filter.mem_of_superset ((coveringChart i).open_target.mem_nhds hz)
    (fun w hw ↦ ⟨hw, mem_univ _⟩)

private theorem valueAt_lift_smooth {k : ℕ} (η : Form atlas.{u} univ k) :
    ContDiff ℝ ∞ (valueAt η ∘ q.{u}) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let i := q.{u} z
  have hz : q.{u} z ∈ (coveringChart i).source := chart_covers _
  have hc := coeff_smooth_at η ((coveringChart i).map_source hz)
  have he : z + (coveringChart i (q.{u} z) - z) = coveringChart i (q.{u} z) := by abel
  have htrans : ContDiff ℝ ∞ (fun w : V ↦ w + (coveringChart i (q.{u} z) - z)) :=
    contDiff_id.add contDiff_const
  have hx : ContDiffAt ℝ ∞ (fun w ↦ η.coeff i (w + (coveringChart i (q.{u} z) - z))) z := by
    exact (show ContDiffAt ℝ ∞ (η.coeff i) (z + (coveringChart i (q.{u} z) - z)) from
      he.symm ▸ hc).comp z htrans.contDiffAt
  exact hx.congr_of_eventuallyEq (valueAt_local η hz)

private def evalOne (v : V) : Alt 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem evalOne_apply (v : V) (a : Alt 1) : evalOne v a = a ![v] := by
  have h := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (0 : Fin 1)).apply_symm_apply a
  exact congrArg (fun b : Alt 1 ↦ b ![v]) h

private def scalarValue (α : Form atlas.{u} univ 1) (v : V) (x : T.{u}) : ℝ :=
  evalOne v (valueAt α x)

private theorem scalarLift_smooth (α : Form atlas.{u} univ 1) (v : V) :
    ContDiff ℝ ∞ (scalarValue α v ∘ q.{u}) :=
  (evalOne v).contDiff.comp (valueAt_lift_smooth α)

private theorem scalar_cont (α : Form atlas.{u} univ 1) (v : V) :
    Continuous (scalarValue α v) :=
  (IsOpenQuotientMap.mk q_surj q_cont q_open).continuous_comp_iff.mp
    (scalarLift_smooth α v).continuous

private theorem scalar_fderiv_at (α : Form atlas.{u} univ 1) (v : V) {i : T.{u}} {z : V}
    (hz : q.{u} z ∈ (coveringChart i).source) :
    fderiv ℝ (scalarValue α v ∘ q.{u}) z =
      fderiv ℝ (fun w ↦ α.coeff i w ![v]) (coveringChart i (q.{u} z)) := by
  let s : V → ℝ := fun w ↦ α.coeff i w ![v]
  have hs : DifferentiableAt ℝ s (coveringChart i (q.{u} z)) := by
    simpa [s, Function.comp_def, evalOne_apply] using (evalOne v).differentiableAt.comp
      (coveringChart i (q.{u} z)) ((coeff_smooth_at α ((coveringChart i).map_source hz)).differentiableAt
        (by simp))
  let d := coveringChart i (q.{u} z) - z
  have he : z + d = coveringChart i (q.{u} z) := by dsimp [d]; abel
  have hdr : HasFDerivAt s (fderiv ℝ s (coveringChart i (q.{u} z))) (z + d) := he.symm ▸ hs.hasFDerivAt
  have H := hdr.comp z ((hasFDerivAt_id z).add_const d)
  have heq : (scalarValue α v ∘ q.{u}) =ᶠ[𝓝 z] (s ∘ fun w ↦ w + d) := by
    simpa [scalarValue, s, d, Function.comp_def, evalOne_apply] using
      (valueAt_local α hz).fun_comp (evalOne v)
  simpa [s] using (H.congr_of_eventuallyEq heq).fderiv

private def directionDerivative (α : Form atlas.{u} univ 1) (u v : V) (x : T.{u}) : ℝ :=
  fderiv ℝ (fun w ↦ α.coeff x w ![v]) (coveringChart x x) u

private theorem direction_at_q (α : Form atlas.{u} univ 1) (u v z : V) :
    directionDerivative α u v (q.{u} z) = fderiv ℝ (scalarValue α v ∘ q.{u}) z u := by
  rw [scalar_fderiv_at α v (chart_covers (q.{u} z))]
  rfl

private theorem direction_cont (α : Form atlas.{u} univ 1) (u v : V) :
    Continuous (directionDerivative α u v) := by
  apply (IsOpenQuotientMap.mk q_surj q_cont q_open).continuous_comp_iff.mp
  simpa [Function.comp_def, direction_at_q] using
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      ((scalarLift_smooth α v).continuous_fderiv (by simp))

private theorem direction_mean (α : Form atlas.{u} univ 1) (u v : V) :
    ∫ x, directionDerivative α u v x ∂(torusMeasure.{u}) = 0 := by
  apply derivative_mean u (scalarValue α v) _ (scalar_cont α v) (direction_cont α u v)
  intro x s
  let z := lift x + s • u
  have he (b : ℝ) : q.{u} (lift x + b • u) = x + q.{u} (b • u) := by rw [q_add, q_lift]
  have hd := (((scalarLift_smooth α v).contDiffAt (x := z)).differentiableAt (by simp)).hasFDerivAt
  have hh := hd.comp_hasDerivAt s (((hasDerivAt_id s).smul_const u).const_add (lift x))
  have hv : directionDerivative α u v (x + q.{u} (s • u)) =
      fderiv ℝ (scalarValue α v ∘ q.{u}) z u := by
    rw [← he, direction_at_q]
  simpa [Function.comp_def, he, hv] using hh

private theorem exact_value (α : Form atlas.{u} univ 1) (u v : V) (x : T.{u}) :
    extDeriv (α.coeff x) (coveringChart x x) ![u, v] =
      directionDerivative α u v x - directionDerivative α v u x := by
  have h := coeff_smooth_at α ((coveringChart x).map_source (chart_covers x))
  rw [extDeriv_one_eval (h.differentiableAt (by simp))]
  rfl

private theorem exact_mean (α : Form atlas.{u} univ 1) (u v : V) :
    ∫ x, extDeriv (α.coeff x) (coveringChart x x) ![u, v] ∂(torusMeasure.{u}) = 0 := by
  simp_rw [exact_value]
  rw [integral_sub (torus_integrable (direction_cont α u v))
    (torus_integrable (direction_cont α v u)), direction_mean, direction_mean, sub_self]

private theorem exact_integrable (α : Form atlas.{u} univ 1) (u v : V) :
    Integrable (fun x ↦ extDeriv (α.coeff x) (coveringChart x x) ![u, v]) torusMeasure.{u} := by
  simp_rw [exact_value]
  exact (torus_integrable (direction_cont α u v)).sub (torus_integrable (direction_cont α v u))

private theorem average_in_class {η : Form atlas.{u} univ 2} (hη : SameClass omega₀.{u} η)
    (u v : V) :
    (∫ x, valueAt η x ![u, v] ∂(torusMeasure.{u})) =
      ((torusMeasure.{u}) univ).toReal * constantForm ![u, v] := by
  obtain ⟨α, hα⟩ := hη
  have h (x : T.{u}) : valueAt η x ![u, v] =
      constantForm ![u, v] + extDeriv (α.coeff x) (coveringChart x x) ![u, v] := by
    have he := congrArg (fun a : Alt 2 ↦ a ![u, v])
      (hα x (coveringChart x x) ((coveringChart x).map_source (chart_covers x)))
    change valueAt η x ![u, v] - constantForm ![u, v] =
      extDeriv (α.coeff x) (coveringChart x x) ![u, v] at he
    linarith only [he]
  simp_rw [h]
  rw [integral_add (integrable_const _) (exact_integrable α u v), exact_mean,
    add_zero, integral_const]
  rfl

private def fiberJ (t : ℂ) (v : V) : V := unshear t (Complex.I • shear t v)

private theorem valueAt_invariant {η : Form atlas.{u} univ 2} {t : ℂ}
    (ht : t ∈ unitDisc) (hη : IsKahler family.{u} t η) (x : T.{u}) (w : Fin 2 → V) :
    valueAt η x (fun j ↦ fiberJ t (w j)) = valueAt η x w := by
  let p : ℂ × T.{u} := (t, x)
  let z := shear t (coveringChart x x)
  have hp : p ∈ (family.{u}.chart p).source := family.{u}.covers p ht
  have hz : (t, z) ∈ (family.{u}.chart p).target := (family.{u}.chart p).map_source hp
  have hs : ((family.{u}.chart p).symm (t, z)).2 ∈ (atlas.{u}.chart x).source := by
    change q.{u} (unshear t (shear t (coveringChart x x))) ∈ (coveringChart x).source
    rw [unshear_shear, chart_q (chart_covers x)]
    exact chart_covers x
  have hi := (hη.2 p x z hz hs).1 (fun j ↦ shear t (w j))
  dsimp only at hi
  rw [fiber_deriv hs] at hi
  change
    η.coeff x (coveringChart x (q.{u} (unshear t (shear t (coveringChart x x)))))
      (fun j ↦ fiberJ t (w j)) =
    η.coeff x (coveringChart x (q.{u} (unshear t (shear t (coveringChart x x)))))
      (fun j ↦ unshear t (shear t (w j))) at hi
  rw [unshear_shear, chart_q (chart_covers x)] at hi
  simpa only [unshear_shear, valueAt] using hi

private def e₂ : V := ![0, 1]

private theorem test_pair : constantForm ![e, e₂] = 0 := by
  simp [constantForm_eval, pairing_eval, e, e₂]

private theorem test_twisted_pair (s : ℝ) :
    constantForm ![fiberJ (s : ℂ) e, fiberJ (s : ℂ) e₂] = s := by
  have h₁ : fiberJ (s : ℂ) e = ![Complex.I, 0] := by
    funext i
    fin_cases i <;> simp [fiberJ, shear, unshear, e]
  have h₂ : fiberJ (s : ℂ) e₂ = ![-(s : ℂ), Complex.I] := by
    funext i
    fin_cases i <;> simp [fiberJ, shear, unshear, e, e₂]
  rw [h₁, h₂]
  simp [constantForm_eval, pairing_eval]

private theorem nearby_bad (s : ℝ) (hs : s ≠ 0) (ht : (s : ℂ) ∈ unitDisc) :
    ¬ ∃ η : Form atlas.{u} univ 2, IsKahler family.{u} (s : ℂ) η ∧ SameClass omega₀.{u} η := by
  rintro ⟨η, hη, hclass⟩
  let a := fiberJ (s : ℂ) e
  let b := fiberJ (s : ℂ) e₂
  have hw : (fun j : Fin 2 ↦ fiberJ (s : ℂ) (![e, e₂] j)) = ![a, b] := by
    funext j
    fin_cases j <;> rfl
  have he (x : T.{u}) : valueAt η x ![a, b] = valueAt η x ![e, e₂] := by
    simpa only [hw] using valueAt_invariant ht hη x ![e, e₂]
  have hmean := integral_congr_ae (μ := (torusMeasure.{u})) (ae_of_all _ he)
  rw [average_in_class hclass a b, average_in_class hclass e e₂] at hmean
  have h := mul_left_cancel₀ (ne_of_gt torusMeasure_pos) hmean
  change constantForm ![fiberJ (s : ℂ) e, fiberJ (s : ℂ) e₂] = constantForm ![e, e₂] at h
  rw [test_twisted_pair, test_pair] at h
  exact hs h

end

end OMA.Mo301894

open OMA.Mo301894 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301894.main) := by
  intro h
  obtain ⟨r, hr, hr₁, hnear⟩ := h 2 T atlas family omega₀ central_kahler central_integral
  let s : ℝ := r / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : s < r := by dsimp [s]; linarith
  have hn : ‖(s : ℂ)‖ < r := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] using hsr
  have hd : (s : ℂ) ∈ unitDisc := by
    change dist (s : ℂ) 0 < 1
    rw [dist_zero_right]
    exact hn.trans_le hr₁
  exact nearby_bad s hs.ne' hd (hnear (s : ℂ) hn)
