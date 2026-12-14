import OMAStatements.S_mo_220918

/-
Crux. For every a b : ℝ × ℝ → ℝ of class C¹, if
(∀ x y : ℝ, a (x, y + 1) = a (x, y)) and
(∀ x y : ℝ, b (x + 1, y) = b (x, y)), then there exists p : ℝ × ℝ with
fderiv ℝ b p (1, 0) - fderiv ℝ a p (0, 1) ≤ 0.
This is the zero-degree obstruction on the torus component collapsed by the pullback.
-/

open MeasureTheory Set
open scoped ContDiff Topology

private theorem periodic_curl {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hpa : ∀ x y, a (x, y + 1) = a (x, y))
    (hpb : ∀ x y, b (x + 1, y) = b (x, y)) :
    ¬ ∀ p, 0 < fderiv ℝ b p (1, 0) - fderiv ℝ a p (0, 1) := by
  intro hpos
  let s := Ioc (0 : ℝ) 1
  let D := s ×ˢ s
  let A : ℝ × ℝ → ℝ := fun p => fderiv ℝ a p (0, 1)
  let B : ℝ × ℝ → ℝ := fun p => fderiv ℝ b p (1, 0)
  have hA : Continuous A := (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hB : Continuous B := (hb.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have intOn (f : ℝ × ℝ → ℝ) (hf : Continuous f) : IntegrableOn f D :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have intA (x : ℝ) : ∫ y in (0 : ℝ)..1, A (x, y) = 0 := by
    have hd (y : ℝ) : HasDerivAt (fun t => a (x, t)) (A (x, y)) y :=
      ((ha.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right x y)).hasDerivAt
    rw [intervalIntegral.integral_deriv_eq_sub' (fun t => a (x, t))
      (funext fun y => (hd y).deriv) (fun y _ => (hd y).differentiableAt)]
    · simpa using sub_eq_zero.mpr (hpa x 0)
    · exact (hA.comp (continuous_const.prodMk continuous_id)).continuousOn
  have intB (y : ℝ) : ∫ x in (0 : ℝ)..1, B (x, y) = 0 := by
    have hd (x : ℝ) : HasDerivAt (fun t => b (t, y)) (B (x, y)) x :=
      ((hb.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x y)).hasDerivAt
    rw [intervalIntegral.integral_deriv_eq_sub' (fun t => b (t, y))
      (funext fun x => (hd x).deriv) (fun x _ => (hd x).differentiableAt)]
    · simpa using sub_eq_zero.mpr (hpb 0 y)
    · exact (hB.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hswap (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      (∫ p in D, f p) = ∫ x in s, ∫ y in s, f (x, y) := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod f (by simpa only [← Measure.volume_eq_prod] using intOn f hf)
  have hzA : ∫ p in D, A p = 0 := by
    rw [hswap A hA]
    simp only [s, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), intA, intervalIntegral.integral_zero]
  have hzB : ∫ p in D, B p = 0 := by
    have hswap' : (∫ p in D, B p) = ∫ p in D, (B ∘ Prod.swap) p := by
      rw [Measure.volume_eq_prod]
      exact (setIntegral_prod_swap s s B).symm
    rw [hswap', hswap _ (hB.comp continuous_swap)]
    simp only [Function.comp_apply, Prod.swap, s, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intB, intervalIntegral.integral_zero]
  have hD : (volume : Measure (ℝ × ℝ)) D ≠ 0 := by
    simp [D, s, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  have hp : 0 < ∫ p in D, B p - A p := by
    rw [integral_pos_iff_support_of_nonneg (fun p => (hpos p).le) ((intOn B hB).sub (intOn A hA))]
    have hsupp : Function.support (fun p => B p - A p) = univ := by
      ext p
      simp [Function.mem_support, show B p - A p ≠ 0 from (hpos p).ne']
    change 0 < volume.restrict D (Function.support (fun p => B p - A p))
    simpa [hsupp, Measure.restrict_apply_univ] using (pos_iff_ne_zero.mpr hD)
  rw [integral_sub (intOn B hB) (intOn A hA), hzA, hzB, sub_zero] at hp
  exact (lt_irrefl _ hp)

open OMA.S_mo_220918
open Set Filter Topology
open scoped ContDiff Manifold

namespace OMA

-- The two components are copies of the square complex torus.
private abbrev E := Coordinates 1
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev Torus := Circle × Circle
universe u

private abbrev LiftedTorus := ULift.{u} Torus
private abbrev Base := LiftedTorus.{u} ⊕ LiftedTorus.{u}

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def coord : E ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)

private noncomputable def xy : E ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℂ)).trans Complex.equivRealProdCLM

private def modOne (x : ℝ) : Circle := x

private noncomputable def q (z : E) : Torus :=
  (modOne (xy z).1, modOne (xy z).2)

private theorem q_surj : Function.Surjective q := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ))) a
  obtain ⟨y, rfl⟩ := (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ))) b
  exact ⟨xy.symm (x, y), by simp [q, modOne]⟩

private theorem q_add (z w : E) : q (z + w) = q z + q w := by
  simp [q, modOne]

private theorem q_local : IsLocalHomeomorph q := by
  have hc : IsLocalHomeomorph modOne := AddCircle.isLocalHomeomorph_coe 1
  have hp : IsLocalHomeomorph (fun t : ℝ × ℝ => (modOne t.1, modOne t.2)) := by
    rintro ⟨x, y⟩
    obtain ⟨ex, hx, hex⟩ := hc x
    obtain ⟨ey, hy, hey⟩ := hc y
    exact ⟨ex.prod ey, ⟨hx, hy⟩, congrArg₂ (fun (f g : ℝ → Circle) (t : ℝ × ℝ) => (f t.1, g t.2)) hex hey⟩
  exact hp.comp xy.toHomeomorph.isLocalHomeomorph

private def branch : Base.{u} → Bool := Sum.elim (fun _ => false) (fun _ => true)

private noncomputable def cover (b : Bool) (z : E) : Base.{u} :=
  if b then Sum.inr (ULift.up (q z)) else Sum.inl (ULift.up (q z))

private theorem branch_cover (b : Bool) (z : E) : branch (cover.{u} b z) = b := by
  cases b <;> rfl

private theorem cover_eq_iff {b : Bool} {z w : E} : cover.{u} b z = cover.{u} b w ↔ q z = q w := by
  cases b <;> simp [cover]

private theorem cover_local (b : Bool) : IsLocalHomeomorph (cover.{u} b : E → Base.{u}) := by
  have hp : IsLocalHomeomorph (fun z => (ULift.up (q z) : LiftedTorus.{u})) :=
    Homeomorph.ulift.symm.isLocalHomeomorph.comp q_local
  cases b
  · exact IsOpenEmbedding.inl.isLocalHomeomorph.comp hp
  · exact IsOpenEmbedding.inr.isLocalHomeomorph.comp hp

private theorem exists_lift (p : Base.{u}) : ∃ z, cover.{u} (branch p) z = p := by
  cases p with
  | inl t =>
    rcases t with ⟨t⟩
    obtain ⟨z, rfl⟩ := q_surj t
    exact ⟨z, rfl⟩
  | inr t =>
    rcases t with ⟨t⟩
    obtain ⟨z, rfl⟩ := q_surj t
    exact ⟨z, rfl⟩

private noncomputable def lift (p : Base.{u}) : E := (exists_lift p).choose

private theorem cover_lift (p : Base.{u}) : cover.{u} (branch p) (lift p) = p :=
  (exists_lift p).choose_spec

-- Each chart is a local inverse of the lattice quotient.
private noncomputable def patch (p : Base.{u}) : OpenPartialHomeomorph Base.{u} E :=
  ((cover_local.{u} (branch p) (lift p)).choose).symm

private theorem patch_symm (p : Base.{u}) : ⇑(patch p).symm = cover.{u} (branch p) :=
  (cover_local.{u} (branch p) (lift p)).choose_spec.2.symm

private theorem mem_patch (p : Base.{u}) : p ∈ (patch p).source := by
  have := (patch p).symm.map_source (cover_local.{u} (branch p) (lift p)).choose_spec.1
  change p ∈ (patch p).symm.target
  simpa only [patch_symm, cover_lift] using this

private noncomputable instance : ChartedSpace E Base.{u} where
  atlas := range patch
  chartAt := patch
  mem_chart_source := mem_patch
  chart_mem_atlas p := ⟨p, rfl⟩

private theorem patch_branch {p r : Base.{u}} (hr : r ∈ (patch p).source) :
    branch r = branch p := by
  have h := (patch p).left_inv hr
  rw [patch_symm] at h
  rw [← h, branch_cover.{u}]

private theorem patch_near {p : Base.{u}} {b : Bool} {z : E}
    (h : cover.{u} b z ∈ (patch p).source) :
    (fun w => patch p (cover.{u} b w)) =ᶠ[𝓝 z]
      fun w => w + (patch p (cover.{u} b z) - z) := by
  let d := patch p (cover.{u} b z) - z
  have hb : b = branch p := by simpa only [branch_cover.{u}] using patch_branch h
  have hd : z + d = patch p (cover.{u} b z) := by dsimp [d]; abel
  have hq : q (patch p (cover.{u} b z)) = q z := by
    apply (cover_eq_iff.{u} (b := b)).mp
    have hh := (patch p).left_inv h
    rwa [patch_symm, ← hb] at hh
  have hzero : q d = 0 := by
    rw [← hd, q_add] at hq
    exact add_left_cancel (hq.trans (add_zero (q z)).symm)
  have hz : z + d ∈ (patch p).target := hd.symm ▸ (patch p).map_source h
  have hw : ∀ᶠ w in 𝓝 z, w + d ∈ (patch p).target :=
    (continuous_id.add (continuous_const (y := d))).continuousAt.eventually_mem
      ((patch p).open_target.mem_nhds hz)
  filter_upwards [hw] with w hw
  have he : cover.{u} b (w + d) = cover.{u} b w := cover_eq_iff.mpr (by rw [q_add, hzero, add_zero])
  change patch p (cover.{u} b w) = w + d
  calc
    _ = patch p (cover.{u} b (w + d)) := congrArg (patch p) he.symm
    _ = patch p ((patch p).symm (w + d)) := by rw [patch_symm, ← hb]
    _ = _ := (patch p).right_inv hw

private theorem transition_deriv {p r x : Base.{u}}
    (hp : x ∈ (patch p).source) (hr : x ∈ (patch r).source) :
    fderiv ℝ (fun z => patch r ((patch p).symm z)) (patch p x) =
      ContinuousLinearMap.id ℝ E := by
  have hx : cover.{u} (branch p) (patch p x) = x := by
    rw [← patch_symm, (patch p).left_inv hp]
  have hr' : cover.{u} (branch p) (patch p x) ∈ (patch r).source := hx.symm ▸ hr
  have he := patch_near (p := r) hr'
  have hd := (hasFDerivAt_id (𝕜 := ℝ) (patch p x)).add_const (patch r x - patch p x)
  rw [patch_symm]
  exact (hd.congr_of_eventuallyEq (by simpa only [hx, id_eq] using he)).fderiv

private instance : IsManifold 𝓘(ℂ, E) ω Base.{u} := by
  apply isManifold_of_contDiffOn 𝓘(ℂ, E)
  rintro _ _ ⟨p, rfl⟩ ⟨r, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, range_id, inter_univ]
  change ContDiffOn ℂ ω (fun z => patch r ((patch p).symm z))
    ((patch p).symm.trans (patch r)).source
  intro z hz
  have hr : cover.{u} (branch p) z ∈ (patch r).source := by
    have hh : (patch p).symm z ∈ (patch r).source := hz.2
    simpa only [patch_symm] using hh
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (by simpa only [patch_symm, id_eq] using (patch_near (p := r) hr))).contDiffWithinAt


private abbrev Form1 := E [⋀^Fin 1]→L[ℝ] ℝ
private abbrev Form2 := E [⋀^Fin 2]→L[ℝ] ℝ

private noncomputable def dx : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp xy.toContinuousLinearMap

private noncomputable def dy : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp xy.toContinuousLinearMap

private theorem dx_apply (z : E) : dx z = (z 0).re := rfl
private theorem dy_apply (z : E) : dy z = (z 0).im := rfl

private theorem dx_J (z : E) : dx (Complex.I • z) = -dy z := by
  simp [dx_apply, dy_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re]

private theorem dy_J (z : E) : dy (Complex.I • z) = dx z := by
  simp [dx_apply, dy_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_im]

private theorem extDeriv_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {η : F → F [⋀^Fin 1]→L[ℝ] ℝ} {z : F}
    (h : DifferentiableAt ℝ η z) (u v : F) :
    extDeriv η z ![u, v] =
      fderiv ℝ (fun w => η w ![v]) z u - fderiv ℝ (fun w => η w ![u]) z v := by
  rw [extDeriv_apply h, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth ![u, v] = ![v] := by
    funext i
    fin_cases i
    rfl
  have h1 : (1 : Fin 2).removeNth ![u, v] = ![u] := by
    funext i
    fin_cases i
    rfl
  simp [h0, h1, sub_eq_add_neg]

private theorem extDeriv_translate {k : ℕ}
    (η : E → E [⋀^Fin k]→L[ℝ] ℝ) (z d : E) :
    extDeriv (fun w => η (w + d)) z = extDeriv η (z + d) := by
  simp only [extDeriv, fderiv_comp_add_right]

private theorem dJ_translate (f : E → ℝ) (d : E) :
    differentialCompJ (fun w => f (w + d)) = fun w => differentialCompJ f (w + d) := by
  funext w
  simp only [differentialCompJ, fderiv_comp_add_right]

private theorem dJ_congr {f g : E → ℝ} {z : E} (h : f =ᶠ[𝓝 z] g) :
    differentialCompJ f =ᶠ[𝓝 z] differentialCompJ g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with w hw
  simp only [differentialCompJ, hw]

private theorem dJ_smooth {f : E → ℝ} {z : E} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (differentialCompJ f) z := by
  unfold differentialCompJ
  let A : (E →L[ℝ] ℝ) →L[ℝ] Form1 :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  exact A.contDiff.contDiffAt.comp z
    ((h.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const)

private noncomputable def dxForm : Form1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ 0 dx

private noncomputable def dyForm : Form1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ 0 dy

private noncomputable def area : Form2 :=
  extDeriv (fun z => dx z • dyForm) 0

private theorem area_apply (v : Fin 2 → E) :
    area v = dx (v 0) * dy (v 1) - dx (v 1) * dy (v 0) := by
  have hv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  unfold area
  have h : DifferentiableAt ℝ (fun z => dx z • dyForm) (0 : E) :=
    (dx.smulRight dyForm).differentiableAt
  rw [← hv, extDeriv_one h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousAlternatingMap.smul_apply,
    dyForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul]
  have hd (u : E) : fderiv ℝ (fun z : E => dx z * dy u) 0 = dy u • dx := by
    simp_rw [mul_comm (dx _) (dy u)]
    exact (dx.hasFDerivAt.const_mul _).fderiv
  rw [hd, hd]
  simp [mul_comm]

private theorem area_J (v : Fin 2 → E) : area (fun i => Complex.I • v i) = area v := by
  rw [area_apply, area_apply]
  simp only [dx_J, dy_J]
  ring

private theorem area_positive {v : E} (hv : v ≠ 0) : 0 < area ![v, Complex.I • v] := by
  rw [area_apply]
  change 0 < dx v * dy (Complex.I • v) - dx (Complex.I • v) * dy v
  rw [dx_J, dy_J, dx_apply, dy_apply]
  have h : v 0 ≠ 0 := by
    intro hz
    apply hv
    funext i
    fin_cases i
    exact hz
  have hp : 0 < Complex.normSq (v 0) := Complex.normSq_pos.mpr h
  rw [Complex.normSq_apply] at hp
  nlinarith

private noncomputable def areaForm (w : Bool → ℝ) : RealForm 1 Base.{u} 2 where
  coeff p := fun _ => w (branch p) • area
  smooth _ := contDiffOn_const
  compatible x y p hx hy := by
    change w (branch x) • area = (w (branch y) • area).compContinuousLinearMap
      (fderiv ℝ (fun z => patch y ((patch x).symm z)) (patch x p))
    rw [transition_deriv hx hy, ← patch_branch hx, ← patch_branch hy]
    ext v
    rfl

private theorem areaForm_closed (w : Bool → ℝ) : Closed (areaForm w) := by
  intro p z hz
  change extDeriv (fun _ : E => w (branch p) • area) z = 0
  simp [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]

private theorem areaForm_type (w : Bool → ℝ) : IsTypeOneOne (areaForm w) := by
  intro p z hz v
  change (w (branch p) • area) (fun i => Complex.I • v i) = (w (branch p) • area) v
  simp only [ContinuousAlternatingMap.smul_apply, area_J]

private theorem areaForm_positive (w : Bool → ℝ) (p : Base.{u}) (h : 0 < w (branch p)) :
    PositiveAt (areaForm w) p := by
  intro v hv
  exact mul_pos h (area_positive hv)

private theorem base_kahler : IsKahler 1 Base.{u} :=
  ⟨areaForm (fun _ => 1), areaForm_closed _, areaForm_type _,
    fun p => areaForm_positive _ p zero_lt_one⟩

private noncomputable def potential (z : E) : ℝ := -2 * Real.pi * (dy z)^2

private theorem potential_smooth : ContDiff ℝ ∞ potential :=
  contDiff_const.mul (dy.contDiff.pow 2)

private theorem dj_potential (z : E) :
    differentialCompJ potential z = (-4 * Real.pi * dy z) • dxForm := by
  have hd := ((dy.hasFDerivAt (x := z)).pow 2).const_mul (-2 * Real.pi)
  unfold differentialCompJ potential
  rw [hd.fderiv]
  ext v
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul, ContinuousAlternatingMap.smul_apply, dxForm]
  change (-2 * Real.pi) * ((2 : ℕ) • (dy z) ^ (2 - 1) * dy (Complex.I • v 0)) =
    (-4 * Real.pi * dy z) * dx (v 0)
  rw [dy_J]
  norm_num [nsmul_eq_mul]
  ring

private theorem curvature_potential (z : E) :
    (4 * Real.pi)⁻¹ • extDeriv (differentialCompJ potential) z = area := by
  ext v
  have hv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, ContinuousAlternatingMap.smul_apply, smul_eq_mul, area_apply]
  have hfun : differentialCompJ potential = fun z => (-4 * Real.pi * dy z) • dxForm :=
    funext dj_potential
  rw [hfun]
  have hs : DifferentiableAt ℝ (fun z => (-4 * Real.pi * dy z) • dxForm) z :=
    ((dy.differentiableAt.const_mul _).smul (differentiableAt_const _))
  rw [extDeriv_one hs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousAlternatingMap.smul_apply,
    dxForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul]
  have hc (v : E) :
      fderiv ℝ (fun z => -4 * Real.pi * dy z * dx v) z =
        (-4 * Real.pi * dx v) • dy := by
    simp_rw [mul_assoc (-4 * Real.pi), mul_comm (dy _) (dx v), ← mul_assoc (-4 * Real.pi)]
    exact (dy.hasFDerivAt.const_mul _).fderiv
  rw [hc, hc]
  simp only [smul_apply, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

-- Use the torus transition factors on the left and a single frame on the right.
private noncomputable def frameDomain (i : Base.{u}) : Set Base.{u} :=
  if branch i then branch ⁻¹' {true} else (patch i).source

private theorem frameDomain_open (i : Base.{u}) : IsOpen (frameDomain i) := by
  have h : Continuous branch := continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩
  unfold frameDomain
  split
  · exact h.isOpen_preimage _ (isOpen_discrete _)
  · exact (patch i).open_source

private theorem frameDomain_self (i : Base.{u}) : i ∈ frameDomain i := by
  by_cases hi : branch i = true <;> simp [frameDomain, hi, mem_patch]

private theorem frameDomain_branch {i p : Base.{u}} (h : p ∈ frameDomain i) :
    branch p = branch i := by
  by_cases hi : branch i = true
  · simpa [frameDomain, hi] using h
  · exact patch_branch (by simpa [frameDomain, hi] using h)

private noncomputable def exponent (z : ℂ) (a : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)) * z - (Real.pi : ℂ) * (a : ℂ)^2

private noncomputable def factor (z : ℂ) (a : ℝ) : ℂ := Complex.exp (exponent z a)

private theorem factor_add (z : ℂ) (m k : ℤ) (a : ℝ) :
    factor z a * factor (z + (m : ℂ) + (a : ℂ) * Complex.I) (k : ℝ) =
      factor z (a + (k : ℝ)) := by
  unfold factor
  rw [← Complex.exp_add]
  have he :
      exponent z a + exponent (z + (m : ℂ) + (a : ℂ) * Complex.I) (k : ℝ) =
        exponent z (a + (k : ℝ)) + ((m * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    unfold exponent
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem factor_norm (z : ℂ) (a : ℝ) :
    ‖factor z a‖^2 * Real.exp (-2 * Real.pi * z.im^2) =
      Real.exp (-2 * Real.pi * (z.im + a)^2) := by
  have h : (exponent z a).re = -2 * Real.pi * a * z.im - Real.pi * a^2 := by
    simp [exponent, Complex.mul_re, Complex.mul_im, pow_two]
  simp only [factor, Complex.norm_exp, h, pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem lift_difference {i j p : Base.{u}} (hi : p ∈ (patch i).source)
    (hj : p ∈ (patch j).source) :
    (∃ m : ℤ, (m : ℝ) = dx (patch j p - patch i p)) ∧
    (∃ k : ℤ, (k : ℝ) = dy (patch j p - patch i p)) := by
  have hei := (patch i).left_inv hi
  have hej := (patch j).left_inv hj
  rw [patch_symm, ← patch_branch hi] at hei
  rw [patch_symm, ← patch_branch hj] at hej
  have hq := cover_eq_iff.mp (hej.trans hei.symm)
  have h0 := q_add (patch i p) (patch j p - patch i p)
  have he : patch i p + (patch j p - patch i p) = patch j p := by abel
  rw [he, hq] at h0
  have hz : q (patch j p - patch i p) = 0 :=
    add_left_cancel (h0.symm.trans (add_zero _).symm)
  have hx : (↑(dx (patch j p - patch i p)) : Circle) = 0 := congrArg Prod.fst hz
  have hy : (↑(dy (patch j p - patch i p)) : Circle) = 0 := congrArg Prod.snd hz
  exact ⟨by simpa only [zsmul_eq_mul, mul_one] using ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hx),
    by simpa only [zsmul_eq_mul, mul_one] using ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hy)⟩

private noncomputable def transitionFn (i j p : Base.{u}) : ℂ :=
  if branch i then 1 else factor (coord (patch i p)) (dy (patch j p) - dy (patch i p))

private theorem transition_holo (i j : Base.{u}) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (transitionFn i j) (frameDomain i ∩ frameDomain j) := by
  by_cases hi : branch i = true
  · have he : transitionFn i j = fun _ => 1 := funext fun _ => if_pos hi
    rw [he]
    exact contMDiffOn_const
  have hj : ∀ p ∈ frameDomain i ∩ frameDomain j, branch j ≠ true := by
    intro p hp
    rwa [← frameDomain_branch hp.2, frameDomain_branch hp.1]
  let s := frameDomain i ∩ frameDomain j
  have hsi : s ⊆ (patch i).source := fun p hp => by simpa [frameDomain, hi] using hp.1
  have hsj : s ⊆ (patch j).source := fun p hp => by simpa [frameDomain, hj p hp] using hp.2
  have hf : Continuous (fun t : ℂ × ℝ => factor t.1 t.2) := by
    unfold factor exponent
    fun_prop
  have hc : ContinuousOn (transitionFn i j) s := by
    have hci := (patch i).continuousOn.mono hsi
    have hcj := (patch j).continuousOn.mono hsj
    change ContinuousOn (fun p => transitionFn i j p) s
    simp only [transitionFn, if_neg hi]
    simpa only [Function.comp_def, Pi.sub_apply] using
      hf.comp_continuousOn ((coord.continuous.comp_continuousOn hci).prodMk
        ((dy.continuous.comp_continuousOn hcj).sub (dy.continuous.comp_continuousOn hci)))
  intro p hp
  have ht := mem_chart_source ℂ (transitionFn i j p)
  rw [contMDiffWithinAt_iff_of_mem_source (mem_patch p) ht]
  refine ⟨hc p hp, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, range_id, inter_univ]
  change ContDiffWithinAt ℂ ω (fun w => transitionFn i j ((patch p).symm w)) _ (patch p p)
  have he : cover.{u} (branch p) (patch p p) = p := by
    rw [← patch_symm, (patch p).left_inv (mem_patch p)]
  let d := patch i p - patch p p
  let a := dy (patch j p) - dy (patch i p)
  have hs : ContDiff ℂ ω (fun w : E => factor (coord (w + d)) a) := by
    unfold factor exponent
    exact ((contDiff_const.mul (coord.contDiff.comp (contDiff_id.add contDiff_const))).sub
      contDiff_const).cexp
  have hi' : cover.{u} (branch p) (patch p p) ∈ (patch i).source := he.symm ▸ hsi hp
  have hj' : cover.{u} (branch p) (patch p p) ∈ (patch j).source := he.symm ▸ hsj hp
  have hloc : (fun w => transitionFn i j ((patch p).symm w)) =ᶠ[𝓝 (patch p p)]
      fun w => factor (coord (w + d)) a := by
    filter_upwards [patch_near hi', patch_near hj'] with w hiw hjw
    change patch i (cover.{u} (branch p) w) = _ at hiw
    change patch j (cover.{u} (branch p) w) = _ at hjw
    simp only [he] at hiw hjw
    simp only [transitionFn, if_neg hi, patch_symm, hiw, hjw, d, a, map_add, map_sub]
    congr 1
    ring
  exact (hs.contDiffAt.congr_of_eventuallyEq hloc).contDiffWithinAt

private noncomputable def bundle : HolomorphicLineBundle 1 Base.{u} where
  domain := frameDomain
  isOpen_domain := frameDomain_open
  mem_domain := frameDomain_self
  transition := transitionFn
  holomorphic := transition_holo
  nonzero i j p hi hj := by
    unfold transitionFn
    split <;> simp [factor, Complex.exp_ne_zero]
  self i p hi := by
    unfold transitionFn
    split <;> simp [factor, exponent]
  cocycle i j k p hi hj hk := by
    by_cases hbi : branch i = true
    · have hbj : branch j = true := (frameDomain_branch hj).symm.trans
        ((frameDomain_branch hi).trans hbi)
      simp [transitionFn, hbi, hbj]
    have hb : branch p = false := by
      rw [frameDomain_branch hi]
      exact Bool.eq_false_of_not_eq_true hbi
    have hbj : branch j ≠ true := by simp [← frameDomain_branch hj, hb]
    have hbk : branch k ≠ true := by simp [← frameDomain_branch hk, hb]
    have hi' : p ∈ (patch i).source := by simpa [frameDomain, hbi] using hi
    have hj' : p ∈ (patch j).source := by simpa [frameDomain, hbj] using hj
    have hk' : p ∈ (patch k).source := by simpa [frameDomain, hbk] using hk
    obtain ⟨⟨m, hm⟩, _⟩ := lift_difference hi' hj'
    obtain ⟨_, ⟨n, hn⟩⟩ := lift_difference hj' hk'
    have he (u : E) : (dx u : ℂ) + (dy u : ℂ) * Complex.I = coord u :=
      Complex.re_add_im _
    have hh :
        coord (patch j p) = coord (patch i p) + (m : ℂ) +
          ((dy (patch j p) - dy (patch i p) : ℝ) : ℂ) * Complex.I := by
      have hh' := he (patch j p - patch i p)
      rw [← hm, map_sub dy, map_sub coord] at hh'
      push_cast at hh' ⊢
      linear_combination -hh'
    have hd : dy (patch k p) - dy (patch i p) =
        (dy (patch j p) - dy (patch i p)) + (n : ℝ) := by
      rw [hn, map_sub]
      ring
    have hn' : (n : ℝ) = dy (patch k p) - dy (patch j p) := by simpa only [map_sub] using hn
    simp only [transitionFn, if_neg hbi, if_neg hbj]
    rw [← hn', hh, hd]
    exact factor_add _ m n _

private theorem cover_translate (b : Bool) {z t : E} (h : cover.{u} b t = cover.{u} b z) (w : E) :
    cover.{u} b (w + (t - z)) = cover.{u} b w := by
  have hq := cover_eq_iff.mp h
  have hh := q_add z (t - z)
  have he : z + (t - z) = t := by abel
  rw [he, hq] at hh
  have h0 : q (t - z) = 0 := add_left_cancel (hh.symm.trans (add_zero _).symm)
  exact cover_eq_iff.mpr (by rw [q_add, h0, add_zero])

private theorem patch_cover_self (p : Base.{u}) :
    cover.{u} (branch p) (patch p p) = p := by
  rw [← patch_symm, (patch p).left_inv (mem_patch p)]

private noncomputable def pullOne (α : RealForm 1 Base.{u} 1) (b : Bool) (z : E) : Form1 :=
  α.coeff (cover.{u} b z) (patch (cover.{u} b z) (cover.{u} b z))

private theorem pullOne_near (α : RealForm 1 Base.{u} 1) {p : Base.{u}} {b : Bool} {z : E}
    (h : cover.{u} b z ∈ (patch p).source) :
    pullOne α b =ᶠ[𝓝 z] fun w => α.coeff p (w + (patch p (cover.{u} b z) - z)) := by
  have hmem : ∀ᶠ w in 𝓝 z, cover.{u} b w ∈ (patch p).source :=
    (cover_local.{u} b).continuous.continuousAt.eventually_mem ((patch p).open_source.mem_nhds h)
  filter_upwards [hmem, patch_near h] with w hw hnear
  have hh := α.compatible (cover.{u} b w) p (cover.{u} b w) (mem_patch _) hw
  change pullOne α b w = (α.coeff p (patch p (cover.{u} b w))).compContinuousLinearMap
    (fderiv ℝ (fun x => patch p ((patch (cover.{u} b w)).symm x))
      (patch (cover.{u} b w) (cover.{u} b w))) at hh
  rw [hh, transition_deriv (mem_patch _) hw]
  change patch p (cover.{u} b w) = _ at hnear
  rw [hnear]
  ext v
  rfl

private theorem pullOne_smooth (α : RealForm 1 Base.{u} 1) (b : Bool) : ContDiff ℝ ∞ (pullOne α b) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let p := cover.{u} b z
  let t := patch p p
  have ht : t ∈ (patch p).target := (patch p).map_source (mem_patch p)
  have h := (α.smooth p).contDiffAt ((patch p).open_target.mem_nhds ht)
  have htr : z + (t - z) = t := by abel
  have hh : ContDiffAt ℝ ∞ (fun w => α.coeff p (w + (t - z))) z := by
    have hc : ContDiffAt ℝ ∞ (fun w => α.coeff p w) (z + (t - z)) := htr.symm ▸ h
    exact hc.comp z (contDiff_id.add contDiff_const).contDiffAt
  exact hh.congr_of_eventuallyEq (pullOne_near α (mem_patch p))

private noncomputable def rightFrame : Base.{u} := cover.{u} true 0

private theorem rightFrame_mem {z : E} : cover.{u} true z ∈ frameDomain rightFrame.{u} := by
  simp [rightFrame, frameDomain, branch_cover.{u}]

private noncomputable def rightLog (h : HermitianMetric bundle.{u}) (z : E) : ℝ :=
  Real.log (h.squaredNorm rightFrame.{u} (cover.{u} true z))

private theorem rightLog_shift (h : HermitianMetric bundle.{u}) {z t : E}
    (ht : cover.{u} true t = cover.{u} true z) :
    (fun w => rightLog h (w + (t - z))) = rightLog h := by
  funext w
  unfold rightLog
  rw [cover_translate true ht w]

private theorem rightLog_chart (h : HermitianMetric bundle.{u}) {p : Base.{u}} (hp : branch p = true) :
    (fun w => Real.log (h.squaredNorm rightFrame.{u} ((patch p).symm w))) = rightLog h := by
  rw [patch_symm, hp]
  rfl

private theorem rightLog_smooth (h : HermitianMetric bundle.{u}) : ContDiff ℝ ∞ (rightLog h) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let p := cover.{u} true z
  let t := patch p p
  have hp : branch p = true := branch_cover.{u} _ _
  have ht : t ∈ (patch p).target := (patch p).map_source (mem_patch p)
  have hcov : cover.{u} true t = cover.{u} true z := by
    simpa only [hp] using patch_cover_self p
  have hs := h.smooth rightFrame.{u} p
  change ContDiffOn ℝ ∞ (fun w => h.squaredNorm rightFrame.{u} ((patch p).symm w))
    ((patch p).target ∩ (patch p).symm ⁻¹' frameDomain rightFrame.{u}) at hs
  simp only [patch_symm, hp] at hs
  have hs' := (hs.mono (fun w hw => ⟨hw, rightFrame_mem⟩)).contDiffAt
    ((patch p).open_target.mem_nhds ht)
  have hpos : 0 < h.squaredNorm rightFrame.{u} (cover.{u} true t) := h.positive _ _ rightFrame_mem
  have hl : ContDiffAt ℝ ∞ (rightLog h) t :=
    (Real.contDiffAt_log.mpr hpos.ne').comp t hs'
  have htr : z + (t - z) = t := by abel
  have hc : ContDiffAt ℝ ∞ (rightLog h) (z + (t - z)) := htr.symm ▸ hl
  have hta : ContDiffAt ℝ ∞ (fun w : E => w + (t - z)) z :=
    (contDiff_id.add contDiff_const).contDiffAt
  have hl' : ContDiffAt ℝ ∞ (fun w => rightLog h (w + (t - z))) z :=
    ContDiffAt.comp (g := rightLog h) (f := fun w : E => w + (t - z)) z hc hta
  rwa [rightLog_shift h hcov] at hl'

private theorem real_periods (x y : ℝ) :
    cover.{u} true (xy.symm (x + 1, y)) = cover.{u} true (xy.symm (x, y)) ∧
    cover.{u} true (xy.symm (x, y + 1)) = cover.{u} true (xy.symm (x, y)) := by
  constructor <;> apply cover_eq_iff.mpr <;>
    simp [q, modOne]

-- Any Chern representative restricts to a periodic exterior derivative on the right.
private theorem not_positive : ¬ IsPositive bundle.{u} := by
  rintro ⟨form, _, _, ⟨h, α, hrep⟩, hpos⟩
  let β : E → Form1 := fun z =>
    (4 * Real.pi)⁻¹ • differentialCompJ (rightLog h) z + pullOne α true z
  have hlog := rightLog_smooth h
  have hdJ : ContDiff ℝ ∞ (differentialCompJ (rightLog h)) :=
    contDiff_iff_contDiffAt.mpr fun _ => dJ_smooth hlog.contDiffAt
  have hα := pullOne_smooth α true
  have hβ : ContDiff ℝ ∞ β :=
    ((contDiff_const (c := (4 * Real.pi)⁻¹)).smul hdJ).add hα
  have dJ_period {z t : E} (ht : cover.{u} true t = cover.{u} true z) :
      (fun w => differentialCompJ (rightLog h) (w + (t - z))) =
        differentialCompJ (rightLog h) := by
    rw [← dJ_translate, rightLog_shift h ht]
  have ext_eq (z : E) :
      extDeriv β z = form.coeff (cover.{u} true z) (patch (cover.{u} true z) (cover.{u} true z)) := by
    let p := cover.{u} true z
    let t := patch p p
    have hp : branch p = true := branch_cover.{u} _ _
    have ht : t ∈ (patch p).target := (patch p).map_source (mem_patch p)
    have hcov : cover.{u} true t = cover.{u} true z := by
      simpa only [hp] using patch_cover_self p
    have hz : z + (t - z) = t := by abel
    have ha : extDeriv (pullOne α true) z = extDeriv (α.coeff p) t := by
      rw [(pullOne_near α (mem_patch p)).extDeriv_eq, extDeriv_translate]
      rw [hz]
    have hl : extDeriv (differentialCompJ (rightLog h)) z =
        extDeriv (differentialCompJ (rightLog h)) t := by
      conv_lhs => rw [← dJ_period hcov]
      rw [extDeriv_translate, hz]
    have hr : (patch p).symm t ∈ frameDomain rightFrame.{u} := by
      rw [patch_symm, hp]
      exact rightFrame_mem
    have hEq := hrep rightFrame.{u} p t ht hr
    change form.coeff p t = (4 * Real.pi)⁻¹ •
      extDeriv (differentialCompJ
        (fun w => Real.log (h.squaredNorm rightFrame.{u} ((patch p).symm w)))) t +
      extDeriv (α.coeff p) t at hEq
    rw [rightLog_chart h hp] at hEq
    change extDeriv (fun w =>
      (4 * Real.pi)⁻¹ • differentialCompJ (rightLog h) w + pullOne α true w) z = form.coeff p t
    have hd : DifferentiableAt ℝ
        (fun w => (4 * Real.pi)⁻¹ • differentialCompJ (rightLog h) w) z :=
      (hdJ.const_smul ((4 * Real.pi)⁻¹)).differentiable (by simp) z
    rw [extDeriv_fun_add hd ((hα.differentiable (by simp)).differentiableAt)]
    have hc : extDeriv (fun w => (4 * Real.pi)⁻¹ • differentialCompJ (rightLog h) w) z =
        (4 * Real.pi)⁻¹ • extDeriv (differentialCompJ (rightLog h)) z :=
      extDeriv_fun_smul (4 * Real.pi)⁻¹ (differentialCompJ (rightLog h))
    rw [hc, ha, hl]
    exact hEq.symm
  have hper {z t : E} (ht : cover.{u} true t = cover.{u} true z) : β t = β z := by
    have hh := congrFun (dJ_period ht) z
    have he : z + (t - z) = t := by abel
    change differentialCompJ (rightLog h) (z + (t - z)) = _ at hh
    rw [he] at hh
    simp only [β, pullOne, ht, hh]
  let u : E := xy.symm (1, 0)
  let v : E := Complex.I • u
  have hu : u ≠ 0 := by
    intro h
    have he := congrArg xy h
    simp [u] at he
  have hv : xy.symm (0, 1) = v := by
    apply xy.injective
    rw [xy.apply_symm_apply]
    change (0, 1) = (dx (Complex.I • u), dy (Complex.I • u))
    rw [dx_J, dy_J]
    change (0, 1) = (-(xy u).2, (xy u).1)
    simp [u]
  have hs (k : E) : ContDiff ℝ 1 (fun w => β w ![k]) := by
    let lin : Form1 ≃L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm.toContinuousLinearEquiv
    have hh := (lin.contDiff.comp (hβ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))).clm_apply
      (contDiff_const (c := k))
    have hk : (fun _ : Fin 1 => k) = ![k] := by
      funext i
      fin_cases i
      rfl
    rw [← hk]
    exact hh
  apply periodic_curl ((hs u).comp xy.symm.contDiff) ((hs v).comp xy.symm.contDiff)
  · intro x y
    exact congrArg (fun η : Form1 => η ![u]) (hper (real_periods x y).2)
  · intro x y
    exact congrArg (fun η : Form1 => η ![v]) (hper (real_periods x y).1)
  · intro p
    have he (k : E) (e : ℝ × ℝ) :
        fderiv ℝ ((fun z => β z ![k]) ∘ xy.symm) p e =
          fderiv ℝ (fun z => β z ![k]) (xy.symm p) (xy.symm e) := by
      rw [fderiv_comp p ((hs k).differentiable one_ne_zero).differentiableAt
        xy.symm.differentiableAt, xy.symm.fderiv, ContinuousLinearMap.comp_apply]
      rfl
    rw [he, he, hv]
    change 0 < fderiv ℝ (fun z => β z ![v]) (xy.symm p) u -
      fderiv ℝ (fun z => β z ![u]) (xy.symm p) v
    rw [← extDeriv_one ((hβ.differentiable (by simp)).differentiableAt) u v, ext_eq]
    exact hpos _ u hu

-- The Gaussian frame norms give the standard area form on the left.
private noncomputable def frameNorm (i p : Base.{u}) : ℝ :=
  if branch i then 1 else Real.exp (potential (patch i p))

private theorem frameNorm_near {i : Base.{u}} {b : Bool} {z : E}
    (hi : branch i ≠ true) (h : cover.{u} b z ∈ frameDomain i) :
    (fun w => frameNorm i (cover.{u} b w)) =ᶠ[𝓝 z]
      fun w => Real.exp (potential (w + (patch i (cover.{u} b z) - z))) := by
  have hx : cover.{u} b z ∈ (patch i).source := by simpa [frameDomain, hi] using h
  filter_upwards [patch_near hx] with w hw
  change patch i (cover.{u} b w) = _ at hw
  simp only [frameNorm, if_neg hi, hw]

private noncomputable def metric : HermitianMetric bundle.{u} where
  squaredNorm := frameNorm
  positive i p hp := by
    unfold frameNorm
    split
    · exact zero_lt_one
    · exact Real.exp_pos _
  smooth i x := by
    change ContDiffOn ℝ ∞ (fun z => frameNorm i ((patch x).symm z))
      ((patch x).target ∩ (patch x).symm ⁻¹' frameDomain i)
    by_cases hi : branch i = true
    · simpa only [frameNorm, if_pos hi] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E => (1 : ℝ)) _)
    intro z hz
    have h : cover.{u} (branch x) z ∈ frameDomain i := by
      have h' : (patch x).symm z ∈ frameDomain i := hz.2
      simpa only [patch_symm] using h'
    rw [patch_symm]
    have hs : ContDiff ℝ ∞ (fun w => Real.exp (potential (w + (patch i (cover.{u} (branch x) z) - z)))) :=
      potential_smooth.exp.comp (contDiff_id.add contDiff_const)
    exact (hs.contDiffAt.congr_of_eventuallyEq (frameNorm_near hi h)).contDiffWithinAt
  compatible i j p hi hj := by
    change frameNorm j p = ‖transitionFn i j p‖ ^ 2 * frameNorm i p
    have hb : branch j = branch i := (frameDomain_branch hj).symm.trans (frameDomain_branch hi)
    by_cases hbi : branch i = true
    · have hbj := hb.trans hbi
      simp [frameNorm, transitionFn, hbi, hbj]
    have hbj : branch j ≠ true := by rwa [hb]
    simp only [frameNorm, transitionFn, if_neg hbi, if_neg hbj, potential]
    have h := (factor_norm (coord (patch i p)) (dy (patch j p) - dy (patch i p))).symm
    change Real.exp (-2 * Real.pi * (dy (patch i p) + (dy (patch j p) - dy (patch i p)))^2)
      = _ at h
    have hsum : dy (patch i p) + (dy (patch j p) - dy (patch i p)) = dy (patch j p) := by ring
    rwa [hsum] at h

private noncomputable def zeroOne : RealForm 1 Base.{u} 1 where
  coeff _ _ := 0
  smooth _ := contDiffOn_const
  compatible x y p hx hy := by
    ext v
    rfl

private def weight (b : Bool) : ℝ := if b then 0 else 1

private theorem represents_area : RepresentsFirstChernClass bundle.{u} (areaForm weight) := by
  refine ⟨metric, zeroOne.{u}, ?_⟩
  intro i x
  dsimp only
  intro z hz hp
  change (patch x).symm z ∈ frameDomain i at hp
  have hx : branch ((patch x).symm z) = branch x :=
    patch_branch ((patch x).map_target hz)
  have hix : branch x = branch i := hx.symm.trans (frameDomain_branch hp)
  have hd0 : extDeriv (zeroOne.coeff x) z = 0 := by
    change extDeriv (fun _ : E => (0 : Form1)) z = 0
    simp [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  change weight (branch x) • area =
    (4 * Real.pi)⁻¹ • extDeriv (differentialCompJ
      (fun w => Real.log (frameNorm i ((patch x).symm w)))) z + extDeriv (zeroOne.coeff x) z
  rw [hd0, add_zero, hix, patch_symm]
  by_cases hi : branch i = true
  · have hf : differentialCompJ (fun w => Real.log (frameNorm i (cover.{u} (branch x) w))) =
        fun _ => 0 := by
      funext w
      ext v
      simp [frameNorm, hi, differentialCompJ, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    simp [weight, hi, hf, extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  have hp' : cover.{u} (branch x) z ∈ frameDomain i := by simpa only [patch_symm] using hp
  have hloc : (fun w => Real.log (frameNorm i (cover.{u} (branch x) w))) =ᶠ[𝓝 z]
      fun w => potential (w + (patch i (cover.{u} (branch x) z) - z)) := by
    filter_upwards [frameNorm_near hi hp'] with w hw
    change frameNorm i (cover.{u} (branch x) w) = _ at hw
    rw [hw, Real.log_exp]
  rw [(dJ_congr hloc).extDeriv_eq, dJ_translate, extDeriv_translate, curvature_potential]
  simp [weight, hi]

private theorem bundle_quasi : IsQuasiPositive bundle.{u} := by
  refine ⟨areaForm weight, areaForm_closed _, areaForm_type _, represents_area, ?_, ?_⟩
  · intro p z hz v
    change 0 ≤ weight (branch p) * area ![v, Complex.I • v]
    have hw : 0 ≤ weight (branch p) := by unfold weight; split <;> norm_num
    apply mul_nonneg hw
    by_cases hv : v = 0
    · subst v
      rw [area_apply]
      simp
    · exact (area_positive hv).le
  · exact ⟨cover.{u} false 0, areaForm_positive _ _ (by simp [weight, branch_cover.{u}])⟩

end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220918.main) := by
  intro h
  exact not_positive (h (n := 1) (M := Base) base_kahler bundle bundle_quasi)
