import OMAStatements.S_mo_37827

/-
Crux. For every c : ℝ and z v : Fin 1 → ℂ with c + Complex.normSq (z 0) ≠ 0,
  leviDiagonal (fun w : Fin 1 → ℂ => Real.log (c + Complex.normSq (w 0))) z v =
    4 * c * Complex.normSq (v 0) / (c + Complex.normSq (z 0)) ^ 2.
The case c = 1 gives strict positivity. The case c = 0 gives zero Levi form
for the term added when changing frames.
-/

open Set Filter Topology
open scoped Manifold ContDiff Topology
open OMA.S_mo_37827

universe u

private abbrev C := Fin 1 → ℂ
private abbrev S := OnePoint ℂ
private abbrev X := ℕ × ULift.{u} S

-- The two affine charts of the sphere are related by complex inversion.
private noncomputable def sphereInv : S → S :=
  OnePoint.rec ((0 : ℂ) : S) fun z => if z = 0 then OnePoint.infty else (↑z⁻¹ : S)

private theorem flip_inf : sphereInv (OnePoint.infty : S) = (↑(0 : ℂ) : S) := rfl
private theorem flip_zero : sphereInv (↑(0 : ℂ) : S)  = (OnePoint.infty : S) := by
  change (if (0 : ℂ) = 0 then (OnePoint.infty : S) else ↑((0 : ℂ)⁻¹)) = OnePoint.infty
  simp
private theorem flip_coe {z : ℂ} (hz : z ≠ 0) : sphereInv (↑z : S) = (↑z⁻¹ : S) := by
  change (if z = 0 then (OnePoint.infty : S) else ↑z⁻¹) = ↑z⁻¹
  simp [hz]

private theorem flip_involutive : Function.Involutive sphereInv := by
  intro p
  induction p using OnePoint.rec with
  | infty => rw [flip_inf, flip_zero]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      rw [flip_zero, flip_inf]
    rw [flip_coe hz, flip_coe (inv_ne_zero hz), inv_inv]

private theorem continuous_flip : Continuous sphereInv := by
  have hc : coclosedCompact ℂ = Bornology.cobounded ℂ :=
    coclosedCompact_eq_cocompact.trans Metric.cobounded_eq_cocompact.symm
  rw [continuous_iff_continuousAt]
  intro p
  refine OnePoint.rec (C := fun x : S => ContinuousAt sphereInv x) ?_ (fun z => ?_) p
  · rw [OnePoint.continuousAt_infty', flip_inf, hc]
    have hh := OnePoint.continuous_coe.continuousAt (x := (0 : ℂ))
    refine (hh.tendsto.comp Filter.tendsto_inv₀_cobounded).congr' ?_
    have hne : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 :=
      (Filter.tendsto_inv₀_cobounded' (α := ℂ)).eventually
        (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℂ)) |>.mono
          fun z hz hz0 => by simpa [hz0] using hz
    exact hne.mono fun z hz => (flip_coe hz).symm
  · rw [OnePoint.continuousAt_coe]
    by_cases hz : z = 0
    · subst z
      change Tendsto (sphereInv ∘ (↑)) (𝓝 (0 : ℂ)) (𝓝 (sphereInv (↑(0 : ℂ) : S)))
      rw [flip_zero, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
      refine ⟨?_, ?_⟩
      swap
      · simpa only [Function.comp_apply, flip_zero] using
          (tendsto_pure_nhds (sphereInv ∘ (OnePoint.some : ℂ → S)) (0 : ℂ))
      have hinv : Tendsto Inv.inv (𝓝[≠] (0 : ℂ)) (coclosedCompact ℂ) := by
        rw [hc]
        exact Filter.tendsto_inv₀_nhdsNE_zero
      have hh := (OnePoint.tendsto_coe_infty (X := ℂ)).comp hinv
      refine hh.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℂ)) (a := (0 : ℂ))]
        with w hw
      exact (flip_coe (by simpa using hw)).symm
    · have hh := (OnePoint.continuous_coe (X := ℂ)).continuousAt.comp (continuousAt_inv₀ hz)
      apply hh.congr
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact (flip_coe hw).symm

private noncomputable def flipHomeo : S ≃ₜ S where
  toFun := sphereInv
  invFun := sphereInv
  left_inv := flip_involutive
  right_inv := flip_involutive
  continuous_toFun := continuous_flip
  continuous_invFun := continuous_flip

private noncomputable def sphereParam (b : Bool) (z : ℂ) : S :=
  if b then sphereInv (↑z : S) else ↑z

private theorem sphereParam_open (b : Bool) : IsOpenEmbedding (sphereParam b) := by
  cases b
  · exact OnePoint.isOpenEmbedding_coe
  · exact flipHomeo.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

private def component (n : ℕ) (y : S) : X.{u} := (n, ULift.up y)

private theorem component_open (n : ℕ) : IsOpenEmbedding (component.{u} n) := by
  have hopen : IsOpenEmbedding (Prod.mk n : ULift.{u} S → X.{u}) := by
    refine ⟨isEmbedding_prodMkRight n, ?_⟩
    have h : range (Prod.mk n : ULift.{u} S → X.{u}) = Prod.fst ⁻¹' {n} := by
      ext ⟨m, y⟩
      simp [Prod.ext_iff, eq_comm]
    rw [h]
    exact (isOpen_discrete _).preimage continuous_fst
  exact hopen.comp (Homeomorph.ulift.symm : S ≃ₜ ULift.{u} S).isOpenEmbedding

private noncomputable def param (n : ℕ) (b : Bool) (z : C) : X.{u} :=
  component n (sphereParam b (z 0))

private theorem param_open (n : ℕ) (b : Bool) : IsOpenEmbedding (param n b) :=
  (component_open n).comp ((sphereParam_open b).comp
    (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)).toHomeomorph.isOpenEmbedding)

private noncomputable def cpChart (n : ℕ) (b : Bool) : OpenPartialHomeomorph X.{u} C :=
  ((param_open n b).toOpenPartialHomeomorph (param n b)).symm

private theorem chart_source (n : ℕ) (b : Bool) : (cpChart n b).source = range (param n b) :=
  (param_open n b).toOpenPartialHomeomorph_target _

private theorem chart_symm (n : ℕ) (b : Bool) : ⇑(cpChart n b).symm = param n b :=
  (param_open n b).toOpenPartialHomeomorph_apply _

private theorem chart_param (n : ℕ) (b : Bool) (z : C) :
    cpChart n b (param n b z) = z :=
  (param_open n b).toOpenPartialHomeomorph_left_inv _

private theorem param_chart {n : ℕ} {b : Bool} {x : X.{u}} (hx : x ∈ (cpChart n b).source) :
    param n b (cpChart n b x) = x := by
  simpa only [chart_symm] using (cpChart n b).left_inv hx

private theorem param_in_chart (n : ℕ) (b : Bool) (z : C) :
    param n b z ∈ (cpChart n b).source := by
  rw [chart_source]
  exact mem_range_self z

private noncomputable def kind (x : X.{u}) : Bool := by
  classical
  exact decide (x.2.down = (OnePoint.infty : S))

private noncomputable instance xCharted : ChartedSpace C X.{u} where
  atlas := range (fun p : ℕ × Bool => cpChart p.1 p.2)
  chartAt x := cpChart x.1 (kind x)
  mem_chart_source x := by
    rw [chart_source]
    obtain ⟨n, ⟨y⟩⟩ := x
    induction y using OnePoint.rec with
    | infty => exact ⟨0, by simp [param, component, kind, sphereParam, flip_zero]⟩
    | coe z => exact ⟨fun _ => z, by simp [param, component, kind, sphereParam]⟩
  chart_mem_atlas x := ⟨(x.1, kind x), rfl⟩

private theorem chartAt_def (x : X.{u}) : chartAt C x = cpChart x.1 (kind x) := rfl

private theorem chart_fst {n : ℕ} {b : Bool} {x : X.{u}} (hx : x ∈ (cpChart n b).source) :
    x.1 = n := by
  rw [chart_source] at hx
  obtain ⟨z, rfl⟩ := hx
  rfl

private theorem flip_param {z : C} (n : ℕ) (b : Bool) (hz : z 0 ≠ 0) :
    param n (!b) (fun i => (z i)⁻¹) = param n b z := by
  cases b <;> simp [param, sphereParam, flip_coe, hz, inv_ne_zero]

private theorem zero_excluded (n m : ℕ) (b : Bool) :
    param.{u} n b 0 ∉ (cpChart m (!b)).source := by
  rw [chart_source]
  rintro ⟨z, hz⟩
  have he := congrArg (fun x : X.{u} => x.2.down) hz
  cases b
  · change sphereInv (↑(z 0) : S) = (↑(0 : ℂ) : S) at he
    have hh := congrArg sphereInv he
    rw [flip_involutive, flip_zero] at hh
    exact OnePoint.coe_ne_infty _ hh
  · change (↑(z 0) : S) = sphereInv (↑(0 : ℂ) : S) at he
    rw [flip_zero] at he
    exact OnePoint.coe_ne_infty _ he

private theorem change_nonzero {n m : ℕ} {b a : Bool} {z : C} (hne : b ≠ a)
    (hx : param n b z ∈ (cpChart m a).source) : z 0 ≠ 0 := by
  have ha : a = !b := by cases b <;> cases a <;> simp_all
  subst a
  intro hz
  have he : z = 0 := by
    funext i
    simpa [Fin.eq_zero i] using hz
  subst z
  exact zero_excluded n m b hx

private theorem chart_change {n m : ℕ} {b a : Bool} {z : C}
    (hx : param n b z ∈ (cpChart m a).source) :
    cpChart m a (param n b z) = if b = a then z else fun i => (z i)⁻¹ := by
  have hn : n = m := chart_fst hx
  subst m
  by_cases he : b = a
  · subst a
    simp [chart_param]
  · have ha : a = !b := by cases b <;> cases a <;> simp_all
    rw [if_neg he, ha]
    rw [← flip_param n b (change_nonzero he hx), chart_param]

private noncomputable instance xManifold : IsManifold 𝓘(ℂ, C) ω X := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨n, b⟩, rfl⟩ ⟨⟨m, a⟩, rfl⟩
  have hs (z : C) (hz : z ∈ ((cpChart n b).symm.trans (cpChart m a)).source) :
      param n b z ∈ (cpChart m a).source := by
    have hh := (OpenPartialHomeomorph.trans_source (cpChart n b).symm (cpChart m a)).symm
    rw [← hh] at hz
    simpa only [mem_preimage, chart_symm] using hz.2
  change ContDiffOn ℂ ω (fun z => cpChart m a (param n b z))
    (id ⁻¹' ((cpChart n b).symm.trans (cpChart m a)).source ∩ range id)
  by_cases he : b = a
  · apply contDiff_id.contDiffOn.congr
    intro z hz
    simpa [he] using chart_change (hs z hz.1)
  · apply (contDiffOn_pi.mpr (fun i => (ContinuousLinearMap.proj (R := ℂ) i).contDiff.contDiffOn.inv
      (fun z hz => by simpa only [ContinuousLinearMap.proj_apply, Fin.eq_zero i] using change_nonzero he (hs z hz.1)))).congr
    intro z hz
    simpa [he] using chart_change (hs z hz.1)

private theorem x_not_compact : ¬ IsCompact (univ : Set X.{u}) := by
  intro h
  have hproj := h.image (continuous_fst : Continuous (Prod.fst : X.{u} → ℕ))
  have hu : Prod.fst '' (univ : Set X.{u}) = (univ : Set ℕ) := by
    apply image_univ_of_surjective
    intro n
    exact ⟨component n OnePoint.infty, rfl⟩
  rw [hu, isCompact_iff_finite] at hproj
  exact (Set.infinite_univ : (univ : Set ℕ).Infinite) hproj

private noncomputable def reCoord : C →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj 0)
private noncomputable def imCoord : C →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj 0)
private noncomputable def weight (c : ℝ) (z : C) : ℝ := c + reCoord z ^ 2 + imCoord z ^ 2
private noncomputable def potential (c : ℝ) (z : C) : ℝ := Real.log (weight c z)

private theorem weight_formula (c : ℝ) (z : C) : weight c z = c + Complex.normSq (z 0) := by
  simp [weight, reCoord, imCoord, Complex.normSq_apply, pow_two, add_assoc]

private theorem weight_pos (z : C) : 0 < weight 1 z := by
  unfold weight
  positivity

private theorem weight_smooth (c : ℝ) : ContDiff ℝ ∞ (weight c) :=
  (contDiff_const.add (reCoord.contDiff.pow 2)).add (imCoord.contDiff.pow 2)

private theorem potential_smooth (c : ℝ) (z : C) (hz : weight c z ≠ 0) :
    ContDiffAt ℝ ∞ (potential c) z :=
  (weight_smooth c).contDiffAt.log hz

private noncomputable def weightDeriv (z : C) : C →L[ℝ] ℝ :=
  (2 * reCoord z) • reCoord + (2 * imCoord z) • imCoord

private theorem hasFDerivAt_weight (c : ℝ) (z : C) :
    HasFDerivAt (weight c) (weightDeriv z) z := by
  change HasFDerivAt ((fun y => c + reCoord y ^ 2) + (fun y => imCoord y ^ 2)) _ z
  simpa [weightDeriv] using
    ((reCoord.hasFDerivAt (x := z).pow 2).const_add c).add (imCoord.hasFDerivAt.pow 2)

private theorem first_deriv (c : ℝ) (z v : C) (hz : weight c z ≠ 0) :
    fderiv ℝ (potential c) z v = (weight c z)⁻¹ * weightDeriv z v := by
  have h := ((hasFDerivAt_weight c z).log hz).fderiv
  change fderiv ℝ (potential c) z = _ at h
  rw [h]
  rfl

private theorem hessian_eq_directional (f : C → ℝ) (z v : C)
    (hf : ContDiffAt ℝ 2 f z) :
    iteratedFDeriv ℝ 2 f z ![v, v] = fderiv ℝ (fun y => fderiv ℝ f y v) z v := by
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (differentiableAt_const v)]
  simp

private theorem two_le_smooth : (2 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

private theorem second_deriv (c : ℝ) (z v : C) (hz : weight c z ≠ 0) :
    iteratedFDeriv ℝ 2 (potential c) z ![v, v] =
      (weight c z)⁻¹ * (2 * (reCoord v ^ 2 + imCoord v ^ 2)) -
        (weight c z ^ 2)⁻¹ * (weightDeriv z v) ^ 2 := by
  rw [hessian_eq_directional _ _ _ ((potential_smooth c z hz).of_le two_le_smooth)]
  have hnz : ∀ᶠ y in 𝓝 z, weight c y ≠ 0 :=
    (weight_smooth c).continuous.continuousAt.eventually_ne hz
  have he : (fun y => fderiv ℝ (potential c) y v) =ᶠ[𝓝 z]
      (fun y => (weight c y)⁻¹ * weightDeriv y v) :=
    hnz.mono fun y hy => first_deriv c y v hy
  rw [he.fderiv_eq]
  have hw := (hasDerivAt_inv hz).comp_hasFDerivAt z (hasFDerivAt_weight c z)
  have hd : HasFDerivAt (fun y => weightDeriv y v)
      ((2 * reCoord v) • reCoord + (2 * imCoord v) • imCoord) z := by
    have heq : (fun y => weightDeriv y v) =
        (fun y => reCoord y * (2 * reCoord v)) + (fun y => imCoord y * (2 * imCoord v)) := by
      funext y
      simp [weightDeriv]
      ring
    rw [heq]
    exact (reCoord.hasFDerivAt.mul_const (2 * reCoord v)).add
      (imCoord.hasFDerivAt.mul_const (2 * imCoord v))
  have hh : HasFDerivAt (fun y => (weight c y)⁻¹ * weightDeriv y v) _ z := hw.mul hd
  rw [hh.fderiv]
  simp [weightDeriv]
  ring

private theorem curvature_formula (c : ℝ) (z v : C) (hz : weight c z ≠ 0) :
    leviDiagonal (potential c) z v = 4 * c * Complex.normSq (v 0) / weight c z ^ 2 := by
  have hre : reCoord (Complex.I • v) = -imCoord v := Complex.I_mul_re _
  have him : imCoord (Complex.I • v) = reCoord v := Complex.I_mul_im _
  unfold leviDiagonal
  rw [second_deriv c z v hz, second_deriv c z _ hz]
  simp only [weightDeriv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hre, him]
  have hv : Complex.normSq (v 0) = reCoord v ^ 2 + imCoord v ^ 2 := by
    simp [reCoord, imCoord, Complex.normSq_apply, pow_two]
  rw [hv]
  field_simp
  unfold weight
  ring

private theorem curvature_pos (z v : C) (hv : v ≠ 0) :
    0 < leviDiagonal (potential 1) z v := by
  rw [curvature_formula 1 z v (weight_pos z).ne']
  have hv0 : v 0 ≠ 0 := by
    intro hz
    apply hv
    funext i
    rw [Fin.eq_zero i]
    exact hz
  have h4 : (0 : ℝ) < 4 * 1 := by norm_num
  exact div_pos (mul_pos h4 (Complex.normSq_pos.mpr hv0)) (pow_pos (weight_pos z) _)

private theorem second_real_nonpos (f : ℝ → ℝ) (x : ℝ)
    (h : IsLocalMax f x) (hf : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hmin : IsLocalMin f x := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hf
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [h, hmin] with y h₁ h₂
    exact le_antisymm h₁ h₂
  simpa [heq.deriv.deriv_eq] using hp

private theorem diagonal_nonpos (f : C → ℝ) (z v : C)
    (h : IsLocalMax f z) (hf : ContDiffAt ℝ ∞ f z) :
    iteratedFDeriv ℝ 2 f z ![v, v] ≤ 0 := by
  let A : ℝ →L[ℝ] C := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let line : ℝ → C := fun t => z + A t
  have hline (t : ℝ) : HasDerivAt line v t := by
    simpa [A, line] using (A.hasDerivAt (x := t)).const_add z
  have hzero : line 0 = z := by simp [line]
  have ht : Tendsto line (𝓝 0) (𝓝 z) := hzero ▸ (hline 0).continuousAt.tendsto
  have hmax : IsLocalMax (f ∘ line) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), f (line t) ≤ f (line 0)
    rw [hzero]
    exact ht.eventually h
  have hf2 : ContDiffAt ℝ 2 f z := hf.of_le two_le_smooth
  have hnear : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x :=
    (hf2.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by norm_num)
  have heq : deriv (f ∘ line) =ᶠ[𝓝 0] (fun t => fderiv ℝ f (line t) v) :=
    (ht.eventually hnear).mono fun t hft =>
      (hft.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hdir : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z :=
    ((hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const v)
  have h2 := (hdir.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 0) hzero.symm).deriv
  rw [hessian_eq_directional f z v hf2, ← h2]
  change deriv (fun t => fderiv ℝ f (line t) v) 0 ≤ 0
  rw [← heq.deriv_eq]
  exact second_real_nonpos _ _ hmax (hf.continuousAt.comp_of_eq (hline 0).continuousAt hzero)

private theorem potential_inv (z : C) (hz : z 0 ≠ 0) :
    potential 1 (fun i => (z i)⁻¹) = potential 1 z - potential 0 z := by
  have hp := Complex.normSq_pos.mpr hz
  have he : 1 + (Complex.normSq (z 0))⁻¹ =
      (1 + Complex.normSq (z 0)) / Complex.normSq (z 0) := by
    field_simp <;> ring
  simp only [potential, weight_formula, zero_add, Complex.normSq_inv]
  rw [he, Real.log_div (by positivity) hp.ne']

private theorem potential_sub_smooth {z : C} (hz : z 0 ≠ 0) :
    ContDiffAt ℝ ∞ (potential 1 - potential 0) z := by
  have h0 : weight 0 z ≠ 0 := by simpa [weight_formula] using (Complex.normSq_pos.mpr hz).ne'
  exact (potential_smooth 1 z (weight_pos z).ne').sub (potential_smooth 0 z h0)

private theorem potential_sub_levi {z : C} (hz : z 0 ≠ 0) (v : C) :
    leviDiagonal (potential 1 - potential 0) z v = leviDiagonal (potential 1) z v := by
  have h0 : weight 0 z ≠ 0 := by simpa [weight_formula] using (Complex.normSq_pos.mpr hz).ne'
  have H : leviDiagonal (potential 1 - potential 0) z v =
      leviDiagonal (potential 1) z v - leviDiagonal (potential 0) z v := by
    unfold leviDiagonal
    rw [iteratedFDeriv_sub_apply ((potential_smooth 1 z (weight_pos z).ne').of_le two_le_smooth)
      ((potential_smooth 0 z h0).of_le two_le_smooth)]
    simp
    ring
  rw [H, curvature_formula 0 z v h0]
  simp

private instance x_second_countable : SecondCountableTopology X.{u} := by
  let U (p : ℕ × Bool) := (cpChart p.1 p.2).source
  haveI (p : ℕ × Bool) : SecondCountableTopology (U p) :=
    (cpChart p.1 p.2).secondCountableTopology_source
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun p : ℕ × Bool => (cpChart p.1 p.2).open_source)
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨(x.1, kind x), mem_chart_source C x⟩

private def frameDomain (i : X.{u}) : Set X.{u} := (chartAt C i).source

private theorem frame_fst {i x : X.{u}} (hx : x ∈ frameDomain i) : x.1 = i.1 := chart_fst hx

private theorem same_kind_chart {i j x : X.{u}} (hi : x ∈ frameDomain i)
    (hj : x ∈ frameDomain j) (he : kind i = kind j) : chartAt C i = chartAt C j := by
  rw [chartAt_def, chartAt_def, ← frame_fst hi, ← frame_fst hj, he]

private theorem frame_change {i j x : X.{u}} (hi : x ∈ frameDomain i)
    (hj : x ∈ frameDomain j) (he : kind i ≠ kind j) :
    chartAt C i x 0 ≠ 0 ∧ chartAt C j x = fun t => (chartAt C i x t)⁻¹ := by
  change x ∈ (cpChart i.1 (kind i)).source at hi
  change x ∈ (cpChart j.1 (kind j)).source at hj
  have hh : param i.1 (kind i) (chartAt C i x) = x := param_chart hi
  have hmem : param i.1 (kind i) (chartAt C i x) ∈ (cpChart j.1 (kind j)).source := by
    rwa [hh]
  have hc := chart_change hmem
  rw [hh, if_neg he] at hc
  exact ⟨change_nonzero he hmem, hc⟩

private noncomputable def scalar (i j x : X.{u}) : ℂ :=
  if kind i = kind j then 1 else chartAt C i x 0

private theorem scalar_nonzero (i j x : X.{u}) (hi : x ∈ frameDomain i) (hj : x ∈ frameDomain j) :
    scalar i j x ≠ 0 := by
  by_cases he : kind i = kind j
  · simp [scalar, he]
  · simpa [scalar, he] using (frame_change hi hj he).1

private theorem scalar_cocycle (i j k x : X.{u}) (hi : x ∈ frameDomain i) (hj : x ∈ frameDomain j)
    (hk : x ∈ frameDomain k) : scalar i j x * scalar j k x = scalar i k x := by
  by_cases hij : kind i = kind j
  · simp [scalar, hij, same_kind_chart hi hj hij]
  by_cases hjk : kind j = kind k
  · have hik : kind i ≠ kind k := fun h => hij (h.trans hjk.symm)
    simp only [scalar, if_neg hij, if_pos hjk, if_neg hik, mul_one]
  have hik : kind i = kind k := by
    cases hi' : kind i <;> cases hj' : kind j <;> cases hk' : kind k <;> simp_all
  obtain ⟨hn, he⟩ := frame_change hi hj hij
  simp only [scalar, if_neg hij, if_neg hjk, if_pos hik, he, mul_inv_cancel₀ hn]

private noncomputable def lineBundle : HolomorphicLineBundle 1 X.{u} where
  domain := frameDomain
  isOpen_domain i := (chartAt C i).open_source
  mem_domain := mem_chart_source C
  transition := scalar
  nonzero := scalar_nonzero
  cocycle := scalar_cocycle
  holomorphic i j := by
    change MDifferentiableOn 𝓘(ℂ, C) 𝓘(ℂ)
      (fun x => if kind i = kind j then 1 else chartAt C i x 0) (frameDomain i ∩ frameDomain j)
    by_cases he : kind i = kind j
    · simpa [scalar, he] using
        (mdifferentiableOn_const (I := 𝓘(ℂ, C)) (I' := 𝓘(ℂ)) (c := (1 : ℂ))
          (s := frameDomain i ∩ frameDomain j))
    have hchart : MDifferentiableOn 𝓘(ℂ, C) 𝓘(ℂ, C) (chartAt C i) (frameDomain i) :=
      mdifferentiableOn_atlas (chart_mem_atlas C i)
    have hproj : MDifferentiable 𝓘(ℂ, C) 𝓘(ℂ) (fun z : C => z 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).differentiable.mdifferentiable
    simpa [scalar, he, Function.comp_def] using
      (hproj.comp_mdifferentiableOn hchart).mono inter_subset_left

-- On component n, take the dual of the nth tensor power of the positive bundle.
private noncomputable def inversePowers : HolomorphicLineBundle 1 X.{u} where
  domain := frameDomain
  isOpen_domain i := (chartAt C i).open_source
  mem_domain := mem_chart_source C
  transition i j x := (scalar i j x ^ x.1)⁻¹
  nonzero i j x hi hj := inv_ne_zero (pow_ne_zero _ (scalar_nonzero i j x hi hj))
  cocycle i j k x hi hj hk := by
    rw [← mul_inv, ← mul_pow, scalar_cocycle i j k x hi hj hk]
  holomorphic i j := by
    refine ((lineBundle.holomorphic i j).pow i.1).inv
      (fun x hx => pow_ne_zero _ (scalar_nonzero i j x hx.1 hx.2)) |>.congr ?_
    intro x hx
    change (scalar i j x ^ x.1)⁻¹ = (scalar i j x ^ i.1)⁻¹
    rw [frame_fst hx.1]

private theorem levi_congr {f g : C → ℝ} {z : C} (h : f =ᶠ[𝓝 z] g) (v : C) :
    leviDiagonal f z v = leviDiagonal g z v := by
  unfold leviDiagonal
  rw [((h.iteratedFDeriv ℝ 2).eq_of_nhds)]

private theorem lineBundle_positive : (lineBundle.{u}).Positive := by
  let P (i x : X.{u}) : ℝ := potential 1 (chartAt C i x)
  refine ⟨P, ?_, ?_⟩
  · intro i j x hi hj
    change x ∈ frameDomain i at hi
    change x ∈ frameDomain j at hj
    change potential 1 (chartAt C j x) =
      potential 1 (chartAt C i x) - Real.log (Complex.normSq (scalar i j x))
    by_cases h : kind i = kind j
    · simp [scalar, h, same_kind_chart hi hj h]
    · obtain ⟨hn, he⟩ := frame_change hi hj h
      rw [he]
      simpa [scalar, h, potential, weight_formula] using potential_inv (chartAt C i x) hn
  · intro i x hi
    let z := chartAt C x x
    let f := P i ∘ (chartAt C x).symm
    change ContDiffAt ℝ ∞ f z ∧ ∀ v : C, v ≠ 0 → 0 < leviDiagonal f z v
    have hx : x ∈ frameDomain x := mem_chart_source C x
    have hsymm : (chartAt C x).symm z = x := (chartAt C x).left_inv hx
    have hct : Continuous (chartAt C x).symm := by
      rw [chartAt_def, chart_symm]
      exact (param_open x.1 (kind x)).continuous
    have hleft : (chartAt C x).symm z ∈ frameDomain i := by rwa [hsymm]
    have hnear : ∀ᶠ w in 𝓝 z, (chartAt C x).symm w ∈ frameDomain i :=
      hct.continuousAt.preimage_mem_nhds ((chartAt C i).open_source.mem_nhds hleft)
    have own (w : C) : (chartAt C x).symm w ∈ frameDomain x := by
      rw [frameDomain, chartAt_def, chart_symm]
      exact param_in_chart _ _ _
    have invown (w : C) : chartAt C x ((chartAt C x).symm w) = w := by
      rw [chartAt_def, chart_symm, chart_param]
    by_cases h : kind x = kind i
    · have heq : f =ᶠ[𝓝 z] potential 1 := by
        filter_upwards [hnear] with w hw
        change potential 1 (chartAt C i ((chartAt C x).symm w)) = potential 1 w
        rw [← same_kind_chart (own w) hw h, invown]
      exact ⟨(potential_smooth 1 z (weight_pos z).ne').congr_of_eventuallyEq heq,
        fun v hv => levi_congr heq v ▸ curvature_pos z v hv⟩
    · have hn : z 0 ≠ 0 := (frame_change hx hi h).1
      have heq : f =ᶠ[𝓝 z] (potential 1 - potential 0) := by
        filter_upwards [hnear] with w hw
        have hh := frame_change (own w) hw h
        rw [invown] at hh
        change potential 1 (chartAt C i ((chartAt C x).symm w)) = potential 1 w - potential 0 w
        rw [hh.2, potential_inv w hh.1]
      exact ⟨(potential_sub_smooth hn).congr_of_eventuallyEq heq,
        fun v hv => by rw [levi_congr heq v, potential_sub_levi hn]; exact curvature_pos z v hv⟩

-- The transitions cancel on component m. A positive metric would give a global
-- potential there, whose maximum contradicts strict positivity of its Levi form.
private theorem not_positive_tensor (m : ℕ) :
    ¬ ((lineBundle.{u}).tensorPowTensor inversePowers m).Positive := by
  intro h
  obtain ⟨P, overlap, positive⟩ := h
  have same (i j x : X.{u}) (hi : x ∈ frameDomain i) (hj : x ∈ frameDomain j) (hn : x.1 = m) :
      P j x = P i x := by
    have h := overlap i j x ⟨hi, hi⟩ ⟨hj, hj⟩
    change P j x = P i x - Real.log (Complex.normSq (scalar i j x ^ m *
      (scalar i j x ^ x.1)⁻¹)) at h
    simpa [hn, mul_inv_cancel₀ (pow_ne_zero m (scalar_nonzero i j x hi hj))] using h
  let G (y : S) : ℝ := P (component.{u} m y) (component m y)
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro y
    let x := component.{u} m y
    let e := chartAt C x
    have hx : x ∈ frameDomain x := mem_chart_source C x
    have hs : ContDiffAt ℝ ∞ (P x ∘ e.symm) (e x) := (positive x x ⟨hx, hx⟩).1
    have hc : ContinuousAt (P x) x := by
      refine (hs.continuousAt.comp (e.continuousAt hx)).congr ?_
      filter_upwards [e.open_source.mem_nhds hx] with t ht
      change P x (e.symm (e t)) = P x t
      rw [e.left_inv ht]
    have hcomponent : ContinuousAt (component.{u} m) y := (component_open m).continuous.continuousAt
    have hlocal : ContinuousAt (P x ∘ component.{u} m) y :=
      ContinuousAt.comp (f := component.{u} m) (x := y) hc hcomponent
    refine hlocal.congr ?_
    filter_upwards [hcomponent.preimage_mem_nhds
      (e.open_source.mem_nhds hx)] with t ht
    exact (same x (component m t) (component m t) ht (mem_chart_source C _) rfl).symm
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG.continuousOn
  let x := component.{u} m y
  let e := chartAt C x
  let z := e x
  let f := P x ∘ e.symm
  have hx : x ∈ frameDomain x := mem_chart_source C x
  have hpos : ContDiffAt ℝ ∞ f z ∧ ∀ v : C, v ≠ 0 → 0 < leviDiagonal f z v :=
    positive x x ⟨hx, hx⟩
  have hm : ∀ w : C, f w = G (e.symm w).2.down := by
    intro w
    have ht : e.symm w ∈ frameDomain x := by
      change (chartAt C x).symm w ∈ (chartAt C x).source
      rw [chartAt_def, chart_symm]
      exact param_in_chart _ _ _
    have hfst : (e.symm w).1 = m := frame_fst ht
    have hpair : component m (e.symm w).2.down = e.symm w := Prod.ext hfst.symm rfl
    have hsame := same x (e.symm w) (e.symm w) ht (mem_chart_source C _) hfst
    exact hsame.symm.trans (congrArg (fun i : X.{u} => P i i) hpair.symm)
  have hmax : IsLocalMax f z := by
    apply Eventually.of_forall
    intro w
    rw [hm w, hm z]
    change G (e.symm w).2.down ≤ G (e.symm (e x)).2.down
    rw [e.left_inv hx]
    exact hy (mem_univ _)
  let v : C := 1
  have hv : v ≠ 0 := by
    intro he
    have hh := congrFun he 0
    exact one_ne_zero hh
  have hle : leviDiagonal f z v ≤ 0 :=
    add_nonpos (diagonal_nonpos f z v hmax hpos.1)
      (diagonal_nonpos f z (Complex.I • v) hmax hpos.1)
  exact (not_lt_of_ge hle) (hpos.2 v hv)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37827.main) := by
  intro h
  obtain ⟨M, hM⟩ := h 1 X x_not_compact lineBundle inversePowers lineBundle_positive
  exact not_positive_tensor M (hM M le_rfl)
