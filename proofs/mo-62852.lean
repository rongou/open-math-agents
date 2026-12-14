import OMAStatements.S_mo_62852

/- Crux. For every smooth map f : ℝ × ℝ → (ℝ/ℤ)² and every R : ℝ and p in
   the torus such that f a = p for every a with R ≤ ‖a‖, the integral over
   ℝ × ℝ of det(Df(a)(1, 0), Df(a)(0, 1)) in the translation atlas is zero. -/

open Filter Set MeasureTheory OMA.S_mo_62852
open scoped Manifold ContDiff Topology

universe u
private abbrev E := Coord 2
private abbrev C := AddCircle (1 : ℝ)
private abbrev W := ULift.{u} (C × C)

private noncomputable def L : E ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.piFinTwo ℝ fun _ => ℝ)

private def circle (x : ℝ) : C := QuotientAddGroup.mk x

private theorem circleLocal : IsLocalHomeomorph circle := (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph

private theorem prodLocal : IsLocalHomeomorph (Prod.map circle circle) := by
  intro p
  let e := (circleLocal.localInverseAt p.1).symm.prod (circleLocal.localInverseAt p.2).symm
  refine ⟨e, ⟨circleLocal.self_mem_localInverseAt_target, circleLocal.self_mem_localInverseAt_target⟩, ?_⟩
  funext z
  exact Prod.ext (congrFun (circleLocal.localInverseAt_symm p.1) z.1).symm
    (congrFun (circleLocal.localInverseAt_symm p.2) z.2).symm

private noncomputable def project (v : E) : W.{u} := ⟨Prod.map circle circle (L v)⟩

private theorem projectLocal : IsLocalHomeomorph (project : E → W.{u}) :=
  Homeomorph.ulift.symm.isLocalHomeomorph.comp (prodLocal.comp L.toHomeomorph.isLocalHomeomorph)

private theorem project_surj : Function.Surjective (project : E → W.{u}) := by
  intro p
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective p.down.1
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective p.down.2
  refine ⟨L.symm (x, y), ?_⟩
  apply ULift.ext
  change Prod.map circle circle (L (L.symm (x, y))) = p.down
  rw [L.apply_symm_apply]
  exact Prod.ext hx hy

private theorem project_sub {a b : E} (h : (project a : W.{u}) = project b) :
    (project (a-b) : W.{u}) = project 0 := by
  have h₁ := congrArg (fun p : W.{u} => p.down.1) h
  have h₂ := congrArg (fun p : W.{u} => p.down.2) h
  change circle (L a).1 = circle (L b).1 at h₁
  change circle (L a).2 = circle (L b).2 at h₂
  apply ULift.ext
  apply Prod.ext
  · change circle (L (a-b)).1 = circle (L 0).1
    simp only [map_sub, map_zero, Prod.fst_sub, Prod.fst_zero, circle,
      QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zero] at *
    exact sub_eq_zero.mpr h₁
  · change circle (L (a-b)).2 = circle (L 0).2
    simp only [map_sub, map_zero, Prod.snd_sub, Prod.snd_zero, circle,
      QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zero] at *
    exact sub_eq_zero.mpr h₂

-- Continuous lifts with the same projection differ locally by a fixed translation.
private theorem localTranslation {A : Type*} [TopologicalSpace A] {f g : A → E} {a : A}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (heq : ∀ᶠ x in 𝓝 a, (project (f x) : W.{u}) = project (g x)) :
    f =ᶠ[𝓝 a] fun x => g x + (f a - g a) := by
  let k := f a - g a
  let c := (projectLocal : IsLocalHomeomorph (project : E → W.{u})).localInverseAt k
  have hk : k ∈ c.target := projectLocal.self_mem_localInverseAt_target
  have hmem : ∀ᶠ x in 𝓝 a, f x - g x ∈ c.target :=
    (hf.sub hg) (c.open_target.mem_nhds hk)
  have hcenter : (project k : W.{u}) = project 0 := project_sub heq.self_of_nhds
  filter_upwards [heq, hmem] with x hx hxc
  have hd := (projectLocal : IsLocalHomeomorph (project : E → W.{u})).injOn_localInverseAt_target
    hxc hk ((project_sub hx).trans hcenter.symm)
  exact sub_eq_iff_eq_add'.mp hd

private noncomputable def torusChart (p : W.{u}) : OpenPartialHomeomorph W.{u} E :=
  projectLocal.localInverseAt (project_surj p).choose

private theorem mem_torusChart (p : W.{u}) : p ∈ (torusChart p).source := by
  let b := (project_surj p).choose
  change p ∈ (projectLocal.localInverseAt b).source
  have h : (project b : W.{u}) = p := (project_surj p).choose_spec
  rw [← h]
  exact projectLocal.apply_self_mem_localInverseAt_source

private theorem torusChart_symm (p : W.{u}) : ⇑(torusChart p).symm = project :=
  projectLocal.localInverseAt_symm _

private noncomputable instance torusCharts : ChartedSpace E W.{u} where
  atlas := Set.range torusChart
  chartAt := torusChart
  mem_chart_source := mem_torusChart
  chart_mem_atlas := Set.mem_range_self

private theorem chart_project {p : W.{u}} {b : E} (hb : project b ∈ (torusChart p).source) :
    (fun a => torusChart p (project a)) =ᶠ[𝓝 b]
      fun a => a + (torusChart p (project b) - b) := by
  have hn : ∀ᶠ a in 𝓝 b, project a ∈ (torusChart p).source :=
    projectLocal.continuous.continuousAt ((torusChart p).open_source.mem_nhds hb)
  apply localTranslation (f := fun a => torusChart p (project a)) (g := fun a => a)
    (((torusChart p).continuousAt hb).comp projectLocal.continuous.continuousAt) continuousAt_id
  filter_upwards [hn] with a ha
  simpa only [torusChart_symm] using (torusChart p).left_inv ha

private theorem torusChange (p q : W.{u}) :
    ContDiffOn ℝ ∞ ((torusChart p).symm.trans (torusChart q))
      ((torusChart p).symm.trans (torusChart q)).source := by
  intro b hb
  have hq : project b ∈ (torusChart q).source := by
    rw [← torusChart_symm p]
    exact hb.2
  apply ContDiffAt.contDiffWithinAt
  apply ((contDiff_id.add (contDiff_const (c := torusChart q (project b) - b))).contDiffAt
    (x := b)).congr_of_eventuallyEq
  filter_upwards [chart_project hq] with a ha
  simpa only [OpenPartialHomeomorph.trans_apply, torusChart_symm, id_eq] using ha

private instance torusSmooth : IsManifold (𝓘(ℝ, E)) ∞ W.{u} := by
  refine { toHasGroupoid := ⟨?_⟩ }
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  change _ ∧ _
  constructor
  · simpa [contDiffPregroupoid, mfld_simps] using torusChange p q
  · simpa [contDiffPregroupoid, mfld_simps] using torusChange q p

private theorem project_smooth : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (project : E → W.{u}) := by
  intro b
  refine contMDiffAt_iff_target.mpr ⟨projectLocal.continuous.continuousAt, ?_⟩
  apply ContDiffAt.contMDiffAt
  exact ((contDiff_id.add contDiff_const).contDiffAt (x := b)).congr_of_eventuallyEq
    (chart_project (mem_torusChart (project b : W.{u})))

private noncomputable def cx : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L.toContinuousLinearMap
private noncomputable def cy : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.toContinuousLinearMap

private noncomputable def mxy : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
    (fun i => if i = 0 then cx else cy)

private noncomputable def myx : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
    (fun i => if i = 0 then cy else cx)

private noncomputable def omega : E [⋀^Fin 2]→L[ℝ] ℝ where
  toContinuousMultilinearMap := mxy - myx
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change v 0 = v 1 at hij
      simp [mxy, myx, Fin.prod_univ_two, hij, mul_comm]
    · change v 1 = v 0 at hij
      simp [mxy, myx, Fin.prod_univ_two, hij, mul_comm]
    · exact (hne rfl).elim

private theorem omega_apply (a b : E) :
    omega ![a, b] = cx a * cy b - cx b * cy a := by
  change (mxy - myx) ![a, b] = _
  simp [mxy, myx, Fin.prod_univ_two, mul_comm]

private noncomputable def J₀ : E →L[ℝ] E :=
  L.symm.toContinuousLinearMap.comp ((-cy).prod cx)

private theorem Jxy (a : E) : cx (J₀ a) = -cy a ∧ cy (J₀ a) = cx a := by
  simp [cx, cy, J₀]

private theorem extCoords {a b : E} (hx : cx a = cx b) (hy : cy a = cy b) : a = b :=
  L.injective (Prod.ext hx hy)

private theorem omega_nonzero (v : E) (h : ∀ w : E, omega ![v, w] = 0) : v = 0 := by
  have hh := h (J₀ v)
  rw [omega_apply, (Jxy v).1, (Jxy v).2] at hh
  apply extCoords <;> simp only [map_zero] <;> nlinarith [sq_nonneg (cx v), sq_nonneg (cy v)]

private theorem J_sq (v : E) : J₀ (J₀ v) = -v := by
  apply extCoords <;> simp only [(Jxy _).1, (Jxy _).2, map_neg]

private theorem omega_J (v w : E) : omega ![J₀ v, J₀ w] = omega ![v, w] := by
  simp only [omega_apply, (Jxy _).1, (Jxy _).2]
  ring

private theorem omega_pos (v : E) (hv : v ≠ 0) : 0 < omega ![v, J₀ v] := by
  simp only [omega_apply, (Jxy _).1, (Jxy _).2]
  by_contra! h
  exact hv (extCoords (by simp only [map_zero]; nlinarith [sq_nonneg (cy v)])
    (by simp only [map_zero]; nlinarith [sq_nonneg (cx v)]))

-- The determinant is a divergence whose flux vanishes on a sufficiently large box.
private theorem planeArea (u v : ℝ × ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (R : ℝ)
    (hR : 0 < R) (hzero : ∀ p, R ≤ ‖p‖ → fderiv ℝ v p = 0) :
    (∫ p : ℝ × ℝ, fderiv ℝ u p (1, 0) * fderiv ℝ v p (0, 1) -
      fderiv ℝ u p (0, 1) * fderiv ℝ v p (1, 0)) = 0 := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let F := fun p => u p * fderiv ℝ v p e₂
  let G := fun p => -(u p * fderiv ℝ v p e₁)
  have hdv := hv.fderiv_right (m := ∞) (by simp)
  have hF : ContDiff ℝ ∞ F := hu.mul (hdv.clm_apply contDiff_const)
  have hG : ContDiff ℝ ∞ G := (hu.mul (hdv.clm_apply contDiff_const)).neg
  have hdiv (p : ℝ × ℝ) :
      fderiv ℝ F p e₁ + fderiv ℝ G p e₂ =
        fderiv ℝ u p e₁ * fderiv ℝ v p e₂ - fderiv ℝ u p e₂ * fderiv ℝ v p e₁ := by
    have h₁ := (hdv.differentiable (by simp) p).hasFDerivAt.clm_apply
      (hasFDerivAt_const e₂ p)
    have h₂ := (hdv.differentiable (by simp) p).hasFDerivAt.clm_apply
      (hasFDerivAt_const e₁ p)
    have hFu := ((hu.differentiable (by simp) p).hasFDerivAt.mul h₁).fderiv
    have hGu := (((hu.differentiable (by simp) p).hasFDerivAt.mul h₂).neg).fderiv
    change fderiv ℝ F p e₁ + fderiv ℝ G p e₂ = _
    rw [show fderiv ℝ F p = _ from hFu, show fderiv ℝ G p = _ from hGu]
    have hs := (hv.contDiffAt (x := p)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) e₁ e₂
    simp at hs ⊢
    rw [hs]
    ring
  let A := Icc (-R) R
  have hle : -R ≤ R := by linarith
  have hRnorm (p : ℝ × ℝ) : (R ≤ |p.1| ∨ R ≤ |p.2|) → R ≤ ‖p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_iff.mpr
  have hFz (p : ℝ × ℝ) (hp : R ≤ ‖p‖) : F p = 0 := by simp [F, hzero p hp]
  have hGz (p : ℝ × ℝ) (hp : R ≤ ‖p‖) : G p = 0 := by simp [G, hzero p hp]
  let D := fun p => fderiv ℝ F p e₁ + fderiv ℝ G p e₂
  have hD : Continuous D :=
    ((hF.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const).add
      ((hG.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const)
  have hDi : IntegrableOn D (A ×ˢ A) :=
    hD.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hb₁ (y : ℝ) : F (R, y) = 0 := hFz _ (hRnorm _ (Or.inl (by simpa [abs_of_pos hR])))
  have hb₂ (y : ℝ) : F (-R, y) = 0 := hFz _ (hRnorm _ (Or.inl (by simpa [abs_of_pos hR])))
  have hb₃ (x : ℝ) : G (x, R) = 0 := hGz _ (hRnorm _ (Or.inr (by simpa [abs_of_pos hR])))
  have hb₄ (x : ℝ) : G (x, -R) = 0 := hGz _ (hRnorm _ (Or.inr (by simpa [abs_of_pos hR])))
  have hd := integral2_divergence_prod_of_hasFDerivAt_off_countable F G
    (fderiv ℝ F) (fderiv ℝ G) (-R) (-R) R R ∅ countable_empty
    hF.continuous.continuousOn hG.continuous.continuousOn
    (fun p _ => (hF.differentiable (by simp) p).hasFDerivAt)
    (fun p _ => (hG.differentiable (by simp) p).hasFDerivAt)
    (by simpa only [uIcc_of_le hle, D, A, e₁, e₂] using hDi)
  simp only [hb₁, hb₂, hb₃, hb₄, intervalIntegral.integral_zero, sub_self, add_zero, sub_zero] at hd
  have hcompl (p : ℝ × ℝ) (hp : p ∉ A ×ˢ A) : D p = 0 := by
    rw [show D p = _ from hdiv p]
    have hn : R ≤ ‖p‖ := by
      apply hRnorm
      by_contra! h
      exact hp ⟨⟨(abs_lt.mp h.1).1.le, (abs_lt.mp h.1).2.le⟩,
        ⟨(abs_lt.mp h.2).1.le, (abs_lt.mp h.2).2.le⟩⟩
    simp [hzero p hn]
  change (∫ p, fderiv ℝ u p e₁ * fderiv ℝ v p e₂ -
    fderiv ℝ u p e₂ * fderiv ℝ v p e₁) = 0
  simp_rw [← hdiv]
  change (∫ p, D p) = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, setIntegral_prod D hDi]
  simpa only [intervalIntegral.integral_of_le hle, setIntegral_congr_set Ioc_ae_eq_Icc, A, D, e₁, e₂] using hd

private theorem project_mfderiv (b : E) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (project : E → W.{u}) b = ContinuousLinearMap.id ℝ E := by
  refine HasMFDerivAt.mfderiv ⟨projectLocal.continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps, extChartAt_model_space_eq_id, Function.comp_def]
  exact (((hasFDerivAt_id b).add_const _).congr_of_eventuallyEq
    (chart_project (mem_torusChart (project b : W.{u})))).hasFDerivWithinAt

private noncomputable def symp : Form W.{u} 2 := fun _ => omega

private theorem torusSymplectic : IsSymplectic (symp : Form W.{u} 2) := by
  refine ⟨?_, fun p v h => omega_nonzero v h⟩
  intro p
  have he : chartForm symp p = fun _ => omega := by
    funext b
    change omega.compContinuousLinearMap
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (torusChart p).symm b) = omega
    rw [torusChart_symm, project_mfderiv]
    ext v
    rfl
  rw [he]
  refine ⟨contDiffOn_const, fun a _ => ?_⟩
  ext v
  rw [extDeriv_apply (differentiableAt_const _)]
  simp

private theorem lift_smooth {f : ℝ × ℝ → W.{u}}
    (hf : ContMDiff (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, E)) ∞ f)
    (F : C(ℝ × ℝ, E)) (hF : project ∘ F = f) : ContDiff ℝ ∞ F := by
  rw [contDiff_iff_contDiffAt]
  intro a
  let c := torusChart (f a)
  have hc : ∀ᶠ b in 𝓝 a, f b ∈ c.source :=
    hf.continuous.continuousAt (c.open_source.mem_nhds (mem_torusChart (f a)))
  have h := (contMDiffAt_iff_target.mp (hf a)).2
  have hs : ContDiffAt ℝ ∞ (fun b => c (f b)) a := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact h
  have he : ∀ᶠ b in 𝓝 a, (project (F b) : W.{u}) = project (c (f b)) := by
    filter_upwards [hc] with b hb
    have he' : project (F b) = f b := congrFun hF b
    rw [he']
    simpa only [c, torusChart_symm] using ((torusChart (f a)).left_inv hb).symm
  exact (hs.add contDiffAt_const).congr_of_eventuallyEq
    (localTranslation F.continuous.continuousAt hs.continuousAt he)

private theorem torusLift (f : C(ℝ × ℝ, W.{u})) :
    ∃ F : C(ℝ × ℝ, E), project ∘ F = f := by
  have liftOne (g : C(ℝ × ℝ, C)) : ∃ G : C(ℝ × ℝ, ℝ), circle ∘ G = g := by
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (g (0, 0))
    obtain ⟨G, ⟨_, hG⟩, _⟩ :=
      (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts g (0, 0) b hb
    exact ⟨G, hG⟩
  let f₁ : C(ℝ × ℝ, C) := ⟨fun a => (f a).down.1,
    continuous_fst.comp (Homeomorph.ulift.continuous.comp f.continuous)⟩
  let f₂ : C(ℝ × ℝ, C) := ⟨fun a => (f a).down.2,
    continuous_snd.comp (Homeomorph.ulift.continuous.comp f.continuous)⟩
  obtain ⟨F₁, h₁⟩ := liftOne f₁
  obtain ⟨F₂, h₂⟩ := liftOne f₂
  refine ⟨⟨fun a => L.symm (F₁ a, F₂ a),
    L.symm.continuous.comp (F₁.continuous.prodMk F₂.continuous)⟩, ?_⟩
  funext a
  apply ULift.ext
  change Prod.map circle circle (L (L.symm (F₁ a, F₂ a))) = (f a).down
  rw [L.apply_symm_apply]
  exact Prod.ext (congrFun h₁ a) (congrFun h₂ a)

private theorem aspherical : IsSymplecticallyAspherical (symp : Form W.{u} 2) := by
  intro f hf ⟨R, p, hp⟩
  obtain ⟨F, hF⟩ := torusLift ⟨f, hf.continuous⟩
  have hFs := lift_smooth hf F hF
  have hmf (a : ℝ × ℝ) :
      mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, E)) f a = fderiv ℝ F a := by
    have hc : f = project ∘ F := hF.symm
    rw [hc, mfderiv_comp a (project_smooth.contMDiffAt.mdifferentiableAt (by simp))
      (hFs.contMDiff.contMDiffAt.mdifferentiableAt (by simp)), project_mfderiv]
    have he := mfderiv_eq_fderiv (𝕜 := ℝ) (f := (F : ℝ × ℝ → E)) (x := a)
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun D : ℝ × ℝ →L[ℝ] E => D v) he
  let S := max R 0 + 1
  have hS : 0 < S := by dsimp [S]; positivity
  have hSR : R < S := by dsimp [S]; linarith [le_max_left R 0]
  have hz (a : ℝ × ℝ) (ha : S ≤ ‖a‖) : fderiv ℝ F a = 0 := by
    have ha' : R < ‖a‖ := hSR.trans_le ha
    have hN : ∀ᶠ c in 𝓝 a, R < ‖c‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds ha'
    have he : ∀ᶠ c in 𝓝 a, (project (F c) : W.{u}) = project (F a) := by
      filter_upwards [hN] with c hc
      exact (congrFun hF c).trans ((hp c hc.le).trans ((hp a ha'.le).symm.trans (congrFun hF a).symm))
    have hE : (F : ℝ × ℝ → E) =ᶠ[𝓝 a] fun _ => F a := by
      simpa using localTranslation (g := fun _ => F a) F.continuous.continuousAt continuousAt_const he
    rw [hE.fderiv_eq]
    exact (hasFDerivAt_const (F a) a).fderiv
  have dx (a : ℝ × ℝ) : fderiv ℝ (cx ∘ F) a = cx.comp (fderiv ℝ F a) :=
    (cx.hasFDerivAt.comp a ((hFs.differentiable (by simp)) a).hasFDerivAt).fderiv
  have dy (a : ℝ × ℝ) : fderiv ℝ (cy ∘ F) a = cy.comp (fderiv ℝ F a) :=
    (cy.hasFDerivAt.comp a ((hFs.differentiable (by simp)) a).hasFDerivAt).fderiv
  have hi := planeArea (cx ∘ F) (cy ∘ F) (cx.contDiff.comp hFs) (cy.contDiff.comp hFs) S hS
    (fun a ha => by rw [dy, hz a ha, ContinuousLinearMap.comp_zero])
  convert hi using 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with a
  simp only [hmf, symp, dx, dy, ContinuousLinearMap.comp_apply]
  exact omega_apply _ _

private abbrev TB := TangentBundle (𝓘(ℝ, E)) W.{u}

private theorem tangent_chart_val (x y : TB.{u}) (hy : y.proj ∈ (torusChart x.proj).source) :
    (chartAt (ModelProd E E) x) y = (torusChart x.proj y.proj, y.snd) := by
  rw [FiberBundle.chartedSpace_chartAt]
  simp only [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.prod_apply,
    Bundle.Trivialization.coe_coe, TangentBundle.trivializationAt_apply]
  have he : (project (torusChart y.proj y.proj) : W.{u}) = y.proj := by
    simpa only [torusChart_symm] using (torusChart y.proj).left_inv (mem_torusChart y.proj)
  have hd : fderiv ℝ (fun a => torusChart x.proj (project a)) (torusChart y.proj y.proj) =
      ContinuousLinearMap.id ℝ E := by
    have hmem : project (torusChart y.proj y.proj) ∈ (torusChart x.proj).source := he.symm ▸ hy
    rw [(chart_project hmem).fderiv_eq]
    exact ((hasFDerivAt_id _).add_const _).fderiv
  change (torusChart x.proj y.proj,
    fderivWithin ℝ ((torusChart x.proj) ∘ (torusChart y.proj).symm)
      (range (id : E → E)) (torusChart y.proj y.proj) y.snd) = _
  rw [torusChart_symm, range_id, fderivWithin_univ]
  exact Prod.ext rfl (congrArg (fun D : E →L[ℝ] E => D y.snd) hd)

private theorem tangent_chart_mem (x y : TB.{u}) :
    y ∈ (chartAt (ModelProd E E) x).source ↔ y.proj ∈ (torusChart x.proj).source := by
  rw [FiberBundle.chartedSpace_chartAt]
  simp [OpenPartialHomeomorph.trans_source, TangentBundle.trivializationAt_apply]
  rfl

private noncomputable def rotate (y : TB.{u}) : TB.{u} := ⟨y.proj, J₀ y.snd⟩

private theorem rotate_smooth :
    ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) ∞
      (rotate : TB.{u} → TB.{u}) := by
  intro x
  let I := (𝓘(ℝ, E)).prod (𝓘(ℝ, E))
  let c := chartAt (ModelProd E E) x
  let c' := chartAt (ModelProd E E) (rotate x)
  let R : E × E → E × E := fun b => (b.1, J₀ b.2)
  have hR : ContDiff ℝ ∞ R := by dsimp [R]; fun_prop
  have hs : ContMDiffAt I (𝓘(ℝ, E × E)) ∞ (R ∘ c) x :=
    hR.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt (I := I))
  have hloc {y : TB.{u}} (hy : y ∈ c.source) :
      rotate y ∈ c'.source ∧ c' (rotate y) = R (c y) := by
    have hy' := (tangent_chart_mem x y).mp hy
    refine ⟨(tangent_chart_mem (rotate x) (rotate y)).mpr hy', ?_⟩
    change chartAt (ModelProd E E) (rotate x) (rotate y) = R (chartAt (ModelProd E E) x y)
    rw [tangent_chart_val (rotate x) (rotate y) hy', tangent_chart_val x y hy']
    rfl
  have hx := hloc (mem_chart_source (ModelProd E E) x)
  have ht : R (c x) ∈ c'.target := hx.2 ▸ c'.map_source hx.1
  have htarget : (extChartAt I (rotate x)).target = c'.target := by
    rw [extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
    rfl
  have hinv : ContMDiffAt (𝓘(ℝ, E × E)) I ∞ (extChartAt I (rotate x)).symm (R (c x)) := by
    apply (contMDiffOn_extChartAt_symm (I := I) (rotate x)).contMDiffAt
    rw [htarget]
    exact c'.open_target.mem_nhds ht
  apply (hinv.comp x hs).congr_of_eventuallyEq
  have hn : c.source ∈ 𝓝 x := c.open_source.mem_nhds (mem_chart_source (ModelProd E E) x)
  filter_upwards [hn] with y hy
  change rotate y = c'.symm (R (c y))
  rw [← (hloc hy).2]
  exact (c'.left_inv (hloc hy).1).symm

private theorem compatible : IsCompatible (symp : Form W.{u} 2) (fun _ _ => J₀) := by
  exact ⟨rotate_smooth.comp contMDiff_snd, fun _ _ => ⟨J_sq, omega_J, omega_pos⟩⟩

private noncomputable def q (s : ℝ) : ℝ := (1 / 8) * Real.smoothTransition (1 - s * s)

private theorem q_smooth : ContDiff ℝ ∞ q := by
  unfold q
  fun_prop

private theorem q_zero_outside {s : ℝ} (hs : 1 ≤ |s|) : q s = 0 := by
  have hss : 1 ≤ s * s := by
    rw [← sq, ← sq_abs s]
    nlinarith [abs_nonneg s]
  simp [q, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hss)]

private theorem q_at_zero : q 0 = 1 / 8 := by
  simp [q, Real.smoothTransition.one_of_one_le]

private theorem q_bounds (s : ℝ) : 0 ≤ q s ∧ q s ≤ 1 / 8 := by
  unfold q
  exact ⟨mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)⟩

private noncomputable def wave (x : ℝ) := Real.sin (2 * Real.pi * x)

private theorem wave_periodic : Function.Periodic wave 1 := by
  intro x
  simpa only [wave, mul_add, mul_one] using Real.sin_add_two_pi (2 * Real.pi * x)

private noncomputable def potential (p : W.{u}) : ℝ := wave_periodic.lift p.down.1

private theorem potential_project (b : E) : potential (project b : W.{u}) = wave (cx b) :=
  wave_periodic.lift_coe (cx b)

private theorem potential_smooth :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ (potential : W.{u} → ℝ) := by
  intro p
  rw [contMDiffAt_iff_source]
  change ContMDiffWithinAt (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞
    (potential ∘ (torusChart p).symm) _ _
  rw [torusChart_symm]
  have he : (potential : W.{u} → ℝ) ∘ project = wave ∘ cx := funext fun b =>
    potential_project.{u} b
  rw [he]
  exact (show ContDiff ℝ ∞ (wave ∘ cx) by unfold wave; fun_prop).contMDiff.contMDiffAt.contMDiffWithinAt

private noncomputable def Q (s : ℝ) : E := L.symm (q s, 0)

private theorem Qx (s : ℝ) : cx (Q s) = q s := by simp [cx, Q]
private theorem Qy (s : ℝ) : cy (Q s) = 0 := by simp [cy, Q]

private theorem denom_pos (s : ℝ) : 0 < 2 * Real.pi * Real.cos (2 * Real.pi * q s) := by
  have hpi := Real.pi_pos
  refine mul_pos (by positivity) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · nlinarith [(q_bounds s).1, mul_nonneg hpi.le (q_bounds s).1]
  · nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr (q_bounds s).2)]

private noncomputable def coef (s : ℝ) :=
  -deriv q s / (2 * Real.pi * Real.cos (2 * Real.pi * q s))

private theorem coef_smooth : ContDiff ℝ ∞ coef := by
  have hd : ContDiff ℝ ∞ (deriv q) := by
    change ContDiff ℝ ∞ fun x => fderiv ℝ q x 1
    exact (q_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact hd.neg.div (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul q_smooth)))
    (fun s => (denom_pos s).ne')

private theorem coef_zero {s : ℝ} (hs : 2 ≤ |s|) : coef s = 0 := by
  have hn : {x : ℝ | 1 < |x|} ∈ 𝓝 s :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds (lt_of_lt_of_le (by norm_num) hs)
  have he : q =ᶠ[𝓝 s] (fun _ => 0) := by
    filter_upwards [hn] with x hx
    exact q_zero_outside (le_of_lt hx)
  simp [coef, he.deriv_eq]

private noncomputable def ham (s : ℝ) (p : W.{u}) (_ : ℝ) : ℝ := coef s * potential p

private theorem ham_smooth : ContMDiff
    ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ)))) (𝓘(ℝ, ℝ)) ∞
    (fun b : ℝ × (W.{u} × ℝ) => ham b.1 b.2.1 b.2.2) := by
  exact (coef_smooth.contMDiff.comp contMDiff_fst).mul
    (potential_smooth.comp (contMDiff_fst.comp contMDiff_snd))

private theorem ham_mfderiv (s t : ℝ) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) (fun p : W.{u} => ham s p t) (project (Q s)) =
      (-deriv q s) • cx := by
  have hh : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ (fun p : W.{u} => ham s p t) :=
    contMDiff_const.mul potential_smooth
  have h := mfderiv_comp (Q s) (hh.contMDiffAt.mdifferentiableAt (by simp))
    (project_smooth.contMDiffAt.mdifferentiableAt (by simp))
  rw [project_mfderiv] at h
  change _ = (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) (fun p : W.{u} => ham s p t)
    (project (Q s))).comp (ContinuousLinearMap.id ℝ E) at h
  have h' : mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ((fun p : W.{u} => ham s p t) ∘ project) (Q s) =
      mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) (fun p : W.{u} => ham s p t) (project (Q s)) := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun D : E →L[ℝ] ℝ => D v) h
  rw [← h', mfderiv_eq_fderiv]
  have he : (fun p : W.{u} => ham s p t) ∘ project = fun b => coef s * wave (cx b) := by
    funext b
    simp [Function.comp_def, ham, potential_project]
  rw [he]
  change fderiv ℝ (fun b : E => coef s * Real.sin (2 * Real.pi * cx b)) (Q s) = _
  rw [(((cx.hasFDerivAt (x := Q s)).const_mul (2 * Real.pi)).sin.const_mul (coef s)).fderiv]
  rw [smul_smul, smul_smul, Qx]
  congr 1
  rw [mul_assoc, mul_comm (Real.cos _) (2 * Real.pi), coef, div_mul_cancel₀ _ (denom_pos s).ne']

private noncomputable def path (a : ℝ × ℝ) : W.{u} := project (Q a.1)

private noncomputable def pathD (s : ℝ) : ℝ × ℝ →L[ℝ] E :=
  L.symm.toContinuousLinearMap.comp
    (((deriv q s) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))

private theorem Qfst_smooth : ContDiff ℝ ∞ (fun a : ℝ × ℝ => Q a.1) := by
  unfold Q
  exact L.symm.toContinuousLinearMap.contDiff.comp ((q_smooth.comp contDiff_fst).prodMk contDiff_const)

private theorem path_smooth :
    ContMDiff (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, E)) ∞ (path : ℝ × ℝ → W.{u}) :=
  project_smooth.comp Qfst_smooth.contMDiff

private theorem path_mfderiv (a : ℝ × ℝ) :
    mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, E)) (path : ℝ × ℝ → W.{u}) a = pathD a.1 := by
  change mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, E))
    ((project : E → W.{u}) ∘ fun b : ℝ × ℝ => Q b.1) a = _
  rw [mfderiv_comp a (project_smooth.contMDiffAt.mdifferentiableAt (by simp))
    (Qfst_smooth.contMDiff.contMDiffAt.mdifferentiableAt (by simp)), project_mfderiv]
  change (ContinuousLinearMap.id ℝ E).comp
    (mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, E)) (fun b : ℝ × ℝ => Q b.1) a) = _
  have he := mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun b : ℝ × ℝ => Q b.1) (x := a)
  have hfd : fderiv ℝ (fun b : ℝ × ℝ => Q b.1) a = pathD a.1 := by
    have hq := (q_smooth.differentiable (by simp) a.1).hasDerivAt
    exact (L.symm.hasFDerivAt.comp a ((hq.comp_hasFDerivAt a
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
      (hasFDerivAt_const (0 : ℝ) a))).fderiv
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun D : ℝ × ℝ →L[ℝ] E => D v) (he.trans hfd)

private theorem pathD_coords (s : ℝ) (v : ℝ × ℝ) :
    cx (pathD s v) = deriv q s * v.1 ∧ cy (pathD s v) = 0 := by
  simp [pathD, cx, cy]

private theorem loopLimitConst {A : Type*} {l : Filter A} {f : A → ℝ → W.{u}} {p : W.{u}}
    (h : ∀ᶠ a in l, ∀ t, f a t = p) : SmoothLoopLimit (d := 2) l f (fun _ => p) := by
  intro t
  refine ⟨1, one_pos, fun _ _ => mem_torusChart p, ?_, ?_⟩
  · filter_upwards [h] with a ha x _
    rw [ha]
    exact mem_torusChart p
  · intro k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h] with a ha x _
    have he : (fun t => torusChart p (f a t)) = fun _ => torusChart p p := funext fun t => by rw [ha]
    change dist (iteratedFDeriv ℝ k (fun _ : ℝ => torusChart p p) x)
      (iteratedFDeriv ℝ k (fun t => torusChart p (f a t)) x) < ε
    simpa only [he, dist_self] using hε

private theorem constant_orbit (p : W.{u}) :
    IsHamiltonianOrbit symp (fun _ _ => 0) (fun _ => p) := by
  refine ⟨fun _ => rfl, contMDiff_const, ?_⟩
  intro t v
  simp only [symp, mfderiv_const, ContinuousLinearMap.zero_apply, neg_zero]
  change omega ![(0 : E), v] = -(0 : ℝ)
  rw [neg_zero]
  simpa only [map_zero, zero_mul, mul_zero, sub_zero] using omega_apply 0 v

private theorem distinct_points : (project (Q 0) : W.{u}) ≠ project 0 := by
  intro h
  have hh := congrArg (fun p : W.{u} => p.down.1) h
  change circle (cx (Q 0)) = circle (cx 0) at hh
  rw [Qx, q_at_zero, map_zero] at hh
  have hn : ∃ n : ℤ, (n : ℝ) = 1 / 8 := by
    simpa only [zsmul_one] using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hh
  obtain ⟨n, hn⟩ := hn
  rcases le_or_gt n 0 with h₀ | h₀
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h₀
    linarith
  · have h₁ : 1 ≤ n := by omega
    have : (1 : ℝ) ≤ n := by exact_mod_cast h₁
    linarith

private theorem path_solution : IsContinuationSolution
    (symp : Form W.{u} 2) ham (fun _ _ => J₀) (fun _ => project 0) path := by
  refine ⟨path_smooth, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro s t v
    dsimp only
    rw [path_mfderiv, show (path (s, t) : W.{u}) = project (Q s) from rfl, ham_mfderiv]
    simp only [symp, omega_apply, map_add, (Jxy _).1, (Jxy _).2, pathD_coords,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    norm_num
  · apply loopLimitConst
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs t
    have h := q_zero_outside (s := s) (by rw [abs_of_nonpos (by linarith)]; linarith)
    simp [path, Q, h, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
  · apply loopLimitConst
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs t
    have h := q_zero_outside (s := s) (by rw [abs_of_nonneg (by linarith)]; linarith)
    simp [path, Q, h, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]

theorem OMA.solution : type_of% @OMA.S_mo_62852.main := by
  refine ⟨2, W, inferInstance, torusCharts, torusSmooth, inferInstance, inferInstance,
    inferInstance, symp, (fun _ _ => 0), (fun _ => J₀), ham, (fun _ _ => J₀),
    (fun _ => project 0), (fun _ => project (Q 0)), (fun _ => path), (fun _ => 0), ?_⟩
  refine ⟨torusSymplectic, aspherical, compatible, ham_smooth, (fun _ _ _ => rfl), ?_,
    constant_orbit _, constant_orbit _, ?_, (fun _ => path_solution), ?_, ?_⟩
  · refine ⟨2, fun s hs => ⟨?_, rfl⟩⟩
    funext p t
    simp [ham, coef_zero hs]
  · intro he
    exact distinct_points (congrFun he 0)
  · exact ⟨0, fun _ => by simp⟩
  · apply loopLimitConst
    exact Eventually.of_forall fun _ _ => rfl
