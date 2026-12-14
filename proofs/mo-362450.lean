import OMAStatements.S_mo_362450

/-
Crux (infinitesimal adjoint action).
For all types E and G with [NormedAddCommGroup E], [NormedSpace ℝ E],
[FiniteDimensional ℝ E], [Group G], [TopologicalSpace G], [T2Space G],
[ChartedSpace E G], and [LieGroup 𝓘(ℝ, E) ∞ G], put I = 𝓘(ℝ, E).
For every u v : GroupLieAlgebra I G, the derivative of the adjoint action is
  mfderiv I I (fun g : G =>
    show E from (mfderiv I I (fun x : G => g * x * g⁻¹) (1 : G)) v) (1 : G) u
      = ⁅u, v⁆.
-/

open scoped Manifold ContDiff Pointwise Topology
open Set Filter Function Bundle MeasureTheory TopologicalSpace
open OMA.S_mo_362450

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

private instance lieGroupThree : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := by
  simpa only [minSmoothness_of_isRCLikeNormedField] using
    (inferInstance : LieGroup 𝓘(ℝ, E) 3 G)

private def conjugation (g x : G) : G := g * x * g⁻¹

private theorem smoothConjugation :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry (conjugation (G := G))) :=
  (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv

private theorem smoothConjugationConst (g : G) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (conjugation g) :=
  (smoothConjugation (E := E)).comp (contMDiff_const.prodMk contMDiff_id)

private theorem mdConj (g x : G) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (conjugation g) x :=
  (smoothConjugationConst (E := E) g).contMDiffAt.mdifferentiableAt (by simp)

private theorem mdLeft (g x : G) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x :=
  (contMDiff_mul_left (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)

private theorem mdRight (g x : G) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) x :=
  (contMDiff_mul_right (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)

private def adjoint (g : G) : (GroupLieAlgebra 𝓘(ℝ, E) G) →L[ℝ] (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (conjugation g) (1 : G)

private theorem adjoint_one : adjoint (1 : G) = ContinuousLinearMap.id ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (conjugation (1 : G)) 1 = _
  rw [show conjugation (1 : G) = id by ext x; simp [conjugation], mfderiv_id]

private theorem adjoint_mul (g h : G) :
    adjoint (E := E) (g * h) = (adjoint (E := E) g).comp (adjoint (E := E) h) := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (conjugation (g * h)) 1 = _
  rw [show conjugation (g * h) = conjugation g ∘ conjugation h by
    ext x; simp only [conjugation, comp_apply]; group]
  rw [mfderiv_comp (I' := 𝓘(ℝ, E)) (1 : G) (mdConj (E := E) g (conjugation h 1)) (mdConj (E := E) h 1)]
  rw [show conjugation h 1 = (1 : G) by simp [conjugation]]
  rfl

private theorem adjoint_smooth (v : (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (fun g : G => show E from adjoint g v) := by
  intro g
  have h := ((smoothConjugation (E := E)).of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffAt
    (x := (g, (1 : G)))
  have hh := h.mfderiv_apply (conjugation (G := G)) (fun _ : G => (1 : G)) id
    (fun _ : G => show E from v) contMDiffAt_const contMDiffAt_id contMDiffAt_const
    (m := 1) (by norm_num)
  have he (x : G) : conjugation x 1 = 1 := by simp [conjugation]
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards with x
  simp only [id_eq]
  rw [inTangentCoordinates_eq_mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    (by exact mem_chart_source E (1 : G))
    (by simp only [he]; exact mem_chart_source E (1 : G))]
  have hleft : (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (extChartAt 𝓘(ℝ, E) (conjugation g 1)) (conjugation x 1)) = ContinuousLinearMap.id ℝ E := by
    rw [he g, he x]
    exact mfderiv_extChartAt_self
  have hright : (show E →L[ℝ] E from mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (1 : G)).symm
      (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) (1 : G) 1)) = ContinuousLinearMap.id ℝ E :=
    mfderivWithin_range_extChartAt_symm
  change (adjoint x : E →L[ℝ] E) v =
    ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (conjugation g 1)) (conjugation x 1)) ∘L
      (show E →L[ℝ] E from adjoint x) ∘L
      (show E →L[ℝ] E from mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (1 : G)).symm
        (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) (1 : G) 1))) v
  rw [hleft, hright, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rfl

private theorem leftInvariant_push (g x : G) (v : (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x (mulInvariantVectorField v x) =
      mulInvariantVectorField v (g * x) := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, E)) (1 : G)
    (mdLeft (E := E) g (x * 1)) (mdLeft (E := E) x 1)
  have he : (g * ·) ∘ (x * ·) = ((g * x) * ·) := by ext y; simp [mul_assoc]
  rw [he, mul_one] at h
  exact congrArg (fun f : (GroupLieAlgebra 𝓘(ℝ, E) G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (g * x) => f v) h.symm

private theorem conjugation_push (g x : G) (v : (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (conjugation g) x (mulInvariantVectorField v x) =
      mulInvariantVectorField (adjoint g v) (conjugation g x) := by
  have he : conjugation g ∘ (x * ·) = (conjugation g x * ·) ∘ conjugation g := by
    ext y
    simp only [conjugation, comp_apply]
    group
  have h₁ := mfderiv_comp (I' := 𝓘(ℝ, E)) (1 : G)
    (mdConj (E := E) g (x * 1)) (mdLeft (E := E) x 1)
  have h₂ := mfderiv_comp (I' := 𝓘(ℝ, E)) (1 : G)
    (mdLeft (E := E) (conjugation g x) (conjugation g 1)) (mdConj (E := E) g 1)
  rw [he, mul_one] at h₁
  rw [show conjugation g 1 = 1 by simp [conjugation]] at h₂
  exact congrArg (fun f : (GroupLieAlgebra 𝓘(ℝ, E) G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (conjugation g x) => f v)
    (h₁.symm.trans h₂)

private theorem leftInvariant_C1 (v : (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x : G => (⟨x, mulInvariantVectorField v x⟩ :
      TangentBundle 𝓘(ℝ, E) G)) :=
  (contMDiff_mulInvariantVectorField v).of_le (by norm_num [minSmoothness_of_isRCLikeNormedField])

private theorem globalCurve (v : (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    ∃ c : ℝ → G, c 0 = 1 ∧ IsMIntegralCurve c (mulInvariantVectorField v) := by
  obtain ⟨c, hc, h⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (t₀ := (0 : ℝ)) (x₀ := (1 : G)) (leftInvariant_C1 v).contMDiffAt
  obtain ⟨s, hs, hcs⟩ := isMIntegralCurveAt_iff.mp h
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hs
  -- Left translation gives an interval of the same length at every starting point.
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn (leftInvariant_C1 v) hε _ 1
  intro x
  refine ⟨(x * ·) ∘ c, by simp [hc], ?_⟩
  intro t ht
  have ht' : t ∈ s := hεs (by simpa [Real.dist_eq, abs_lt] using ht)
  have hd := ((contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := 1) (a := x)).contMDiffAt (x := c t)).mdifferentiableAt (by decide)
  have hεs' : Ioo (-ε) ε ⊆ s := fun u hu => hεs (by simpa [Real.dist_eq, abs_lt] using hu)
  have hcomp := hd.hasMFDerivAt.comp_hasMFDerivWithinAt t ((hcs t ht').mono hεs')
  refine hcomp.congr_mfderiv ?_
  change (show ℝ →L[ℝ] E from _) = _
  apply ContinuousLinearMap.ext
  intro a
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x * ·) (c t)) (a • mulInvariantVectorField v (c t)) =
    a • mulInvariantVectorField v (x * c t)
  rw [map_smul, leftInvariant_push]

private theorem centralCurve (v : (GroupLieAlgebra 𝓘(ℝ, E) G)) (hv : ∀ g : G, adjoint g v = v) :
    ∃ c : ℝ → G, c 0 = 1 ∧ IsMIntegralCurve c (mulInvariantVectorField v) ∧
      ∀ t, c t ∈ centerIdentityComponent G := by
  obtain ⟨c, hc, h⟩ := globalCurve v
  have hconj (g : G) : conjugation g ∘ c = c := by
    refine isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (leftInvariant_C1 v) ?_ h ?_
    · intro t
      have hcomp := (mdConj (E := E) g (c t)).hasMFDerivAt.comp t (h t)
      refine hcomp.congr_mfderiv ?_
      change (show ℝ →L[ℝ] E from _) = _
      apply ContinuousLinearMap.ext
      intro a
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (conjugation g) (c t)) (a • mulInvariantVectorField v (c t)) =
        a • mulInvariantVectorField v (conjugation g (c t))
      rw [map_smul, conjugation_push, hv]
    · simp [hc, conjugation]
  have hcenter (t : ℝ) : c t ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hh : conjugation g (c t) = c t := congrFun (hconj g) t
    have hmul := congrArg (· * g) hh
    simpa [conjugation, mul_assoc] using hmul
  let d : ℝ → Subgroup.center G := fun t => ⟨c t, hcenter t⟩
  have hd : Continuous d := h.continuous.subtype_mk _
  have hd0 : d 0 = 1 := Subtype.ext hc
  refine ⟨c, hc, h, fun t => ⟨d t, ?_, rfl⟩⟩
  rw [← hd0]
  exact hd.mapsTo_connectedComponent 0 (by simp [PreconnectedSpace.connectedComponent_eq_univ])

private theorem chartInvSmooth (x : G) {y : E} {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n G] (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (extChartAt 𝓘(ℝ, E) x).symm y :=
  (contMDiffWithinAt_extChartAt_symm_target x hy).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hy)

private theorem adjoint_derivative (u v : (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => show E from adjoint g v) (1 : G) u = ⁅u, v⁆ := by
  let φ := extChartAt 𝓘(ℝ, E) (1 : G)
  let a : E := φ 1
  let p : E × E := (a, a)
  let M : E × E → E := fun q => φ (φ.symm q.1 * φ.symm q.2)
  let A : E → E := fun y => show E from adjoint (φ.symm y) v
  let L (w : E) (y : E) : E := fderiv ℝ M (y, a) (0, w)
  let R (w : E) (y : E) : E := fderiv ℝ M (a, y) (w, 0)
  have ha : a ∈ φ.target := mem_extChartAt_target _
  have ha1 : φ.symm a = 1 := (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv (mem_extChartAt_source _)
  have hφ : ∀ {x : G}, x ∈ φ.source → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 φ x :=
    fun hx => contMDiffAt_extChartAt' (by simpa [φ] using hx)
  have hψ : ∀ {y : E}, y ∈ φ.target → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 φ.symm y :=
    fun hy => chartInvSmooth 1 hy
  have hM {q : E × E} (h₁ : q.1 ∈ φ.target) (h₂ : q.2 ∈ φ.target)
      (hm : φ.symm q.1 * φ.symm q.2 ∈ φ.source) : ContDiffAt ℝ 2 M q := by
    let e₁ := (hψ h₁).comp q (contMDiffAt_fst (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)))
    let e₂ := (hψ h₂).comp q (contMDiffAt_snd (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)))
    have hc : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 2 M q := (hφ hm).comp q (e₁.mul e₂)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hc
    exact hc.contDiffAt
  have hMp : ContDiffAt ℝ 2 M p := by
    apply hM ha ha
    change φ.symm a * φ.symm a ∈ φ.source
    rw [ha1, one_mul]
    exact mem_extChartAt_source _
  have hDa : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm a = ContinuousLinearMap.id ℝ E := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm a = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (φ.symm a))
    rw [← mfderivWithin_univ, ← show range 𝓘(ℝ, E) = (univ : Set E) by simp]
    exact mfderivWithin_range_extChartAt_symm
  have hA : DifferentiableAt ℝ A a := by
    have hh := (adjoint_smooth v).contMDiffAt (x := φ.symm a)
    exact (hh.comp a ((hψ ha).of_le (by norm_num))).contDiffAt.differentiableAt (by decide)
  have hA0 : A a = v := by
    change (show E from adjoint (φ.symm a) v) = v
    rw [ha1, adjoint_one]
    rfl
  have hchartD (x : G) (hx : x ∈ φ.source) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := (hφ hx).mdifferentiableAt (by decide)
  have hL (y : E) (hy : y ∈ φ.target) (w : E) :
      L w y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y) (mulInvariantVectorField w (φ.symm y)) := by
    have hxy := φ.map_target hy
    have hd := (hM (q := (y, a)) hy ha (by simpa [ha1] using hxy)).differentiableAt (by decide)
    have hd' := hd.hasFDerivAt.comp a ((hasFDerivAt_const (𝕜 := ℝ) y a).prodMk (hasFDerivAt_id (𝕜 := ℝ) a))
    have he := congrArg (fun d : E →L[ℝ] E => d (show E from w)) hd'.fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply] at he
    change _ = L w y at he
    rw [← he]
    have hcomp : (fun z : E => M (y, z)) = φ ∘ (φ.symm y * ·) ∘ φ.symm := rfl
    change fderiv ℝ (fun z => M (y, z)) a w = _
    erw [hcomp, ← mfderiv_eq_fderiv]
    rw [mfderiv_comp (I' := 𝓘(ℝ, E)) _ (by simpa [ha1] using hchartD _ hxy)
      ((mdLeft (E := E) _ _).comp _ ((hψ ha).mdifferentiableAt (by decide)))]
    rw [mfderiv_comp (I' := 𝓘(ℝ, E)) _ (mdLeft (E := E) _ _) ((hψ ha).mdifferentiableAt (by decide))]
    rw [hDa]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y * φ.symm a)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm y * ·) (φ.symm a) w) = _
    erw [ha1, mul_one]
    rfl
  have hR (y : E) (hy : y ∈ φ.target) (w : E) :
      R w y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * φ.symm y) (1 : G) w) := by
    have hxy := φ.map_target hy
    have hd := (hM (q := (a, y)) ha hy (by simpa [ha1] using hxy)).differentiableAt (by decide)
    have hd' := hd.hasFDerivAt.comp a ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const (𝕜 := ℝ) y a))
    have he := congrArg (fun d : E →L[ℝ] E => d (show E from w)) hd'.fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply] at he
    change _ = R w y at he
    rw [← he]
    have hcomp : (fun z : E => M (z, y)) = φ ∘ (· * φ.symm y) ∘ φ.symm := rfl
    change fderiv ℝ (fun z => M (z, y)) a w = _
    erw [hcomp, ← mfderiv_eq_fderiv]
    rw [mfderiv_comp (I' := 𝓘(ℝ, E)) _ (by simpa [ha1] using hchartD _ hxy)
      ((mdRight (E := E) _ _).comp _ ((hψ ha).mdifferentiableAt (by decide)))]
    rw [mfderiv_comp (I' := 𝓘(ℝ, E)) _ (mdRight (E := E) _ _) ((hψ ha).mdifferentiableAt (by decide))]
    rw [hDa]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm a * φ.symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * φ.symm y) (φ.symm a) w) = _
    erw [ha1, one_mul]
  -- In the chart, the left-invariant field is the right derivative applied to Ad.
  have hfactor : (fun y => L v y) =ᶠ[𝓝 a] (fun y => R (A y) y) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)] with y hy
    erw [hL y hy v, hR y hy (A y)]
    congr 1
    change mulInvariantVectorField v (φ.symm y) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * φ.symm y) (1 : G) (adjoint (φ.symm y) v)
    have h (g : G) : (g * ·) = (· * g) ∘ conjugation g := by
      ext x
      simp [conjugation, mul_assoc]
    have hcomp := mfderiv_comp (I' := 𝓘(ℝ, E)) (1 : G)
      (mdRight (E := E) (φ.symm y) (conjugation (φ.symm y) 1)) (mdConj (E := E) (φ.symm y) 1)
    rw [← h] at hcomp
    have h₁ (g : G) : conjugation g 1 = 1 := by simp [conjugation]
    rw [h₁] at hcomp
    exact congrArg (fun d : (GroupLieAlgebra 𝓘(ℝ, E) G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (φ.symm y) => d v) hcomp
  have hF := (hMp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  let D := fderiv ℝ (fderiv ℝ M) p
  have hL' (w : E) (x : E) : fderiv ℝ (L w) a x = D (x, 0) (0, w) := by
    have hh := (HasFDerivAt.comp (f := fun y : E => (y, a)) a hF.hasFDerivAt ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const (𝕜 := ℝ) a a))).clm_apply
      (hasFDerivAt_const (0, w) a)
    simpa [L, D, Function.comp_def] using congrArg (fun d : E →L[ℝ] E => d x) hh.fderiv
  have hR' (x : E) :
      fderiv ℝ (fun y => R (A y) y) a x = fderiv ℝ M p (fderiv ℝ A a x, 0) + D (0, x) (v, 0) := by
    have hh := (HasFDerivAt.comp (f := fun y : E => (a, y)) a hF.hasFDerivAt ((hasFDerivAt_const (𝕜 := ℝ) a a).prodMk (hasFDerivAt_id (𝕜 := ℝ) a))).clm_apply
      (hA.hasFDerivAt.prodMk (hasFDerivAt_const (0 : E) a))
    simpa [R, D, p, hA0] using congrArg (fun d : E →L[ℝ] E => d x) hh.fderiv
  have hR0 (x : E) : fderiv ℝ M p (x, 0) = x := by
    change R x a = x
    rw [hR a ha, ha1, mfderiv_extChartAt_self]
    rw [show (fun z : G => z * 1) = id by ext z; simp, mfderiv_id]
    rfl
  -- Symmetry of the mixed second derivatives identifies the right derivative term.
  have hsymm := (hMp.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq
    (0, (show E from u)) ((show E from v), 0)
  have hcalc := congrArg (fun d : E →L[ℝ] E => d (show E from u)) hfactor.fderiv_eq
  change fderiv ℝ (L v) a u = fderiv ℝ (fun y => R (A y) y) a u at hcalc
  rw [hL' (show E from v) (show E from u), hR' (show E from u), hR0] at hcalc
  change D (u, 0) (0, v) = fderiv ℝ A a u + D (0, u) (v, 0) at hcalc
  change D (0, u) (v, 0) = D (v, 0) (0, u) at hsymm
  erw [hsymm, ← hL' (show E from v) (show E from u), ← hL' (show E from u) (show E from v)] at hcalc
  have hD : fderiv ℝ A a = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => show E from adjoint g v) 1 := by
    rw [← mfderiv_eq_fderiv]
    have hr : A = (fun g : G => show E from adjoint g v) ∘ φ.symm := rfl
    rw [hr, mfderiv_comp (I' := 𝓘(ℝ, E)) _ ((adjoint_smooth v).contMDiffAt.mdifferentiableAt (by decide))
      ((hψ ha).mdifferentiableAt (by decide)), hDa]
    erw [ha1]
    rfl
  rw [hD] at hcalc
  rw [GroupLieAlgebra.bracket_def]
  unfold VectorField.mlieBracket
  rw [VectorField.mlieBracketWithin_apply, mfderiv_extChartAt_self]
  erw [ContinuousLinearMap.inverse_id]
  have hrange : range 𝓘(ℝ, E) = univ := by simp
  have hpull (w : (GroupLieAlgebra 𝓘(ℝ, E) G)) :
      VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (mulInvariantVectorField w) (range 𝓘(ℝ, E))
        =ᶠ[𝓝 a] L w := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)] with y hy
    erw [VectorField.mpullbackWithin, hL y hy w]
    congr 1
    exact ContinuousLinearMap.inverse_eq
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hy)
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy)
  simp only [hrange, preimage_univ, inter_univ]
  have hp (w : (GroupLieAlgebra 𝓘(ℝ, E) G)) : VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm
      (mulInvariantVectorField w) univ =ᶠ[𝓝 a] L w := by simpa [hrange] using hpull w
  let W (w : (GroupLieAlgebra 𝓘(ℝ, E) G)) : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm
    (mulInvariantVectorField w) univ
  change (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => show E from adjoint g v) (1 : G) u) =
    VectorField.lieBracketWithin ℝ (W u) (W v) univ a
  rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
  change (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => show E from adjoint g v) (1 : G) u) =
    fderiv ℝ (W v) a (W u a) - fderiv ℝ (W u) a (W v a)
  have heq (w : (GroupLieAlgebra 𝓘(ℝ, E) G)) : W w =ᶠ[𝓝 a] L w := hp w
  erw [(heq u).fderiv_eq, (heq v).fderiv_eq, (heq u).eq_of_nhds, (heq v).eq_of_nhds]
  have hL0 (w : E) : L w a = w := by
    erw [hL a ha, ha1, mfderiv_extChartAt_self]
    unfold mulInvariantVectorField
    erw [show (fun x : G => 1 * x) = id by funext x; simp, mfderiv_id]
    try rfl
  erw [hL0 u, hL0 v]
  exact (eq_sub_iff_add_eq).2 hcalc.symm

private theorem bracket_mem_derived (u v : (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    ⁅u, v⁆ ∈ derivedLieSubspace G := by
  unfold derivedLieSubspace
  change ⁅u, v⁆ ∈ ((LieAlgebra.derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) 1 : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  rw [LieAlgebra.coe_derivedSeries_one_eq]
  exact Submodule.subset_span ⟨u, v, rfl⟩

private theorem locallyConstant_of_mfderiv_zero [IsManifold 𝓘(ℝ, E) 1 G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : G → V}
    (hq : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, V) q)
    (hd : ∀ g, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) q g = 0) :
    IsLocallyConstant q := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  let φ := extChartAt 𝓘(ℝ, E) g
  have hφ := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) g
  have H {y : E} (hy : y ∈ φ.target) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y :=
    (chartInvSmooth (n := 1) g hy).mdifferentiableAt one_ne_zero
  have hcomp : ∀ y ∈ φ.target, DifferentiableAt ℝ (q ∘ φ.symm) y :=
    fun y hy => ((hq (φ.symm y)).comp y (H hy)).differentiableAt
  have hz : φ.target.EqOn (fderiv ℝ (q ∘ φ.symm)) 0 := by
    intro y hy
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (hq (φ.symm y)) (H hy), hd]
    exact ContinuousLinearMap.zero_comp _
  let U := φ.target ∩ (q ∘ φ.symm) ⁻¹' {q g}
  have ho : IsOpen U := hφ.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun y hy => (hcomp y hy).differentiableWithinAt) hz _
  have hg : φ g ∈ U := ⟨mem_extChartAt_target g, by
    change q (φ.symm (φ g)) = q g
    rw [φ.left_inv (mem_extChartAt_source g)]⟩
  filter_upwards [(continuousAt_extChartAt g).preimage_mem_nhds (ho.mem_nhds hg),
    extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) g] with x hx hxs
  have hx' : q (φ.symm (φ x)) = q g := hx.2
  rwa [φ.left_inv hxs] at hx'

private theorem adjoint_average [CompactSpace G] [ConnectedSpace G] [SecondCountableTopology G]
    (v : (GroupLieAlgebra 𝓘(ℝ, E) G)) : ∃ z : (GroupLieAlgebra 𝓘(ℝ, E) G), (∀ g : G, adjoint g z = z) ∧ v - z ∈ derivedLieSubspace G := by
  -- The adjoint action induces a constant orbit in the quotient by the derived ideal.
  let D : Submodule ℝ E := derivedLieSubspace G
  letI : IsClosed (D : Set E) := Submodule.closed_of_finiteDimensional D
  let q (w : (GroupLieAlgebra 𝓘(ℝ, E) G)) (g : G) : E ⧸ D := D.mkQL (show E from adjoint g w)
  let Iq := 𝓘(ℝ, E ⧸ D)
  have hq (w : (GroupLieAlgebra 𝓘(ℝ, E) G)) : MDifferentiable 𝓘(ℝ, E) Iq (q w) :=
    (D.mkQL.differentiable.mdifferentiable).comp
      ((adjoint_smooth w).mdifferentiable one_ne_zero)
  have hq₁ (w : (GroupLieAlgebra 𝓘(ℝ, E) G)) : mfderiv 𝓘(ℝ, E) Iq (q w) (1 : G) = 0 := by
    change mfderiv 𝓘(ℝ, E) Iq (D.mkQL ∘ (fun g : G => show E from adjoint g w)) (1 : G) = 0
    rw [mfderiv_comp (1 : G) (D.mkQL.differentiableAt.mdifferentiableAt)
      ((adjoint_smooth w).mdifferentiable one_ne_zero _), mfderiv_eq_fderiv, D.mkQL.fderiv]
    apply ContinuousLinearMap.ext
    intro u
    change (D.mkQL ∘L (show E →L[ℝ] E from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => show E from adjoint g w) (1 : G))) u = (0 : E →L[ℝ] E ⧸ D) u
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    let b : (GroupLieAlgebra 𝓘(ℝ, E) G) := ⁅(show (GroupLieAlgebra 𝓘(ℝ, E) G) from u), w⁆
    have hb : (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G => show E from adjoint g w) (1 : G) u) =
        (show E from b) := adjoint_derivative (show (GroupLieAlgebra 𝓘(ℝ, E) G) from u) w
    calc
      _ = D.mkQL (show E from b) := congrArg (fun y : E => D.mkQL y) hb
      _ = 0 := by
        rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact bracket_mem_derived (show (GroupLieAlgebra 𝓘(ℝ, E) G) from u) w
  have hqg (w : (GroupLieAlgebra 𝓘(ℝ, E) G)) (g : G) : mfderiv 𝓘(ℝ, E) Iq (q w) g = 0 := by
    have he : q w = q (adjoint g w) ∘ (· * g⁻¹) := by
      funext x
      change D.mkQL (adjoint x w) = D.mkQL (adjoint (x * g⁻¹) (adjoint g w))
      rw [← ContinuousLinearMap.comp_apply, ← adjoint_mul, mul_assoc, inv_mul_cancel, mul_one]
    conv_lhs => rw [he]
    rw [mfderiv_comp g (hq _ _) (mdRight (E := E) g⁻¹ g), mul_inv_cancel, hq₁]
    exact ContinuousLinearMap.zero_comp _
  have hqc (g : G) : q v g = D.mkQL v := by
    have hloc := locallyConstant_of_mfderiv_zero (hq v) (hqg v)
    simpa only [q, adjoint_one, ContinuousLinearMap.id_apply] using
      hloc.apply_eq_of_preconnectedSpace g (1 : G)
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  let K : PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f (g : G) : E := adjoint g v
  have hf : Integrable f μ :=
    (adjoint_smooth v).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let z : E := ∫ g, f g ∂μ
  refine ⟨z, ?_, ?_⟩
  · intro g
    let A : E →L[ℝ] E := adjoint g
    change A z = z
    rw [show A z = ∫ x, A (f x) ∂μ from (A.integral_comp_comm hf).symm]
    calc
      (∫ x, A (f x) ∂μ) = ∫ x, f (g * x) ∂μ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        exact (congrArg (fun B : (GroupLieAlgebra 𝓘(ℝ, E) G) →L[ℝ] (GroupLieAlgebra 𝓘(ℝ, E) G) => B v) (adjoint_mul g x)).symm
      _ = z := integral_mul_left_eq_self (μ := μ) f g
  · have hz : D.mkQL z = D.mkQL v := by
      rw [show D.mkQL z = ∫ g, D.mkQL (f g) ∂μ from (D.mkQL.integral_comp_comm hf).symm]
      change (∫ g, q v g ∂μ) = D.mkQL v
      simp only [hqc, integral_const, probReal_univ, one_smul]
    have hm : D.mkQL ((show E from v) - z) = 0 := by rw [map_sub, hz, sub_self]
    rwa [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm

private theorem integralCurve_C1 (v : (GroupLieAlgebra 𝓘(ℝ, E) G)) {c : ℝ → G} (h : IsMIntegralCurve c (mulInvariantVectorField v))
    (t₀ : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c t₀ := by
  let φ := extChartAt 𝓘(ℝ, E) (c t₀)
  let s := c ⁻¹' φ.source
  have hs : IsOpen s := (isOpen_extChartAt_source _).preimage h.continuous
  have ht₀ : t₀ ∈ s := mem_extChartAt_source _
  have hφ (x : G) (hx : x ∈ φ.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ x :=
    contMDiffAt_extChartAt' (by simpa [φ] using hx)
  let d (t : ℝ) : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (c t) (mulInvariantVectorField v (c t))
  have hd (t : ℝ) (ht : t ∈ s) : HasDerivAt (φ ∘ c) (d t) t := by
    have hh := ((hφ (c t) ht).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp t (h t)
    have hf := hh.hasFDerivAt
    rw [hasDerivAt_iff_hasFDerivAt]
    refine hf.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro a
    let r : ℝ := a
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (c t) (r • mulInvariantVectorField v (c t)) = r • d t
    exact map_smul _ _ _
  have hφon : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ φ.source := fun x hx => (hφ x hx).contMDiffWithinAt
  have hb := hφon.continuousOn_tangentMapWithin le_rfl (isOpen_extChartAt_source _).uniqueMDiffOn
  have hcv : Continuous (fun t : ℝ => (⟨c t, mulInvariantVectorField v (c t)⟩ : TangentBundle 𝓘(ℝ, E) G)) :=
    (leftInvariant_C1 v).continuous.comp h.continuous
  have hdc : ContinuousOn d s := by
    have ha := hb.comp hcv.continuousOn (fun _ ht => ht)
    have hproj : Continuous (fun p : TangentBundle 𝓘(ℝ, E) E => (show E from p.2)) :=
      (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := 0)).continuous
    refine (hproj.continuousOn.comp ha (mapsTo_univ _ _)).congr ?_
    intro t ht
    change d t = (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ φ.source (c t)) (mulInvariantVectorField v (c t))
    rw [mfderivWithin_of_isOpen (isOpen_extChartAt_source _) (show c t ∈ φ.source from ht)]
  have hcd : ContDiffOn ℝ 1 (φ ∘ c) s := (contDiffOn_one_iff_derivWithin hs.uniqueDiffOn).mpr
    ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,
      hdc.congr fun t ht => (hd t ht).hasDerivWithinAt.derivWithin (hs.uniqueDiffOn t ht)⟩
  exact contMDiffAt_iff_target.mpr ⟨h.continuous.continuousAt,
    (hcd.contDiffAt (hs.mem_nhds ht₀)).contMDiffAt⟩

private theorem mfderiv_mul_one_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → G} {x : X} (hf : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, E) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, E) g x) (hf₀ : f x = 1) (hg₀ : g x = 1) (v : X) :
    mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) (fun y => f y * g y) x v =
      (show E from mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) f x v) + (show E from mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) g x v) := by
  let m : G × G → G := fun p => p.1 * p.2
  have hm : MDifferentiable (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) m :=
    (contMDiff_mul 𝓘(ℝ, E) ∞).mdifferentiable (by simp)
  change mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) (m ∘ fun y => (f y, g y)) x v = _
  rw [mfderiv_comp x (hm _) (hf.prodMk hg), (hf.hasMFDerivAt.prodMk hg.hasMFDerivAt).mfderiv]
  change mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) m (f x, g x)
    (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) f x v, mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) g x v) = _
  erw [mfderiv_prod_eq_add_apply (hm _)]
  change ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g x) (f x))
       (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) f x v) +
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f x * ·) (g x))
       (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) g x v)) = _
  have h₁ : (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g x) (f x)) = ContinuousLinearMap.id ℝ E := by
    rw [hg₀, show (fun y : G => y * 1) = id by funext y; simp, mfderiv_id]
    rfl
  have h₂ : (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f x * ·) (g x)) = ContinuousLinearMap.id ℝ E := by
    rw [hf₀, show (fun y : G => 1 * y) = id by funext y; simp, mfderiv_id]
    rfl
  rw [h₁, h₂]
  rfl

private theorem subgroup_eq_top_of_curves [ConnectedSpace G] (P : Subgroup G)
    (h : ∀ v : E, ∃ c : ℝ → G, c 0 = 1 ∧ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c 0 ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 1 = v ∧ ∀ t, c t ∈ P) :
    (P : Set G) = univ := by
  classical
  let n := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  choose c hc₀ hc hd hp using fun j : Fin n => h (b j)
  let f (l : List (Fin n)) (x : Fin n → ℝ) : G := (l.map fun j => c j (x j)).prod
  have hf₀ (l : List (Fin n)) : f l 0 = 1 := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [f, hc₀, show (l.map fun i => c i 0).prod = 1 from ih]
  have hf (l : List (Fin n)) : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) 1 (f l) 0 := by
    induction l with
    | nil => exact contMDiffAt_const
    | cons j l ih =>
      exact ((hc j).comp_of_eq ((contDiff_apply ℝ ℝ j).contDiffAt.contMDiffAt) rfl).mul ih
  have hmem (l : List (Fin n)) (x : Fin n → ℝ) : f l x ∈ P := by
    induction l with
    | nil => exact P.one_mem
    | cons j l ih => exact P.mul_mem (hp j (x j)) ih
  have hdf (l : List (Fin n)) (x : Fin n → ℝ) :
      (show E from mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (f l) 0 x) = (l.map fun j => x j • b j).sum := by
    induction l with
    | nil =>
      change (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (fun _ => (1 : G)) 0) x = 0
      rw [mfderiv_const]
      rfl
    | cons j l ih =>
      have hproj : HasFDerivAt (fun y : Fin n → ℝ => y j) (ContinuousLinearMap.proj j) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt
      have hprojM := hproj.hasMFDerivAt
      have hhead := HasMFDerivAt.comp (0 : Fin n → ℝ)
        (show HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c j) ((fun y : Fin n → ℝ => y j) 0) _ from
          ((hc j).mdifferentiableAt one_ne_zero).hasMFDerivAt) hprojM
      let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c j) 0
      have hL : L 1 = b j := hd j
      have hhead' : (show (Fin n → ℝ) →L[ℝ] E from
          mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (c j ∘ fun y : Fin n → ℝ => y j) 0) =
          L ∘L (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) :=
        hhead.mfderiv
      have hx : L (x j) = x j • b j := by
        calc
          L (x j) = L (x j • (1 : ℝ)) := by simp
          _ = x j • b j := by rw [map_smul, hL]
      calc
        _ = (show E from mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (c j ∘ fun y : Fin n → ℝ => y j) 0 x)
              + (show E from mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (f l) 0 x) :=
          mfderiv_mul_one_apply hhead.mdifferentiableAt ((hf l).mdifferentiableAt one_ne_zero)
            (hc₀ j) (hf₀ l) x
        _ = _ := by
          change ((show (Fin n → ℝ) →L[ℝ] E from
            mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (c j ∘ fun y : Fin n → ℝ => y j) 0) x) +
            (show E from mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (f l) 0 x) = _
          rw [hhead']
          change L (x j) + (show E from mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (f l) 0 x) = _
          rw [hx, ih, List.map_cons, List.sum_cons]
  -- The product of the basis curves has surjective derivative at the origin.
  let f₀ := f (List.finRange n)
  have h₀ : f₀ 0 = 1 := hf₀ _
  let df : (Fin n → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) f₀ 0
  have htop : df.range = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    change (show E from mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (f (List.finRange n)) 0 (Pi.single j 1)) = b j
    rw [hdf]
    simpa [List.sum_ofFn, List.finRange, Function.comp_def] using Finset.sum_eq_single j
      (s := (Finset.univ : Finset (Fin n))) (f := fun k => Pi.single j (1 : ℝ) k • b k)
      (fun k _ hkj => by simp [Pi.single_eq_of_ne hkj]) (by simp)
  let φ := extChartAt 𝓘(ℝ, E) (1 : G)
  have hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ (f₀ 0) := by
    rw [h₀]
    exact contMDiffAt_extChartAt' (mem_chart_source E (1 : G))
  have hcd := (hφ.comp 0 (hf _)).contDiffAt
  have hder : fderiv ℝ (φ ∘ f₀) 0 = df := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp 0 (hφ.mdifferentiableAt one_ne_zero)
      ((hf _).mdifferentiableAt one_ne_zero)]
    have hchart : (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (f₀ 0)) = ContinuousLinearMap.id ℝ E := by
      rw [h₀]
      exact mfderiv_extChartAt_self
    change (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (f₀ 0)) ∘L df = df
    rw [hchart, ContinuousLinearMap.id_comp]
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hmap := (hcd.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (hder ▸ htop)
  have hset : φ.symm ⁻¹' (P : Set G) ∈ 𝓝 (φ 1) := by
    rw [← h₀]
    change _ ∈ 𝓝 ((φ ∘ f₀) 0)
    rw [← hmap, mem_map]
    filter_upwards [((hf _).continuousAt).preimage_mem_nhds
      (show φ.source ∈ 𝓝 (f₀ 0) by rw [h₀]; exact extChartAt_source_mem_nhds _)] with x hx
    change φ.symm (φ (f₀ x)) ∈ P
    rw [φ.left_inv hx]
    exact hmem _ x
  have hP : (P : Set G) ∈ 𝓝 (1 : G) := by
    filter_upwards [(continuousAt_extChartAt (1 : G)).preimage_mem_nhds hset,
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)] with g hg hs
    exact (φ.left_inv hs) ▸ hg
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  have ho := P.isOpen_of_mem_nhds hP
  exact IsClopen.eq_univ ⟨P.isClosed_of_isOpen ho, ho⟩ ⟨1, P.one_mem⟩

private theorem integralCurve_mfderiv_one (v : (GroupLieAlgebra 𝓘(ℝ, E) G)) {c : ℝ → G}
    (hc₀ : c 0 = 1) (hc : IsMIntegralCurve c (mulInvariantVectorField v)) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 1 = v := by
  rw [(hc 0).mfderiv, hc₀]
  change (1 : ℝ) • mulInvariantVectorField v (1 : G) = v
  rw [one_smul]
  unfold mulInvariantVectorField
  rw [show (fun x : G => 1 * x) = id by ext x; simp, mfderiv_id]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_362450.main := by
  intro E _ _ _ G _ _ _ _ _ _ _ _ F _ _ _ S _ _ _ _ _ _ _ i _ hi hr
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  let Z := (Subgroup.connectedComponentOfOne (Subgroup.center G)).map (Subgroup.center G).subtype
  have hZ : (Z : Set G) = centerIdentityComponent G := rfl
  have hcZ : Z ≤ Subgroup.center G := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  let P := Z ⊔ i.range
  have hP : (P : Set G) = centerIdentityComponent G * (i.range : Set G) := by
    rw [← hZ]
    exact Subgroup.coe_mul_of_left_le_normalizer_right Z i.range
      (hcZ.trans (Subgroup.center_le_normalizer _))
  rw [← hP]
  symm
  apply subgroup_eq_top_of_curves (E := E)
  intro v
  obtain ⟨z, hz, hv⟩ := adjoint_average (G := G) (show (GroupLieAlgebra 𝓘(ℝ, E) G) from v)
  have hv' : (show TangentSpace 𝓘(ℝ, E) (i 1) from (show (GroupLieAlgebra 𝓘(ℝ, E) G) from v) - z) ∈
      LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i (1 : S)).toLinearMap := by
    rw [hr]
    exact hv
  obtain ⟨w, hw⟩ := hv'
  obtain ⟨c, hc₀, hc, hcz⟩ := centralCurve z hz
  obtain ⟨d, hd₀, hd⟩ := globalCurve (G := S) w
  have h₁ := integralCurve_C1 z hc 0
  have h₂ := integralCurve_C1 w hd 0
  have hi₁ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 1 i := hi.contMDiff.of_le (by simp)
  have h₂i : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (i ∘ d) 0 := hi₁.contMDiffAt.comp 0 h₂
  have hdi : (i ∘ d) 0 = 1 := by simp [hd₀]
  refine ⟨fun t => c t * i (d t), by simp [hc₀, hd₀], h₁.mul h₂i, ?_, ?_⟩
  · change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => c t * (i ∘ d) t) 0 1 = v
    erw [mfderiv_mul_one_apply (h₁.mdifferentiableAt one_ne_zero) (h₂i.mdifferentiableAt one_ne_zero)
      hc₀ hdi, integralCurve_mfderiv_one z hc₀ hc,
      mfderiv_comp 0 (hi₁.mdifferentiable one_ne_zero (d 0)) (h₂.mdifferentiableAt one_ne_zero)]
    let H (p : S) : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i p
    let a : E := z
    let b : F := w
    let db : F := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) d 0 1
    have hd' : db = b := integralCurve_mfderiv_one w hd₀ hd
    have hw' : H 1 b = v - a := hw
    calc
      _ = a + H (d 0) b := congrArg (fun x : F => a + H (d 0) x) hd'
      _ = a + (v - a) := by rw [hd₀, hw']
      _ = v := by abel
  · intro t
    have hzP : c t ∈ Z := by
      change c t ∈ (Z : Set G)
      rw [hZ]
      exact hcz t
    exact P.mul_mem ((show Z ≤ P from le_sup_left) hzP)
      ((show i.range ≤ P from le_sup_right) ⟨d t, rfl⟩)
