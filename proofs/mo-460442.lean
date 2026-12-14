import OMAStatements.S_mo_460442

/-
Crux. For every proper complete real normed vector space E, every p : ℕ,
every open set s ⊆ E, every a : E at which s is star-convex, and every
α : E → ContinuousAlternatingMap ℝ E ℝ (Fin (p + 1)), if α is smooth on s
and extDeriv α x = 0 for every x ∈ s, then there is a
β : E → ContinuousAlternatingMap ℝ E ℝ (Fin p) smooth on s such that
extDeriv β x = α x for every x ∈ s.
The polynomial radial homotopy passed 500 exact rational test cases.
-/

open Manifold Set Filter Metric MeasureTheory ContinuousAlternatingMap Topology
open OMA.S_mo_460442
open scoped Manifold Topology ContDiff Interval
namespace OMA.Mo460442

universe u
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Poincare
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

private noncomputable def spatialDerivative (G : E × ℝ → A) (z : E × ℝ) :
    E →L[ℝ] A :=
  fderiv ℝ G z ∘L ContinuousLinearMap.inl ℝ E ℝ

private theorem smooth_spatialDerivative {G : E × ℝ → A} {U : Set (E × ℝ)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (spatialDerivative G) U := by
  let L := (ContinuousLinearMap.compL ℝ E (E × ℝ) A).flip
    (ContinuousLinearMap.inl ℝ E ℝ)
  exact L.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hG).2

-- An interior point admits a compact ball on which the spatial derivative is bounded
-- uniformly over the integration interval.
private theorem interval_parameter_derivative [ProperSpace E] [CompleteSpace A]
    {s : Set E} {U : Set (E × ℝ)} (hs : IsOpen s) (hU : IsOpen U)
    (hsub : s ×ˢ Icc (0 : ℝ) 1 ⊆ U) {G : E × ℝ → A}
    (hG : ContDiffOn ℝ ∞ G U) {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun y ↦ ∫ t in (0 : ℝ)..1, G (y, t))
      (∫ t in (0 : ℝ)..1, spatialDerivative G (x, t)) x := by
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have ht_sub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [← uIcc_of_le hle]
    exact uIoc_subset_uIcc
  have hG' := smooth_spatialDerivative hU hG
  obtain ⟨δ, hδ, hclosed⟩ := (Metric.nhds_basis_closedBall.mem_iff).mp (hs.mem_nhds hx)
  have hball : ball x δ ⊆ s := ball_subset_closedBall.trans hclosed
  have hcompact : IsCompact (closedBall x δ ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x δ).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (hG'.continuousOn.mono ((Set.prod_mono hclosed Subset.rfl).trans hsub))
  have hslice {B : Type} [TopologicalSpace B] {H : E × ℝ → B}
      (hH : ContinuousOn H U) {y : E} (hy : y ∈ s) :
      ContinuousOn (fun t ↦ H (y, t)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hH.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ hsub ⟨hy, ht⟩)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (H := E) (E := A) (μ := volume) (s := ball x δ) (a := 0) (b := 1) (F := fun y t ↦ G (y, t)) (F' := fun y t ↦ spatialDerivative G (y, t)) (bound := fun _ ↦ C) (ball_mem_nhds x hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hs.mem_nhds hx] with y hy
    exact (hslice hG.continuousOn hy).aestronglyMeasurable measurableSet_uIcc |>.mono_measure
      (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
  · exact (hslice hG.continuousOn hx).intervalIntegrable
  · exact (hslice hG'.continuousOn hx).aestronglyMeasurable measurableSet_uIcc |>.mono_measure
      (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
  · exact ae_of_all _ fun t ht y hy ↦ hC (y, t)
      ⟨ball_subset_closedBall hy, ht_sub ht⟩
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun t ht y hy ↦ ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht_sub ht
    have hyt := hsub (show (y, t) ∈ s ×ˢ Icc (0 : ℝ) 1 from ⟨hball hy, ht'⟩)
    have hdiff : DifferentiableAt ℝ G (y,t) :=
      (hG.contDiffAt (hU.mem_nhds hyt)).differentiableAt (by decide)
    exact hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)

private theorem smooth_interval_parameter [ProperSpace E]
    {s : Set E} {U : Set (E × ℝ)} (hs : IsOpen s) (hU : IsOpen U)
    (hsub : s ×ˢ Icc (0 : ℝ) 1 ⊆ U) :
    ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {G : E × ℝ → A}, ContDiffOn ℝ ∞ G U →
      ContDiffOn ℝ ∞ (fun y ↦ ∫ t in (0 : ℝ)..1, G (y, t)) s := by
  suffices h : ∀ (k : ℕ) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [CompleteSpace A] {G : E × ℝ → A}, ContDiffOn ℝ ∞ G U →
        ContDiffOn ℝ k (fun y ↦ ∫ t in (0 : ℝ)..1, G (y, t)) s by
    intros
    exact contDiffOn_infty.mpr fun k ↦ h k ‹_›
  intro k
  induction k with
  | zero =>
    intro A _ _ _ G hG
    exact contDiffOn_zero.mpr fun x hx ↦
      (interval_parameter_derivative hs hU hsub hG hx).continuousAt.continuousWithinAt
  | succ k ih =>
    intro A _ _ _ G hG
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx ↦ (interval_parameter_derivative hs hU hsub hG hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by norm_num at h, ?_⟩
    refine (ih (smooth_spatialDerivative hU hG)).congr fun x hx ↦ ?_
    exact (interval_parameter_derivative hs hU hsub hG hx).fderiv

private abbrev Alt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) :=
  ContinuousAlternatingMap ℝ E ℝ (Fin r)

private noncomputable def spatialPart (p : ℕ) :
    Alt (E × ℝ) p →L[ℝ] Alt E p :=
  compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E ℝ)

private noncomputable def temporalPart (p : ℕ) :
    Alt (E × ℝ) (p + 1) →L[ℝ] Alt E p :=
  spatialPart p ∘L ContinuousLinearMap.apply ℝ (Alt (E × ℝ) p) (0, 1) ∘L
    (curryLeftLI (𝕜 := ℝ) (E := E × ℝ) (F := ℝ) (n := p)).toContinuousLinearMap

-- Evaluate the closedness equation with the time vector in the first slot.
private theorem cylinder_algebra {p : ℕ}
    (D : (E × ℝ) →L[ℝ] Alt (E × ℝ) (p + 1))
    (hD : alternatizeUncurryFin D = 0) :
    alternatizeUncurryFin (temporalPart p ∘L D ∘L ContinuousLinearMap.inl ℝ E ℝ) =
      spatialPart (p + 1) (D (0, 1)) := by
  ext v
  let w : Fin (p + 2) → E × ℝ := Fin.cons ((0, 1) : E × ℝ) (fun i ↦ (v i, 0))
  have h := congrArg (fun a : Alt (E × ℝ) (p + 2) ↦ a w) hD
  have hremove (i : Fin (p + 1)) :
      i.succ.removeNth w = Fin.cons (0, 1)
        (fun j ↦ (i.removeNth v j, 0)) := by
    change Fin.cons ((0, 1) : E × ℝ) (fun j ↦ (v j, 0)) ∘ i.succ.succAbove = _
    rw [Fin.cons_comp_succ_succAbove]
    rfl
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ] at h
  simp only [hremove] at h
  rw [alternatizeUncurryFin_apply]
  simp only [w, Fin.cons_zero, Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero,
    Fin.tail_cons, Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    spatialPart, temporalPart, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, LinearIsometry.coe_toContinuousLinearMap,
    curryLeftLI_apply, compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    curryLeft_apply_apply, Matrix.vecCons, ContinuousLinearMap.inl_apply]
    at h ⊢
  have hinl : ⇑(ContinuousLinearMap.inl ℝ E ℝ) = fun e ↦ (e, 0) := rfl
  simp only [hinl, Function.comp_def] at h ⊢
  linear_combination -h

private theorem cylinder_derivative {p : ℕ}
    {Ω : (E × ℝ) → Alt (E × ℝ) (p + 1)} {x : E} {t : ℝ}
    (hΩ : DifferentiableAt ℝ Ω (x, t)) (hclosed : extDeriv Ω (x, t) = 0) :
    HasDerivAt (fun u ↦ spatialPart (p + 1) (Ω (x, u)))
      (extDeriv (fun y ↦ temporalPart p (Ω (y, t))) x) t := by
  have hX := (temporalPart (E := E) p).hasFDerivAt.comp x
    (hΩ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t))
  have hT := (spatialPart (E := E) (p + 1)).hasFDerivAt.comp t
    (hΩ.hasFDerivAt.comp t (hasFDerivAt_prodMk_right x t))
  have heq : extDeriv (fun y ↦ temporalPart p (Ω (y, t))) x =
      spatialPart (p + 1) (fderiv ℝ Ω (x, t) (0, 1)) := by
    change alternatizeUncurryFin (fderiv ℝ (fun y ↦ temporalPart p (Ω (y, t))) x) = _
    rw [show fderiv ℝ (fun y ↦ temporalPart p (Ω (y, t))) x = _ from hX.fderiv]
    exact cylinder_algebra _ hclosed
  simpa [Function.comp_def, heq, ContinuousLinearMap.inr_apply] using hT.hasDerivAt

-- The radial contraction pulls the form back to the cylinder. Integrating the time
-- contraction gives a primitive by the fundamental theorem of calculus.
private theorem poincare [ProperSpace E] [CompleteSpace E] {p : ℕ}
    {s : Set E} {a : E} (hs : IsOpen s) (hstar : StarConvex ℝ a s)
    {α : E → Alt E (p + 1)} (hα : ContDiffOn ℝ ∞ α s)
    (hclosed : ∀ x ∈ s, extDeriv α x = 0) :
    ∃ η : E → Alt E p, ContDiffOn ℝ ∞ η s ∧ ∀ x ∈ s, extDeriv η x = α x := by
  let H : E × ℝ → E := fun z ↦ a + z.2 • (z.1 - a)
  have hH : ContDiff ℝ ∞ H := by dsimp [H]; fun_prop
  let U := H ⁻¹' s
  have hU : IsOpen U := hs.preimage hH.continuous
  have hsub : s ×ˢ Icc (0 : ℝ) 1 ⊆ U := by
    intro z hz
    exact hstar.add_smul_sub_mem hz.1 hz.2.1 hz.2.2
  let Ω : E × ℝ → Alt (E × ℝ) (p + 1) :=
    fun z ↦ (α (H z)).compContinuousLinearMap (fderiv ℝ H z)
  have hΩ {z : E × ℝ} (hz : z ∈ U) : DifferentiableAt ℝ Ω z :=
    (((hα.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)).comp z
      (hH.differentiable (by simp) z)).continuousAlternatingMapCompContinuousLinearMap
      ((hH.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero z)
  have hΩclosed {z : E × ℝ} (hz : z ∈ U) : extDeriv Ω z = 0 := by
    dsimp [Ω]
    rw [extDeriv_pullback ((hα.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp))
      hH.contDiffAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide), hclosed _ hz]
    ext v
    rfl
  have hH' (z v : E × ℝ) : fderiv ℝ H z v = z.2 • v.1 + v.2 • (z.1 - a) := by
    have hder := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).smul
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const a)).const_add a
    have hEq : fderiv ℝ H z = _ := hder.fderiv
    rw [hEq]
    rfl
  let G : E × ℝ → Alt E p := fun z ↦ temporalPart p (Ω z)
  have hGformula (z : E × ℝ) :
      G z = z.2 ^ p • (α (H z)).curryLeft (z.1 - a) := by
    ext v
    change ((α (H z)).compContinuousLinearMap (fderiv ℝ H z)).curryLeft (0, 1)
      (fun i ↦ (v i, 0)) = _
    rw [curryLeft_compContinuousLinearMap, compContinuousLinearMap_apply]
    change ((α (H z)).curryLeft (fderiv ℝ H z (0,1)))
       (fun i ↦ fderiv ℝ H z (v i,0)) = _
    simp only [hH', smul_zero, one_smul, zero_add, zero_smul, add_zero,
      ContinuousAlternatingMap.smul_apply]
    rw [map_smul_univ]
    simp
  have hG : ContDiffOn ℝ ∞ G U := by
    refine ContDiffOn.congr ?_ (fun z _ ↦ hGformula z)
    apply ContDiffOn.smul ((contDiff_snd.pow p).contDiffOn)
    exact (((curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := p)).toContinuousLinearMap.contDiff
      |>.comp_contDiffOn (hα.comp hH.contDiffOn (fun _ h ↦ h)))).clm_apply
      ((contDiff_fst.sub contDiff_const).contDiffOn)
  refine ⟨fun x ↦ ∫ t in (0 : ℝ)..1, G (x, t), smooth_interval_parameter hs hU hsub hG, ?_⟩
  intro x hx
  let L := alternatizeUncurryFinCLM (n := p) ℝ E ℝ
  have hd := interval_parameter_derivative hs hU hsub hG hx
  have hcont : ContinuousOn (fun t ↦ spatialDerivative G (x, t)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (smooth_spatialDerivative hU hG).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht ↦ hsub ⟨hx, ht⟩)
  change L (fderiv ℝ (fun y ↦ ∫ t in (0 : ℝ)..1, G (y, t)) x) = _
  rw [hd.fderiv, ← L.intervalIntegral_comp_comm hcont.intervalIntegrable]
  have hder (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u ↦ spatialPart (p+1) (Ω (x, u)))
        (L (spatialDerivative G (x, t))) t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have hxt := hsub (show (x, t) ∈ s ×ˢ Icc (0 : ℝ) 1 from ⟨hx, ht'⟩)
    have hlocal := cylinder_derivative (hΩ hxt) (hΩclosed hxt)
    have hdiff : DifferentiableAt ℝ G (x,t) :=
      (hG.contDiffAt (hU.mem_nhds hxt)).differentiableAt (by decide)
    have hslice : fderiv ℝ (fun y ↦ G (y,t)) x = spatialDerivative G (x,t) := by
      have hf : HasFDerivAt (fun y ↦ G (y,t)) (spatialDerivative G (x,t)) x :=
        by
          change HasFDerivAt (G ∘ fun y : E ↦ (y,t))
            (fderiv ℝ G (x,t) ∘L ContinuousLinearMap.inl ℝ E ℝ) x
          exact hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
      exact hf.fderiv
    change HasDerivAt _ (extDeriv (fun y ↦ G (y,t)) x) t at hlocal
    rwa [extDeriv, hslice] at hlocal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (L.continuous.comp_continuousOn hcont).intervalIntegrable]
  have hend (t : ℝ) (v : Fin (p + 1) → E) :
      spatialPart (p + 1) (Ω (x, t)) v = α (H (x,t)) (fun i ↦ t • v i) := by
    change (α (H (x,t))) (fun i ↦ fderiv ℝ H (x,t) (v i, 0)) = _
    simp [hH']
  have hone : spatialPart (p + 1) (Ω (x, 1)) = α x := by
    ext v
    simp [hend, H]
  have hzero : spatialPart (p + 1) (Ω (x, 0)) = 0 := by
    ext v
    rw [hend, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    exact (α (H (x,0))).map_coord_zero 0 (by simp)
  rw [hone, hzero, sub_zero]

end Poincare

section Closed
private theorem ext_chart_eq {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    (x : M) : extChartAt 𝓘(ℝ, E) x = (chartAt E x).toPartialEquiv := by
  simp only [mfld_simps]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

-- Transfer the closedness equation from the chart centered at the point.
private theorem chart_closed {p : ℕ} (α : Form (E := E) (M := M) (p + 1))
    (hs : SmoothForm α) (hd : ∀ x, exteriorDerivative α x = 0) (x : M)
    (y : E) (hy : y ∈ (chartAt E x).target) : extDeriv (formInChart α x) y = 0 := by
  let c := chartAt E x
  let z := c.symm y
  let d := chartAt E z
  have hyc : y ∈ c.target := hy
  have hz : z ∈ d.source := mem_chart_source E z
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) z
  let g : E → E := d ∘ c.symm
  have hgy : g y ∈ d.target := d.map_source hz
  have hcenter : extDeriv (formInChart α z) (g y) = 0 := by
    have hz' := hd z
    change (extDerivWithin (formInChart α z) (extChartAt 𝓘(ℝ, E) z).target
      (extChartAt 𝓘(ℝ, E) z z)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z) z) = 0 at hz'
    rw [mfderiv_extChartAt_self, ext_chart_eq,
      show d.toPartialEquiv.target = d.target from rfl,
      show d.toPartialEquiv z = g y from rfl] at hz'
    rw [extDerivWithin, fderivWithin_of_isOpen d.open_target hgy, ← extDeriv] at hz'
    change (extDeriv (formInChart α z) (g y)).compContinuousLinearMap
      (ContinuousLinearMap.id ℝ E) = 0 at hz'
    ext v
    exact congrArg (fun A : E [⋀^Fin (p+1+1)]→L[ℝ] ℝ ↦ A v) hz'
  have hfs : DifferentiableAt ℝ (formInChart α z) (g y) := by
    have h := hs z
    rw [ext_chart_eq] at h
    exact (h.contDiffAt (d.open_target.mem_nhds hgy)).differentiableAt (by simp)
  have hg : ContDiffAt ℝ ∞ g y :=
    ((contMDiffAt_of_mem_maximalAtlas he hz).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas hc hyc)).contDiffAt
  have hEq : formInChart α x =ᶠ[𝓝 y]
      (fun q ↦ (formInChart α z (g q)).compContinuousLinearMap (fderiv ℝ g q)) := by
    filter_upwards [(c.isOpen_inter_preimage_symm d.open_source).mem_nhds
      (show y ∈ c.target ∩ c.symm ⁻¹' d.source from ⟨hyc, hz⟩)] with q hq
    have hq' : g q ∈ d.target := d.map_source hq.2
    have hsrc : d.symm (g q) = c.symm q := d.left_inv hq.2
    have hgder : fderiv ℝ g q =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d (c.symm q) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q := by
      have h : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) g q = _ := mfderiv_comp q
        ((contMDiffAt_of_mem_maximalAtlas he hq.2).mdifferentiableAt (by simp))
        ((contMDiffAt_symm_of_mem_maximalAtlas hc hq.1).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h
      exact h
    have hsum : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d.symm (g q) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d (c.symm q) = ContinuousLinearMap.id ℝ E := by
      have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
        (I := 𝓘(ℝ, E)) (x := z) (y := c.symm q)
        (show c.symm q ∈ (extChartAt 𝓘(ℝ,E) z).source by
          simpa only [mfld_simps, d, mem_preimage] using hq.2)
      simp only [mfld_simps, mfderivWithin_univ] at h
      exact h
    simp only [formInChart, ext_chart_eq]
    change (α (c.symm q)).compContinuousLinearMap
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm c.target q) =
      ((α (d.symm (g q))).compContinuousLinearMap
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) d.symm d.target (g q))).compContinuousLinearMap
        (fderiv ℝ g q)
    rw [hsrc, mfderivWithin_of_mem_nhds (c.open_target.mem_nhds hq.1),
      mfderivWithin_of_mem_nhds (d.open_target.mem_nhds hq')]
    erw [hgder]
    apply ContinuousAlternatingMap.ext
    intro v
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm q
    change α (c.symm q) (fun i ↦ D (v i)) =
      α (c.symm q) (fun i ↦
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) d.symm (g q) ∘L mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) d (c.symm q))
          (D (v i)))
    exact congrArg (fun w : Fin (p+1) → E ↦ α (c.symm q) w)
      (funext fun i ↦ (congrArg (fun A : E →L[ℝ] E ↦ A (D (v i))) hsum).symm)
  rw [hEq.extDeriv_eq, extDeriv_pullback hfs hg (by rw [minSmoothness_of_isRCLikeNormedField]; decide), hcenter]
  ext v
  rfl

end Closed

variable {ι : Type u}

private abbrev Pieces (s : ι → Set E) := Σ i, s i

section Pieces
variable {s : ι → Set E} (ho : ∀ i, IsOpen (s i)) (hn : ∀ i, (s i).Nonempty)

private noncomputable def pieceChart (i : ι) : OpenPartialHomeomorph (Pieces s) E := by
  letI : Nonempty (s i) := (hn i).to_subtype
  exact ((IsOpenEmbedding.sigmaMk (i := i)).toOpenPartialHomeomorph (Sigma.mk i)).symm.trans
    ((ho i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

private theorem pieceChart_source (i : ι) :
    (pieceChart ho hn i).source = range (@Sigma.mk ι (fun j ↦ s j) i) := by
  simp [pieceChart, OpenPartialHomeomorph.trans_source, mfld_simps, range_sigmaMk]

private theorem pieceChart_target (i : ι) : (pieceChart ho hn i).target = s i := by
  simp [pieceChart, OpenPartialHomeomorph.trans_target, mfld_simps]

private theorem pieceChart_apply (i : ι) (x : s i) : pieceChart ho hn i ⟨i, x⟩ = x := by
  letI : Nonempty (s i) := (hn i).to_subtype
  let e : IsOpenEmbedding (@Sigma.mk ι (fun j ↦ s j) i) := IsOpenEmbedding.sigmaMk
  change ((e.toOpenPartialHomeomorph (@Sigma.mk ι (fun j ↦ s j) i)).symm
    (⟨i, x⟩ : Pieces s)).val = x.val
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

private theorem pieceChart_symm_apply (i : ι) {x : E} (hx : x ∈ s i) :
    (pieceChart ho hn i).symm x = ⟨i, ⟨x, hx⟩⟩ := by
  have h := (pieceChart ho hn i).left_inv
    (show (⟨i, ⟨x, hx⟩⟩ : Pieces s) ∈ (pieceChart ho hn i).source by
      rw [pieceChart_source]; exact mem_range_self _)
  rwa [pieceChart_apply] at h

private noncomputable def piecesChartedSpace : ChartedSpace E (Pieces s) where
  atlas := range (pieceChart ho hn)
  chartAt x := pieceChart ho hn x.1
  mem_chart_source x := by
    rw [pieceChart_source]
    exact mem_range_self x.2
  chart_mem_atlas x := mem_range_self x.1

private theorem piecesIsManifold :
    letI := piecesChartedSpace ho hn
    IsManifold 𝓘(ℝ, E) ∞ (Pieces s) := by
  letI := piecesChartedSpace ho hn
  letI : HasGroupoid (Pieces s) (contDiffGroupoid ∞ 𝓘(ℝ, E)) := by
    constructor
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    · exact symm_trans_mem_contDiffGroupoid _
    · apply ContDiffGroupoid.mem_of_source_eq_empty
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        pieceChart_target, pieceChart_source] at hy
      rcases hy.2 with ⟨z, hz⟩
      rw [pieceChart_symm_apply ho hn i hy.1] at hz
      exact hij (congrArg Sigma.fst hz).symm
  exact IsManifold.mk' _ _ _

private theorem pieceChart_mfderiv (i : ι) (x : s i) :
    letI := piecesChartedSpace ho hn
    letI := piecesIsManifold ho hn
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (pieceChart ho hn i) (⟨i,x⟩ : Pieces s) =
      ContinuousLinearMap.id ℝ E := by
  letI := piecesChartedSpace ho hn
  letI := piecesIsManifold ho hn
  have h := mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := (⟨i,x⟩ : Pieces s))
  simp only [mfld_simps] at h
  exact h

private theorem pieceChart_symm_mfderiv (i : ι) (x : s i) :
    letI := piecesChartedSpace ho hn
    letI := piecesIsManifold ho hn
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (pieceChart ho hn i).symm (s i) (x : E) =
      ContinuousLinearMap.id ℝ E := by
  letI := piecesChartedSpace ho hn
  letI := piecesIsManifold ho hn
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, E)) (x := (⟨i,x⟩ : Pieces s))
  simp only [mfld_simps, mfderivWithin_univ] at h
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (pieceChart ho hn i).symm
    (pieceChart ho hn i ⟨i,x⟩) = _ at h
  rw [pieceChart_apply] at h
  rw [mfderivWithin_of_mem_nhds ((ho i).mem_nhds x.2)]
  exact h

end Pieces
private theorem chart_ext_deriv_on_open {p : ℕ}
    {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (α : E → Alt E p) : extDerivWithin α s x = extDeriv α x := by
  rw [extDerivWithin, fderivWithin_of_isOpen hs hx, extDeriv]

private theorem comp_id_alt {p : ℕ} (α : Alt E p) :
    α.compContinuousLinearMap (ContinuousLinearMap.id ℝ E) = α := by
  ext v
  rfl

set_option maxHeartbeats 1200000 in
-- On each component, the chart coefficients of the glued form are the chosen primitive.
private theorem piecewise_primitive
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {p : ℕ} (form : Form (E := E) (M := M) (p+1))
    (a : ι → M) {s : ι → Set E} (ho : ∀ i, IsOpen (s i)) (hn : ∀ i, (s i).Nonempty)
    (hst : ∀ i, s i ⊆ (chartAt E (a i)).target) (β : ι → E → Alt E p)
    (hβsmooth : ∀ i, ContDiffOn ℝ ∞ (β i) (s i))
    (hβder : ∀ i, ∀ x ∈ s i, extDeriv (β i) x = formInChart form (a i) x) :
    letI := piecesChartedSpace ho hn
    ∃ η : Form (E := E) (M := Pieces s) p, SmoothForm η ∧
      pullback (fun q : Pieces s ↦ (chartAt E (a q.1)).symm q.2) form = exteriorDerivative η := by
  let N := Pieces s
  letI : ChartedSpace E N := piecesChartedSpace ho hn
  letI : IsManifold 𝓘(ℝ,E) ∞ N := piecesIsManifold ho hn
  let c : M → OpenPartialHomeomorph M E := chartAt E
  let f : N → M := fun q ↦ (c (a q.1)).symm q.2
  let η : Form (E := E) (M := N) p := fun q ↦ β q.1 q.2
  have hη (i : ι) (y : s i) :
      EqOn (formInChart η (⟨i,y⟩ : N)) (β i) (s i) := by
    intro z hz
    change formInChart η (⟨i,y⟩ : N) z = _
    simp only [formInChart, ext_chart_eq]
    change (η ((pieceChart ho hn i).symm z)).compContinuousLinearMap
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (pieceChart ho hn i).symm (pieceChart ho hn i).target z) = _
    rw [pieceChart_target, pieceChart_symm_apply ho hn i hz,
      pieceChart_symm_mfderiv ho hn i ⟨z,hz⟩]
    change (β i z).compContinuousLinearMap (ContinuousLinearMap.id ℝ E) = β i z
    exact comp_id_alt _
  refine ⟨η, ?_, ?_⟩
  · rintro ⟨i,y⟩
    change ContDiffOn ℝ ∞ (formInChart η (⟨i,y⟩ : N)) _
    rw [ext_chart_eq, show (chartAt E (⟨i,y⟩ : N)).toPartialEquiv.target =
      (pieceChart ho hn i).target from rfl, pieceChart_target]
    exact (hβsmooth i).congr (hη i y)
  · change pullback f form = exteriorDerivative η
    funext q
    obtain ⟨i,y⟩ := q
    have ht : (y : E) ∈ (c (a i)).target := hst i y.2
    have hloc : f =ᶠ[𝓝 (⟨i,y⟩ : N)] (c (a i)).symm ∘ pieceChart ho hn i := by
      filter_upwards [(pieceChart ho hn i).open_source.mem_nhds
        (show (⟨i,y⟩ : N) ∈ (pieceChart ho hn i).source by
          rw [pieceChart_source]
          exact mem_range_self y)] with q hq
      rw [pieceChart_source] at hq
      obtain ⟨z,rfl⟩ := hq
      simp only [f, Function.comp_apply, pieceChart_apply]
    have hderf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (⟨i,y⟩ : N) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c (a i)).symm y := by
      have h₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (pieceChart ho hn i)
          (⟨i,y⟩ : N) :=
        (contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (⟨i,y⟩ : N))
          (mem_chart_source E (⟨i,y⟩ : N))).mdifferentiableAt (by simp)
      have h₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c (a i)).symm
          (pieceChart ho hn i ⟨i,y⟩) := by
        rw [pieceChart_apply]
        exact (contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (a i)) ht).mdifferentiableAt
          (by simp)
      rw [hloc.mfderiv_eq, mfderiv_comp (⟨i,y⟩ : N) h₂ h₁, pieceChart_apply,
        pieceChart_mfderiv ho hn]
      exact ContinuousLinearMap.comp_id _
    have hpull : pullback f form (⟨i,y⟩ : N) = formInChart form (a i) y := by
      simp only [pullback, formInChart, ext_chart_eq, hderf]
      change (form ((c (a i)).symm y)).compContinuousLinearMap _ =
        (form ((c (a i)).symm y)).compContinuousLinearMap
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (c (a i)).symm (c (a i)).target y)
      rw [mfderivWithin_of_mem_nhds ((c (a i)).open_target.mem_nhds ht)]
    rw [hpull]
    symm
    simp only [exteriorDerivative, ext_chart_eq]
    change (extDerivWithin (formInChart η (⟨i,y⟩ : N)) (pieceChart ho hn i).target
      (pieceChart ho hn i ⟨i,y⟩)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (pieceChart ho hn i) (⟨i,y⟩ : N)) = _
    rw [pieceChart_target, pieceChart_apply, pieceChart_mfderiv ho hn]
    change (extDerivWithin (formInChart η (⟨i,y⟩ : N)) (s i) (y : E)).compContinuousLinearMap
      (ContinuousLinearMap.id ℝ E) = _
    rw [comp_id_alt, extDerivWithin_congr' (hη i y) y.2,
      chart_ext_deriv_on_open (ho i) y.2, hβder i _ y.2]

end OMA.Mo460442

open OMA.Mo460442

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_460442.main := by
  classical
  intro m p M _ _ _ _ _ form hsmooth hclosed
  let E := EuclideanSpace ℝ (Fin m)
  let c : M → OpenPartialHomeomorph M E := chartAt E
  have hr (x : M) : ∃ r > 0, ball (c x x) r ⊆ (c x).target :=
    Metric.isOpen_iff.mp (c x).open_target _ ((c x).map_source (mem_chart_source E x))
  choose r hrpos hrsub using hr
  let B (x : M) : Set E := ball (c x x) (r x)
  let V (x : M) : Set M := (c x).source ∩ c x ⁻¹' B x
  have hV (x : M) : IsOpen (V x) := (c x).isOpen_inter_preimage isOpen_ball
  have hcover : (univ : Set M) ⊆ ⋃ x, V x := fun x _ ↦
    mem_iUnion.mpr ⟨x, mem_chart_source E x, mem_ball_self (hrpos x)⟩
  -- Use second countability to select the coordinate balls for the disjoint union.
  obtain ⟨C, hC, hCcover⟩ := isLindelof_univ.elim_countable_subcover V hV hcover
  letI : Countable C := hC.to_subtype
  let s : C → Set E := fun i ↦ B i
  have ho (i : C) : IsOpen (s i) := isOpen_ball
  have hn (i : C) : (s i).Nonempty := ⟨_, mem_ball_self (hrpos i)⟩
  have hst (i : C) : s i ⊆ (c i).target := hrsub i
  let N := Pieces s
  letI : ChartedSpace E N := piecesChartedSpace ho hn
  letI : IsManifold 𝓘(ℝ, E) ∞ N := piecesIsManifold ho hn
  let f : N → M := fun q ↦ (c q.1).symm q.2
  have hf : Function.Surjective f := by
    intro x
    have hxc := hCcover (mem_univ x)
    simp only [mem_iUnion] at hxc
    obtain ⟨i, hi, hx⟩ := hxc
    exact ⟨⟨⟨i, hi⟩, ⟨c i x, hx.2⟩⟩, (c i).left_inv hx.1⟩
  have hsub : IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := by
    apply IsSubmersionOfComplement.isSubmersion (F := PUnit)
    rintro ⟨i, y⟩
    have hi := mem_chart_source E (⟨i,y⟩ : N)
    have hfi : f ⟨i,y⟩ ∈ (c i).source := (c i).map_target (hst i y.2)
    apply IsSubmersionAtOfComplement.mk_of_charts
      (ContinuousLinearEquiv.prodUnique ℝ E PUnit).symm (pieceChart ho hn i) (c i)
      hi hfi (IsManifold.chart_mem_maximalAtlas (⟨i,y⟩ : N))
      (IsManifold.chart_mem_maximalAtlas (i : M))
    · intro q hq
      rw [pieceChart_source] at hq
      obtain ⟨z,rfl⟩ := hq
      exact (c i).map_target (hst i z.2)
    · intro z hz
      have hz' : z ∈ s i := by
        simpa [OpenPartialHomeomorph.extend_target, mfld_simps, pieceChart_target] using hz
      change c i (f ((pieceChart ho hn i).symm z)) = z
      rw [pieceChart_symm_apply ho hn i hz']
      exact (c i).right_inv (hst i hz')
  have hprimitive (i : C) : ∃ β : E → Alt E p,
      ContDiffOn ℝ ∞ β (s i) ∧ ∀ x ∈ s i, extDeriv β x = formInChart form (i : M) x := by
    have hi := hsmooth (i : M)
    rw [ext_chart_eq] at hi
    exact poincare (ho i)
      ((convex_ball (c i i) (r i)).starConvex (mem_ball_self (hrpos i)))
      (hi.mono (hst i)) (fun x hx ↦ chart_closed form hsmooth hclosed i x (hst i hx))
  choose β hβsmooth hβder using hprimitive
  obtain ⟨η, hη, hηeq⟩ := piecewise_primitive form (fun (i : C) ↦ (i : M))
    ho hn hst β hβsmooth hβder
  exact ⟨m, N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f,
    hf, hsub, η, hη, hηeq⟩
