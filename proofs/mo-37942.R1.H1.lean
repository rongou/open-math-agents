import OMAReductions.R_mo_37942_R1

-- Step mo-37942.R1.H1 of reduction mo-37942.R1.
-- The body below is the ACCEPTED root proof proofs/mo-37942.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_37942, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_mo_37942).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Crux
-- ∀ (F : Sphere 1 × Interval → Sphere 3),
--   ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ F →
--   (∀ s : Interval, SmoothKnot (fun x : Sphere 1 => F (x, s))) →
--   ∀ s : Interval, ∀ᶠ t in 𝓝 s,
--     AmbientlyIsotopic (fun x : Sphere 1 => F (x, s)) (fun x : Sphere 1 => F (x, t)) ∧
--     AmbientlyIsotopic (fun x : Sphere 1 => F (x, t)) (fun x : Sphere 1 => F (x, s)).

open scoped Manifold ContDiff unitInterval
open Set Function Filter Topology Manifold
open OMA.S_mo_37942

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev Iₑ := 𝓘(ℝ, E)
private abbrev Iₜ := 𝓡∂ 1
private instance : Fact (Module.finrank ℝ E = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem sphere_coe_smooth : ContMDiff (𝓡 3) Iₑ ∞ (Subtype.val : Sphere 3 → E) :=
  contMDiff_coe_sphere

private theorem sphere_norm (y : Sphere 3) : ‖(y : E)‖ = 1 := by
  simpa using y.property

private theorem normalized_mem_sphere {y : E} (hy : y ≠ 0) :
    ‖y‖⁻¹ • y ∈ Sphere 3 := by
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
    using inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)

private noncomputable def sphereProjection (y : E) : Sphere 3 :=
  if hy : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖y‖⁻¹ • y, normalized_mem_sphere hy⟩

private theorem projection_coe (y : Sphere 3) : sphereProjection (y : E) = y := by
  have hy : (y : E) ≠ 0 := norm_ne_zero_iff.mp (by simp [sphere_norm y])
  apply Subtype.ext
  simp [sphereProjection, hy, sphere_norm y]

private theorem projection_smooth_on :
    ContMDiffOn Iₑ (𝓡 3) ∞ sphereProjection ({0}ᶜ : Set E) := by
  let U : TopologicalSpace.Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hv : ContMDiff Iₑ Iₑ ∞ (Subtype.val : U → E) := contMDiff_subtype_val
  have hs : ContMDiff Iₑ Iₑ ∞ (fun y : U => ‖(y : E)‖⁻¹ • (y : E)) := by
    intro y
    have hy : (y : E) ≠ 0 := y.prop
    have hn : ContMDiffAt Iₑ 𝓘(ℝ) ∞ (fun z : E => ‖z‖) (y : E) :=
      (contDiffAt_norm ℝ hy).contMDiffAt
    exact ((hn.comp y (hv y)).inv₀ (norm_ne_zero_iff.mpr hy)).smul (hv y)
  have h := hs.codRestrict_sphere (n := 3) (fun y : U => normalized_mem_sphere y.prop)
  have he : (fun y : U => sphereProjection (y : E)) =
      (Set.codRestrict _ _ (fun y : U => normalized_mem_sphere y.prop)) := by
    funext y
    apply Subtype.ext
    simp [sphereProjection, show (y : E) ≠ 0 from y.prop, Set.codRestrict]
  rw [← he] at h
  intro y hy
  exact (contMDiffAt_subtype_iff.mp (h (⟨y, hy⟩ : U))).contMDiffWithinAt

-- An immersion chart straightens the knot so that projection recovers its parameter.
private theorem local_retract (k : Sphere 1 → Sphere 3) (hk : SmoothKnot k) (x : Sphere 1) :
    ∃ (U : Set E) (r : E → Sphere 1), IsOpen U ∧ (k x : E) ∈ U ∧
      U ⊆ (Metric.ball (0 : E) 2 \ Metric.closedBall 0 (1/2)) ∧
      ContMDiffOn Iₑ (𝓡 1) ∞ r U ∧ ∀ z : Sphere 1, (k z : E) ∈ U → r (k z : E) = z := by
  have h := hk.isImmersion.isImmersionAt x
  let q : Sphere 3 → EuclideanSpace ℝ (Fin 1) :=
    fun y => (h.equiv.symm ((h.codChart.extend (𝓡 3)) y)).1
  have hq : ContMDiffOn (𝓡 3) (𝓡 1) ∞ q h.codChart.source := by
    have hlin : ContDiff ℝ ∞ (fun y => (h.equiv.symm y).1) :=
      contDiff_fst.comp h.equiv.symm.contDiff
    exact hlin.contMDiff.comp_contMDiffOn
      (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas)
  have hqk : ∀ z ∈ h.domChart.source, q (k z) = (h.domChart.extend (𝓡 1)) z := by
    intro z hz
    have hz' : z ∈ (h.domChart.extend (𝓡 1)).source := by simpa using hz
    have H := h.writtenInCharts ((h.domChart.extend (𝓡 1)).map_source hz')
    dsimp only [Function.comp_apply] at H
    rw [(h.domChart.extend (𝓡 1)).left_inv hz'] at H
    change (h.equiv.symm ((h.codChart.extend (𝓡 3)) (k z))).1 = _
    rw [H, h.equiv.symm_apply_apply]
  have hd := h.domChart.open_source
  obtain ⟨W, hW, hWd⟩ := hk.isEmbedding.isInducing.isOpen_iff.mp hd
  let V : Set (Sphere 3) := W ∩ h.codChart.source ∩ q ⁻¹' (h.domChart.extend (𝓡 1)).target
  have hdtarget : IsOpen (h.domChart.extend (𝓡 1)).target := by
    simpa using h.domChart.open_target
  have hV : IsOpen V := by
    rw [show V = W ∩ (h.codChart.source ∩ q ⁻¹' (h.domChart.extend (𝓡 1)).target) from
      Set.inter_assoc ..]
    exact hW.inter (hq.continuousOn.isOpen_inter_preimage h.codChart.open_source hdtarget)
  have hxV : k x ∈ V := by
    refine ⟨⟨?_, h.mem_codChart_source⟩, ?_⟩
    · change x ∈ k ⁻¹' W
      rw [hWd]
      exact h.mem_domChart_source
    · change q (k x) ∈ (h.domChart.extend (𝓡 1)).target
      rw [hqk x h.mem_domChart_source]
      exact (h.domChart.extend (𝓡 1)).map_source (by simpa using h.mem_domChart_source)
  let A : Set E := Metric.ball (0 : E) 2 \ Metric.closedBall 0 (1/2)
  have hA : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hAne : A ⊆ ({0}ᶜ : Set E) := by
    intro y hy
    change y ≠ 0
    rintro rfl
    exact hy.2 (by norm_num)
  let U := A ∩ sphereProjection ⁻¹' V
  let r := fun y : E => (h.domChart.extend (𝓡 1)).symm (q (sphereProjection y))
  refine ⟨U, r, ?_, ?_, inter_subset_left, ?_, ?_⟩
  · exact (projection_smooth_on.continuousOn.mono hAne).isOpen_inter_preimage hA hV
  · refine ⟨?_, ?_⟩
    · exact ⟨by simpa [Metric.mem_ball, dist_zero_right, sphere_norm] using
          (show (1 : ℝ) < 2 by norm_num),
        by simpa [Metric.mem_closedBall, dist_zero_right, sphere_norm] using
          (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num)⟩
    · simpa [projection_coe] using hxV
  · apply (contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).comp
      (hq.comp (projection_smooth_on.mono (inter_subset_left.trans hAne)) ?_) ?_
    · exact fun y hy => hy.2.1.2
    · intro y hy
      simpa using hy.2.2
  · intro z hz
    have hzV : k z ∈ V := by simpa [projection_coe] using hz.2
    have hzd : z ∈ h.domChart.source := by
      rw [← hWd]
      exact hzV.1.1
    dsimp only [r]
    rw [projection_coe, hqk z hzd]
    exact (h.domChart.extend (𝓡 1)).left_inv (by simpa using hzd)

-- Patch the local displacement functions on an annulus containing the unit sphere.
private theorem extend_displacement (F : Sphere 1 × Interval → Sphere 3)
    (hF : ContMDiff ((𝓡 1).prod Iₜ) (𝓡 3) ∞ F) (s : Interval)
    (hk : SmoothKnot (fun x => F (x, s))) :
    ∃ u : E × Interval → E, ContMDiff (Iₑ.prod Iₜ) Iₑ ∞ u ∧
      (∀ y : E, u (y, s) = 0) ∧
      (∀ p : E × Interval, p.1 ∉ Metric.ball (0 : E) 2 \ Metric.closedBall 0 (1/2) → u p = 0) ∧
      (∀ (x : Sphere 1) (t : Interval),
        u (↑(F (x, s)), t) = (F (x, t) : E) - (F (x, s) : E)) := by
  classical
  let k : Sphere 1 → Sphere 3 := fun x => F (x, s)
  choose U r Uopen Uk UA hr hleft using fun x => local_retract k hk x
  let K : Set (E × Interval) := (range (fun x => (k x : E))) ×ˢ univ
  have hK : IsClosed K :=
    ((isCompact_range (continuous_subtype_val.comp hk.contMDiff.continuous)).isClosed).prod
      isClosed_univ
  let V : Sphere 1 → Set (E × Interval) := fun x => U x ×ˢ univ
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (Iₑ.prod Iₜ) hK V
    (fun x => (Uopen x).prod isOpen_univ) (by
      rintro ⟨y, t⟩ ⟨⟨x, rfl⟩, _⟩
      exact mem_iUnion.mpr ⟨x, Uk x, mem_univ t⟩)
  let g : Sphere 1 → E × Interval → E :=
    fun x p => (F (r x p.1, p.2) : E) - (F (r x p.1, s) : E)
  have hg : ∀ x, ContMDiffOn (Iₑ.prod Iₜ) Iₑ ∞ (g x) (V x) := by
    intro x
    have hR : ContMDiffOn (Iₑ.prod Iₜ) (𝓡 1) ∞ (fun p => r x p.1) (V x) :=
      (hr x).comp contMDiff_fst.contMDiffOn (fun p (hp : p ∈ V x) => hp.1)
    exact ((sphere_coe_smooth.comp hF).comp_contMDiffOn
      (hR.prodMk contMDiff_snd.contMDiffOn)).sub
      ((sphere_coe_smooth.comp hF).comp_contMDiffOn
        (hR.prodMk contMDiffOn_const))
  refine ⟨fun p => ∑ᶠ x, ρ x p • g x p,
    hρ.contMDiff_finsum_smul (fun x => (Uopen x).prod isOpen_univ) hg, ?_, ?_, ?_⟩
  · intro y
    simp [g]
  · intro p hp
    have hzero : ∀ i, ρ i p = 0 := by
      intro i
      by_contra hn
      exact hp (UA i ((hρ i (subset_tsupport _ hn)).1))
    simp [hzero]
  · intro x t
    change (∑ᶠ i, ρ i (k x, t) • g i (k x, t)) = _
    have hg' : ∀ i, ρ i (k x, t) • g i (k x, t) =
        ρ i (k x, t) • ((F (x, t) : E) - (F (x, s) : E)) := by
      intro i
      by_cases hn : ρ i (k x, t) = 0
      · simp [hn]
      · dsimp only [g]
        rw [hleft i x ((hρ i (subset_tsupport _ hn)).1)]
    simp_rw [hg', ← finsum_smul, ρ.sum_eq_one (show (↑(k x), t) ∈ K from
      ⟨mem_range_self _, mem_univ _⟩), one_smul]

private theorem interval_val_smooth :
    ContMDiff Iₜ 𝓘(ℝ) ∞ (Subtype.val : Interval → ℝ) := by
  intro t
  let d : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  by_cases ht : (t : ℝ) < 1
  · have h : ContMDiffAt Iₜ (𝓡 1) ∞ ((IccLeftChart 0 1).extend Iₜ) t :=
      (IccLeftChart 0 1).contMDiffAt_extend (by
          rw [← Icc_chartedSpaceChartAt_of_le_top (show ((0 : Interval) : ℝ) < 1 by norm_num)]
          exact IsManifold.chart_mem_maximalAtlas _) (show t ∈ (IccLeftChart 0 1).source from ht)
    have he : (fun z : Interval => d ((IccLeftChart 0 1).extend Iₜ z) + 0) = Subtype.val := by
      funext z
      change (z : ℝ) - 0 + 0 = (z : ℝ)
      simp
    rw [← he]
    exact (d.contDiff.contMDiff.contMDiffAt.comp t h).add contMDiffAt_const
  · have ht' : 0 < (t : ℝ) := lt_of_lt_of_le zero_lt_one (le_of_not_gt ht)
    have h : ContMDiffAt Iₜ (𝓡 1) ∞ ((IccRightChart 0 1).extend Iₜ) t :=
      (IccRightChart 0 1).contMDiffAt_extend (by
          rw [← Icc_chartedSpaceChartAt_of_top_le (show (1 : ℝ) ≤ ((1 : Interval) : ℝ) by norm_num)]
          exact IsManifold.chart_mem_maximalAtlas _) (show t ∈ (IccRightChart 0 1).source from ht')
    have he : (fun z : Interval => 1 - d ((IccRightChart 0 1).extend Iₜ z)) = Subtype.val := by
      funext z
      change 1 - (1 - (z : ℝ)) = (z : ℝ)
      ring
    rw [← he]
    exact contMDiffAt_const.sub (d.contDiff.contMDiff.contMDiffAt.comp t h)

private theorem interval_codRestrict_smooth {f : Interval → ℝ}
    (hf : ContMDiff Iₜ 𝓘(ℝ) ∞ f) (hb : ∀ t, f t ∈ Icc (0 : ℝ) 1) :
    ContMDiff Iₜ Iₜ ∞ (fun t => (⟨f t, hb t⟩ : Interval)) := by
  rw [contMDiff_iff_target]
  refine ⟨hf.continuous.subtype_mk _, fun t => ?_⟩
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  by_cases ht : (t : ℝ) < 1
  · have he : (extChartAt Iₜ t ∘ fun z => (⟨f z, hb z⟩ : Interval)) =
        (fun z => f z • v) := by
      funext z
      rw [extChartAt, Icc_chartedSpaceChartAt_of_le_top ht]
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change f z - 0 = f z * v 0
      simp [v]
    rw [he]
    exact (hf.smul contMDiff_const).contMDiffOn
  · have he : (extChartAt Iₜ t ∘ fun z => (⟨f z, hb z⟩ : Interval)) =
        (fun z => (1 - f z) • v) := by
      funext z
      rw [extChartAt, Icc_chartedSpaceChartAt_of_top_le (le_of_not_gt ht)]
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change 1 - f z = (1 - f z) * v 0
      simp [v]
    rw [he]
    exact ((contMDiff_const.sub hf).smul contMDiff_const).contMDiffOn

private def intervalLine (a b u : Interval) : Interval :=
  ⟨(1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ), by
    have hu := u.prop
    have ha := a.prop
    have hb := b.prop
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) ha.1) (mul_nonneg hu.1 hb.1)
    · calc
        _ ≤ (1 - (u : ℝ)) * 1 + (u : ℝ) * 1 := add_le_add
          (mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hu.2))
          (mul_le_mul_of_nonneg_left hb.2 hu.1)
        _ = 1 := by ring⟩

private theorem intervalLine_smooth (a b : Interval) :
    ContMDiff Iₜ Iₜ ∞ (intervalLine a b) :=
  interval_codRestrict_smooth
    (((contMDiff_const.sub interval_val_smooth).mul contMDiff_const).add
      (interval_val_smooth.mul contMDiff_const)) (fun u => (intervalLine a b u).prop)

private theorem intervalLine_zero (a b : Interval) : intervalLine a b 0 = a := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * (a : ℝ) + 0 * (b : ℝ) = (a : ℝ)
  ring

private theorem intervalLine_one (a b : Interval) : intervalLine a b 1 = b := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * (a : ℝ) + 1 * (b : ℝ) = (b : ℝ)
  ring

private theorem intervalLine_mem_ball {s t : Interval} {ε : ℝ}
    (ht : t ∈ Metric.ball s ε) (u : Interval) : intervalLine s t u ∈ Metric.ball s ε := by
  have he : (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) - (s : ℝ) =
      (u : ℝ) * ((t : ℝ) - (s : ℝ)) := by ring
  change dist (↑t : ℝ) ↑s < ε at ht
  change dist (↑(intervalLine s t u) : ℝ) ↑s < ε
  rw [Real.dist_eq] at ht ⊢
  change |(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) - (s : ℝ)| < ε
  rw [he, abs_mul, abs_of_nonneg u.prop.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) u.prop.2).trans_lt ht

private theorem intervalLine_reverse (s t u : Interval) :
    intervalLine t s u = intervalLine s t (unitInterval.symm u) := by
  apply Subtype.ext
  change (1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (s : ℝ) =
    (1 - (1 - (u : ℝ))) * (s : ℝ) + (1 - (u : ℝ)) * (t : ℝ)
  ring

private theorem small_perturbation (f : E → E) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ y, ‖fderiv ℝ f y - ContinuousLinearMap.id ℝ E‖ < 1/2) :
    ∃ e : E ≃ E, (∀ y, e y = f y) ∧ ContDiff ℝ ∞ e.symm := by
  let L := ContinuousLinearEquiv.refl ℝ E
  have hdiff : ∀ y, DifferentiableAt ℝ f y :=
    fun y => (hf.differentiable (by simp)).differentiableAt
  have hApprox : ApproximatesLinearOn f (L : E →L[ℝ] E) univ (1/2) := by
    intro x hx y hy
    apply Convex.norm_image_sub_le_of_norm_fderiv_le'
      (fun x _ => hdiff x) (fun x _ => (hb x).le) convex_univ hy hx
  have hc : Subsingleton E ∨ (1/2 : NNReal) < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    change (1/2 : NNReal) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id, inv_one]
    norm_num
  have hinj : Injective f := by simpa only [injOn_univ] using hApprox.injOn hc
  let e := Equiv.ofBijective f ⟨hinj, hApprox.surjective hc⟩
  refine ⟨e, fun _ => rfl, ?_⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  change ContDiffAt ℝ ∞ (⇑e.symm) (f x)
  have hClose : ‖(1 : E →L[ℝ] E) - fderiv ℝ f x‖ < 1 := by
    rw [norm_sub_rev]
    exact (hb x).trans (by norm_num)
  let u := Units.oneSub (1 - fderiv ℝ f x) hClose
  let A := ContinuousLinearEquiv.ofUnit u
  have hA : (A : E →L[ℝ] E) = fderiv ℝ f x := by
    change (u : E →L[ℝ] E) = _
    simp [u, Units.val_oneSub]
  have hder : HasFDerivAt f (A : E →L[ℝ] E) x := by rw [hA]; exact (hdiff x).hasFDerivAt
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt
  have hS := hfx.hasStrictFDerivAt' hder (by simp)
  apply (hfx.to_localInverse hder (by simp)).congr_of_eventuallyEq
  filter_upwards [hS.eventually_right_inverse] with z hz
  apply hinj
  exact (e.apply_symm_apply z).trans hz.symm

private theorem spatial_derivative_continuous {G : E × Interval → E} {p : E × Interval}
    (hG : ContMDiffAt (Iₑ.prod Iₜ) Iₑ ∞ G p) :
    ContinuousAt (fun z : E × Interval => fderiv ℝ (fun x => G (x, z.2)) z.1) p := by
  have hh : ContMDiff ((Iₑ.prod Iₜ).prod Iₑ) (Iₑ.prod Iₜ) ∞
      (fun z : (E × Interval) × E => (z.2, z.1.2)) :=
    contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
  have hg := hG.comp (p, p.1) (hh (p, p.1))
  have hfst : ContMDiffAt (Iₑ.prod Iₜ) Iₑ 0 (Prod.fst : E × Interval → E) p :=
    contMDiffAt_fst
  have h := ContMDiffAt.mfderiv («I» := Iₑ) (I' := Iₑ)
    (fun (z : E × Interval) (x : E) => G (x, z.2)) Prod.fst hg hfst (by simp)
  simpa only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] using h.continuousAt

private theorem scale_norm_self (y : E) : (‖y‖ / ‖y‖) • y = y := by
  by_cases h : y = 0
  · simp [h]
  · rw [div_self (norm_ne_zero_iff.mpr h), one_smul]

private theorem normalized_family (u : E × Interval → E)
    (hu : ContMDiff (Iₑ.prod Iₜ) Iₑ ∞ u) (s : Interval)
    (hu₀ : ∀ y, u (y, s) = 0)
    (huS : ∀ p, p.1 ∉ Metric.ball (0 : E) 2 \ Metric.closedBall 0 (1/2) → u p = 0) :
    let q : E × Interval → E := fun p => p.1 + u p
    let G : E × Interval → E := fun p => (‖p.1‖ / ‖q p‖) • q p
    ∀ᶠ t in 𝓝 s,
      (∀ y, ContMDiffAt (Iₑ.prod Iₜ) Iₑ ∞ G (y, t)) ∧
      (∀ y, ‖G (y, t)‖ = ‖y‖) ∧
      (∃ e : E ≃ E, (∀ y, e y = G (y, t)) ∧ ContDiff ℝ ∞ e.symm) := by
  dsimp only
  let q : E × Interval → E := fun p => p.1 + u p
  let G : E × Interval → E := fun p => (‖p.1‖ / ‖q p‖) • q p
  change ∀ᶠ t in 𝓝 s,
    (∀ y, ContMDiffAt (Iₑ.prod Iₜ) Iₑ ∞ G (y, t)) ∧
      (∀ y, ‖G (y, t)‖ = ‖y‖) ∧
      (∃ e : E ≃ E, (∀ y, e y = G (y, t)) ∧ ContDiff ℝ ∞ e.symm)
  have hq : ContMDiff (Iₑ.prod Iₜ) Iₑ ∞ q := contMDiff_fst.add hu
  have hU (p : E × Interval) (hp : p.1 ∉ Metric.ball (0 : E) 2 \ Metric.closedBall 0 (1/2)) :
      q p = p.1 := by simp [q, huS p hp]
  let V₀ : Set (E × Interval) := Prod.fst ⁻¹' Metric.ball (0 : E) (1/2)
  let V₁ : Set (E × Interval) :=
    (Prod.fst ⁻¹' ({0}ᶜ : Set E)) ∩ (q ⁻¹' ({0}ᶜ : Set E))
  let V := V₀ ∪ V₁
  have hV₀ : IsOpen V₀ := Metric.isOpen_ball.preimage continuous_fst
  have hV₁ : IsOpen V₁ := (isOpen_compl_singleton.preimage continuous_fst).inter
    (isOpen_compl_singleton.preimage hq.continuous)
  have hV : IsOpen V := hV₀.union hV₁
  have hq0 (p : E × Interval) (hp : p ∈ V₀) : q p = p.1 :=
    hU p (fun h => h.2 (Metric.ball_subset_closedBall hp))
  have hBase : (fun y : E => G (y, s)) = id := by
    funext y
    simpa [G, q, hu₀, scale_norm_self]
  have hBaseV (y : E) : (y, s) ∈ V := by
    by_cases hy : y = 0
    · left
      change y ∈ Metric.ball 0 (1/2)
      simp [hy]
    · right
      exact ⟨hy, by simpa [q, hu₀] using hy⟩
  have hSmooth (p : E × Interval) (hp : p ∈ V) :
      ContMDiffAt (Iₑ.prod Iₜ) Iₑ ∞ G p := by
    rcases hp with hp | ⟨hp, hpq⟩
    · apply contMDiffAt_fst.congr_of_eventuallyEq
      filter_upwards [hV₀.mem_nhds hp] with z hz
      simp [G, hq0 z hz, scale_norm_self]
    · have hn₁ : ContMDiffAt Iₑ 𝓘(ℝ) ∞ (fun z : E => ‖z‖) p.1 :=
        (contDiffAt_norm ℝ hp).contMDiffAt
      have hn₂ : ContMDiffAt Iₑ 𝓘(ℝ) ∞ (fun z : E => ‖z‖) (q p) :=
        (contDiffAt_norm ℝ hpq).contMDiffAt
      exact ((hn₁.comp p contMDiffAt_fst).div₀ (hn₂.comp p (hq p))
        (norm_ne_zero_iff.mpr hpq)).smul (hq p)
  have hNorm (p : E × Interval) (hp : p ∈ V) : ‖G p‖ = ‖p.1‖ := by
    rcases hp with hp | ⟨_, hn⟩
    · simp [G, hq0 p hp, scale_norm_self]
    · rw [show G p = (‖p.1‖ / ‖q p‖) • q p from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  -- Compactness gives a common time neighborhood for points in the closed ball.
  let K := Metric.closedBall (0 : E) 2
  have hTube := (isCompact_closedBall (0 : E) 2).eventually_forall_of_forall_eventually
    (P := fun t y => (y, t) ∈ V ∧
      ‖fderiv ℝ (fun z : E => G (z, t)) y - ContinuousLinearMap.id ℝ E‖ < 1/2)
    (x₀ := s) (fun y _ => by
      have ha := spatial_derivative_continuous (hSmooth (y, s) (hBaseV y))
      have hb := (ha.sub (continuousAt_const (y := ContinuousLinearMap.id ℝ E))).norm
      have hc : ‖fderiv ℝ (fun z : E => G (z, s)) y - ContinuousLinearMap.id ℝ E‖ < 1/2 := by
        rw [hBase, fderiv_id]
        norm_num
      have hn : ∀ᶠ p : E × Interval in 𝓝 (y, s), p ∈ V := hV.mem_nhds (hBaseV y)
      have hp : ContinuousAt (Prod.swap : Interval × E → E × Interval) (s, y) :=
        continuous_swap.continuousAt
      exact (hp.eventually (hn.and (hb.eventually_lt continuousAt_const hc))))
  filter_upwards [hTube] with t ht
  have hGood : ∀ y : E, (y, t) ∈ V ∧
      ‖fderiv ℝ (fun z : E => G (z, t)) y - ContinuousLinearMap.id ℝ E‖ < 1/2 := by
    intro y
    by_cases hy : y ∈ K
    · exact ht y hy
    · have he : y ∈ (Metric.closedBall (0 : E) 2)ᶜ := hy
      have hzero (z : E) (hz : z ∈ (Metric.closedBall (0 : E) 2)ᶜ) : q (z, t) = z :=
        hU (z, t) (fun h => hz (Metric.ball_subset_closedBall h.1))
      have hEq : (fun z : E => G (z, t)) =ᶠ[𝓝 y] id := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds he] with z hz
        simp [G, hzero z hz, scale_norm_self]
      refine ⟨Or.inr ⟨?_, ?_⟩, ?_⟩
      · intro hm
        change y = 0 at hm
        exact he (by simp [hm])
      · change q (y, t) ≠ 0
        rw [hzero y he]
        intro hm
        exact he (by simp [hm])
      · rw [hEq.fderiv_eq, fderiv_id]
        norm_num
  refine ⟨fun y => hSmooth (y, t) (hGood y).1, fun y => hNorm (y, t) (hGood y).1, ?_⟩
  apply small_perturbation (fun y => G (y, t)) ?_ (fun y => (hGood y).2)
  rw [contDiff_iff_contDiffAt]
  intro y
  exact ((hSmooth (y, t) (hGood y).1).comp y
    (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt

private theorem restrict_sphere_equiv (e : E ≃ E) (hn : ∀ y, ‖e y‖ = ‖y‖)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm) :
    ∃ d : Sphere 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere 3, ∀ y : Sphere 3, (d y : E) = e (y : E) := by
  have hh (y : E) : y ∈ Sphere 3 ↔ e y ∈ Sphere 3 := by
    simp [Sphere, Metric.mem_sphere, dist_zero_right, hn y]
  let d := e.subtypeEquiv hh
  have h1 := (he.contMDiff.comp sphere_coe_smooth).codRestrict_sphere
    (n := 3) (fun y : Sphere 3 => (hh y).mp y.prop)
  have h2 := (hi.contMDiff.comp sphere_coe_smooth).codRestrict_sphere
    (n := 3) (fun y : Sphere 3 => (hh (e.symm y)).mpr (by simpa using y.prop))
  exact ⟨⟨d, h1, h2⟩, fun y => rfl⟩

private theorem smooth_slice {G : E × Interval → E} {t : Interval}
    (hs : ∀ y, ContMDiffAt (Iₑ.prod Iₜ) Iₑ ∞ G (y, t)) :
    ContDiff ℝ ∞ (fun y : E => G (y, t)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  exact ((hs y).comp y (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt

private theorem ambient_of_segment (G : E × Interval → E)
    (kₐ kᵦ : Sphere 1 → Sphere 3) (a b : Interval)
    (ht : ∀ u : Interval, let t := intervalLine a b u
      (∀ y, ContMDiffAt (Iₑ.prod Iₜ) Iₑ ∞ G (y, t)) ∧
      (∀ y, ‖G (y, t)‖ = ‖y‖) ∧
      ∃ e : E ≃ E, (∀ y, e y = G (y, t)) ∧ ContDiff ℝ ∞ e.symm)
    (k : Sphere 1 → E)
    (ha : ∀ x, G (k x, a) = (kₐ x : E))
    (hb : ∀ x, G (k x, b) = (kᵦ x : E)) :
    AmbientlyIsotopic kₐ kᵦ := by
  have haGood := ht 0
  dsimp only at haGood
  rw [intervalLine_zero] at haGood
  obtain ⟨hSa, hNa, e, he, hsInv⟩ := haGood
  have hs : ContDiff ℝ ∞ e := by
    rw [show (e : E → E) = (fun y => G (y, a)) from funext he]
    exact smooth_slice hSa
  have eInvNorm (y : E) : ‖e.symm y‖ = ‖y‖ := by
    calc
      ‖e.symm y‖ = ‖G (e.symm y, a)‖ := (hNa _).symm
      _ = ‖y‖ := by rw [← he, e.apply_symm_apply]
  -- Precompose with the inverse of the first slice to start at the identity.
  let P : Sphere 3 × Interval → E × Interval := fun p =>
    (e.symm (p.1 : E), intervalLine a b p.2)
  have hP : ContMDiff ((𝓡 3).prod Iₜ) (Iₑ.prod Iₜ) ∞ P :=
    (hsInv.contMDiff.comp sphere_coe_smooth).prodMap (intervalLine_smooth a b)
  have hH : ContMDiff ((𝓡 3).prod Iₜ) Iₑ ∞ (G ∘ P) :=
    fun p => ((ht p.2).1 _).comp p (hP p)
  have hmem (p : Sphere 3 × Interval) : (G ∘ P) p ∈ Sphere 3 := by
    change dist (G (e.symm (p.1 : E), intervalLine a b p.2)) 0 = 1
    rw [dist_zero_right, (ht p.2).2.1, eInvNorm, sphere_norm]
  refine ⟨Set.codRestrict _ _ hmem, hH.codRestrict_sphere (n := 3) hmem, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨hsu, hn, f, hf, hfi⟩ := ht u
    have hff : (f : E → E) = fun y => G (y, intervalLine a b u) := funext hf
    have hC : ContDiff ℝ ∞ (e.symm.trans f : E → E) := by
      change ContDiff ℝ ∞ (f ∘ e.symm)
      rw [hff]
      exact (smooth_slice hsu).comp hsInv
    have hI : ContDiff ℝ ∞ ((e.symm.trans f).symm : E → E) := by
      change ContDiff ℝ ∞ (e ∘ f.symm)
      exact hs.comp hfi
    have hp (y : E) : ‖(e.symm.trans f) y‖ = ‖y‖ := by
      change ‖f (e.symm y)‖ = ‖y‖
      rw [hf, hn, eInvNorm]
    obtain ⟨d, hd⟩ := restrict_sphere_equiv _ hp hC hI
    exact ⟨d, fun y => Subtype.ext ((hd y).trans (hf _))⟩
  · intro y
    apply Subtype.ext
    change G (e.symm ↑y, intervalLine a b 0) = ↑y
    rw [intervalLine_zero, ← he, e.apply_symm_apply]
  · intro x
    apply Subtype.ext
    change G (e.symm ↑(kₐ x), intervalLine a b 1) = ↑(kᵦ x)
    rw [intervalLine_one, ← ha x, ← he, e.symm_apply_apply, hb]

private theorem local_reachability (F : Sphere 1 × Interval → Sphere 3)
    (hF : ContMDiff ((𝓡 1).prod Iₜ) (𝓡 3) ∞ F)
    (hK : ∀ s : Interval, SmoothKnot fun x => F (x, s)) (s : Interval) :
    ∀ᶠ t in 𝓝 s,
      AmbientlyIsotopic (fun x => F (x, s)) (fun x => F (x, t)) ∧
      AmbientlyIsotopic (fun x => F (x, t)) (fun x => F (x, s)) := by
  obtain ⟨u, hu, hu₀, hus, htu⟩ := extend_displacement F hF s (hK s)
  let q : E × Interval → E := fun p => p.1 + u p
  let G : E × Interval → E := fun p => (‖p.1‖ / ‖q p‖) • q p
  let k : Sphere 1 → E := fun x => ↑(F (x, s))
  have hTrack (x : Sphere 1) (t : Interval) : G (k x, t) = (F (x, t) : E) := by
    have hq : q (k x, t) = (F (x, t) : E) := by
      change (F (x, s) : E) + u (↑(F (x, s)), t) = _
      rw [htu]
      abel
    change (‖(F (x, s) : E)‖ / ‖q (k x, t)‖) • q (k x, t) = _
    rw [hq, sphere_norm, sphere_norm, div_one, one_smul]
  have hGood := normalized_family u hu s hu₀ hus
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hGood
  filter_upwards [Metric.ball_mem_nhds s hε] with t ht
  exact ⟨ambient_of_segment G _ _ s t
      (fun v => hball (intervalLine_mem_ball ht v)) k (fun x => hTrack x s) (fun x => hTrack x t),
    ambient_of_segment G _ _ t s
      (fun v => hball (by rw [intervalLine_reverse]; exact intervalLine_mem_ball ht _))
      k (fun x => hTrack x t) (fun x => hTrack x s)⟩

private theorem knot_postcompose {k : Sphere 1 → Sphere 3} (hk : SmoothKnot k)
    (e : Sphere 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere 3) : SmoothKnot (e ∘ k) := by
  refine ⟨?_, e.toHomeomorph.isEmbedding.comp hk.isEmbedding⟩
  obtain ⟨F, ng, ns, hi⟩ := hk.isImmersion
  letI := ng
  letI := ns
  refine ⟨F, ng, ns, fun x => ?_⟩
  let h := hi x
  let c := e.symm.toHomeomorph.transOpenPartialHomeomorph h.codChart
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (Sphere 3) := by
    apply c.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        e.symm.contMDiff.contMDiffOn (fun _ hy => hy)
    · exact e.contMDiff.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv h.domChart c
    h.mem_domChart_source ?_ h.domChart_mem_maximalAtlas hc ?_ ?_
  · change e.symm (e (k x)) ∈ h.codChart.source
    rw [e.symm_apply_apply]
    exact h.mem_codChart_source
  · intro y hy
    change e.symm (e (k y)) ∈ h.codChart.source
    rw [e.symm_apply_apply]
    exact h.source_subset_preimage_source hy
  · intro z hz
    change (𝓡 3) (h.codChart (e.symm (e (k ((h.domChart.extend (𝓡 1)).symm z))))) =
      h.equiv (z, 0)
    rw [e.symm_apply_apply]
    exact h.writtenInCharts hz

private theorem ambient_to_smooth {k₀ k₁ : Sphere 1 → Sphere 3} (hk : SmoothKnot k₀)
    (h : AmbientlyIsotopic k₀ k₁) : SmoothlyIsotopic k₀ k₁ := by
  obtain ⟨H, hH, hD, h₀, h₁⟩ := h
  refine ⟨fun p => H (k₀ p.1, p.2), hH.comp (hk.contMDiff.prodMap contMDiff_id), ?_,
    fun x => h₀ (k₀ x), h₁⟩
  intro t
  obtain ⟨e, he⟩ := hD t
  rw [show (fun x => H (k₀ x, t)) = (e ∘ k₀) from funext (fun x => (he (k₀ x)).symm)]
  exact knot_postcompose hk e

private theorem ambient_refl (k : Sphere 1 → Sphere 3) : AmbientlyIsotopic k k := by
  exact ⟨Prod.fst, contMDiff_fst, fun _ => ⟨Diffeomorph.refl _ _ _, fun _ => rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem ambient_trans {k₀ k₁ k₂ : Sphere 1 → Sphere 3}
    (h : AmbientlyIsotopic k₀ k₁) (h₂ : AmbientlyIsotopic k₁ k₂) :
    AmbientlyIsotopic k₀ k₂ := by
  obtain ⟨H, hH, hD, h₀, h₁⟩ := h
  obtain ⟨G, hG, hE, g₀, g₁⟩ := h₂
  refine ⟨fun p => G (H p, p.2), hG.comp (hH.prodMk contMDiff_snd), ?_, ?_, ?_⟩
  · intro t
    obtain ⟨e, he⟩ := hD t
    obtain ⟨f, hf⟩ := hE t
    exact ⟨e.trans f, fun y => by simp [Diffeomorph.coe_trans, he, hf]⟩
  · intro y
    change G (H (y, 0), 0) = y
    rw [h₀, g₀]
  · intro x
    change G (H (k₀ x, 1), 1) = k₂ x
    rw [h₁, g₁]

theorem oma_root_main_mo_37942 : type_of% @OMA.S_mo_37942.main := by
  intro k₀ k₁ hk₀ hk₁
  refine ⟨?_, ambient_to_smooth hk₀⟩
  rintro ⟨F, hF, hK, h₀, h₁⟩
  let K : Interval → Sphere 1 → Sphere 3 := fun t x => F (x, t)
  let A : Set Interval := { t | AmbientlyIsotopic (K 0) (K t) }
  -- Local extensions in both directions make the set of reachable times clopen.
  have hA : IsClopen A := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs => ?_),
      isOpen_iff_mem_nhds.mpr fun s hs => ?_⟩
    · filter_upwards [local_reachability F hF hK s] with t ht
      exact fun h => hs (ambient_trans h ht.2)
    · filter_upwards [local_reachability F hF hK s] with t ht
      exact ambient_trans hs ht.1
  have hUniv := hA.eq_univ ⟨0, ambient_refl (K 0)⟩
  have hLast : AmbientlyIsotopic (K 0) (K 1) :=
    show (1 : Interval) ∈ A by rw [hUniv]; trivial
  rwa [show K 0 = k₀ from funext h₀, show K 1 = k₁ from funext h₁] at hLast

end

theorem OMA.solution : OMA.R_mo_37942_R1.H1 := by
  intro k F θ hθ hθ0 hF
  -- The rotation by `s` in the coordinate plane (0, 2), as a continuous linear map of `E`.
  let e0 : E := EuclideanSpace.single 0 1
  let e1 : E := EuclideanSpace.single 1 1
  let e2 : E := EuclideanSpace.single 2 1
  let e3 : E := EuclideanSpace.single 3 1
  let P0 : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P1 : E →L[ℝ] ℝ := EuclideanSpace.proj 1
  let P2 : E →L[ℝ] ℝ := EuclideanSpace.proj 2
  let P3 : E →L[ℝ] ℝ := EuclideanSpace.proj 3
  let A : E →L[ℝ] E := P0.smulRight e0 + P2.smulRight e2
  let B : E →L[ℝ] E := (-P2).smulRight e0 + P0.smulRight e2
  let C : E →L[ℝ] E := P1.smulRight e1 + P3.smulRight e3
  let R : ℝ → E →L[ℝ] E := fun s => Real.cos s • A + Real.sin s • B + C
  have hR (s : ℝ) (v : E) : R s v = WithLp.toLp 2 ![Real.cos s * v 0 - Real.sin s * v 2,
      v 1, Real.sin s * v 0 + Real.cos s * v 2, v 3] := by
    ext i
    fin_cases i <;> simp [R, A, B, C, P0, P1, P2, P3, e0, e1, e2, e3] <;> ring
  have hRn (s : ℝ) (v : E) : ‖R s v‖ = ‖v‖ := by
    rw [hR, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_four]
    linear_combination (v 0 ^ 2 + v 2 ^ 2) * Real.cos_sq_add_sin_sq s
  have hRinv (s : ℝ) (v : E) : R (-s) (R s v) = v := by
    rw [hR, hR]
    ext i
    fin_cases i <;> simp <;>
      first
      | linear_combination v 0 * Real.cos_sq_add_sin_sq s
      | linear_combination v 2 * Real.cos_sq_add_sin_sq s
  have hR0 (v : E) : R 0 v = v := by
    rw [hR]
    ext i
    fin_cases i <;> simp
  -- Joint smoothness of the rotated sphere family.
  have hv : ContMDiff ((𝓡 3).prod Iₜ) Iₑ ∞ (fun p : Sphere 3 × Interval => (p.1 : E)) :=
    sphere_coe_smooth.comp contMDiff_fst
  have hcos : ContMDiff ((𝓡 3).prod Iₜ) 𝓘(ℝ) ∞
      (fun p : Sphere 3 × Interval => Real.cos (θ p.2)) :=
    Real.contDiff_cos.contMDiff.comp (hθ.comp contMDiff_snd)
  have hsin : ContMDiff ((𝓡 3).prod Iₜ) 𝓘(ℝ) ∞
      (fun p : Sphere 3 × Interval => Real.sin (θ p.2)) :=
    Real.contDiff_sin.contMDiff.comp (hθ.comp contMDiff_snd)
  have hfun : (fun p : Sphere 3 × Interval => R (θ p.2) (p.1 : E)) =
      (fun p : Sphere 3 × Interval => (Real.cos (θ p.2) • A (p.1 : E) +
        Real.sin (θ p.2) • B (p.1 : E)) + C (p.1 : E)) := by
    funext p
    first
    | rfl
    | simp [R]
  have hG : ContMDiff ((𝓡 3).prod Iₜ) Iₑ ∞
      (fun p : Sphere 3 × Interval => R (θ p.2) (p.1 : E)) := by
    rw [hfun]
    exact ((hcos.smul (A.contDiff.contMDiff.comp hv)).add
      (hsin.smul (B.contDiff.contMDiff.comp hv))).add (C.contDiff.contMDiff.comp hv)
  have hmem (p : Sphere 3 × Interval) : R (θ p.2) (p.1 : E) ∈ Sphere 3 := by
    change dist (R (θ p.2) (p.1 : E)) 0 = 1
    rw [dist_zero_right, hRn, sphere_norm]
  refine ⟨Set.codRestrict _ _ hmem, hG.codRestrict_sphere (n := 3) hmem, ?_, ?_, ?_⟩
  · -- Each time slice is the restriction of a linear isometry with smooth inverse.
    intro t
    let e : E ≃ E :=
      { toFun := fun v => R (θ t) v
        invFun := fun v => R (-θ t) v
        left_inv := fun v => hRinv (θ t) v
        right_inv := fun v => by
          have h := hRinv (-θ t) v
          rwa [neg_neg] at h }
    have he : ContDiff ℝ ∞ (e : E → E) := by
      first
      | exact (R (θ t)).contDiff
      | (change ContDiff ℝ ∞ (fun v => R (θ t) v); exact (R (θ t)).contDiff)
    have hi : ContDiff ℝ ∞ (e.symm : E → E) := by
      first
      | exact (R (-θ t)).contDiff
      | (change ContDiff ℝ ∞ (fun v => R (-θ t) v); exact (R (-θ t)).contDiff)
    obtain ⟨d, hd⟩ := restrict_sphere_equiv e (fun y => hRn (θ t) y) he hi
    exact ⟨d, fun y => Subtype.ext (hd y)⟩
  · intro y
    apply Subtype.ext
    change R (θ 0) y.1 = y.1
    rw [hθ0, hR0]
  · intro x t
    apply Subtype.ext
    change R (θ t) (k x).1 = (F (x, t)).1
    have h := hF x t
    dsimp only at h
    rw [hR, h]
