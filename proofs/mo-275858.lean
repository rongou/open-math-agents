import OMAStatements.S_mo_275858

/- Crux: for every finite-dimensional real normed space E, every Hausdorff
   second-countable smooth E-manifold M, every p : M, U : Opens M and x : E,
   if U lies in the source of chartAt E p and ChartDomain p U is convex and
   contains x, then for every K : PresheafComplexes M, evaluation at U of
   (tensorLeft K).map (augmentation (E := E) (M := M)) is a quasi-isomorphism. -/

open Set MeasureTheory Filter ContinuousAlternatingMap TopologicalSpace
open OMA.S_mo_275858
open scoped ContDiff Interval Topology Manifold

namespace OMA
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem interval_integral_hasFDerivAt {D : Set (ℝ × E)} (hD : IsOpen D)
    {f : ℝ × E → V} {g : ℝ × E → E →L[ℝ] V} {x : E}
    (hx : Icc (0 : ℝ) 1 ×ˢ {x} ⊆ D)
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (hd : ∀ z ∈ D, HasFDerivAt (fun y => f (z.1, y)) (g z) z.2) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (t, y))
      (∫ t in (0 : ℝ)..1, g (t, x)) x := by
  obtain ⟨U, W, hU, hW, hIU, hxW, hUW⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hD hx
  have hxW' : x ∈ W := hxW (mem_singleton x)
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW x hxW'
  have hsmall : Metric.closedBall x (r / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrW
  have hprod : Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x (r / 2) ⊆ D :=
    (Set.prod_mono hIU hsmall).trans hUW
  have hxr : x ∈ Metric.closedBall x (r / 2) := Metric.mem_closedBall_self (by positivity)
  have hslice {B : Type u} [TopologicalSpace B] {p : ℝ × E → B}
      (hp : ContinuousOn p D) {y : E} (hy : y ∈ Metric.closedBall x (r / 2)) :
      ContinuousOn (fun t => p (t, y)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hp.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hprod ⟨ht, hy⟩)
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x (r / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall x (r / 2))
  obtain ⟨z, hz, hmax⟩ := hcompact.exists_isMaxOn
    ⟨(0, x), left_mem_Icc.mpr zero_le_one, hxr⟩ (hg.mono hprod).norm
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (s := Metric.closedBall x (r / 2)) (bound := fun _ => ‖g z‖)
    (Metric.closedBall_mem_nhds x (by positivity))
  · filter_upwards [Metric.closedBall_mem_nhds x (by positivity : 0 < r / 2)] with y hy
    exact ((hslice hf hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hslice hf hxr).intervalIntegrable
  · exact ((hslice hg hxr).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards with t ht y hy
    rw [uIoc_of_le zero_le_one] at ht
    exact hmax ⟨⟨ht.1.le, ht.2⟩, hy⟩
  · exact intervalIntegrable_const
  · filter_upwards with t ht y hy
    rw [uIoc_of_le zero_le_one] at ht
    exact hd (t, y) (hprod ⟨⟨ht.1.le, ht.2⟩, hy⟩)

private noncomputable def spatialFDeriv (f : ℝ × E → V) (z : ℝ × E) : E →L[ℝ] V :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)

private theorem hasFDerivAt_slice {f : ℝ × E → V} {z : ℝ × E}
    (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt (fun y => f (z.1, y)) (spatialFDeriv f z) z.2 := by
  have h : HasFDerivAt (fun y : E => (z.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) z.2 := by
    simpa using ((ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt (x := z.2)).const_add (z.1, 0)
  exact hf.hasFDerivAt.comp z.2 h

private theorem smooth_spatialFDeriv {D : Set (ℝ × E)} (hD : IsOpen D)
    {f : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (spatialFDeriv f) D :=
  ((ContinuousLinearMap.compL ℝ E (ℝ × E) V).flip
    (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hD (by simp))

private theorem hasFDerivAt_integrate_smooth {D : Set (ℝ × E)} (hD : IsOpen D)
    {f : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f D) {x : E}
    (hx : Icc (0 : ℝ) 1 ×ˢ {x} ⊆ D) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (t, y))
      (∫ t in (0 : ℝ)..1, spatialFDeriv f (t, x)) x :=
  interval_integral_hasFDerivAt hD hx hf.continuousOn
    (smooth_spatialFDeriv hD hf).continuousOn
    (fun z hz => hasFDerivAt_slice
      ((hf.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)))

private theorem smooth_integral_nat {D : Set (ℝ × E)} {s : Set E} (hD : IsOpen D)
    (hs : IsOpen s) (hDs : Icc (0 : ℝ) 1 ×ˢ s ⊆ D) (n : ℕ) :
    ∀ {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      {f : ℝ × E → B}, ContDiffOn ℝ ∞ f D →
        ContDiffOn ℝ (n : ℕ∞ω) (fun x => ∫ t in (0 : ℝ)..1, f (t, x)) s := by
  induction n with
  | zero =>
    intro B _ _ _ f hf
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_integrate_smooth hD hf
      ((Set.prod_mono_right (singleton_subset_iff.mpr hx)).trans hDs)).continuousAt.continuousWithinAt
  | succ n ih =>
    intro B _ _ _ f hf
    have hd (x : E) (hx : x ∈ s) := hasFDerivAt_integrate_smooth hD hf
      ((Set.prod_mono_right (singleton_subset_iff.mpr hx)).trans hDs)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (smooth_spatialFDeriv hD hf)).congr (fun x hx => (hd x hx).fderiv)

private theorem smooth_integral {D : Set (ℝ × E)} {s : Set E} (hD : IsOpen D)
    (hs : IsOpen s) (hDs : Icc (0 : ℝ) 1 ×ˢ s ⊆ D)
    {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {f : ℝ × E → B} (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f (t, x)) s :=
  contDiffOn_infty.mpr (fun n => smooth_integral_nat hD hs hDs n hf)

private abbrev RealForm (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E [⋀^Fin k]→L[ℝ] ℝ

private def spaceDirection : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E

private noncomputable def insertTime (k : ℕ) :
    RealForm (ℝ × E) (k + 1) →L[ℝ] RealForm E k :=
  (compContinuousLinearMapCLM spaceDirection).comp
    ((ContinuousLinearMap.apply ℝ (RealForm (ℝ × E) k) (1, 0)).comp
      curryLeftLI.toContinuousLinearMap)

private noncomputable def restrictSpace (k : ℕ) :
    RealForm (ℝ × E) k →L[ℝ] RealForm E k :=
  compContinuousLinearMapCLM spaceDirection

private theorem removeNth_cons_succ {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 1) → α)
    (i : Fin (n + 1)) :
    i.succ.removeNth (Fin.cons (α := fun _ => α) a v) =
      Fin.cons (α := fun _ => α) a (i.removeNth v) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [Fin.removeNth]
  · simp [Fin.removeNth]

private theorem cylinder_alternatize {k : ℕ}
    (D : (ℝ × E) →L[ℝ] RealForm (ℝ × E) (k + 1))
    (hD : alternatizeUncurryFin D = 0) :
    alternatizeUncurryFin ((insertTime k).comp (D.comp spaceDirection)) =
      restrictSpace (k + 1) (D (1, 0)) := by
  ext v
  let w : Fin (k + 2) → ℝ × E := Fin.cons (1, 0) (fun i => spaceDirection (v i))
  have H := DFunLike.congr_fun hD w
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ] at H
  simp only [w, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero,
    Fin.cons_succ, removeNth_cons_succ, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib] at H
  change _ = (0 : ℝ) at H
  rw [alternatizeUncurryFin_apply]
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact H

private def radialMap (c : E) (z : ℝ × E) : E :=
  c + z.1 • (z.2 - c)

private theorem radialMap_smooth (c : E) : ContDiff ℝ ∞ (radialMap c) :=
  contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))

private theorem radialMap_fderiv (c : E) (z : ℝ × E) :
    fderiv ℝ (radialMap c) z =
      z.1 • ContinuousLinearMap.snd ℝ ℝ E +
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (z.2 - c) :=
  ((hasFDerivAt_fst.smul (hasFDerivAt_snd.sub_const c)).const_add c).fderiv

private theorem radialMap_fderiv_space (c : E) (z : ℝ × E) (v : E) :
    fderiv ℝ (radialMap c) z (spaceDirection v) = z.1 • v := by
  rw [radialMap_fderiv]
  simp [spaceDirection]

private theorem radialMap_fderiv_time (c : E) (z : ℝ × E) :
    fderiv ℝ (radialMap c) z (1, 0) = z.2 - c := by
  rw [radialMap_fderiv]
  simp

private noncomputable def radialPullback {k : ℕ} (c : E) (form : E → RealForm E k)
    (z : ℝ × E) : RealForm (ℝ × E) k :=
  (form (radialMap c z)).compContinuousLinearMap (fderiv ℝ (radialMap c) z)

private theorem radial_insertTime {k : ℕ} (c : E) (form : E → RealForm E (k + 1))
    (z : ℝ × E) :
    insertTime k (radialPullback c form z) =
      z.1 ^ k • (form (radialMap c z)).curryLeft (z.2 - c) := by
  ext v
  change (form (radialMap c z))
      (fun i => fderiv ℝ (radialMap c) z (Fin.cons (α := fun _ => ℝ × E) (1, 0) (fun j => spaceDirection (v j)) i)) =
    z.1 ^ k • (form (radialMap c z)).curryLeft (z.2 - c) v
  have h :
      (fun i => fderiv ℝ (radialMap c) z (Fin.cons (α := fun _ => ℝ × E) (1, 0) (fun j => spaceDirection (v j)) i)) =
        Fin.cons (α := fun _ => E) (z.2 - c) (fun j => z.1 • v j) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, Fin.cons_zero, radialMap_fderiv_time]
    · rw [Fin.cons_succ, Fin.cons_succ, radialMap_fderiv_space]
  rw [h]
  change (form (radialMap c z)).curryLeft (z.2 - c) (fun j => z.1 • v j) = _
  rw [map_smul_univ]
  simp

private theorem radial_restrictSpace {k : ℕ} (c : E) (form : E → RealForm E k)
    (z : ℝ × E) :
    restrictSpace k (radialPullback c form z) = z.1 ^ k • form (radialMap c z) := by
  ext v
  change (form (radialMap c z)) (fun i => fderiv ℝ (radialMap c) z (spaceDirection (v i))) =
    z.1 ^ k • (form (radialMap c z)) v
  simp_rw [radialMap_fderiv_space]
  rw [map_smul_univ]
  simp

private theorem cylinder_hasDerivAt {k : ℕ} {F : (ℝ × E) → RealForm (ℝ × E) (k + 1)}
    {z : ℝ × E} (hF : DifferentiableAt ℝ F z) (hc : extDeriv F z = 0) :
    HasDerivAt (fun t => restrictSpace (k + 1) (F (t, z.2)))
      (alternatizeUncurryFin
        (spatialFDeriv (fun w => insertTime k (F w)) z)) z.1 := by
  have hd : spatialFDeriv (fun w => insertTime k (F w)) z =
      (insertTime k).comp ((fderiv ℝ F z).comp spaceDirection) := by
    unfold spatialFDeriv
    have h := ((insertTime k).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
    change fderiv ℝ (⇑(insertTime k) ∘ F) z ∘L _ = _
    rw [h]
    rfl
  rw [hd, cylinder_alternatize _ hc]
  have ht :
      HasFDerivAt (fun t : ℝ => (t, z.2)) (ContinuousLinearMap.inl ℝ ℝ E) z.1 := by
    simpa using ((ContinuousLinearMap.inl ℝ ℝ E).hasFDerivAt (x := z.1)).const_add (0, z.2)
  exact (((restrictSpace (k + 1)).hasFDerivAt.comp z hF.hasFDerivAt).comp z.1 ht).hasDerivAt

private theorem poincare_on_convex
    {s : Set E} (hs : IsOpen s) (hconv : Convex ℝ s) {c : E} (hc : c ∈ s)
    {k : ℕ} {form : E → RealForm E (k + 1)} (hform : ContDiffOn ℝ ∞ form s)
    (hclosed : ∀ x ∈ s, extDeriv form x = 0) :
    ∃ η : E → RealForm E k, ContDiffOn ℝ ∞ η s ∧ ∀ x ∈ s, extDeriv η x = form x := by
  let D := radialMap c ⁻¹' s
  have hD : IsOpen D := hs.preimage (radialMap_smooth c).continuous
  have hDs : Icc (0 : ℝ) 1 ×ˢ s ⊆ D := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    simpa [D, radialMap, AffineMap.lineMap_apply, add_comm] using hconv.lineMap_mem hc hx ht
  let F := radialPullback c form
  let g := fun z => insertTime k (F z)
  have hg : ContDiffOn ℝ ∞ g D := by
    have h1 : ContDiffOn ℝ ∞ (fun z => form (radialMap c z)) D :=
      hform.comp (radialMap_smooth c).contDiffOn (fun _ hz => hz)
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × E => z.2 - c) D :=
      contDiffOn_snd.sub contDiffOn_const
    have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × E => z.1 ^ k) D := contDiffOn_fst.pow k
    have H := h3.smul ((curryLeftLI.contDiff.comp_contDiffOn h1).clm_apply h2)
    exact H.congr (fun z _ => radial_insertTime c form z)
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, g (t, x), smooth_integral hD hs hDs hg, ?_⟩
  intro x hx
  let L := alternatizeUncurryFinCLM ℝ E ℝ (n := k)
  have hd := hasFDerivAt_integrate_smooth hD hg
    ((Set.prod_mono_right (singleton_subset_iff.mpr hx)).trans hDs)
  have hcont : ContinuousOn (fun t => spatialFDeriv g (t, x)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (smooth_spatialFDeriv hD hg).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => hDs ⟨ht, hx⟩)
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => restrictSpace (k + 1) (F (u, x)))
        (L (spatialFDeriv g (t, x))) t := by
    have hmem : radialMap c (t, x) ∈ s := hDs ⟨ht, hx⟩
    have hw : DifferentiableAt ℝ form (radialMap c (t, x)) :=
      (hform.contDiffAt (hs.mem_nhds hmem)).differentiableAt (by simp)
    have hF : DifferentiableAt ℝ F (t, x) := by
      have hcomp := hw.comp (t, x) ((radialMap_smooth c).differentiable (by simp) _)
      exact hcomp.continuousAlternatingMapCompContinuousLinearMap
          (((radialMap_smooth c).fderiv_right (m := ∞) (by simp)).differentiable (by simp) _)
    have hclosedF : extDeriv F (t, x) = 0 := by
      change extDeriv (fun z => (form (radialMap c z)).compContinuousLinearMap
        (fderiv ℝ (radialMap c) z)) (t, x) = 0
      rw [extDeriv_pullback hw (radialMap_smooth c).contDiffAt (by simpa using (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))),
        hclosed _ hmem]
      rfl
    exact cylinder_hasDerivAt hF hclosedF
  have hradial0 : radialMap c (0, x) = c := by simp [radialMap]
  have hradial1 : radialMap c (1, x) = x := by simp [radialMap, add_comm]
  calc
    extDeriv (fun y => ∫ t in (0 : ℝ)..1, g (t, y)) x =
        L (∫ t in (0 : ℝ)..1, spatialFDeriv g (t, x)) := by
      change L _ = _
      rw [hd.fderiv]
    _ = ∫ t in (0 : ℝ)..1, L (spatialFDeriv g (t, x)) :=
      (L.intervalIntegral_comp_comm hcont.intervalIntegrable).symm
    _ = restrictSpace (k + 1) (F (1, x)) - restrictSpace (k + 1) (F (0, x)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => restrictSpace (k + 1) (F (t, x)))
      · simpa [uIcc_of_le zero_le_one] using htime
      · exact (L.continuous.comp_continuousOn hcont).intervalIntegrable
    _ = form x := by
      change restrictSpace (k + 1) (radialPullback c form (1, x)) -
        restrictSpace (k + 1) (radialPullback c form (0, x)) = _
      rw [radial_restrictSpace, radial_restrictSpace, hradial0, hradial1]
      simp


section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem finiteDimensional_continuousMultilinear [FiniteDimensional ℝ E] (k : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) := by
  let B := Module.finBasis ℝ E
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →ₗ[ℝ]
      ((Fin k → Fin (Module.finrank ℝ E)) → ℝ) :=
    { toFun := fun f v => f (fun i => B (v i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective ev
  intro a b hab
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  exact Module.Basis.ext_multilinear (fun _ => B) (fun v => congrFun hab v)

private theorem contDiffOn_pullback [FiniteDimensional ℝ E]
    {s : Set E} {k : ℕ} {a : E → AlternatingForm E k} {g : E → E →L[ℝ] E}
    (ha : ContDiffOn ℝ ∞ a s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => (a x).compContinuousLinearMap (g x)) s := by
  letI := finiteDimensional_continuousMultilinear (E := E) k
  let J : AlternatingForm E k →ₗᵢ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ :=
    toContinuousMultilinearMapLI
  obtain ⟨P, hP⟩ := J.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr J.injective)
  let Q := LinearMap.toContinuousLinearMap P
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin k => E) (fun _ : Fin k => E) ℝ
  have hC0 : ContDiff ℝ ∞ (fun l : Fin k → (E →L[ℝ] E) => C l) := by
    exact @ContinuousMultilinearMap.contDiff ℝ _
      (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
      _ _ (Fin k) (fun _ => E →L[ℝ] E) _ _ _ C (n := ∞)
  have hC : ContDiffOn ℝ ∞ (fun x => C (fun _ => g x)) s :=
    hC0.comp_contDiffOn (contDiffOn_pi.mpr (fun _ => hg))
  have H := hC.clm_apply (J.contDiff.comp_contDiffOn ha)
  apply (Q.contDiff.comp_contDiffOn H).congr
  intro x _
  change (a x).compContinuousLinearMap (g x) = P (J ((a x).compContinuousLinearMap (g x)))
  exact (LinearMap.congr_fun hP _).symm

private theorem degree_zero_const {s : Set E} (hs : IsOpen s) (hconv : Convex ℝ s)
    {c : E} (hc : c ∈ s) {a : E → AlternatingForm E 0}
    (ha : ContDiffOn ℝ ∞ a s) (hd : ∀ x ∈ s, extDeriv a x = 0) :
    ∃ r : ℝ, ∀ x ∈ s, a x = constOfIsEmptyLIE ℝ E ℝ (Fin 0) r := by
  let C := constOfIsEmptyLIE ℝ E ℝ (Fin 0)
  let f := fun x => C.symm (a x)
  have hf := C.symm.contDiff.comp_contDiffOn ha
  have hdf : EqOn (fderiv ℝ f) 0 s := by
    intro x hx
    have heq : a = fun y => constOfIsEmpty ℝ E (Fin 0) (f y) :=
      funext (fun y => (C.apply_symm_apply (a y)).symm)
    have H := hd x hx
    rw [heq, extDeriv_constOfIsEmpty] at H
    ext v
    exact DFunLike.congr_fun H (fun _ => v)
  refine ⟨f c, fun x hx => ?_⟩
  exact (C.apply_symm_apply (a x)).symm.trans
    (congrArg C (hs.is_const_of_fderiv_eq_zero hconv.isPreconnected
      (hf.differentiableOn (by simp)) hdf hx hc))

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem chartChange_apply_comp {p q r : M} {x : E}
    (hx : x ∈ (ChartChange r q).source) :
    ChartChange q p (ChartChange r q x) = ChartChange r p x := by
  change chartAt E p ((chartAt E q).symm (chartAt E q ((chartAt E r).symm x))) =
    chartAt E p ((chartAt E r).symm x)
  have h : (chartAt E r).symm x ∈ (chartAt E q).source := hx.2
  rw [(chartAt E q).left_inv h]

private theorem chartChange_fderiv_comp {p q r : M} {x : E}
    (hx : x ∈ (ChartChange r q).source)
    (hy : ChartChange r q x ∈ (ChartChange q p).source) :
    fderiv ℝ (ChartChange r p) x =
      (fderiv ℝ (ChartChange q p) (ChartChange r q x)).comp
        (fderiv ℝ (ChartChange r q) x) := by
  have h :
      (fun y => ChartChange q p (ChartChange r q y)) =ᶠ[𝓝 x] ChartChange r p := by
    filter_upwards [(ChartChange r q).open_source.mem_nhds hx] with y hy'
    exact chartChange_apply_comp hy'
  rw [← h.fderiv_eq, fderiv_fun_comp]
  · exact ((smooth_chartChange q p).contDiffAt
        ((ChartChange q p).open_source.mem_nhds hy)).differentiableAt (by simp)
  · exact ((smooth_chartChange r q).contDiffAt
        ((ChartChange r q).open_source.mem_nhds hx)).differentiableAt (by simp)

private theorem chartChange_self_eventually {p : M} {x : E} (hx : x ∈ (chartAt E p).target) :
    (ChartChange p p : E → E) =ᶠ[𝓝 x] id := by
  filter_upwards [(chartAt E p).open_target.mem_nhds hx] with y hy
  exact (chartAt E p).right_inv hy

private theorem chartChange_mem_of_subset {p q : M} {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt E p).source) {x : E} (hx : x ∈ ChartDomain q U) :
    x ∈ (ChartChange q p).source :=
  ⟨hx.1, hU hx.2⟩

private noncomputable def extendChartForm [FiniteDimensional ℝ E] {p : M} {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt E p).source) {k : ℕ} {a : E → AlternatingForm E k}
    (ha : ContDiffOn ℝ ∞ a (ChartDomain p U)) : forms (E := E) U k := by
  classical
  refine ⟨fun q => (ChartDomain q U).indicator
    (fun x => (a (ChartChange q p x)).compContinuousLinearMap (fderiv ℝ (ChartChange q p) x)),
    ⟨fun _ _ hx => indicator_of_notMem hx _, ?_, ?_⟩⟩
  · intro q
    have hsub : ChartDomain q U ⊆ (ChartChange q p).source :=
      fun _ hx => chartChange_mem_of_subset hU hx
    have hs := (smooth_chartChange q p).mono hsub
    apply (contDiffOn_pullback
      (ha.comp hs (fun _ hx => chartChange_mem hx (hsub hx)))
      (hs.fderiv_of_isOpen (isOpen_chartDomain q U) (by simp))).congr
    exact fun _ hx => indicator_of_mem hx _
  · intro q r x hx hqr
    have hy := chartChange_mem hx hqr
    rw [indicator_of_mem hx, indicator_of_mem hy,
      chartChange_apply_comp hqr, chartChange_fderiv_comp hqr (chartChange_mem_of_subset hU hy)]
    rfl

private theorem extendChartForm_at [FiniteDimensional ℝ E] {p : M} {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt E p).source) {k : ℕ} {a : E → AlternatingForm E k}
    (ha : ContDiffOn ℝ ∞ a (ChartDomain p U)) {x : E} (hx : x ∈ ChartDomain p U) :
    (extendChartForm hU ha).val p x = a x := by
  change (ChartDomain p U).indicator
    (fun y => (a (ChartChange p p y)).compContinuousLinearMap (fderiv ℝ (ChartChange p p) y)) x = a x
  rw [indicator_of_mem hx]
  have h := chartChange_self_eventually (p := p) hx.1
  rw [h.eq_of_nhds, h.fderiv_eq, fderiv_id]
  rfl

private theorem forms_ext_chart {p : M} {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt E p).source) {k : ℕ} {a b : forms (E := E) U k}
    (h : EqOn (a.val p) (b.val p) (ChartDomain p U)) : a = b := by
  apply Subtype.ext
  funext q x
  by_cases hx : x ∈ ChartDomain (E := E) q U
  · have hchange := chartChange_mem_of_subset hU hx
    rw [a.property.compatible q p x hx hchange, b.property.compatible q p x hx hchange,
      h (chartChange_mem hx hchange)]
  · rw [a.property.zero_outside q x hx, b.property.zero_outside q x hx]

private theorem chart_extDeriv_eq_zero {p : M} {U : Opens M} {k : ℕ}
    {a : forms (E := E) U k} (ha : exteriorDerivative U k a = 0) {x : E}
    (hx : x ∈ ChartDomain (E := E) p U) : extDeriv (a.val p) x = 0 := by
  have h := congrArg (fun b : forms (E := E) U (k + 1) => b.val p x) ha
  change (ChartDomain (E := E) p U).indicator (extDeriv (a.val p)) x = 0 at h
  simpa only [indicator_of_mem hx] using h

private theorem chart_exact_zero {p : M} {U : Opens M} (c : E) (hc : c ∈ ChartDomain (E := E) p U)
    (hU : (U : Set M) ⊆ (chartAt E p).source) (hconv : Convex ℝ (ChartDomain (E := E) p U))
    {a : forms (E := E) U 0} (ha : exteriorDerivative U 0 a = 0) :
    ∃ r : ℝ, constantForm U r = a := by
  obtain ⟨r, hr⟩ := degree_zero_const (isOpen_chartDomain p U) hconv hc (a.property.smooth p)
    (fun _ hx => chart_extDeriv_eq_zero ha hx)
  refine ⟨r, forms_ext_chart hU (fun x hx => ?_)⟩
  change (ChartDomain (E := E) p U).indicator (fun _ => constOfIsEmptyLIE ℝ E ℝ (Fin 0) r) x = a.val p x
  rw [indicator_of_mem hx]
  exact (hr x hx).symm

private theorem chart_constant_injective {p : M} {U : Opens M} (c : E)
    (hc : c ∈ ChartDomain (E := E) p U) : Function.Injective (constantForm (E := E) U) := by
  intro r s hrs
  have h := congrArg (fun b : forms (E := E) U 0 => b.val p c) hrs
  change (ChartDomain (E := E) p U).indicator (fun _ => constOfIsEmptyLIE ℝ E ℝ (Fin 0) r) c =
    (ChartDomain (E := E) p U).indicator (fun _ => constOfIsEmptyLIE ℝ E ℝ (Fin 0) s) c at h
  rw [indicator_of_mem hc, indicator_of_mem hc] at h
  exact (constOfIsEmptyLIE ℝ E ℝ (Fin 0)).injective h

private theorem chart_exact_positive [FiniteDimensional ℝ E] {p : M} {U : Opens M}
    (c : E) (hc : c ∈ ChartDomain (E := E) p U) (hU : (U : Set M) ⊆ (chartAt E p).source)
    (hconv : Convex ℝ (ChartDomain (E := E) p U)) {k : ℕ} {a : forms (E := E) U (k + 1)}
    (ha : exteriorDerivative U (k + 1) a = 0) :
    ∃ b : forms (E := E) U k, exteriorDerivative U k b = a := by
  obtain ⟨primitive, hs, hd⟩ := poincare_on_convex (isOpen_chartDomain p U) hconv hc
    (a.property.smooth p) (fun _ hx => chart_extDeriv_eq_zero ha hx)
  let b := extendChartForm hU hs
  refine ⟨b, forms_ext_chart hU (fun x hx => ?_)⟩
  change (ChartDomain (E := E) p U).indicator (extDeriv (b.val p)) x = a.val p x
  have h : b.val p =ᶠ[𝓝 x] primitive := by
    filter_upwards [(isOpen_chartDomain p U).mem_nhds hx] with y hy
    exact extendChartForm_at hU hs hy
  rw [indicator_of_mem hx, h.extDeriv_eq]
  exact hd x hx

private theorem exists_convex_chart_open (p : M) (U : Opens M) (hp : p ∈ U) :
    ∃ V : Opens M, V ≤ U ∧ p ∈ V ∧ (V : Set M) ⊆ (chartAt E p).source ∧
      Convex ℝ (ChartDomain (E := E) p V) ∧ chartAt E p p ∈ ChartDomain (E := E) p V := by
  let e := chartAt E p
  have hp_source : p ∈ e.source := mem_chart_source E p
  have he : e p ∈ ChartDomain (E := E) p U := ⟨e.mapsTo hp_source, by
    change e.symm (e p) ∈ U
    rwa [e.left_inv hp_source]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_chartDomain p U) (e p) he
  let V : Opens M := ⟨e.source ∩ e ⁻¹' Metric.ball (e p) r,
    e.isOpen_inter_preimage Metric.isOpen_ball⟩
  have hpV : p ∈ V := ⟨hp_source, Metric.mem_ball_self hr⟩
  have hV : ChartDomain (E := E) p V = Metric.ball (e p) r := by
    ext x
    constructor
    · rintro ⟨hx, _, hv⟩
      change e (e.symm x) ∈ Metric.ball (e p) r at hv
      rwa [e.right_inv hx] at hv
    · intro hx
      have hxt := (hball hx).1
      exact ⟨hxt, e.symm.mapsTo hxt, by
        change e (e.symm x) ∈ Metric.ball (e p) r
        rwa [e.right_inv hxt]⟩
  refine ⟨V, ?_, hpV, fun _ hx => hx.1, by rw [hV]; exact convex_ball (e p) r, ?_⟩
  · intro x hx
    have h := (hball hx.2).2
    rwa [mem_preimage, e.left_inv hx.1] at h
  · rw [hV]
    exact Metric.mem_ball_self hr

open CategoryTheory in
private theorem chart_deRhamNat_exact [FiniteDimensional ℝ E] {p : M} {U : Opens M}
    (c : E) (hc : c ∈ ChartDomain (E := E) p U)
    (hU : (U : Set M) ⊆ (chartAt E p).source) (hconv : Convex ℝ (ChartDomain (E := E) p U))
    (k : ℕ) :
    ((((CategoryTheory.evaluation (Opens M)ᵒᵖ RealModules.{u}).obj (Opposite.op U)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (deRhamNat (E := E) (M := M))).ExactAt (k + 1) := by
  let F := (CategoryTheory.evaluation (Opens M)ᵒᵖ RealModules.{u}).obj (Opposite.op U)
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (deRhamNat (E := E) (M := M))
  have hprev : (ComplexShape.up ℕ).prev (k + 1) = k := by
    apply ComplexShape.prev_eq'
    rfl
  have hnext : (ComplexShape.up ℕ).next (k + 1) = k + 1 + 1 := by
    apply ComplexShape.next_eq'
    rfl
  apply (HomologicalComplex.exactAt_iff' K k (k + 1) (k + 1 + 1) hprev hnext).2
  apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
  have hd (j : ℕ) : K.d j (j + 1) = (differential (E := E) j).app (Opposite.op U) := by
    change F.map ((deRhamNat (E := E) (M := M)).d j (j + 1)) =
      F.map (differential (E := E) (M := M) j)
    apply congrArg F.map
    unfold deRhamNat
    exact CochainComplex.of_d _ _ j
  change (K.d k (k + 1)).hom.range = (K.d (k + 1) (k + 1 + 1)).hom.ker
  rw [hd, hd]
  have hcomp (b : forms (E := E) U k) :
      exteriorDerivative U (k + 1) (exteriorDerivative U k b) = 0 := by
    have hz := K.d_comp_d k (k + 1) (k + 1 + 1)
    rw [hd, hd] at hz
    exact congrArg (fun m : K.X k ⟶ K.X (k + 1 + 1) => m b) hz
  ext a
  change (∃ b : forms (E := E) U k, exteriorDerivative U k b = a) ↔
    exteriorDerivative U (k + 1) a = 0
  constructor
  · rintro ⟨b, rfl⟩
    exact hcomp b
  · intro ha
    exact chart_exact_positive c hc hU hconv ha

open CategoryTheory in
private theorem chart_augmentation_exact {p : M} {U : Opens M}
    (c : E) (hc : c ∈ ChartDomain (E := E) p U)
    (hU : (U : Set M) ⊆ (chartAt E p).source) (hconv : Convex ℝ (ChartDomain (E := E) p U)) :
    let f := (constantToForms (E := E) (M := M)).app (Opposite.op U)
    Mono f ∧
      (CategoryTheory.ShortComplex.mk f ((differential (E := E) 0).app (Opposite.op U))
        (congrArg (fun η => η.app (Opposite.op U))
          (constantToForms_closed (E := E) (M := M)))).Exact := by
  dsimp only
  constructor
  · apply (ModuleCat.mono_iff_injective _).2
    intro a b hab
    exact ULift.ext _ _ (chart_constant_injective c hc hab)
  · apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
    ext a
    change (∃ r : Scalars.{u}, constantForm U r.down = a) ↔ exteriorDerivative U 0 a = 0
    constructor
    · rintro ⟨r, rfl⟩
      have hz := congrArg (fun η => η.app (Opposite.op U))
        (constantToForms_closed (E := E) (M := M))
      exact congrArg (fun m => m r) hz
    · intro ha
      obtain ⟨r, hr⟩ := chart_exact_zero c hc hU hconv ha
      exact ⟨⟨r⟩, hr⟩

end Chart
section CategoryBridges
open CategoryTheory CategoryTheory.Limits Opposite

section Stalk

variable {M : Type u} [TopologicalSpace M]

private theorem stalk_iso_of_local_iso {P Q : Presheaves M} (f : P ⟶ Q)
    (x : M) (h : ∀ U : Opens M, x ∈ U → ∃ V : Opens M, V ≤ U ∧ x ∈ V ∧
      IsIso (f.app (op V))) :
    IsIso ((TopCat.Presheaf.stalkFunctor RealModules.{u} (X := TopCat.of M) x).map f) := by
  let g := (TopCat.Presheaf.stalkFunctor RealModules.{u} (X := TopCat.of M) x).map f
  have ng (U : Opens M) (hx : x ∈ U) (s : P.obj (op U)) :
      g (TopCat.Presheaf.germ (X := TopCat.of M) P U x hx s) = TopCat.Presheaf.germ (X := TopCat.of M) Q U x hx (f.app (op U) s) := by
    change (TopCat.Presheaf.germ (X := TopCat.of M) P U x hx ≫ g) s = (f.app (op U) ≫ TopCat.Presheaf.germ (X := TopCat.of M) Q U x hx) s
    rw [TopCat.Presheaf.stalkFunctor_map_germ] <;> rfl
  have res (F : Presheaves M) {U V : Opens M} (k : V ⟶ U) (hx : x ∈ V)
      (hu : x ∈ U) (s : F.obj (op U)) :
      TopCat.Presheaf.germ (X := TopCat.of M) F V x hx (F.map k.op s) = TopCat.Presheaf.germ (X := TopCat.of M) F U x hu s := by
    change (F.map k.op ≫ TopCat.Presheaf.germ (X := TopCat.of M) F V x hx) s = _
    exact congrArg (fun m => m s) (TopCat.Presheaf.germ_res (X := TopCat.of M) F k x hx)
  have nf {U V : Opens M} (k : V ⟶ U) (s : P.obj (op U)) :
      Q.map k.op (f.app (op U) s) = f.app (op V) (P.map k.op s) := by
    change (f.app (op U) ≫ Q.map k.op) s = (P.map k.op ≫ f.app (op V)) s
    rw [f.naturality]
  have hm : Mono g := (ModuleCat.mono_iff_injective g).2 (by
    intro a b hab
    obtain ⟨U, hu, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := TopCat.of M) P a
    obtain ⟨V, hv, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := TopCat.of M) P b
    change g (TopCat.Presheaf.germ (X := TopCat.of M) P U x hu s) = g (TopCat.Presheaf.germ (X := TopCat.of M) P V x hv t) at hab
    rw [ng, ng] at hab
    obtain ⟨W, hw, jU, jV, e⟩ := TopCat.Presheaf.germ_eq (X := TopCat.of M) Q x hu hv _ _ hab
    change Q.map jU.op (f.app (op U) s) = Q.map jV.op (f.app (op V) t) at e
    obtain ⟨T, hTW, ht, hiso⟩ := h W hw
    let j : T ⟶ W := homOfLE hTW
    have he := congrArg (fun z => Q.map j.op z) e
    rw [nf, nf, nf, nf] at he
    have hinj := (ModuleCat.mono_iff_injective (f.app (op T))).1 (show Mono (f.app (op T)) by infer_instance)
    have ht' := hinj he
    change TopCat.Presheaf.germ (X := TopCat.of M) P U x hu s = TopCat.Presheaf.germ (X := TopCat.of M) P V x hv t
    calc
      _ = TopCat.Presheaf.germ (X := TopCat.of M) P T x ht (P.map j.op (P.map jU.op s)) := ((res P j ht hw _).trans (res P jU hw hu s)).symm
      _ = TopCat.Presheaf.germ (X := TopCat.of M) P T x ht (P.map j.op (P.map jV.op t)) := congrArg _ ht'
      _ = _ := (res P j ht hw _).trans (res P jV hw hv t))
  have he : Epi g := (ModuleCat.epi_iff_surjective g).2 (by
    intro b
    obtain ⟨U, hu, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := TopCat.of M) Q b
    obtain ⟨V, hVU, hv, hIso⟩ := h U hu
    let j : V ⟶ U := homOfLE hVU
    have hsurj := (ModuleCat.epi_iff_surjective (f.app (op V))).1 (show Epi (f.app (op V)) by infer_instance)
    obtain ⟨t, ht⟩ := hsurj (Q.map j.op s)
    refine ⟨TopCat.Presheaf.germ (X := TopCat.of M) P V x hv t, ?_⟩
    change g (TopCat.Presheaf.germ (X := TopCat.of M) P V x hv t) = TopCat.Presheaf.germ (X := TopCat.of M) Q U x hu s
    rw [ng, ht]
    exact res Q j hv hu s)
  exact isIso_of_mono_of_epi g

end Stalk
section LocalQuasiIso

variable {M : Type u} [TopologicalSpace M]

private theorem sheafify_iso_of_local_iso {P Q : Presheaves M} (f : P ⟶ Q)
    (h : ∀ (x : M) (U : Opens M), x ∈ U →
      ∃ V : Opens M, V ≤ U ∧ x ∈ V ∧ IsIso (f.app (op V))) :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology M) RealModules.{u}).map f) := by
  letI (x : M) : IsIso ((TopCat.Presheaf.stalkFunctor RealModules.{u} (X := TopCat.of M) x).map
    (((presheafToSheaf (Opens.grothendieckTopology M) RealModules.{u}).map f).hom)) := by
    let S := TopCat.Presheaf.stalkFunctor RealModules.{u} (X := TopCat.of M) x
    let J := Opens.grothendieckTopology M
    let G := presheafToSheaf J RealModules.{u}
    letI : IsIso (S.map f) := stalk_iso_of_local_iso f x (h x)
    letI : IsIso (S.map (toSheafify J P)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (X := TopCat.of M) RealModules.{u} P
    letI : IsIso (S.map (toSheafify J Q)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (X := TopCat.of M) RealModules.{u} Q
    have e : S.map (toSheafify J P) ≫ S.map (G.map f).hom =
        S.map f ≫ S.map (toSheafify J Q) := by
      rw [← S.map_comp, ← S.map_comp, toSheafify_naturality]
    exact IsIso.of_isIso_fac_left e
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (X := TopCat.of M)
    ((presheafToSheaf (Opens.grothendieckTopology M) RealModules.{u}).map f)

private theorem map_homology_iso_iff
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n) ↔
      IsIso (F.map (HomologicalComplex.homologyMap f n)) := by
  let φ := (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n).map f
  let a := ShortComplex.homologyMap (F.mapShortComplex.map φ)
  let b := F.map (ShortComplex.homologyMap φ)
  let l := ((K.sc n).mapHomologyIso F).hom
  let r := ((L.sc n).mapHomologyIso F).hom
  have e : a ≫ r = l ≫ b := ShortComplex.mapHomologyIso_hom_naturality φ F
  have hl : IsIso l := inferInstanceAs (IsIso ((K.sc n).mapHomologyIso F).hom)
  have hr : IsIso r := inferInstanceAs (IsIso ((L.sc n).mapHomologyIso F).hom)
  change IsIso a ↔ IsIso b
  constructor
  · intro hf
    letI : IsIso l := hl
    haveI : IsIso (l ≫ b) := e ▸ IsIso.comp_isIso' hf hr
    exact (isIso_comp_left_iff l b).1 inferInstance
  · intro hf
    have hc : IsIso (a ≫ r) := e.symm ▸ IsIso.comp_isIso' hl hf
    exact (@isIso_comp_right_iff _ _ _ _ _ a r hr).1 hc

private theorem sheafify_quasiIso_of_local_quasiIso {K L : PresheafComplexes M} (f : K ⟶ L)
    (h : ∀ (x : M) (U : Opens M), x ∈ U →
      ∃ V : Opens M, V ≤ U ∧ x ∈ V ∧
        QuasiIso ((((evaluation (Opens M)ᵒᵖ RealModules.{u}).obj (op V)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map f)) :
    QuasiIso ((sheafifyComplex M).map f) := by
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
  apply (map_homology_iso_iff (presheafToSheaf _ _) f n).2
  apply sheafify_iso_of_local_iso
  intro x U hx
  obtain ⟨V, hVU, hxV, hV⟩ := h x U hx
  refine ⟨V, hVU, hxV, ?_⟩
  let F := (evaluation (Opens M)ᵒᵖ RealModules.{u}).obj (op V)
  exact (map_homology_iso_iff F f n).1 (by infer_instance)

end LocalQuasiIso

section SmoothMultiplication

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold 𝓘(ℝ, E) ∞ M]

private noncomputable def mulSmoothForm (b : M → ℝ)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ b) (U : Opens M) (k : ℕ) :
    forms (E := E) U k →ₗ[ℝ] forms (E := E) U k where
  toFun a := ⟨fun p x => b ((chartAt E p).symm x) • a.val p x, by
    refine ⟨fun p x hx => ?_, fun p => ?_, fun p q x hx hchange => ?_⟩
    · rw [a.property.zero_outside p x hx, smul_zero]
    · have hp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p).symm
          (chartAt E p).target := contMDiffOn_chart_symm
      exact ((hb.comp_contMDiffOn hp).contDiffOn.mono (fun _ hx => hx.1)).smul
        (a.property.smooth p)
    · have hsource : (chartAt E p).symm x ∈ (chartAt E q).source := hchange.2
      have hcoord : (chartAt E q).symm (ChartChange p q x) = (chartAt E p).symm x :=
        (chartAt E q).left_inv hsource
      change b ((chartAt E p).symm x) • a.val p x =
        ContinuousAlternatingMap.compContinuousLinearMap
          (b ((chartAt E q).symm (ChartChange p q x)) • a.val q (ChartChange p q x))
          (fderiv ℝ (ChartChange p q) x)
      rw [hcoord]
      conv_lhs => rw [a.property.compatible p q x hx hchange]
      ext v
      rfl⟩
  map_add' a a' := by
    apply Subtype.ext
    funext p x
    exact smul_add _ _ _
  map_smul' r a := by
    apply Subtype.ext
    funext p x
    change b ((chartAt E p).symm x) • (r • a.val p x) =
      r • (b ((chartAt E p).symm x) • a.val p x)
    exact smul_comm _ _ _

private noncomputable def mulSmoothFormsPresheaf (b : M → ℝ)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ b) (k : ℕ) :
    formsPresheaf (E := E) (M := M) k ⟶ formsPresheaf (E := E) (M := M) k where
  app U := ModuleCat.ofHom (liftScalars (mulSmoothForm b hb U.unop k))
  naturality {U V} j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p x
    let D := ChartDomain (E := E) p V.unop
    change b ((chartAt E p).symm x) • D.indicator (a.val p) x =
      D.indicator (fun x => b ((chartAt E p).symm x) • a.val p x) x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

private theorem mulSmoothFormsPresheaf_eq_zero (b : M → ℝ)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ b) (k : ℕ) (U : Opens M)
    (h : ∀ x ∈ U, b x = 0) :
    (mulSmoothFormsPresheaf b hb k).app (op U) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext p x
  change b ((chartAt E p).symm x) • a.val p x = 0
  by_cases hx : x ∈ ChartDomain (E := E) p U
  · rw [h _ hx.2, zero_smul]
  · rw [a.property.zero_outside p x hx, smul_zero]

private theorem mulSmoothFormsPresheaf_eq_id (b : M → ℝ)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ b) (k : ℕ) (U : Opens M)
    (h : ∀ x ∈ U, b x = 1) :
    (mulSmoothFormsPresheaf b hb k).app (op U) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext p x
  change b ((chartAt E p).symm x) • a.val p x = a.val p x
  by_cases hx : x ∈ ChartDomain (E := E) p U
  · rw [h _ hx.2, one_smul]
  · rw [a.property.zero_outside p x hx, smul_zero]

end SmoothMultiplication

end CategoryBridges

end OMA

namespace OMA
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open HomologicalComplex
universe u

private theorem vectorSpace_injective (X : RealModules.{u}) : CategoryTheory.Injective X := by
  constructor
  intro Y Z g f hf
  obtain ⟨l, hl⟩ := f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
  refine ⟨ModuleCat.ofHom (g.hom.comp l), ?_⟩
  ext x
  change g (l (f x)) = g x
  exact congrArg g (LinearMap.congr_fun hl x)

section ChartAugmentation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold 𝓘(ℝ, E) ∞ M]

local instance (X : RealModules.{u}) : CategoryTheory.Injective X := vectorSpace_injective X

private noncomputable abbrev evaluateComplex (U : Opens M) :=
  ((evaluation (Opens M)ᵒᵖ RealModules.{u}).obj (op U)).mapHomologicalComplex
    (ComplexShape.up ℤ)

private theorem chart_aug_homotopyEquiv {p : M} {U : Opens M}
    (x : E) (hx : x ∈ ChartDomain (E := E) p U)
    (hU : (U : Set M) ⊆ (chartAt E p).source)
    (hconv : Convex ℝ (ChartDomain (E := E) p U)) :
    homotopyEquivalences RealModules.{u} (ComplexShape.up ℤ)
      ((evaluateComplex U).map (augmentation (E := E) (M := M))) := by
  with_unfolding_all
    let V := (evaluation (Opens M)ᵒᵖ RealModules.{u}).obj (op U)
    let G := evaluateComplex U
    let c := ComplexShape.up ℤ
    let e := ComplexShape.embeddingUpNat
    let R := deRhamNat (E := E) (M := M)
    let S : PresheafComplexes M := HomologicalComplex.tensorUnit (Presheaves M) c
    let a : S ⟶ R.extend e := augmentation (E := E)
    let K : CochainComplex RealModules.{u} ℤ := G.obj S
    let L : CochainComplex RealModules.{u} ℤ := G.obj (R.extend e)
    let f : K ⟶ L := G.map a
    have hS (j : ℤ) (hj : j ≠ 0) : IsZero (K.X j) :=
      Functor.map_isZero V (isZero_single_obj_X c 0 (𝟙_ (Presheaves M)) j hj)
    have hL (j : ℤ) (hj : j < 0) : IsZero (L.X j) :=
      Functor.map_isZero V (R.isZero_extend_X e j (fun i hi => by
        change (i : ℤ) = j at hi
        omega))
    letI : CochainComplex.IsStrictlyGE K 0 := (CochainComplex.isStrictlyGE_iff K 0).2 (fun j hj => hS j (by omega))
    letI : CochainComplex.IsStrictlyGE L 0 := (CochainComplex.isStrictlyGE_iff L 0).2 hL
    letI : CochainComplex.IsKInjective K := CochainComplex.isKInjective_of_injective K 0
    letI : CochainComplex.IsKInjective L := CochainComplex.isKInjective_of_injective L 0
    apply (CochainComplex.IsKInjective.quasiIso_iff f).1
    constructor
    intro j
    have hzero (j : ℤ) (h : IsZero (K.X j)) : K.ExactAt j :=
      (K.exactAt_iff j).2 (ShortComplex.exact_of_isZero_X₂ _ h)
    by_cases hj : j < 0
    · exact (quasiIsoAt_iff_exactAt f j (hzero j (hS j (by omega)))).2
        ((L.exactAt_iff j).2 (ShortComplex.exact_of_isZero_X₂ _ (hL j hj)))
    rcases Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j) with ⟨j, rfl⟩
    let iso (k : ℕ) : L.X (k : ℤ) ≅ V.obj (R.X k) :=
      V.mapIso (R.extendXIso e (rfl : e.f k = (k : ℤ)))
    have hd (i j : ℕ) : L.d (i : ℤ) (j : ℤ) = (iso i).hom ≫ V.map (R.d i j) ≫
        (iso j).inv := by
      change V.map ((R.extend e).d (e.f i) (e.f j)) = _
      rw [R.extend_d_eq e (rfl : e.f i = (i : ℤ)) (rfl : e.f j = (j : ℤ))]
      simp only [Functor.map_comp]
      rfl
    cases j with
    | succ k =>
      apply (quasiIsoAt_iff_exactAt f _ (hzero _ (hS _ (by omega)))).2
      let B := (V.mapHomologicalComplex (ComplexShape.up ℕ)).obj R
      have hB : (B.sc' k (k + 1) (k + 1 + 1)).Exact :=
        (B.exactAt_iff' k (k + 1) (k + 1 + 1)
          (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)).1
            (chart_deRhamNat_exact x hx hU hconv k)
      have hprev : c.prev ((k + 1 : ℕ) : ℤ) = (k : ℤ) :=
        ComplexShape.prev_eq' _ (by change (k : ℤ) + 1 = _; omega)
      have hnext : c.next ((k + 1 : ℕ) : ℤ) = ((k + 1 + 1 : ℕ) : ℤ) :=
        ComplexShape.next_eq' _ (by change ((k + 1 : ℕ) : ℤ) + 1 = _; omega)
      apply (L.exactAt_iff' _ _ _ hprev hnext).2
      apply (ShortComplex.exact_iff_of_iso
        (ShortComplex.isoMk (iso k) (iso (k + 1)) (iso (k + 1 + 1)) ?_ ?_)).2 hB
      · change _ ≫ V.map (R.d k (k + 1)) = L.d (k : ℤ) ((k + 1 : ℕ) : ℤ) ≫ _
        rw [hd, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · change _ ≫ V.map (R.d (k + 1) (k + 1 + 1)) =
          L.d ((k + 1 : ℕ) : ℤ) ((k + 1 + 1 : ℕ) : ℤ) ≫ _
        rw [hd, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | zero =>
      change QuasiIsoAt f 0
      apply (quasiIsoAt_iff' f (-1) 0 1 (ComplexShape.prev_eq' _ (by change (-1 : ℤ) + 1 = 0; omega))
        (ComplexShape.next_eq' _ rfl)).2
      let B := L.sc' (-1) 0 1
      let A := K.sc' (-1) 0 1
      let φ : A ⟶ B := (shortComplexFunctor' _ _ (-1) 0 1).map f
      have hAf : A.f = 0 := (hS (-1) (by omega)).eq_of_src _ _
      have hAg : A.g = 0 := (hS 1 (by omega)).eq_of_tgt _ _
      have hBf : B.f = 0 := (hL (-1) (by omega)).eq_of_src _ _
      apply (ShortComplex.quasiIso_iff_isIso_liftCycles φ hAf hAg hBf).2
      let C := ShortComplex.mk φ.τ₂ B.g (by rw [φ.comm₂₃, hAg, zero_comp])
      have hC : C.Exact ∧ Mono C.f := by
        obtain ⟨hm, he⟩ := chart_augmentation_exact x hx hU hconv
        let A₀ := V.mapIso (singleObjXSelf c 0 (𝟙_ (Presheaves M)))
        have hclosed : (constantToForms (E := E) (M := M)).app (op U) ≫
            (differential (E := E) (M := M) 0).app (op U) = 0 :=
          congrArg (fun η => η.app (op U)) (constantToForms_closed (E := E) (M := M))
        let D := ShortComplex.mk _ _ hclosed
        have hfac : C.f = A₀.hom ≫ D.f ≫ (iso 0).inv := by
          change V.map (a.f 0) = _
          unfold a augmentation
          rw [mkHomFromSingle_f]
          simp only [Functor.map_comp]
          rfl
        have hdiff : B.g = (iso 0).hom ≫ D.g ≫ (iso 1).inv := by
          change L.d ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = _
          rw [hd 0 1]
          congr 2
        refine ⟨(ShortComplex.exact_iff_of_iso (ShortComplex.isoMk A₀ (iso 0) (iso 1) ?_ ?_)).2 he, ?_⟩
        · change _ ≫ D.f = C.f ≫ _
          erw [hfac, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        · change _ ≫ D.g = B.g ≫ _
          erw [hdiff, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rfl
        · rw [hfac]
          apply (ModuleCat.mono_iff_injective _).2
          have hA := (ModuleCat.mono_iff_injective A₀.hom).1 inferInstance
          have hD := (ModuleCat.mono_iff_injective D.f).1 hm
          have hI := (ModuleCat.mono_iff_injective (iso 0).inv).1 inferInstance
          exact hI.comp (hD.comp hA)
      letI : Mono C.f := hC.2
      let i := B.liftCycles φ.τ₂ (by rw [φ.comm₂₃, hAg, zero_comp])
      have hi : i ≫ B.moduleCatCyclesIso.hom ≫ B.moduleCatLeftHomologyData.i = C.f := by
        rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.liftCycles_i]
      haveI : Mono i := mono_of_mono_fac hi
      haveI : Epi i := (ModuleCat.epi_iff_surjective i).2 (by
        intro y
        let z := B.moduleCatCyclesIso.hom y
        have hz : (z.val : C.X₂) ∈ C.f.hom.range :=
          ((ShortComplex.moduleCat_exact_iff_range_eq_ker C).1 hC.1).symm ▸ z.property
        obtain ⟨r, hr⟩ := hz
        refine ⟨r, ?_⟩
        apply (ModuleCat.mono_iff_injective (B.moduleCatCyclesIso.hom)).1 inferInstance
        apply Subtype.ext
        exact (congrArg (fun h => h r) hi).trans hr)
      exact isIso_of_mono_of_epi i

end ChartAugmentation
end OMA

namespace OMA
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open HomologicalComplex
open scoped BigOperators
universe u

section TensorHomotopy

private theorem rel_succ (i : ℤ) : (ComplexShape.up ℤ).Rel i (i + 1) := rfl

private theorem tensor_ι_d {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [HasZeroObject C] [MonoidalPreadditive C]
    (K L : CochainComplex C ℤ) [HasTensor K L] (p q n p' q' n' : ℤ)
    (h : p + q = n) (hp : p + 1 = p') (hq : q + 1 = q') (hn : n + 1 = n') :
    ιTensorObj K L p q n h ≫ (HomologicalComplex.tensorObj K L).d n n' =
      (K.d p p' ▷ L.X q) ≫ ιTensorObj K L p' q n' (by change _ + _ = _; omega) +
      p.negOnePow • ((K.X p ◁ L.d q q') ≫
        ιTensorObj K L p q' n' (by change _ + _ = _; omega)) := by
  subst p' q' n'
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (rel_succ p) q _ (by change _ + _ = _; omega),
    mapBifunctor.d₂_eq _ _ _ _ p (rel_succ q) _ (by change _ + _ = _; omega)]
  simp only [show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = 1 from rfl, one_smul]
  rfl

private noncomputable def tensorHomotopyRight (K : CochainComplex RealModules.{u} ℤ)
    {L N : CochainComplex RealModules.{u} ℤ} {f g : L ⟶ N} (H : Homotopy f g) :
    Homotopy ((tensorLeft K).map f) ((tensorLeft K).map g) :=
  mapBifunctorMapHomotopy₂ (𝟙 K) H (curriedTensor RealModules.{u}) (ComplexShape.up ℤ)

end TensorHomotopy


private theorem pullback_unit_local_germ {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : TopCat.Sheaf RealModules.{u} Y) (x : X)
    (t : ↥(TopCat.Presheaf.stalk (C := RealModules.{u}) (X := X)
      ((TopCat.Sheaf.pullback RealModules.{u} f).obj F).1 x)) :
    ∃ (U : Opens Y) (hx : f x ∈ U) (s : F.1.obj (op U)),
      TopCat.Presheaf.germ (X := X) ((TopCat.Sheaf.pullback RealModules.{u} f).obj F).1
        ((Opens.map f).obj U) x hx
          (((TopCat.Sheaf.pullbackPushforwardAdjunction RealModules.{u} f).unit.app F).hom.app (op U) s) = t := by
  with_unfolding_all
    let J := Opens.grothendieckTopology X
    let P := (TopCat.Presheaf.pullback RealModules.{u} f).obj F.1
    let G := (presheafToSheaf J RealModules.{u}).obj P
    let H := (TopCat.Sheaf.pullback RealModules.{u} f).obj F
    let e : H ≅ G := (TopCat.Sheaf.pullbackIso RealModules.{u} f).app F
    let S := TopCat.Presheaf.stalkFunctor RealModules.{u} (X := X) x
    let k : S.obj H.1 ≅ S.obj G.1 :=
      S.mapIso ((TopCat.Sheaf.forget RealModules.{u} X).mapIso e)
    have hIso : IsIso (S.map (toSheafify J P)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x RealModules.{u} P
    let m := TopCat.Presheaf.stalkPullbackIso RealModules.{u} f F.1 x ≪≫
      (@asIso _ _ _ _ (S.map (toSheafify J P)) hIso) ≪≫ k.symm
    obtain ⟨U, hx, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (X := Y) F.1 (m.inv t)
    refine ⟨U, hx, s, ?_⟩
    apply (ModuleCat.mono_iff_injective k.hom).1 inferInstance
    let η := ((TopCat.Sheaf.pullbackPushforwardAdjunction RealModules.{u} f).unit.app F).hom
    let η₀ := (TopCat.Presheaf.pullbackPushforwardAdjunction RealModules.{u} f).unit.app F.1
    have hη (U : Opens Y) :
        η.app (op U) ≫ e.hom.hom.app (op ((Opens.map f).obj U)) =
          η₀.app (op U) ≫ (toSheafify J P).app (op ((Opens.map f).obj U)) := by
      let a := TopCat.Sheaf.pullbackPushforwardAdjunction RealModules.{u} f
      let b := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f)
        RealModules.{u} (Opens.grothendieckTopology Y) J
      have he := a.unit_leftAdjointUniq_hom_app b F
      have h := congrArg (fun (α : F ⟶ _) => α.hom.app (op U)) he
      exact h
    have hc := TopCat.Presheaf.germ_stalkPullbackHom RealModules.{u} f F.1 x U hx
    have hh : k.hom (m.hom (TopCat.Presheaf.germ (X := Y) F.1 U (f x) hx s)) = k.hom t := by
      rw [hs]
      exact congrArg (fun g => k.hom (g t)) m.inv_hom_id
    rw [← hh]
    have hx' : x ∈ (Opens.map f).obj U := hx
    change S.map e.hom.hom (TopCat.Presheaf.germ (X := X) H.1 ((Opens.map f).obj U) x hx' (η.app (op U) s)) = _
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply ((Opens.map f).obj U)
      x hx' e.hom.hom (η.app (op U) s)]
    change TopCat.Presheaf.germ (X := X) G.1 ((Opens.map f).obj U) x hx'
      ((η.app (op U) ≫ e.hom.hom.app (op ((Opens.map f).obj U))) s) = _
    rw [hη U]
    simp only [m, Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply]
    rw [show ∀ t : S.obj G.1, k.hom (k.inv t) = t from
      fun t => congrArg (fun g => g t) k.inv_hom_id]
    change _ = S.map (toSheafify J P) ((TopCat.Presheaf.germ (X := Y) F.1 U (f x) hx ≫
      TopCat.Presheaf.stalkPullbackHom RealModules.{u} f F.1 x) s)
    rw [hc, ConcreteCategory.comp_apply]
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply ((Opens.map f).obj U)
      x hx' (toSheafify J P) (η₀.app (op U) s)).symm

private theorem preimage_open_lift {M : Type u} [TopologicalSpace M] (Z : Set M)
    (V : Opens (TopCat.of Z)) :
    ∃ U : Opens M, (Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of Z ⟶ TopCat.of M)).obj U = V := by
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp V.2
  exact ⟨⟨U, hU⟩, Opens.ext hUV⟩

private theorem pullback_unit_local_lift {M : Type u} [TopologicalSpace M] (Z : Set M)
    (F : Sheaves M)
    (t : ((TopCat.Sheaf.pullback RealModules.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of Z ⟶ TopCat.of M)).obj F).1.obj (op ⊤)) :
    let i : TopCat.of Z ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let H := (TopCat.Sheaf.pullback RealModules.{u} i).obj F
    let η := ((TopCat.Sheaf.pullbackPushforwardAdjunction RealModules.{u} i).unit.app F).hom
    ∀ x : Z, ∃ (U : Opens M) (_ : (x : M) ∈ U) (s : F.1.obj (op U)),
      η.app (op U) s = H.1.map (homOfLE (show (Opens.map i).obj U ≤ ⊤ from le_top)).op t := by
  with_unfolding_all
    intro i H η x
    obtain ⟨U, hxU, s, hs⟩ := pullback_unit_local_germ i F x
      (TopCat.Presheaf.germ (X := TopCat.of Z) H.1 (⊤ : Opens Z) x (by trivial) t)
    have hxPre : x ∈ (Opens.map i).obj U := hxU
    obtain ⟨V, hxV, j, k, hv⟩ := TopCat.Presheaf.germ_eq (X := TopCat.of Z) H.1
      (U := (Opens.map i).obj U) (V := ⊤) x hxPre (by trivial) _ _ hs
    obtain ⟨U', hU'⟩ := preimage_open_lift Z V
    let W := U' ⊓ U
    have hxW : (x : M) ∈ W := ⟨by change x ∈ (Opens.map i).obj U'; rwa [hU'], hxU⟩
    let l : W ⟶ U := homOfLE inf_le_right
    refine ⟨W, hxW, F.1.map l.op s, ?_⟩
    let m : (Opens.map i).obj W ⟶ V :=
      (Opens.map i).map (homOfLE inf_le_left : W ⟶ U') ≫ eqToHom hU'
    have hn := congrArg (fun g => g s) (η.naturality l.op)
    change η.app (op W) (F.1.map l.op s) =
      H.1.map ((Opens.map i).map l).op (η.app (op U) s) at hn
    rw [hn]
    let Q : (Opens (TopCat.of Z))ᵒᵖ ⥤ RealModules.{u} := H.1
    let l' : (Opens.map i).obj W ⟶ ⊤ := homOfLE le_top
    change Q.map ((Opens.map i).map l).op (η.app (op U) s) = Q.map l'.op t
    have ej : ((Opens.map i).map l).op = j.op ≫ m.op := Subsingleton.elim _ _
    have ek : l'.op = k.op ≫ m.op := Subsingleton.elim _ _
    rw [ej, ek, Q.map_comp, Q.map_comp]
    exact congrArg (fun r => Q.map m.op r) hv

section SoftPartition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
variable [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem soft_of_multipliers (F : Sheaves M)
    (μ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ →+ (F ⟶ F))
    (hzero : ∀ (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (U : Opens M),
      (∀ x ∈ U, b x = 0) → (μ b).hom.app (op U) = 0)
    (hone : ∀ (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (U : Opens M),
      (∀ x ∈ U, b x = 1) → (μ b).hom.app (op U) = 𝟙 _) :
    IsSoft M F := by
  with_unfolding_all
    classical
    intro Z hZ i t
    let H := (TopCat.Sheaf.pullback RealModules.{u} i).obj F
    let η := ((TopCat.Sheaf.pullbackPushforwardAdjunction RealModules.{u} i).unit.app F).hom
    choose V hxV sV hsV using pullback_unit_local_lift Z F t
    let U : Option Z → Opens M := fun z => z.elim ⟨Zᶜ, hZ.isOpen_compl⟩ V
    let s : ∀ j, F.1.obj (op (U j)) := fun j => Option.rec 0 sV j
    have cover : (univ : Set M) ⊆ ⋃ j, (U j : Set M) := by
      intro x _
      by_cases hx : x ∈ Z
      · exact mem_iUnion_of_mem (some ⟨x, hx⟩) (hxV ⟨x, hx⟩)
      · exact mem_iUnion_of_mem none hx
    letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E))
      isClosed_univ (fun j => (U j : Set M)) (fun j => (U j).2) cover
    let b (j : Option Z) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ :=
      ρ j
    choose T N hN hNU hNT using fun x =>
      ρ.toPartitionOfUnity.exists_finset_nhds_support_subset hρ (fun j => (U j).2) x
    choose G hGN hGo hxG using fun x => mem_nhds_iff.mp (hN x)
    let W (x : M) : Opens M := ⟨G x, hGo x⟩
    have hWU (x : M) (j : Option Z) (hj : j ∈ T x) : W x ≤ U j :=
      fun y hy => mem_iInter₂.mp (hNU x (hGN x hy)) j hj
    have hsupport (x : M) (y : M) (hy : y ∈ W x) (j : Option Z) (hj : j ∉ T x) :
        b j y = 0 := by
      by_contra hb
      exact hj (hNT x y (hGN x hy) hb)
    have hsum (x y : M) (hy : y ∈ W x) : (∑ j ∈ T x, b j) y = 1 := by
      let ev : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ →+ ℝ :=
        AddMonoidHom.mk' (fun b => b y) (fun _ _ => rfl)
      change ev (∑ j ∈ T x, b j) = 1
      rw [_root_.map_sum]
      change ∑ j ∈ T x, ρ j y = 1
      rw [← finsum_eq_sum_of_support_subset (fun j => ρ j y) (hNT x y (hGN x hy))]
      exact ρ.sum_eq_one trivial
    let mul (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (O : Opens M) := (μ b).hom.app (op O)
    have mul_nat (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) {O P : Opens M} (k : O ⟶ P)
        (r : F.1.obj (op P)) :
        F.1.map k.op (mul b P r) = mul b O (F.1.map k.op r) := by
      exact (congrArg (fun a => a r) ((μ b).hom.naturality k.op)).symm
    let w (O : Opens M) (j : Option Z) : F.1.obj (op O) :=
      if h : O ≤ U j then mul (b j) O (F.1.map (homOfLE h).op (s j)) else 0
    have w_nat (j : Option Z) {O P : Opens M} (k : O ⟶ P) (h : P ≤ U j) :
        F.1.map k.op (w P j) = w O j := by
      dsimp only [w]
      rw [dif_pos h, dif_pos (k.le.trans h), mul_nat]
      congr 1
      exact (congrArg (fun f => f (s j)) (F.1.map_comp (homOfLE h).op k.op)).symm
    have w_zero (x : M) {O : Opens M} (hO : O ≤ W x) (j : Option Z) (hj : j ∉ T x) :
        w O j = 0 := by
      dsimp only [w]
      split_ifs
      · have hz := hzero (b j) O (fun y hy => hsupport x y (hO hy) j hj)
        change (μ (b j)).hom.app _ _ = 0
        rw [hz]
        rfl
      · rfl
    let r (x : M) : F.1.obj (op (W x)) := ∑ j ∈ T x, w (W x) j
    have hcompat : TopCat.Presheaf.IsCompatible (X := TopCat.of M) F.1 W r := by
      intro x y
      let O := W x ⊓ W y
      let kx : O ⟶ W x := homOfLE inf_le_left
      let ky : O ⟶ W y := homOfLE inf_le_right
      change F.1.map kx.op (∑ j ∈ T x, w (W x) j) =
        F.1.map ky.op (∑ j ∈ T y, w (W y) j)
      rw [_root_.map_sum, _root_.map_sum]
      calc
        _ = ∑ j ∈ T x, w O j := Finset.sum_congr rfl fun j hj => w_nat j kx (hWU x j hj)
        _ = ∑ j ∈ T x ∪ T y, w O j :=
          Finset.sum_subset Finset.subset_union_left fun j _ hj => w_zero x inf_le_left j hj
        _ = ∑ j ∈ T y, w O j :=
          (Finset.sum_subset Finset.subset_union_right fun j _ hj => w_zero y inf_le_right j hj).symm
        _ = _ := Finset.sum_congr rfl fun j hj => (w_nat j ky (hWU y j hj)).symm
    have hcover : (⊤ : Opens M) ≤ iSup W := by
      intro x _
      rw [Opens.mem_iSup]
      exact ⟨x, hxG x⟩
    obtain ⟨g, hg, _⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of M) F W ⊤
      (fun _ => homOfLE le_top) hcover r hcompat
    refine ⟨g, ?_⟩
    change η.app (op (⊤ : Opens M)) g = t
    apply TopCat.Presheaf.section_ext (X := TopCat.of Z) H ⊤
    intro x hx
    let O := W (x : M) ⊓ V x
    let P := (Opens.map i).obj O
    let k : O ⟶ W (x : M) := homOfLE inf_le_left
    let k' : O ⟶ V x := homOfLE inf_le_right
    let l : P ⟶ ⊤ := homOfLE le_top
    have hxP : x ∈ P := ⟨hxG x, hxV x⟩
    rw [← TopCat.Presheaf.germ_res_apply (X := TopCat.of Z) H.presheaf l x hxP
        (η.app (op (⊤ : Opens M)) g),
      ← TopCat.Presheaf.germ_res_apply (X := TopCat.of Z) H.presheaf l x hxP t]
    congr 1
    have η_nat {P Q : Opens M} (j : P ⟶ Q) (a : F.1.obj (op Q)) :
        η.app (op P) (F.1.map j.op a) =
          H.1.map ((Opens.map i).map j).op (η.app (op Q) a) :=
      congrArg (fun g => g a) (η.naturality j.op)
    have hη := η_nat (k ≫ homOfLE le_top) g
    change η.app (op O) (F.1.map (k ≫ homOfLE le_top).op g) =
      H.1.map l.op (η.app (op (⊤ : Opens M)) g) at hη
    rw [← hη, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hg]
    change η.app (op O) (F.1.map k.op (∑ j ∈ T (x : M), w (W (x : M)) j)) = _
    let a : F.1.obj (op O) := F.1.map k'.op (sV x)
    have restrict_top {S : Opens (TopCat.of Z)} (j : P ⟶ S) :
        H.1.map j.op (H.1.map (homOfLE (le_top : S ≤ ⊤)).op t) = H.1.map l.op t := by
      have hj : (homOfLE (le_top : S ≤ ⊤)).op ≫ j.op = l.op := Subsingleton.elim _ _
      exact congrArg (fun g => g t)
        ((H.1.map_comp _ _).symm.trans (congrArg H.1.map hj))
    have ha : η.app (op O) a = H.1.map l.op t := by
      change η.app (op O) (F.1.map k'.op (sV x)) = _
      rw [η_nat, hsV x]
      exact restrict_top ((Opens.map i).map k')
    have hterm (j : Option Z) (hj : j ∈ T (x : M)) :
        η.app (op O) (F.1.map k.op (w (W (x : M)) j)) =
          η.app (op O) (mul (b j) O a) := by
      have h := k.le.trans (hWU x j hj)
      rw [w_nat j k (hWU x j hj)]
      dsimp only [w]
      rw [dif_pos h]
      have hn := congrArg (fun (a : F ⟶ _) => a.hom.app (op O))
        ((TopCat.Sheaf.pullbackPushforwardAdjunction RealModules.{u} i).unit.naturality (μ (b j)))
      let d := (((TopCat.Sheaf.pushforward RealModules.{u} i).map
        ((TopCat.Sheaf.pullback RealModules.{u} i).map (μ (b j)))).hom.app (op O))
      change mul (b j) O ≫ η.app (op O) = η.app (op O) ≫ d at hn
      have hmul (r : F.1.obj (op O)) :
          η.app (op O) (mul (b j) O r) = d (η.app (op O) r) :=
        congrArg (fun g => g r) hn
      rw [hmul, hmul]
      congr 1
      rw [ha]
      cases j with
      | none => exact ((h hxP) x.property).elim
      | some z =>
        rw [η_nat]
        have hs : η.app (op (V z)) (sV z) =
            H.1.map (homOfLE (le_top : (Opens.map i).obj (V z) ≤ ⊤)).op t := hsV z
        change H.1.map ((Opens.map i).map (homOfLE (show O ≤ V z from h))).op
          (η.app (op (V z)) (sV z)) = _
        rw [hs]
        exact restrict_top ((Opens.map i).map (homOfLE (show O ≤ V z from h)))
    rw [_root_.map_sum, _root_.map_sum]
    have hterms :
        (∑ j ∈ T (x : M), η.app (op O) (F.1.map k.op (w (W (x : M)) j))) =
          ∑ j ∈ T (x : M), η.app (op O) (mul (b j) O a) :=
      Finset.sum_congr rfl hterm
    let ev : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ →+ F.1.obj (op O) :=
      AddMonoidHom.mk' (fun b => mul b O a) (fun b c => by
        change (μ (b + c)).hom.app (op O) a = _
        rw [map_add]
        rfl)
    have hsum_mul : η.app (op O) (ev (∑ j ∈ T (x : M), b j)) =
        ∑ j ∈ T (x : M), η.app (op O) (mul (b j) O a) := by
      rw [_root_.map_sum, _root_.map_sum]
      rfl
    have hresult : η.app (op O) (ev (∑ j ∈ T (x : M), b j)) = H.1.map l.op t := by
      change η.app (op O) (mul (∑ j ∈ T (x : M), b j) O a) = _
      rw [show mul (∑ j ∈ T (x : M), b j) O = 𝟙 _ from
        hone _ O (fun y hy => hsum x y (k.le hy))]
      exact ha
    exact hterms.trans (hsum_mul.symm.trans hresult)

end SoftPartition


section EvaluationAndResolution

variable {M : Type u} [TopologicalSpace M]

local instance : MonoidalPreadditive (Presheaves M) :=
  OMA.S_mo_275858.presheafTensorPreadditive
local instance (X : Presheaves M) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  OMA.S_mo_275858.preservesColimits_tensorLeft X
local instance (X : Presheaves M) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  OMA.S_mo_275858.preservesColimits_tensorRight X

private noncomputable def evalTensorDegree (U : Opens M) (K L : PresheafComplexes M) (n : ℤ) :
    (((evaluateComplex U).obj K) ⊗ ((evaluateComplex U).obj L)).X n ≅
      ((evaluateComplex U).obj (K ⊗ L)).X n := by
  let V := (evaluation (Opens M)ᵒᵖ RealModules.{u}).obj (op U)
  let c := ComplexShape.up ℤ
  let p := ComplexShape.π c c c
  let B := (((curriedTensor (Presheaves M)).mapBifunctorHomologicalComplex c c).obj K).obj L
  let B' := (((curriedTensor RealModules.{u}).mapBifunctorHomologicalComplex c c).obj
    ((evaluateComplex U).obj K)).obj ((evaluateComplex U).obj L)
  exact IsColimit.coconePointUniqueUpToIso (B'.toGradedObject.isColimitCofanMapObj p n)
    (isColimitCofanMkObjOfIsColimit V
      (fun j : {j : ℤ × ℤ // p j = n} => B.toGradedObject j.1)
      (B.toGradedObject.cofanMapObj p n).inj
      (B.toGradedObject.isColimitCofanMapObj p n))

private theorem evalTensorDegree_ι (U : Opens M) (K L : PresheafComplexes M)
    (p q n : ℤ) (h : p + q = n) :
    ιTensorObj ((evaluateComplex U).obj K) ((evaluateComplex U).obj L) p q n h ≫
      (evalTensorDegree U K L n).hom = (ιTensorObj K L p q n h).app (op U) := by
  unfold evalTensorDegree
  apply IsColimit.fac

private noncomputable def evalTensorIso (U : Opens M) (K L : PresheafComplexes M) :
    (evaluateComplex U).obj K ⊗ (evaluateComplex U).obj L ≅ (evaluateComplex U).obj (K ⊗ L) := by
  with_unfolding_all
    refine HomologicalComplex.Hom.isoOfComponents (evalTensorDegree U K L) ?_
    intro i j hij
    change i + 1 = j at hij
    subst j
    apply mapBifunctor.hom_ext
    intro p q hpq
    change p + q = i at hpq
    have h := congrArg (fun f => f.app (op U)) (tensor_ι_d K L p q i (p + 1) (q + 1) (i + 1) hpq rfl rfl rfl)
    simp only [← Category.assoc, evalTensorDegree_ι]
    let A := (evaluateComplex U).obj K
    let B := (evaluateComplex U).obj L
    change _ = (ιTensorObj A B p q i hpq ≫ (HomologicalComplex.tensorObj A B).d i (i + 1)) ≫ _
    rw [tensor_ι_d A B p q i (p + 1) (q + 1) (i + 1) hpq rfl rfl rfl]
    dsimp only [A, B]
    simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, evalTensorDegree_ι]
    exact h

private theorem tensor_ι_map_right {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [HasZeroObject C] [MonoidalPreadditive C]
    {A B D : CochainComplex C ℤ} (k : B ⟶ D)
    [HasTensor A B] [HasTensor A D] (p q n : ℤ) (hpq : p + q = n) :
    ιTensorObj A B p q n hpq ≫ (tensorHom (𝟙 A) k).f n =
      (A.X p ◁ k.f q) ≫ ιTensorObj A D p q n hpq := by
  rw [ι_mapBifunctorMap]
  change (𝟙 (A.X p) ▷ B.X q) ≫ _ = _
  rw [id_whiskerRight, Category.id_comp]
  rfl

private theorem evalTensorIso_naturality (U : Opens M) (K : PresheafComplexes M)
    {L N : PresheafComplexes M} (f : L ⟶ N) :
    (tensorLeft ((evaluateComplex U).obj K)).map ((evaluateComplex U).map f) ≫
      (evalTensorIso U K N).hom =
      (evalTensorIso U K L).hom ≫ (evaluateComplex U).map ((tensorLeft K).map f) := by
  with_unfolding_all
    ext n : 1
    apply mapBifunctor.hom_ext
    intro p q hpq
    change p + q = n at hpq
    simp only [comp_f, ← Category.assoc]
    rw [show ιTensorObj ((evaluateComplex U).obj K) ((evaluateComplex U).obj L) p q n hpq ≫
        (evalTensorIso U K L).hom.f n = _ from evalTensorDegree_ι U K L p q n hpq]
    let A := (evaluateComplex U).obj K
    let B := (evaluateComplex U).obj L
    let D := (evaluateComplex U).obj N
    let g := (evaluateComplex U).map f
    change (ιTensorObj A B p q n hpq ≫ (HomologicalComplex.tensorHom (𝟙 A) g).f n) ≫
      (evalTensorDegree U K N n).hom = _
    have hg := tensor_ι_map_right (A := A) g p q n hpq
    rw [hg, Category.assoc]
    dsimp only [A, D]
    rw [evalTensorDegree_ι U K N p q n hpq]
    exact (congrArg (fun g => g.app (op U)) (tensor_ι_map_right (A := K) f p q n hpq)).symm


section ResolutionQuasiIso

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
variable [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem resolution_unit_quasiIso (A : SheafComplexes M) :
    QuasiIso ((resolutionUnit (M := M) E).app A) := by
  let K := (forgetComplex M).obj A
  let a := augmentation (E := E) (M := M)
  let f := (tensorLeft K).map a
  let F := sheafifyComplex M
  have hF : QuasiIso (F.map f) := by
    apply sheafify_quasiIso_of_local_quasiIso f
    intro x U hx
    obtain ⟨V, hVU, hxV, hsrc, hconv, hxchart⟩ := exists_convex_chart_open (E := E) x U hx
    refine ⟨V, hVU, hxV, ?_⟩
    let G := evaluateComplex V
    obtain ⟨e, he⟩ := chart_aug_homotopyEquiv (chartAt E x x) hxchart hsrc hconv
    let B := tensorLeft (G.obj K)
    let e' : HomotopyEquiv (B.obj _) (B.obj _) :=
      ⟨B.map e.hom, B.map e.inv,
        by
          rw [← B.map_comp, ← B.map_id]
          exact tensorHomotopyRight (G.obj K) e.homotopyHomInvId,
        by
          rw [← B.map_comp, ← B.map_id]
          exact tensorHomotopyRight (G.obj K) e.homotopyInvHomId⟩
    let l := (evalTensorIso V K (𝟙_ (PresheafComplexes M))).hom
    let r := (evalTensorIso V K (deRham (E := E) (M := M))).hom
    have he' : QuasiIso (B.map (G.map a)) := by
      rw [← he]
      exact e'.quasiIso_hom
    have hcmp : B.map (G.map a) ≫ r = l ≫ G.map f := evalTensorIso_naturality V K a
    letI : QuasiIso l := inferInstanceAs (QuasiIso (evalTensorIso V K (𝟙_ (PresheafComplexes M))).hom)
    letI : QuasiIso r := inferInstanceAs (QuasiIso (evalTensorIso V K (deRham (E := E) (M := M))).hom)
    apply (quasiIso_iff_comp_left l (G.map f)).1
    rw [← hcmp]
    infer_instance
  change QuasiIso ((sheafifyForget M).inv.app A ≫ F.map ((ρ_ K).inv ≫ f))
  rw [Functor.map_comp]
  infer_instance

end ResolutionQuasiIso

section AddSmoothMultiplier
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold 𝓘(ℝ, E) ∞ M]
private theorem mulSmoothFormsPresheaf_add (b c : M → ℝ)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ b)
    (hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c) (k : ℕ) :
    mulSmoothFormsPresheaf (fun x => b x + c x) (hb.add hc) k =
      mulSmoothFormsPresheaf b hb k + mulSmoothFormsPresheaf c hc k := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext p x
  exact add_smul _ _ _

end AddSmoothMultiplier

section ResolutionMultipliers

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold 𝓘(ℝ, E) ∞ M]

private noncomputable def formsDegreeIso (k : ℕ) :
    (deRham (E := E) (M := M)).X (.ofNat k) ≅ formsPresheaf (E := E) (M := M) k :=
  (deRhamNat (E := E) (M := M)).extendXIso ComplexShape.embeddingUpNat
    (rfl : ComplexShape.embeddingUpNat.f k = Int.ofNat k)

private noncomputable def formsMultiplier (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) :
    ∀ j : ℤ, (deRham (E := E) (M := M)).X j ⟶ (deRham (E := E) (M := M)).X j
  | .ofNat k =>
      let i := formsDegreeIso (E := E) (M := M) k
      i.hom ≫ mulSmoothFormsPresheaf b b.contMDiff k ≫ i.inv
  | .negSucc _ => 0

private theorem formsMultiplier_add (b c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (j : ℤ) :
    formsMultiplier (b + c) j = formsMultiplier b j + formsMultiplier c j := by
  cases j with
  | ofNat k =>
    simp only [formsMultiplier]
    rw [show mulSmoothFormsPresheaf (b + c) (b + c).contMDiff k =
      mulSmoothFormsPresheaf b b.contMDiff k + mulSmoothFormsPresheaf c c.contMDiff k from
        mulSmoothFormsPresheaf_add b c b.contMDiff c.contMDiff k,
      Preadditive.add_comp, Preadditive.comp_add]
  | negSucc k => simp [formsMultiplier]

private theorem formsMultiplier_zero (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (j : ℤ) (U : Opens M)
    (h : ∀ x ∈ U, b x = 0) : (formsMultiplier b j).app (op U) = 0 := by
  cases j with
  | ofNat k =>
    let i := formsDegreeIso (E := E) (M := M) k
    change i.hom.app _ ≫ (mulSmoothFormsPresheaf b b.contMDiff k).app _ ≫ i.inv.app _ = _
    rw [mulSmoothFormsPresheaf_eq_zero b b.contMDiff k U h, zero_comp, comp_zero]
  | negSucc k => rfl

private theorem formsMultiplier_one (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (j : ℤ) (U : Opens M)
    (h : ∀ x ∈ U, b x = 1) : (formsMultiplier b j).app (op U) = 𝟙 _ := by
  cases j with
  | ofNat k =>
    let i := formsDegreeIso (E := E) (M := M) k
    change i.hom.app _ ≫ (mulSmoothFormsPresheaf b b.contMDiff k).app _ ≫ i.inv.app _ = _
    rw [mulSmoothFormsPresheaf_eq_id b b.contMDiff k U h, Category.id_comp]
    exact congrArg (fun f => f.app (op U)) i.hom_inv_id
  | negSucc k =>
    let V := (evaluation (Opens M)ᵒᵖ RealModules.{u}).obj (op U)
    have hz : IsZero (V.obj ((deRham (E := E) (M := M)).X (Int.negSucc k))) :=
      Functor.map_isZero V ((deRhamNat (E := E) (M := M)).isZero_extend_X
        ComplexShape.embeddingUpNat (Int.negSucc k) (fun i hi => by
          change Int.ofNat i = Int.negSucc k at hi
          contradiction))
    exact hz.eq_of_src _ _

private noncomputable def resolutionDegreeMultiplier (K : PresheafComplexes M) (n : ℤ)
    (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) :
    (K ⊗ deRham (E := E) (M := M)).X n ⟶ (K ⊗ deRham (E := E) (M := M)).X n :=
  mapBifunctorDesc fun p q hpq =>
    (K.X p ◁ formsMultiplier b q) ≫ ιTensorObj K (deRham (E := E) (M := M)) p q n hpq

private theorem resolutionDegreeMultiplier_ι (K : PresheafComplexes M) (n p q : ℤ)
    (h : p + q = n) (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) :
    ιTensorObj K (deRham (E := E) (M := M)) p q n h ≫ resolutionDegreeMultiplier K n b =
      (K.X p ◁ formsMultiplier b q) ≫ ιTensorObj K (deRham (E := E) (M := M)) p q n h := by
  unfold resolutionDegreeMultiplier
  rw [ι_mapBifunctorDesc]

private theorem resolutionDegreeMultiplier_add (K : PresheafComplexes M) (n : ℤ)
    (b c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) :
    resolutionDegreeMultiplier K n (b + c) =
      resolutionDegreeMultiplier K n b + resolutionDegreeMultiplier K n c := by
  apply mapBifunctor.hom_ext
  intro p q hpq
  simp only [Preadditive.comp_add, resolutionDegreeMultiplier_ι, formsMultiplier_add,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]

private theorem resolutionDegreeMultiplier_zero (K : PresheafComplexes M) (n : ℤ)
    (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (U : Opens M) (h : ∀ x ∈ U, b x = 0) :
    (resolutionDegreeMultiplier K n b).app (op U) = 0 := by
  let R := deRham (E := E) (M := M)
  apply (cancel_epi (evalTensorDegree U K R n).hom).1
  apply mapBifunctor.hom_ext
  intro p q hpq
  change p + q = n at hpq
  change ιTensorObj ((evaluateComplex U).obj K) ((evaluateComplex U).obj R) p q n hpq ≫
    ((evalTensorDegree U K R n).hom ≫ (resolutionDegreeMultiplier K n b).app (op U)) = _
  erw [← Category.assoc, evalTensorDegree_ι U K R p q n hpq]
  have hc := congrArg (fun f => f.app (op U)) (resolutionDegreeMultiplier_ι K n p q hpq b)
  change _ ≫ (resolutionDegreeMultiplier K n b).app (op U) =
    ((K.X p).obj (op U) ◁ (formsMultiplier b q).app (op U)) ≫ _ at hc
  erw [hc, formsMultiplier_zero b q U h, MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  erw [comp_zero]
  all_goals rfl

private theorem resolutionDegreeMultiplier_one (K : PresheafComplexes M) (n : ℤ)
    (b : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (U : Opens M) (h : ∀ x ∈ U, b x = 1) :
    (resolutionDegreeMultiplier K n b).app (op U) = 𝟙 _ := by
  let R := deRham (E := E) (M := M)
  apply (cancel_epi (evalTensorDegree U K R n).hom).1
  apply mapBifunctor.hom_ext
  intro p q hpq
  change p + q = n at hpq
  change ιTensorObj ((evaluateComplex U).obj K) ((evaluateComplex U).obj R) p q n hpq ≫
    ((evalTensorDegree U K R n).hom ≫ (resolutionDegreeMultiplier K n b).app (op U)) = _
  erw [← Category.assoc, evalTensorDegree_ι U K R p q n hpq]
  have hc := congrArg (fun f => f.app (op U)) (resolutionDegreeMultiplier_ι K n p q hpq b)
  change _ ≫ (resolutionDegreeMultiplier K n b).app (op U) =
    ((K.X p).obj (op U) ◁ (formsMultiplier b q).app (op U)) ≫ _ at hc
  erw [hc, formsMultiplier_one b q U h, whiskerLeft_id, Category.id_comp]

private theorem sheafify_local_equal {P : Presheaves M} (a b : P ⟶ P) (U : Opens M)
    (h : ∀ V : Opens M, V ≤ U → a.app (op V) = b.app (op V)) :
    ((presheafToSheaf (Opens.grothendieckTopology M) RealModules.{u}).map a).hom.app (op U) =
      ((presheafToSheaf (Opens.grothendieckTopology M) RealModules.{u}).map b).hom.app (op U) := by
  let J := Opens.grothendieckTopology M
  let F := (presheafToSheaf J RealModules.{u}).obj P
  let Q := F.1
  let η := toSheafify J P
  let a' := ((presheafToSheaf J RealModules.{u}).map a).hom
  let b' := ((presheafToSheaf J RealModules.{u}).map b).hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change a'.app (op U) s = b'.app (op U) s
  apply TopCat.Presheaf.section_ext (X := TopCat.of M) F U
  intro x hx
  let S := TopCat.Presheaf.stalkFunctor RealModules.{u} (X := TopCat.of M) x
  letI : IsIso (S.map η) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x RealModules.{u} P
  let t := (asIso (S.map η)).inv (TopCat.Presheaf.germ (X := TopCat.of M) Q U x hx s)
  obtain ⟨V, hVU, hxV, r, hr⟩ := TopCat.Presheaf.exists_le_germ_eq
    (X := TopCat.of M) P t hx
  have hgr : S.map η (TopCat.Presheaf.germ (X := TopCat.of M) P V x hxV r) = TopCat.Presheaf.germ (X := TopCat.of M) Q U x hx s := by
    rw [hr]
    exact congrArg (fun g => g (TopCat.Presheaf.germ (X := TopCat.of M) Q U x hx s)) (asIso (S.map η)).inv_hom_id
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx a',
    ← TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx b', ← hgr]
  let z := TopCat.Presheaf.germ (X := TopCat.of M) P V x hxV r
  change S.map a' (S.map η z) = S.map b' (S.map η z)
  have hnat (f : P ⟶ P) :
      S.map η ≫ S.map (((presheafToSheaf J RealModules.{u}).map f).hom) =
        S.map f ≫ S.map η := by
    rw [← S.map_comp, ← S.map_comp]
    exact congrArg S.map (toSheafify_naturality J f).symm
  calc
    _ = S.map η (S.map a z) := congrArg (fun f => f z) (hnat a)
    _ = S.map η (S.map b z) := by
      dsimp only [z, S]
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV a,
        TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV b, h V hVU]
    _ = _ := (congrArg (fun f => f z) (hnat b)).symm

end ResolutionMultipliers

section ResolutionSoft

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
variable [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem resolution_degree_soft (A : SheafComplexes M) (n : ℤ) :
    IsSoft M (((resolution (M := M) E).obj A).X n) := by
  let K := (forgetComplex M).obj A
  let R := deRham (E := E) (M := M)
  let P := (K ⊗ R).X n
  let G := presheafToSheaf (Opens.grothendieckTopology M) RealModules.{u}
  let F := G.obj P
  let μ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ →+ (F ⟶ F) :=
    AddMonoidHom.mk' (fun b => G.map (resolutionDegreeMultiplier K n b))
      (fun b c => by rw [resolutionDegreeMultiplier_add, Functor.map_add])
  change IsSoft M F
  apply soft_of_multipliers F μ
  · intro b U hb
    change (G.map (resolutionDegreeMultiplier K n b)).hom.app (op U) = 0
    have h := sheafify_local_equal (resolutionDegreeMultiplier K n b) (0 : P ⟶ P) U
      (fun V hV => resolutionDegreeMultiplier_zero K n b V (fun x hx => hb x (hV hx)))
    change (G.map (resolutionDegreeMultiplier K n b)).hom.app (op U) =
      (G.map (0 : P ⟶ P)).hom.app (op U) at h
    rw [Functor.map_zero] at h
    exact h
  · intro b U hb
    change (G.map (resolutionDegreeMultiplier K n b)).hom.app (op U) = 𝟙 _
    have h := sheafify_local_equal (resolutionDegreeMultiplier K n b) (𝟙 P) U
      (fun V hV => resolutionDegreeMultiplier_one K n b V (fun x hx => hb x (hV hx)))
    change (G.map (resolutionDegreeMultiplier K n b)).hom.app (op U) =
      (G.map (𝟙 P)).hom.app (op U) at h
    rw [G.map_id P] at h
    exact h

end ResolutionSoft

end EvaluationAndResolution
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_275858.main := by
  intro E _ _ _ M _ _ _ _ _ A
  exact ⟨OMA.resolution_unit_quasiIso A, OMA.resolution_degree_soft A⟩
