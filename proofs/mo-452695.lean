import OMAStatements.S_mo_452695

open MeasureTheory Metric Set Filter Topology InnerProductSpace Real

private noncomputable abbrev vip := Measure.volumeIoiPow
private abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

namespace MO452695

private lemma hasDerivAt_maxSq (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max 0 s) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ => (max 0 s) ^ 2) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [max_eq_left (mem_Iio.mp hs).le]
    rw [max_eq_left ht.le, mul_zero]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto]
    have hle : ∀ s : ℝ, ‖(max 0 s) ^ 2 - (max (0 : ℝ) 0) ^ 2 - (s - 0) • (0 : ℝ)‖ ≤ s ^ 2 := by
      intro s
      simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        smul_eq_mul, mul_zero, norm_eq_abs, abs_pow]
      rw [sq_abs]
      by_cases hs : 0 ≤ s
      · rw [max_eq_right hs]
      · rw [max_eq_left (not_le.mp hs).le]
        simpa using sq_nonneg s
    have h0 : Tendsto (fun s : ℝ => ‖s - 0‖⁻¹ * s ^ 2) (𝓝 0) (𝓝 0) := by
      have hcon : (fun s : ℝ => ‖s - 0‖⁻¹ * s ^ 2) = fun s => |s| := by
        ext s
        simp only [sub_zero, norm_eq_abs]
        by_cases hs : s = 0
        · subst hs; simp
        · rw [← sq_abs s, sq, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hs).ne', one_mul]
      rw [hcon]
      simpa using continuous_abs.tendsto (0 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_ ?_
    · intro s; positivity
    · intro s
      exact mul_le_mul_of_nonneg_left (hle s) (by positivity)
  · have hev : (fun s : ℝ => (max 0 s) ^ 2) =ᶠ[𝓝 t] fun s => s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [max_eq_right (mem_Ioi.mp hs).le]
    rw [max_eq_right ht.le]
    simpa [pow_one] using ((hasDerivAt_pow 2 t).congr_of_eventuallyEq hev)

private lemma hasFDerivAt_cutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (z : E) :
    HasFDerivAt (fun y : E => (max 0 (R ^ 2 - ‖y‖ ^ 2)) ^ 2)
      ((-4 * max 0 (R ^ 2 - ‖z‖ ^ 2)) • innerSL ℝ z) z := by
  have hnorm : HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have h1 : (fun y : E => ‖y‖ ^ 2) = fun y => inner ℝ y y := by
      ext y; exact (real_inner_self_eq_norm_sq y).symm
    rw [h1]
    refine ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, smul_eq_mul]
    change inner ℝ z v + inner ℝ v z = 2 * inner ℝ z v
    rw [real_inner_comm v z]
    ring
  have hsub : HasFDerivAt (fun y : E => R ^ 2 - ‖y‖ ^ 2) (-((2 : ℝ) • innerSL ℝ z)) z :=
    (hasFDerivAt_const (R ^ 2) z).sub hnorm |>.congr_fderiv (by simp)
  have hcomp := (hasDerivAt_maxSq (R ^ 2 - ‖z‖ ^ 2)).comp_hasFDerivAt z hsub
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [neg_apply, smul_apply, smul_eq_mul]
  change (2 * max 0 (R ^ 2 - ‖z‖ ^ 2)) * -(2 * inner ℝ z v) =
    (-4 * max 0 (R ^ 2 - ‖z‖ ^ 2)) * inner ℝ z v
  ring

private lemma radial_weighted_integral_zero {n : ℕ}
    (u : En n → ℝ)
    (hu : InnerProductSpace.HarmonicOnNhd u univ)
    (x : En n) {R : ℝ} (hR : 0 < R) :
    ∫ z in ball (0 : En n) R,
      (R ^ 2 - ‖z‖ ^ 2) * fderiv ℝ u (x + z) z = 0 := by
  let toLpL : (Fin (n + 1) → ℝ) →L[ℝ] En n :=
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearMap
  have htoLpL : ∀ w, toLpL w = WithLp.toLp 2 w := fun _ => rfl
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hb_eq : ∀ i : Fin (n + 1), b i = WithLp.toLp 2 (Pi.single i 1) := by
    intro i; ext j
    simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm]
  have hu_c2 : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.mpr fun z => (hu z (mem_univ z)).1
  have hu_lap : ∀ z, Laplacian.laplacian u z = 0 := fun z =>
    (hu z (mem_univ z)).2.eq_of_nhds
  let df : En n → En n →L[ℝ] ℝ := fderiv ℝ u
  have hdf_c1 : ContDiff ℝ 1 df := hu_c2.fderiv_right (by norm_num)
  have hdf_diff : ∀ z, HasFDerivAt df (fderiv ℝ df z) z := fun z =>
    (hdf_c1.differentiable one_ne_zero z).hasFDerivAt
  let ψ : En n → ℝ := fun z => (max 0 (R ^ 2 - ‖z‖ ^ 2)) ^ 2
  let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i w =>
    ψ (toLpL w) * df (x + toLpL w) (b i)
  let F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun i w =>
    df (x + toLpL w) (b i) •
        (((-4 * max 0 (R ^ 2 - ‖toLpL w‖ ^ 2)) • innerSL ℝ (toLpL w)).comp toLpL) +
      ψ (toLpL w) •
        (((fderiv ℝ df (x + toLpL w)).flip (b i)).comp toLpL)
  have hFd : ∀ w, ∀ i, HasFDerivAt (F i) (F' i w) w := by
    intro w i
    have hψ : HasFDerivAt (fun w' => ψ (toLpL w'))
        (((-4 * max 0 (R ^ 2 - ‖toLpL w‖ ^ 2)) • innerSL ℝ (toLpL w)).comp toLpL) w :=
      (hasFDerivAt_cutoff R (toLpL w)).comp w toLpL.hasFDerivAt
    have hcomp : HasFDerivAt (fun w' => x + toLpL w') toLpL w := by
      refine ((hasFDerivAt_const x w).add toLpL.hasFDerivAt).congr_fderiv ?_
      ext v; simp
    have hdf1 : HasFDerivAt (fun w' => df (x + toLpL w'))
        ((fderiv ℝ df (x + toLpL w)).comp toLpL) w :=
      (hdf_diff (x + toLpL w)).comp w hcomp
    have hdf2 : HasFDerivAt (fun w' => df (x + toLpL w') (b i))
        (((fderiv ℝ df (x + toLpL w)).flip (b i)).comp toLpL) w := by
      let ev : (En n →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (b i)
      refine (ev.hasFDerivAt.comp w hdf1).congr_fderiv ?_
      ext v
      simp [ev, ContinuousLinearMap.flip_apply]
    refine (hψ.mul hdf2).congr_fderiv ?_
    ext v
    simp only [F', add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  let a : Fin (n + 1) → ℝ := fun _ => -R
  let bvec : Fin (n + 1) → ℝ := fun _ => R
  have hle : a ≤ bvec := fun _ => by linarith
  have hcont : ∀ i, ContinuousOn (F i) (Icc a bvec) := fun i =>
    (continuous_iff_continuousAt.mpr fun w => (hFd w i).continuousAt).continuousOn
  have hDF_eq : ∀ w, (∑ i : Fin (n + 1), F' i w (Pi.single i 1)) =
      -4 * max 0 (R ^ 2 - ‖toLpL w‖ ^ 2) * df (x + toLpL w) (toLpL w) := by
    intro w
    let z : En n := toLpL w
    have hdiv_part1 : (∑ i : Fin (n + 1), df (x + z) (b i) *
        ((-4 * max 0 (R ^ 2 - ‖z‖ ^ 2)) * inner ℝ z (b i))) =
        -4 * max 0 (R ^ 2 - ‖z‖ ^ 2) * df (x + z) z := by
      have hlin : (∑ i : Fin (n + 1), inner ℝ z (b i) * df (x + z) (b i)) = df (x + z) z := by
        conv_rhs => arg 2; rw [← b.sum_repr z]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply, real_inner_comm]
      calc (∑ i : Fin (n + 1), df (x + z) (b i) *
              ((-4 * max 0 (R ^ 2 - ‖z‖ ^ 2)) * inner ℝ z (b i)))
          = (-4 * max 0 (R ^ 2 - ‖z‖ ^ 2)) *
              (∑ i : Fin (n + 1), inner ℝ z (b i) * df (x + z) (b i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = -4 * max 0 (R ^ 2 - ‖z‖ ^ 2) * df (x + z) z := by rw [hlin]
    have hdiv_part2 : (∑ i : Fin (n + 1), ψ z * fderiv ℝ df (x + z) (b i) (b i)) = 0 := by
      have hlap_sum : (∑ i : Fin (n + 1), fderiv ℝ df (x + z) (b i) (b i)) = 0 := by
        have h := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) (x + z)
        rw [hu_lap (x + z)] at h
        refine (Finset.sum_congr rfl fun i _ => ?_).trans h.symm
        rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv u (x + z) (b i) (b i)]
        rfl
      rw [← Finset.mul_sum, hlap_sum, mul_zero]
    have hsum : (∑ i : Fin (n + 1), F' i w (Pi.single i 1)) =
        (∑ i : Fin (n + 1), df (x + z) (b i) *
          ((-4 * max 0 (R ^ 2 - ‖z‖ ^ 2)) * inner ℝ z (b i))) +
        (∑ i : Fin (n + 1), ψ z * fderiv ℝ df (x + z) (b i) (b i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F', z, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul, htoLpL, ← hb_eq i]
      rfl
    rw [hsum, hdiv_part1, hdiv_part2, add_zero]
  have hDF_cont : Continuous (fun w => ∑ i : Fin (n + 1), F' i w (Pi.single i 1)) := by
    simp_rw [hDF_eq]
    have hcont_df : Continuous (fun z : En n => df (x + z) z) :=
      (hdf_c1.continuous.comp (continuous_const.add continuous_id)).clm_apply continuous_id
    fun_prop
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a bvec hle
    F F' ∅ countable_empty hcont (fun w _ i => hFd w i)
    (hDF_cont.integrableOn_Icc)
  have hfaces : ∀ i : Fin (n + 1),
      (∫ y in Icc (a ∘ i.succAbove) (bvec ∘ i.succAbove), F i (i.insertNth (bvec i) y)) = 0 ∧
      (∫ y in Icc (a ∘ i.succAbove) (bvec ∘ i.succAbove), F i (i.insertNth (a i) y)) = 0 := by
    intro i
    have hzero_face : ∀ (c : ℝ) (hc : c ^ 2 = R ^ 2) (y : Fin n → ℝ),
        F i (i.insertNth c y) = 0 := by
      intro c hc y
      have hsq_le : R ^ 2 ≤ ‖toLpL (i.insertNth c y)‖ ^ 2 := by
        rw [htoLpL, PiLp.norm_sq_eq_of_L2]
        simp only [norm_eq_abs, sq_abs]
        exact le_trans (by rw [← hc, Fin.insertNth_apply_same])
          (Finset.single_le_sum (f := fun j => (i.insertNth c y j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      have hmax0 : max 0 (R ^ 2 - ‖toLpL (i.insertNth c y)‖ ^ 2) = 0 :=
        max_eq_left (sub_nonpos.mpr hsq_le)
      dsimp only [F, ψ]
      rw [hmax0, sq, zero_mul, zero_mul]
    constructor
    · simp_rw [hzero_face (bvec i) (by simp [bvec])]
      exact integral_zero _ _
    · simp_rw [hzero_face (a i) (by simp [a])]
      exact integral_zero _ _
  have hrhs_zero : (∑ i : Fin (n + 1),
      ((∫ y in Icc (a ∘ i.succAbove) (bvec ∘ i.succAbove), F i (i.insertNth (bvec i) y)) -
        ∫ y in Icc (a ∘ i.succAbove) (bvec ∘ i.succAbove), F i (i.insertNth (a i) y))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hfaces i with ⟨h1, h2⟩
    rw [h1, h2, sub_self]
  rw [hrhs_zero] at hdiv
  simp_rw [hDF_eq] at hdiv
  have heq_E : ∫ z in WithLp.toLp 2 '' Icc a bvec,
      -4 * max 0 (R ^ 2 - ‖z‖ ^ 2) * df (x + z) z = 0 := by
    have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin (n + 1) → ℝ) →
        En n) volume volume :=
      PiLp.volume_preserving_toLp (Fin (n + 1))
    have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin (n + 1) → ℝ) →
        En n) :=
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
    have htr := hmp.setIntegral_preimage_emb hemb
      (fun z : En n => -4 * max 0 (R ^ 2 - ‖z‖ ^ 2) * df (x + z) z)
      (WithLp.toLp 2 '' Icc a bvec)
    have hpre : (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → En n) ⁻¹'
        (WithLp.toLp 2 '' Icc a bvec) = Icc a bvec :=
      preimage_image_eq _ (WithLp.toLp_injective 2)
    rw [hpre] at htr
    rw [← htr]
    exact hdiv
  have hball_sub : ball (0 : En n) R ⊆
      WithLp.toLp 2 '' Icc a bvec := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hcoord : ∀ i : Fin (n + 1), |z i| < R := fun i => by
      have h1 : ‖z i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i
      rw [norm_eq_abs] at h1
      exact h1.trans_lt hz
    exact ⟨z.ofLp, ⟨fun i => (abs_le.mp (hcoord i).le).1, fun i => (abs_le.mp (hcoord i).le).2⟩, rfl⟩
  have himg_meas : MeasurableSet (WithLp.toLp 2 '' Icc a bvec) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding.measurableSet_image.mpr
      measurableSet_Icc
  have hzero_outside : ∀ z ∈ WithLp.toLp 2 '' Icc a bvec,
      z ∉ ball (0 : En n) R →
      -4 * max 0 (R ^ 2 - ‖z‖ ^ 2) * df (x + z) z = 0 := by
    intro z _ hz
    rw [mem_ball_zero_iff, not_lt] at hz
    have hsq : R ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    simp [max_eq_left (sub_nonpos.mpr hsq)]
  have hball_eq_box : (∫ z in ball (0 : En n) R,
      -4 * max 0 (R ^ 2 - ‖z‖ ^ 2) * df (x + z) z) = 0 := by
    refine Eq.trans ?_ heq_E
    rw [← integral_indicator measurableSet_ball, ← integral_indicator himg_meas]
    congr 1 with z
    by_cases hz_ball : z ∈ ball (0 : En n) R
    · rw [indicator_of_mem hz_ball, indicator_of_mem (hball_sub hz_ball)]
    · rw [indicator_of_notMem hz_ball]
      by_cases hz_box : z ∈ WithLp.toLp 2 '' Icc a bvec
      · rw [indicator_of_mem hz_box, hzero_outside z hz_box hz_ball]
      · rw [indicator_of_notMem hz_box]
  have heq_E := hball_eq_box
  have hfactor : ∫ z in ball (0 : En n) R,
      -4 * max 0 (R ^ 2 - ‖z‖ ^ 2) * df (x + z) z =
      -4 * ∫ z in ball (0 : En n) R,
        (R ^ 2 - ‖z‖ ^ 2) * df (x + z) z := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    rw [mem_ball_zero_iff] at hz
    have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
    rw [max_eq_right (sub_nonneg.mpr hsq)]
    ring
  rw [hfactor] at heq_E
  linarith

private lemma integral_ball_eq_polar {n : ℕ}
    (g : En n → ℝ) {R : ℝ} (hR : 0 < R) (hc : Continuous g) :
    (∫ z in ball (0 : En n) R, g z) =
      ∫ r in Ioo (0 : ℝ) R, r ^ n *
        ∫ ω : sphere (0 : En n) 1,
          g (r • ω.1) ∂(volume.toSphere) := by
  let E := En n
  have : Nontrivial E := ⟨⟨WithLp.toLp 2 (fun _ => 1), 0, by
    intro h; have := congrArg (fun v : E => v 0) h; simp at this⟩⟩
  have hdim : Module.finrank ℝ E - 1 = n := by simp [E]
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hemb : MeasurableEmbedding (homeomorphUnitSphereProd E) :=
    (homeomorphUnitSphereProd E).measurableEmbedding
  have hstep1 : (∫ z in ball (0 : E) R, g z) =
      ∫ z : ({(0 : E)}ᶜ : Set E), (ball (0 : E) R).indicator g z.1
        ∂((volume : Measure E).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl
      (fun z => (ball (0 : E) R).indicator g z),
      restrict_compl_singleton, integral_indicator measurableSet_ball]
  have hstep2 : (∫ z : ({(0 : E)}ᶜ : Set E), (ball (0 : E) R).indicator g z.1
        ∂((volume : Measure E).comap Subtype.val)) =
      ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ),
        (univ ×ˢ Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator
          (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => g (p.2.1 • p.1.1)) p
        ∂((volume : Measure E).toSphere.prod (vip n)) := by
    have hcomp := hmp.integral_comp hemb
      (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
        (univ ×ˢ Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator
          (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => g (p.2.1 • p.1.1)) p)
    rw [hdim] at hcomp
    rw [← hcomp]
    congr 1 with z
    by_cases hz : z.1 ∈ ball (0 : E) R
    · rw [indicator_of_mem hz, indicator_of_mem]
      · congr 1
        calc z.1 = ((homeomorphUnitSphereProd E).symm (homeomorphUnitSphereProd E z)).1 := by
              rw [Homeomorph.symm_apply_apply]
          _ = (homeomorphUnitSphereProd E z).2.1 • (homeomorphUnitSphereProd E z).1.1 :=
              homeomorphUnitSphereProd_symm_apply_coe E (homeomorphUnitSphereProd E z)
      · refine ⟨mem_univ _, mem_Iio.mpr (Subtype.coe_lt_coe.mp ?_)⟩
        rw [homeomorphUnitSphereProd_apply_snd_coe E z]
        exact mem_ball_zero_iff.mp hz
    · rw [indicator_of_notMem hz, indicator_of_notMem]
      intro h
      have hlt : (homeomorphUnitSphereProd E z).2 < ⟨R, hR⟩ := h.2
      exact hz (mem_ball_zero_iff.mpr (by
        rw [← homeomorphUnitSphereProd_apply_snd_coe E z]
        exact Subtype.coe_lt_coe.mpr hlt))
  rw [hstep1, hstep2, integral_indicator (MeasurableSet.univ.prod measurableSet_Iio)]
  have hcont_p : Continuous (fun p : Ioi (0 : ℝ) × sphere (0 : E) 1 => g (p.1.1 • p.2.1)) :=
    hc.comp ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd))
  have hbound : ∃ C : ℝ, ∀ p ∈ Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) ×ˢ (univ : Set (sphere (0 : E) 1)),
      ‖g (p.1.1 • p.2.1)‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_closedBall (0 : E) R |>.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C, fun p hp => hC (p.1.1 • p.2.1) ?_⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_abs, abs_of_pos p.1.2]
    have hnorm1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
    rw [hnorm1, mul_one]
    exact hp.1.le
  obtain ⟨C, hC⟩ := hbound
  have hmeas_fin : (vip n |>.prod (volume : Measure E).toSphere)
      (Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) ×ˢ (univ : Set (sphere (0 : E) 1))) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by
      rw [Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.ofReal_lt_top) (measure_lt_top _ _)
  have hint_prod : IntegrableOn (fun p : Ioi (0 : ℝ) × sphere (0 : E) 1 => g (p.1.1 • p.2.1))
      (Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) ×ˢ (univ : Set (sphere (0 : E) 1)))
      ((vip n).prod (volume : Measure E).toSphere) :=
    IntegrableOn.of_bound hmeas_fin hcont_p.aestronglyMeasurable C
      (ae_restrict_of_forall_mem (measurableSet_Iio.prod MeasurableSet.univ) hC)
  have hswap := setIntegral_prod_swap
    (μ := (volume : Measure E).toSphere) (ν := vip n)
    (univ : Set (sphere (0 : E) 1)) (Iio (⟨R, hR⟩ : Ioi (0 : ℝ)))
    (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => g (p.2.1 • p.1.1))
  rw [← hswap]
  change (∫ p in Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) ×ˢ (univ : Set (sphere (0 : E) 1)),
    g (p.1.1 • p.2.1) ∂(vip n).prod (volume : Measure E).toSphere) = _
  rw [setIntegral_prod _ hint_prod]
  let H : ℝ → ℝ := fun r => ∫ ω : sphere (0 : E) 1, g (r • ω.1) ∂(volume : Measure E).toSphere
  have hH_eq : ∫ r in Iio (⟨R, hR⟩ : Ioi (0 : ℝ)),
      (∫ ω in (univ : Set (sphere (0 : E) 1)), g (r.1 • ω.1) ∂(volume : Measure E).toSphere)
      ∂vip n =
      ∫ r in Iio (⟨R, hR⟩ : Ioi (0 : ℝ)), H r.1 ∂vip n := by
    refine setIntegral_congr_fun measurableSet_Iio fun r _ => ?_
    simp [H]
  rw [hH_eq, ← integral_indicator measurableSet_Iio]
  have hwd : ∫ r : Ioi (0 : ℝ), (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator (fun r => H r.1) r
      ∂vip n =
      ∫ r : Ioi (0 : ℝ), toNNReal (r.1 ^ n) •
        (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator (fun r => H r.1) r
      ∂(volume.comap Subtype.val) := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul]
    exact (measurable_subtype_coe.pow_const n).real_toNNReal
  have hsub_ind : (fun r : Ioi (0 : ℝ) =>
      toNNReal (r.1 ^ n) •
        (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator (fun r => H r.1) r) =
      fun r : Ioi (0 : ℝ) => toNNReal (r.1 ^ n) • (Iio R).indicator H r.1 := by
    ext r
    by_cases h1 : r.1 < R
    · have h2 : r < ⟨R, hR⟩ := Subtype.coe_lt_coe.mp h1
      simp [indicator, mem_Iio, h1, h2]
    · have h2 : ¬ r < ⟨R, hR⟩ := fun h => h1 (Subtype.coe_lt_coe.mpr h)
      simp [indicator, mem_Iio, h1, h2]
  rw [hwd, hsub_ind, integral_subtype_comap measurableSet_Ioi fun r : ℝ =>
    toNNReal (r ^ n) • (Iio R).indicator H r]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  by_cases hr0 : 0 < r
  · by_cases hrR : r < R
    · simp only [indicator, mem_Ioi, mem_Iio, mem_Ioo, hr0, hrR, and_self, ↓reduceIte,
        NNReal.smul_def, smul_eq_mul, coe_toNNReal _ (pow_nonneg hr0.le n)]
      rfl
    · simp [hr0, hrR]
  · simp [hr0]

private lemma ball_mvp {n : ℕ}
    (u : En n → ℝ)
    (hu : InnerProductSpace.HarmonicOnNhd u univ)
    (x : En n) {R : ℝ} (hR : 0 < R) :
    (∫ y in ball x R, u y) =
      u x * (volume.real (ball (0 : En n) R)) := by
  let E := En n
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have : Nontrivial E :=
    ⟨⟨WithLp.toLp 2 (fun _ => 1), 0, by
      intro h; have := congrArg (fun v : E => v 0) h; simp at this⟩⟩
  have hu_c2 : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.mpr fun z => (hu z (mem_univ z)).1
  have hu_cont : Continuous u := hu_c2.continuous
  let df : E → E →L[ℝ] ℝ := fderiv ℝ u
  have hdf_cont : Continuous df := (hu_c2.fderiv_right (m := 1) (by norm_num)).continuous
  let h : ℝ → ℝ := fun r => ∫ ω : sphere (0 : E) 1, u (x + r • ω.1) ∂σ
  let h' : ℝ → ℝ := fun r => ∫ ω : sphere (0 : E) 1, df (x + r • ω.1) ω.1 ∂σ
  have hderiv : ∀ r : ℝ, HasDerivAt h (h' r) r := by
    intro r
    let s := ball r 1
    have hs : s ∈ 𝓝 r := ball_mem_nhds r one_pos
    have hK_bound : ∃ M : ℝ, ∀ y ∈ closedBall x (|r| + 1), ‖df y‖ ≤ M :=
      isCompact_closedBall x (|r| + 1) |>.exists_bound_of_continuousOn hdf_cont.continuousOn
    obtain ⟨M, hM⟩ := hK_bound
    have hF_meas : ∀ᶠ t in 𝓝 r,
        AEStronglyMeasurable (fun ω : sphere (0 : E) 1 => u (x + t • ω.1)) σ :=
      Eventually.of_forall fun t =>
        (by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
          u (x + t • ω.1)).aestronglyMeasurable
    have hF_int : Integrable (fun ω : sphere (0 : E) 1 => u (x + r • ω.1)) σ :=
      (by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
        u (x + r • ω.1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF'_meas : AEStronglyMeasurable
        (fun ω : sphere (0 : E) 1 => df (x + r • ω.1) ω.1) σ :=
      (by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
        df (x + r • ω.1) ω.1).aestronglyMeasurable
    have h_bound : ∀ᵐ ω ∂σ, ∀ t ∈ s, ‖df (x + t • ω.1) ω.1‖ ≤ M := by
      refine Eventually.of_forall fun ω t ht => ?_
      have hnorm1 : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
      have hmem : x + t • ω.1 ∈ closedBall x (|r| + 1) := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hnorm1, mul_one,
          norm_eq_abs]
        have ht' : |t - r| < 1 := by simpa [s, dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t r]
      calc ‖df (x + t • ω.1) ω.1‖
          ≤ ‖df (x + t • ω.1)‖ * ‖ω.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖df (x + t • ω.1)‖ := by rw [hnorm1, mul_one]
        _ ≤ M := hM _ hmem
    have h_diff : ∀ᵐ ω ∂σ, ∀ t ∈ s, HasDerivAt (fun t' => u (x + t' • ω.1)) (df (x + t • ω.1) ω.1) t := by
      refine Eventually.of_forall fun ω t _ => ?_
      have hlin : HasDerivAt (fun t' : ℝ => x + t' • ω.1) ω.1 t :=
        ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const ω.1)).congr_deriv
          (by simp)
      have hfu : HasFDerivAt u (df (x + t • ω.1)) (x + t • ω.1) :=
        (hu_c2.differentiable two_ne_zero _).hasFDerivAt
      exact hfu.comp_hasDerivAt t hlin
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound (integrable_const M) h_diff).2
  have hh'_cont : Continuous h' := by
    rw [continuous_iff_continuousAt]
    intro r₀
    obtain ⟨M, hM⟩ := isCompact_closedBall x (|r₀| + 1) |>.exists_bound_of_continuousOn hdf_cont.continuousOn
    refine continuousAt_of_dominated (bound := fun _ : sphere (0 : E) 1 => M) ?_ ?_
      (integrable_const M) ?_
    · refine Eventually.of_forall fun t => ?_
      exact (by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
        df (x + t • ω.1) ω.1).aestronglyMeasurable
    · refine eventually_of_mem (ball_mem_nhds r₀ one_pos) fun t ht => ?_
      refine Eventually.of_forall fun ω => ?_
      have hnorm1 : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
      have hmem : x + t • ω.1 ∈ closedBall x (|r₀| + 1) := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hnorm1, mul_one,
          norm_eq_abs]
        have ht' : |t - r₀| < 1 := by simpa [dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t r₀]
      calc ‖df (x + t • ω.1) ω.1‖
          ≤ ‖df (x + t • ω.1)‖ * ‖ω.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖df (x + t • ω.1)‖ := by rw [hnorm1, mul_one]
        _ ≤ M := hM _ hmem
    · refine Eventually.of_forall fun ω => ?_
      exact (by fun_prop : Continuous fun t : ℝ => df (x + t • ω.1) ω.1).continuousAt
  have hF_zero : ∀ S : ℝ, 0 < S →
      ∫ r in (0 : ℝ)..S, (S ^ 2 - r ^ 2) * (r ^ (n + 1) * h' r) = 0 := by
    intro S hS
    have hrad := radial_weighted_integral_zero u hu x hS
    have hcont_g : Continuous (fun z : E => (S ^ 2 - ‖z‖ ^ 2) * df (x + z) z) := by
      have hc1 : Continuous (fun z : E => df (x + z) z) :=
        (hdf_cont.comp (continuous_const.add continuous_id)).clm_apply continuous_id
      fun_prop
    rw [integral_ball_eq_polar (fun z => (S ^ 2 - ‖z‖ ^ 2) * df (x + z) z) hS hcont_g] at hrad
    rw [intervalIntegral.integral_of_le hS.le,
      integral_Ioc_eq_integral_Ioo (f := fun r => (S ^ 2 - r ^ 2) * (r ^ (n + 1) * h' r))]
    refine Eq.trans ?_ hrad
    refine setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) S)) fun r _ => ?_
    have hsmul : ∫ ω : sphere (0 : E) 1, (S ^ 2 - ‖r • ω.1‖ ^ 2) * df (x + r • ω.1) (r • ω.1) ∂σ =
        (S ^ 2 - r ^ 2) * r * h' r := by
      have hpt : ∀ ω : sphere (0 : E) 1,
          (S ^ 2 - ‖r • ω.1‖ ^ 2) * df (x + r • ω.1) (r • ω.1) =
          ((S ^ 2 - r ^ 2) * r) * df (x + r • ω.1) ω.1 := by
        intro ω
        have hnorm1 : ‖ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
        rw [norm_smul, hnorm1, mul_one, norm_eq_abs, sq_abs, map_smul, smul_eq_mul]
        ring
      simp_rw [hpt, integral_const_mul]
      rfl
    rw [hsmul]
    ring
  have hG_zero : ∀ S : ℝ, 0 < S → ∫ r in (0 : ℝ)..S, r ^ (n + 1) * h' r = 0 := by
    intro S hS
    let G1 : ℝ → ℝ := fun T => ∫ r in (0 : ℝ)..T, r ^ (n + 1) * h' r
    let G2 : ℝ → ℝ := fun T => ∫ r in (0 : ℝ)..T, r ^ (n + 3) * h' r
    have hG1_deriv : ∀ T : ℝ, HasDerivAt G1 (T ^ (n + 1) * h' T) T := fun T =>
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_pow (n + 1) |>.mul hh'_cont).intervalIntegrable _ _)
        ((continuous_pow (n + 1) |>.mul hh'_cont).stronglyMeasurableAtFilter _ _)
        ((continuous_pow (n + 1) |>.mul hh'_cont).continuousAt)
    have hG2_deriv : ∀ T : ℝ, HasDerivAt G2 (T ^ (n + 3) * h' T) T := fun T =>
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_pow (n + 3) |>.mul hh'_cont).intervalIntegrable _ _)
        ((continuous_pow (n + 3) |>.mul hh'_cont).stronglyMeasurableAtFilter _ _)
        ((continuous_pow (n + 3) |>.mul hh'_cont).continuousAt)
    let F : ℝ → ℝ := fun T => T ^ 2 * G1 T - G2 T
    have hF_deriv : HasDerivAt F (2 * S * G1 S) S := by
      have hsq : HasDerivAt (fun T : ℝ => T ^ 2) (2 * S) S := by
        simpa [pow_one] using hasDerivAt_pow 2 S
      have hm := hsq.mul (hG1_deriv S)
      exact (hm.sub (hG2_deriv S)).congr_deriv (by ring)
    have hF_ev : F =ᶠ[𝓝 S] 0 := by
      filter_upwards [Ioi_mem_nhds hS] with T hT
      have hsub : F T = ∫ r in (0 : ℝ)..T, (T ^ 2 - r ^ 2) * (r ^ (n + 1) * h' r) := by
        have h1 : IntervalIntegrable (fun r => T ^ 2 * (r ^ (n + 1) * h' r)) volume 0 T :=
          (continuous_const.mul (continuous_pow (n + 1) |>.mul hh'_cont)).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun r => r ^ (n + 3) * h' r) volume 0 T :=
          (continuous_pow (n + 3) |>.mul hh'_cont).intervalIntegrable _ _
        have hcon : (fun r => (T ^ 2 - r ^ 2) * (r ^ (n + 1) * h' r)) =
            fun r => T ^ 2 * (r ^ (n + 1) * h' r) - r ^ (n + 3) * h' r := by
          ext r; ring
        rw [hcon, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
      rw [hsub, hF_zero T hT]
      rfl
    have hF_d0 : HasDerivAt F 0 S := (hasDerivAt_const S 0).congr_of_eventuallyEq hF_ev
    have hEq := hF_deriv.unique hF_d0
    have h2S : 2 * S ≠ 0 := by positivity
    exact (mul_eq_zero.mp hEq).resolve_left h2S
  have hh'_zero : ∀ r : ℝ, 0 < r → h' r = 0 := by
    intro r hr
    let G1 : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, t ^ (n + 1) * h' t
    have hG1_deriv : HasDerivAt G1 (r ^ (n + 1) * h' r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_pow (n + 1) |>.mul hh'_cont).intervalIntegrable _ _)
        ((continuous_pow (n + 1) |>.mul hh'_cont).stronglyMeasurableAtFilter _ _)
        ((continuous_pow (n + 1) |>.mul hh'_cont).continuousAt)
    have hG1_ev : G1 =ᶠ[𝓝 r] 0 := by
      filter_upwards [Ioi_mem_nhds hr] with T hT
      exact hG_zero T hT
    have hEq := hG1_deriv.unique ((hasDerivAt_const r 0).congr_of_eventuallyEq hG1_ev)
    exact (mul_eq_zero.mp hEq).resolve_left (pow_ne_zero (n + 1) hr.ne')
  have hsphere_mvp : ∀ r : ℝ, 0 ≤ r → h r = u x * σ.real univ := by
    intro r hr
    have hftc : ∫ t in (0 : ℝ)..r, h' t = h r - h 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hh'_cont.intervalIntegrable _ _)
    have hint0 : ∫ t in (0 : ℝ)..r, h' t = 0 := by
      rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
      rw [setIntegral_congr_fun measurableSet_Ioo fun t ht => hh'_zero t ht.1]
      simp
    have h0_eq : h 0 = u x * σ.real univ := by
      simp [h, zero_smul, integral_const, smul_eq_mul, mul_comm]
    linarith
  have htrans : (∫ y in ball x R, u y) = ∫ z in ball (0 : E) R, u (x + z) := by
    have hpre : (fun z : E => x + z) ⁻¹' ball x R = ball 0 R := by
      ext z; simp [dist_eq_norm]
    have hmp : MeasurePreserving (fun z : E => x + z) volume volume :=
      measurePreserving_add_left volume x
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x) u (ball x R), hpre]
  rw [htrans, integral_ball_eq_polar (fun z => u (x + z)) hR
    (hu_cont.comp (continuous_const.add continuous_id))]
  have hvol_polar : volume.real (ball (0 : E) R) =
      ∫ r in Ioo (0 : ℝ) R, r ^ n * σ.real univ := by
    have h1 := integral_ball_eq_polar (fun _ : E => (1 : ℝ)) hR continuous_const
    have h1_lhs : (∫ z in ball (0 : E) R, (1 : ℝ)) =
        (volume : Measure E).real (ball (0 : E) R) := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
      rfl
    rw [h1_lhs] at h1
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    rw [integral_const, smul_eq_mul, mul_one]
  rw [hvol_polar, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr_eq : ∫ ω : sphere (0 : E) 1, u (x + r • ω.1) ∂σ = u x * σ.real univ :=
    hsphere_mvp r hr.1.le
  rw [hr_eq]
  ring

private lemma bernoulli_one_sub {d : ℕ} {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (d : ℝ) * t ≤ (1 - t) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hnonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hmul : (1 - (d : ℝ) * t) * (1 - t) ≤ (1 - t) ^ d * (1 - t) :=
      mul_le_mul_of_nonneg_right ih hnonneg
    have hdrop : 1 - ((d + 1 : ℕ) : ℝ) * t ≤ (1 - (d : ℝ) * t) * (1 - t) := by
      push_cast
      have hsq : 0 ≤ (d : ℝ) * t ^ 2 := by positivity
      linarith
    calc 1 - ((d + 1 : ℕ) : ℝ) * t
        ≤ (1 - (d : ℝ) * t) * (1 - t) := hdrop
      _ ≤ (1 - t) ^ d * (1 - t) := hmul
      _ = (1 - t) ^ (d + 1) := by ring

private lemma lipschitz_of_ball_mvp {n : ℕ} (v : En n → ℝ)
    (hv_cont : Continuous v)
    (hv_mvp : ∀ x : En n, ∀ R > 0,
      (∫ y in ball x R, v y) =
        v x * volume.real (ball (0 : En n) R))
    {α β : ℝ} (hα : 0 ≤ α) (hbound : ∀ z, v z ≤ α * ‖z‖ + β) :
    ∀ x y, |v y - v x| ≤ ((n + 1 : ℕ) : ℝ) * α * ‖x - y‖ := by
  let E := En n
  have : Nontrivial E := ⟨⟨WithLp.toLp 2 (fun _ => 1), 0, by
    intro h; have := congrArg (fun q : E => q 0) h; simp at this⟩⟩
  have hdim : Module.finrank ℝ E = n + 1 := by simp [E]
  have hvol_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
      measure_ball_lt_top.ne
  have hvol_scale : ∀ R : ℝ, 0 < R →
      (volume : Measure E).real (ball (0 : E) R) =
        R ^ (n + 1) * (volume : Measure E).real (ball (0 : E) 1) := by
    intro R hR
    rw [measureReal_def, measureReal_def, (volume : Measure E).addHaar_ball_of_pos 0 hR,
      hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  have hone_side : ∀ x y : E, v y - v x ≤ ((n + 1 : ℕ) : ℝ) * α * ‖x - y‖ := by
    intro x y
    let r : ℝ := ‖x - y‖
    have hr0 : 0 ≤ r := norm_nonneg _
    let C0 : ℝ := α * max ‖x‖ ‖y‖ + β - v x
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hR_ex : ∃ R : ℝ, r < R ∧ ((n + 1 : ℕ) : ℝ) * r * |C0| < ε * R := by
      refine ⟨max (r + 1) ((((n + 1 : ℕ) : ℝ) * r * |C0| + 1) / ε), ?_, ?_⟩
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · have hle : (((n + 1 : ℕ) : ℝ) * r * |C0| + 1) / ε ≤
            max (r + 1) ((((n + 1 : ℕ) : ℝ) * r * |C0| + 1) / ε) := le_max_right _ _
        have hmul : ((n + 1 : ℕ) : ℝ) * r * |C0| + 1 ≤
            ε * max (r + 1) ((((n + 1 : ℕ) : ℝ) * r * |C0| + 1) / ε) :=
          (div_le_iff₀' hε).mp hle
        linarith
    obtain ⟨R, hR_gt, hR_eps⟩ := hR_ex
    have hR : 0 < R := lt_of_le_of_lt hr0 hR_gt
    have hRsub : 0 < R - r := sub_pos.mpr hR_gt
    let S : ℝ := R + max ‖x‖ ‖y‖
    let M : ℝ := α * S + β
    let w : E → ℝ := fun z => M - v z
    have hw_nonneg : ∀ z ∈ ball y R, 0 ≤ w z := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      have hzn : ‖z‖ ≤ S := calc
        ‖z‖ = ‖(z - y) + y‖ := by simp
        _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ R + max ‖x‖ ‖y‖ := add_le_add hz.le (le_max_right _ _)
      have hle := hbound z
      have hmul : α * ‖z‖ ≤ α * S := mul_le_mul_of_nonneg_left hzn hα
      dsimp [w, M]
      linarith
    have hw_x_nonneg : 0 ≤ w x := by
      have hxn : ‖x‖ ≤ S := by dsimp [S]; linarith [le_max_left ‖x‖ ‖y‖]
      have hmul : α * ‖x‖ ≤ α * S := mul_le_mul_of_nonneg_left hxn hα
      have hle := hbound x
      dsimp [w, M]
      linarith
    have hsub_ball : ball x (R - r) ⊆ ball y R := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz ⊢
      calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by congr 1; abel
        _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
        _ < R := by linarith [hz]
    have hw_int_y : IntegrableOn w (ball y R) :=
      (continuous_const.sub hv_cont).continuousOn.integrableOn_compact
        (isCompact_closedBall y R) |>.mono_set ball_subset_closedBall
    have hset_le : ∫ z in ball x (R - r), w z ≤ ∫ z in ball y R, w z :=
      setIntegral_mono_set hw_int_y (ae_restrict_of_forall_mem measurableSet_ball hw_nonneg)
        (LE.le.eventuallyLE hsub_ball)
    have hw_mvp : ∀ p : E, ∀ rad : ℝ, 0 < rad →
        ∫ z in ball p rad, w z = w p * (volume : Measure E).real (ball (0 : E) rad) := by
      intro p rad hrad
      have h1 : ∫ z in ball p rad, (M - v z) =
          (∫ z in ball p rad, (M : ℝ)) - ∫ z in ball p rad, v z := by
        refine integral_sub ?_ ?_
        · exact integrableOn_const measure_ball_lt_top.ne
        · exact hv_cont.continuousOn.integrableOn_compact (isCompact_closedBall p rad)
            |>.mono_set ball_subset_closedBall
      rw [h1, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
        hv_mvp p rad hrad]
      have hvol_eq : (volume : Measure E).real (ball p rad) =
          (volume : Measure E).real (ball (0 : E) rad) := by
        simp [measureReal_def, (volume : Measure E).addHaar_ball_center]
      rw [← measureReal_def, hvol_eq]
      dsimp [w]
      ring
    rw [hw_mvp x (R - r) hRsub, hw_mvp y R hR, hvol_scale (R - r) hRsub, hvol_scale R hR] at hset_le
    have hdiv : w x * (R - r) ^ (n + 1) ≤ w y * R ^ (n + 1) := by
      have hle' : (w x * (R - r) ^ (n + 1)) * (volume : Measure E).real (ball (0 : E) 1) ≤
          (w y * R ^ (n + 1)) * (volume : Measure E).real (ball (0 : E) 1) := by
        linarith
      exact le_of_mul_le_mul_right hle' hvol_pos
    have hw_ratio : (1 - r / R) ^ (n + 1) * w x ≤ w y := by
      have hRp : 0 < R ^ (n + 1) := pow_pos hR _
      have hpow : (1 - r / R) ^ (n + 1) * w x = w x * (R - r) ^ (n + 1) / R ^ (n + 1) := by
        have h1 : 1 - r / R = (R - r) / R := by field_simp
        rw [h1, div_pow]
        field_simp
      rw [hpow, div_le_iff₀ hRp]
      exact hdiv
    have hbern : 1 - ((n + 1 : ℕ) : ℝ) * (r / R) ≤ (1 - r / R) ^ (n + 1) :=
      bernoulli_one_sub (div_nonneg hr0 hR.le) ((div_le_one hR).mpr hR_gt.le)
    have hw_diff : v y - v x ≤ ((n + 1 : ℕ) : ℝ) * (r / R) * w x := by
      have h1 : (1 - ((n + 1 : ℕ) : ℝ) * (r / R)) * w x ≤ (1 - r / R) ^ (n + 1) * w x :=
        mul_le_mul_of_nonneg_right hbern hw_x_nonneg
      have h2 : (1 - ((n + 1 : ℕ) : ℝ) * (r / R)) * w x ≤ w y := h1.trans hw_ratio
      dsimp [w] at h2
      linarith
    have hw_x_eq : w x = α * R + C0 := by dsimp [w, M, S, C0]; ring
    rw [hw_x_eq] at hw_diff
    have hfinal : ((n + 1 : ℕ) : ℝ) * (r / R) * (α * R + C0) ≤
        ((n + 1 : ℕ) : ℝ) * α * r + ε := by
      have hC0_le : ((n + 1 : ℕ) : ℝ) * r * C0 / R ≤ ε := by
        rw [div_le_iff₀ hR]
        calc ((n + 1 : ℕ) : ℝ) * r * C0
            ≤ ((n + 1 : ℕ) : ℝ) * r * |C0| := by
              gcongr; exact le_abs_self C0
          _ ≤ ε * R := hR_eps.le
      have halg : ((n + 1 : ℕ) : ℝ) * (r / R) * (α * R + C0) =
          ((n + 1 : ℕ) : ℝ) * α * r + ((n + 1 : ℕ) : ℝ) * r * C0 / R := by
        field_simp
      linarith
    exact hw_diff.trans hfinal
  intro x y
  rw [abs_le]
  refine ⟨?_, hone_side x y⟩
  have hswap := hone_side y x
  rw [norm_sub_rev] at hswap
  linarith

end MO452695

theorem OMA.solution : type_of% @OMA.S_mo_452695.main := by
  intro d u hu hbound
  rcases d with _ | n
  · refine ⟨0, fun x => ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp
  · let E := En n
    have hu_c2 : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.mpr fun z => (hu z (mem_univ z)).1
    have hu_cont : Continuous u := hu_c2.continuous
    have hu_mvp : ∀ x : E, ∀ R > 0, (∫ y in ball x R, u y) =
        u x * volume.real (ball (0 : E) R) :=
      fun x R hR => MO452695.ball_mvp u hu x hR
    rcases hbound with ⟨α, β, hle⟩
    let α' := max α 0
    have hα' : 0 ≤ α' := le_max_right _ _
    have hle' : ∀ z : E, u z ≤ α' * ‖z‖ + β := fun z =>
      (hle z).trans (by nlinarith [norm_nonneg z, le_max_left α 0])
    have hlip := MO452695.lipschitz_of_ball_mvp u hu_cont hu_mvp hα' hle'
    have hadd : ∀ x h : E, u (x + h) - u x = u h - u 0 := by
      intro x h
      let v : E → ℝ := fun z => u (z + h) - u z
      have hv_cont : Continuous v :=
        (hu_cont.comp (continuous_id.add continuous_const)).sub hu_cont
      have hv_mvp : ∀ p : E, ∀ R > 0, (∫ y in ball p R, v y) =
          v p * volume.real (ball (0 : E) R) := by
        intro p R hR
        have htrans : (∫ y in ball p R, u (y + h)) =
            ∫ z in ball (p + h) R, u z := by
          have hpre : (fun y : E => y + h) ⁻¹' ball (p + h) R = ball p R := by
            ext y; simp [dist_eq_norm]
          have hmp : MeasureTheory.MeasurePreserving (fun y : E => y + h)
              volume volume :=
            MeasureTheory.measurePreserving_add_right volume h
          rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight h) u
            (ball (p + h) R), hpre]
        have hint1 : MeasureTheory.IntegrableOn (fun y : E => u (y + h)) (ball p R) :=
          (hu_cont.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
            (isCompact_closedBall p R) |>.mono_set ball_subset_closedBall
        have hint2 : MeasureTheory.IntegrableOn u (ball p R) :=
          hu_cont.continuousOn.integrableOn_compact (isCompact_closedBall p R)
            |>.mono_set ball_subset_closedBall
        rw [MeasureTheory.integral_sub hint1 hint2, htrans, hu_mvp (p + h) R hR, hu_mvp p R hR]
        dsimp [v]; ring
      have hv_bound : ∀ z : E, v z ≤ 0 * ‖z‖ + ((n + 1 : ℕ) : ℝ) * α' * ‖h‖ := by
        intro z
        have h1 := hlip z (z + h)
        have hnorm : ‖z - (z + h)‖ = ‖h‖ := by
          rw [sub_add_cancel_left, norm_neg]
        rw [hnorm] at h1
        have h2 := (abs_le.mp h1).2
        dsimp [v]
        linarith
      have hv_lip := MO452695.lipschitz_of_ball_mvp v hv_cont hv_mvp le_rfl hv_bound
      have h0 := hv_lip 0 x
      simp only [zero_mul, zero_sub, norm_neg, mul_zero] at h0
      have hzero : v x - v 0 = 0 := abs_nonpos_iff.mp h0
      dsimp [v] at hzero
      rw [zero_add] at hzero
      linarith
    let Ladd : E →+ ℝ :=
      { toFun := fun x => u x - u 0
        map_zero' := sub_self (u 0)
        map_add' := fun x y => by
          have := hadd x y
          linarith }
    let L : E →L[ℝ] ℝ := Ladd.toRealLinearMap (hu_cont.sub continuous_const)
    let c : E := (InnerProductSpace.toDual ℝ E).symm L
    refine ⟨c, fun x => ?_⟩
    have hc : inner ℝ c x = L x := by
      simp [c, InnerProductSpace.toDual_symm_apply]
    have hL : L x = u x - u 0 := rfl
    linarith
