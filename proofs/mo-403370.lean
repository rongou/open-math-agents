import OMAStatements.S_mo_403370
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Topology.MetricSpace.Thickening

open Set MeasureTheory
open OMA.S_mo_403370

private noncomputable def focalCost (f : Fin 3 → ℂ) (z : ℂ) : ℝ := ∑ i, dist z (f i)

private theorem focalCost_eq (f : Fin 3 → ℂ) :
    focalCost f = fun z => dist z (f 0) + dist z (f 1) + dist z (f 2) := by
  funext z
  exact Fin.sum_univ_three (fun i => dist z (f i))

private theorem continuous_focalCost (f : Fin 3 → ℂ) : Continuous (focalCost f) := by
  rw [focalCost_eq]
  exact (((continuous_id.dist (continuous_const (y := f 0))).add
      (continuous_id.dist (continuous_const (y := f 1)))).add
      (continuous_id.dist (continuous_const (y := f 2))))

private theorem convexOn_focalCost (f : Fin 3 → ℂ) :
    ConvexOn ℝ univ (focalCost f) := by
  rw [focalCost_eq]
  exact ((convexOn_dist (f 0) convex_univ).add
    (convexOn_dist (f 1) convex_univ)).add (convexOn_dist (f 2) convex_univ)

private theorem convex_focalBody (f : Fin 3 → ℂ) (r : ℝ) : Convex ℝ (focalBody f r) := by
  simpa [focalBody, focalCost] using (convexOn_focalCost f).convex_le r

private theorem dist_le_focalCost (f : Fin 3 → ℂ) (i : Fin 3) (z : ℂ) :
    dist z (f i) ≤ focalCost f z :=
  Finset.single_le_sum (fun j _ => dist_nonneg (x := z) (y := f j)) (Finset.mem_univ i)

private theorem isCompact_focalBody (f : Fin 3 → ℂ) (r : ℝ) :
    IsCompact (focalBody f r) := by
  have hclosed : IsClosed (focalBody f r) :=
    isClosed_le (continuous_focalCost f) continuous_const
  apply (isCompact_closedBall (f 0) r).of_isClosed_subset hclosed
  intro z hz
  exact Metric.mem_closedBall.mpr ((dist_le_focalCost f 0 z).trans hz)

private theorem mem_interior_focalBody_of_lt {f : Fin 3 → ℂ} {r : ℝ} {z : ℂ}
    (hz : focalCost f z < r) : z ∈ interior (focalBody f r) :=
  interior_maximal
    (show {x | focalCost f x < r} ⊆ focalBody f r from fun _ hx =>
      (show focalCost f _ ≤ r from le_of_lt hx))
    (isOpen_lt (continuous_focalCost f) continuous_const) hz

private theorem triangle_interior {v : Fin 3 → ℂ} (hv : AffineIndependent ℝ v) :
    (interior (triangle v)).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  simp [Complex.finrank_real_complex]

private theorem continuous_projection : Continuous (fun p : ℝ × ℂ => projection p.1 p.2) := by
  unfold projection
  fun_prop

private noncomputable def homothety (c : ℂ) (t : ℝ) (z : ℂ) : ℂ := t • z + (1 - t) • c

private def rayProjection (u z : ℂ) : ℝ := z.re * u.re + z.im * u.im

private theorem abs_rayProjection_le {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    |rayProjection u z| ≤ ‖z‖ := by
  have h := Complex.abs_re_le_norm (z * starRingEnd ℂ u)
  rw [norm_mul, Complex.norm_conj, hu, mul_one] at h
  simpa only [rayProjection, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add] using h

private theorem far_distance_sub_projection {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) (R : ℝ) :
    let p := R - rayProjection u z
    let d := dist z (R • u)
    p ≤ d ∧ (R > 0 → 2 * ‖z‖ ≤ R → d - p ≤ ‖z‖ ^ 2 / R) := by
  dsimp only
  let p := R - rayProjection u z
  let d := dist z (R • u)
  change p ≤ d ∧ (R > 0 → 2 * ‖z‖ ≤ R → d - p ≤ ‖z‖ ^ 2 / R)
  have hsq : d ^ 2 = R ^ 2 - 2 * R * rayProjection u z + ‖z‖ ^ 2 := by
    have hu' : Complex.normSq u = 1 := by simp [Complex.normSq_eq_norm_sq, hu]
    simp only [d, dist_eq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul] at hu' ⊢
    unfold rayProjection
    linear_combination R ^ 2 * hu'
  have habs := abs_rayProjection_le hu z
  have hproj : (rayProjection u z) ^ 2 ≤ ‖z‖ ^ 2 := by
    have habssq := (sq_le_sq₀ (abs_nonneg (rayProjection u z)) (norm_nonneg z)).mpr habs
    simpa only [sq_abs] using habssq
  have hd0 : 0 ≤ d := dist_nonneg
  have hpd : p ≤ d := by
    by_cases hp : 0 ≤ p
    · apply (sq_le_sq₀ hp hd0).mp
      dsimp only [p]
      nlinarith only [hsq, hproj]
    · linarith
  refine ⟨hpd, fun hR hz => (le_div_iff₀ hR).mpr ?_⟩
  have hp' : R ≤ d + p := by
    have h := (le_abs_self (rayProjection u z)).trans habs
    dsimp only [p] at hpd ⊢
    linarith
  have hprod := mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hpd)
  dsimp only [p] at hprod ⊢
  nlinarith only [hsq, hprod, sq_nonneg (rayProjection u z)]

private noncomputable def slantedFoci (e R : ℝ) : Fin 3 → ℂ :=
  let u : ℂ := ⟨e / 2, Real.sqrt (1 - (e / 2) ^ 2)⟩
  ![0, R • u, R • starRingEnd ℂ u]

private theorem slantedFoci_spec {e R : ℝ} (he : 0 < e) (he1 : e < 1) (hR : 0 < R) :
    Function.Injective (slantedFoci e R) ∧ ∀ z : ℂ,
      ‖z‖ - e * z.re ≤ focalCost (slantedFoci e R) z - 2 * R ∧
      (2 * ‖z‖ ≤ R → focalCost (slantedFoci e R) z - 2 * R ≤
        ‖z‖ - e * z.re + 2 * ‖z‖ ^ 2 / R) := by
  let u : ℂ := ⟨e / 2, Real.sqrt (1 - (e / 2) ^ 2)⟩
  have huPos : 0 < 1 - (e / 2) ^ 2 := by nlinarith only [he, he1, sq_nonneg (e - 1)]
  have huSq : (Real.sqrt (1 - (e / 2) ^ 2)) ^ 2 = 1 - (e / 2) ^ 2 := Real.sq_sqrt huPos.le
  have hu : ‖u‖ = 1 := by
    have h : ‖u‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith only [huSq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)
  have hu' : ‖starRingEnd ℂ u‖ = 1 := by simpa only [Complex.norm_conj] using hu
  constructor
  · intro i j hij
    have hr := congrArg Complex.re hij
    have hi := congrArg Complex.im hij
    have h1 : 0 < u.re := by change 0 < e / 2; positivity
    have h2 : 0 < u.im := Real.sqrt_pos.2 huPos
    have hn : 0 < R * u.re := mul_pos hR h1
    have hm : 0 < R * u.im := mul_pos hR h2
    change (![0, R • u, R • starRingEnd ℂ u] i).re = (![0, R • u, R • starRingEnd ℂ u] j).re at hr
    change (![0, R • u, R • starRingEnd ℂ u] i).im = (![0, R • u, R • starRingEnd ℂ u] j).im at hi
    fin_cases i <;> fin_cases j <;> simp [Complex.conj_re, Complex.conj_im,
      hR.ne', h1.ne'] at hr hi ⊢ <;> linarith
  · intro z
    have h₁ := far_distance_sub_projection hu z R
    have h₂ := far_distance_sub_projection hu' z R
    have hsum : rayProjection u z + rayProjection (starRingEnd ℂ u) z = e * z.re := by
      simp only [rayProjection, Complex.conj_re, Complex.conj_im]
      change z.re * (e / 2) + z.im * u.im + (z.re * (e / 2) + z.im * -u.im) = _
      ring
    have hcost : focalCost (slantedFoci e R) z =
        ‖z‖ + dist z (R • u) + dist z (R • starRingEnd ℂ u) := by
      rw [focalCost_eq]
      simp [slantedFoci, u]
    rw [hcost]
    constructor
    · linarith [h₁.1, h₂.1]
    · intro hz
      rw [show 2 * ‖z‖ ^ 2 / R = ‖z‖ ^ 2 / R + ‖z‖ ^ 2 / R by ring]
      linarith [h₁.2 hR hz, h₂.2 hR hz]

-- One finite focus and two distant foci give three-ellipses arbitrarily close to a segment.
private theorem threeEllipse_near_horizontal_segment {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ E : Set ℂ, threeEllipse E ∧ (Complex.ofReal '' Icc 0 L) ⊆ E ∧
      E ⊆ {z | -ε ≤ z.re ∧ z.re ≤ L + ε ∧ |z.im| ≤ ε} := by
  let M := L + ε / 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hLM : L < M := by dsimp [M]; linarith
  let q := min (1 / 2) (min (ε / (2 * M)) (ε ^ 2 / (8 * M ^ 2)))
  have hq : 0 < q := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hq1 : q < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hqM : q * (2 * M) ≤ ε := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hqMsq : q * (8 * M ^ 2) ≤ ε ^ 2 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  let e := 1 - q
  have he : 0 < e := sub_pos.mpr hq1
  have he1 : e < 1 := by dsimp [e]; linarith
  have hgap : 0 < q * (M - L) := mul_pos hq (sub_pos.mpr hLM)
  let R := 2 * L + 2 * L ^ 2 / (q * (M - L)) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hLR : 2 * L ≤ R := by dsimp [R]; linarith [div_nonneg (by positivity : 0 ≤ 2 * L ^ 2) hgap.le]
  have herr : 2 * L ^ 2 / R ≤ q * (M - L) := by
    apply (div_le_iff₀ hR).mpr
    have h := (div_le_iff₀ hgap).mp (show 2 * L ^ 2 / (q * (M - L)) ≤ R by dsimp [R]; linarith)
    simpa only [mul_comm R] using h
  let f := slantedFoci e R
  let r := 2 * R + q * M
  have hspec := slantedFoci_spec he he1 hR
  have hc : focalCost f 0 < r := by
    have h := (hspec.2 0).2 (by simpa using hR.le)
    change focalCost f 0 - 2 * R ≤ _ at h
    simp only [norm_zero, Complex.zero_re, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      add_zero] at h
    dsimp only [r]
    linarith [mul_pos hq hM]
  refine ⟨focalBody f r, ⟨f, r, hspec.1, rfl, ⟨0, mem_interior_focalBody_of_lt hc⟩⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change 0 ≤ x ∧ x ≤ L at hx
    have hxnorm : ‖(x : ℂ)‖ = x := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    have h := (hspec.2 (x : ℂ)).2 (by rw [hxnorm]; linarith [hx.2])
    change focalCost f (x : ℂ) - 2 * R ≤ _ at h
    rw [hxnorm, Complex.ofReal_re] at h
    have hsq := (sq_le_sq₀ hx.1 hL.le).mpr hx.2
    have herrx : 2 * x ^ 2 / R ≤ 2 * L ^ 2 / R := by gcongr
    change focalCost f (x : ℂ) ≤ 2 * R + q * M
    dsimp only [e] at h
    nlinarith only [h, herrx.trans herr, mul_le_mul_of_nonneg_left hx.2 hq.le]
  · intro z hz
    change focalCost f z ≤ 2 * R + q * M at hz
    have h := (hspec.2 z).1
    change ‖z‖ - e * z.re ≤ focalCost f z - 2 * R at h
    have hzre := Complex.abs_re_le_norm z
    have hright := (le_abs_self z.re).trans hzre
    have hleft := (neg_le_abs z.re).trans hzre
    have hnorm : ‖z‖ ≤ M := by
      apply le_of_mul_le_mul_left _ hq
      have ht := mul_le_mul_of_nonneg_left hright he.le
      dsimp only [e] at h ht
      nlinarith only [h, hz, ht]
    refine ⟨?_, hright.trans (hnorm.trans (by dsimp [M]; linarith)), ?_⟩
    · by_cases hx : 0 ≤ z.re
      · linarith
      · have ht := mul_nonpos_of_nonneg_of_nonpos he.le (le_of_not_ge hx)
        nlinarith only [h, hz, ht, hleft, hqM, mul_nonneg hq.le hM.le]
    · have hA : ‖z‖ - z.re ≤ 2 * q * M := by
        have ht := mul_le_mul_of_nonneg_left (hleft.trans hnorm) hq.le
        dsimp only [e] at h
        nlinarith only [h, hz, ht]
      have hB : ‖z‖ + z.re ≤ 2 * M := by linarith only [hright, hnorm]
      have hAB := mul_le_mul hA hB (by linarith only [hleft]) (by positivity)
      have hsq := Complex.sq_norm_sub_sq_re z
      apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
      rw [sq_abs]
      nlinarith only [hAB, hsq, hqMsq, sq_nonneg ε]

private theorem integral_abs_cos_half_turn :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ|) = 2 := by
  have hhalf : 0 ≤ Real.pi / 2 := Real.pi_div_two_pos.le
  have hhalfπ : Real.pi / 2 ≤ Real.pi := by linarith
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ|) := Real.continuous_cos.abs
  have h1 : (∫ θ in (0 : ℝ)..Real.pi / 2, |Real.cos θ|) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hhalf] at hθ
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
  have h2 : (∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ|) =
      ∫ θ in (Real.pi / 2)..Real.pi, -Real.cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hhalfπ] at hθ
    exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.continuousOn.intervalIntegrable) (hcont.continuousOn.intervalIntegrable),
    h1, h2, intervalIntegral.integral_neg, integral_cos, integral_cos]
  norm_num [Real.sin_pi_div_two, Real.sin_pi]

private theorem perimeter_ge_twice_horizontal_span {E : Set ℂ} (hE : IsCompact E)
    {a : ℂ} {L : ℝ} (ha : a ∈ E) (hb : a + (L : ℂ) ∈ E) :
    2 * L ≤ perimeter E := by
  have hcont : Continuous (fun θ => sSup (projection θ '' E) - sInf (projection θ '' E)) :=
    (hE.continuous_sSup continuous_projection).sub (hE.continuous_sInf continuous_projection)
  have hcos : Continuous (fun θ : ℝ => L * |Real.cos θ|) := by fun_prop
  have hInt : (∫ θ in (0 : ℝ)..Real.pi, L * |Real.cos θ|) = 2 * L := by
    rw [intervalIntegral.integral_const_mul, integral_abs_cos_half_turn, mul_comm]
  rw [← hInt]
  apply intervalIntegral.integral_mono_on Real.pi_pos.le hcos.continuousOn.intervalIntegrable
    hcont.continuousOn.intervalIntegrable
  intro θ _
  have hp : Continuous (projection θ) := continuous_projection.comp (continuous_const.prodMk continuous_id)
  have haP := mem_image_of_mem (projection θ) ha
  have hbP := mem_image_of_mem (projection θ) hb
  have hK := hE.image hp
  have hdiff : projection θ (a + (L : ℂ)) - projection θ a = L * Real.cos θ := by
    simp only [projection, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  by_cases hθ : 0 ≤ Real.cos θ
  · rw [abs_of_nonneg hθ, ← hdiff]
    exact sub_le_sub (le_csSup hK.bddAbove hbP) (csInf_le hK.bddBelow haP)
  · rw [abs_of_nonpos (le_of_not_ge hθ), mul_neg, ← hdiff, neg_sub]
    exact sub_le_sub (le_csSup hK.bddAbove haP) (csInf_le hK.bddBelow hbP)

private theorem threeEllipse_translate {E : Set ℂ} (a : ℂ) (hE : threeEllipse E) :
    threeEllipse ((fun z => a + z) '' E) := by
  obtain ⟨f, r, hf, rfl, hN⟩ := hE
  refine ⟨fun i => a + f i, r, fun _ _ he => hf (add_left_cancel he), ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [focalBody, mem_ofPred_eq, dist_add_left] using hw
    · intro hz
      refine ⟨z - a, ?_, by abel⟩
      have he : a + (z - a) = z := by abel
      rw [← he] at hz
      simpa only [focalBody, mem_ofPred_eq, dist_add_left] using hz
  · have hIm := (isOpenMap_add_left a).image_interior_subset (focalBody f r)
    exact (hN.image (fun z => a + z)).mono hIm

private theorem point_near_horizontal_segment {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) {z : ℂ}
    (hz : -ε ≤ z.re ∧ z.re ≤ L + ε ∧ |z.im| ≤ ε) :
    ∃ x ∈ Icc 0 L, dist z (x : ℂ) < 3 * ε := by
  let x := max 0 (min L z.re)
  have hx : x ∈ Icc 0 L := ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩
  have hd : |z.re - x| ≤ ε := by
    apply abs_le.mpr
    constructor
    · have hm : x ≤ z.re + ε := max_le (by linarith [hz.1])
        ((min_le_right _ _).trans (by linarith))
      linarith
    · have hm : z.re - ε ≤ x := (le_min (by linarith [hz.2.1]) (by linarith)).trans
        (le_max_right _ _)
      linarith
  refine ⟨x, hx, ?_⟩
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  have h₁ := (sq_le_sq₀ (abs_nonneg (z.re - x)) hε.le).mpr hd
  have h₂ := (sq_le_sq₀ (abs_nonneg z.im) hε.le).mpr hz.2.2
  rw [sq_abs] at h₁ h₂
  nlinarith only [h₁, h₂, sq_pos_of_pos hε]

private theorem inscribed_perimeter_ge_of_interior_span {T : Set ℂ} {a : ℂ} {L : ℝ} (hL : 0 < L)
    (hseg : (fun x : ℝ => a + (x : ℂ)) '' Icc 0 L ⊆ interior T) :
    ∃ E : Set ℂ, threeEllipse E ∧ E ⊆ T ∧ 2 * L ≤ perimeter E := by
  have hp : Continuous (fun x : ℝ => a + (x : ℂ)) := by fun_prop
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.image hp).exists_thickening_subset_open isOpen_interior hseg
  obtain ⟨E, hE, hlo, hhi⟩ := threeEllipse_near_horizontal_segment hL
    (show 0 < δ / 3 by positivity)
  let E' := (fun z : ℂ => a + z) '' E
  have hsub : E' ⊆ T := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hdist⟩ := point_near_horizontal_segment hL.le
      (show 0 < δ / 3 by positivity) (hhi hz)
    apply interior_subset (hthick (Metric.mem_thickening_iff.mpr ?_))
    refine ⟨a + (x : ℂ), mem_image_of_mem _ hx, ?_⟩
    rw [dist_add_left]
    linarith
  have hEa : a ∈ E' := by
    have hz : (0 : ℂ) ∈ E := hlo (by simpa using
      (mem_image_of_mem Complex.ofReal (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hL.le⟩)))
    simpa [E'] using mem_image_of_mem (fun z : ℂ => a + z) hz
  have hEb : a + (L : ℂ) ∈ E' := mem_image_of_mem _
    (hlo (mem_image_of_mem Complex.ofReal (show L ∈ Icc 0 L from ⟨hL.le, le_rfl⟩)))
  have hcompact : IsCompact E' := by
    obtain ⟨f, r, _, heq, _⟩ := hE
    change IsCompact ((fun z : ℂ => a + z) '' E)
    rw [heq]
    exact (isCompact_focalBody f r).image (by fun_prop)
  exact ⟨E', threeEllipse_translate a hE, hsub,
    perimeter_ge_twice_horizontal_span hcompact hEa hEb⟩

-- Inscribed bodies can approach twice the length of a horizontal side in perimeter.
private theorem inscribed_perimeter_ge_near_horizontal_side {v : Fin 3 → ℂ}
    (hv : AffineIndependent ℝ v) {a : ℂ} {L l : ℝ} (hl : 0 < l) (hlL : l < L)
    (ha : a ∈ triangle v) (hb : a + (L : ℂ) ∈ triangle v) :
    ∃ E : Set ℂ, threeEllipse E ∧ E ⊆ triangle v ∧ 2 * l ≤ perimeter E := by
  obtain ⟨c, hc⟩ := triangle_interior hv
  have hL : 0 < L := hl.trans hlL
  let t := l / L
  have ht : 0 < t := div_pos hl hL
  have ht1 : t < 1 := (div_lt_one hL).mpr hlL
  have htl : t * L = l := div_mul_cancel₀ l hL.ne'
  let b := homothety c t a
  apply inscribed_perimeter_ge_of_interior_span (a := b) hl
  rintro _ ⟨x, hx, rfl⟩
  let s := x / l
  have hs0 : 0 ≤ s := div_nonneg hx.1 hl.le
  have hs1 : s ≤ 1 := (div_le_one hl).mpr hx.2
  have hsL : s * l = x := div_mul_cancel₀ x hl.ne'
  have hconv : Convex ℝ (triangle v) := convex_convexHull ℝ (range v)
  have hy : a + ((s * L : ℝ) : ℂ) ∈ triangle v := by
    have hy' := hconv ha hb (a := 1 - s) (b := s) (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
    convert hy' using 1
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel]
    simp [Complex.real_smul, Complex.ofReal_mul, mul_comm]
  have h := hconv.combo_self_interior_mem_interior hy hc ht.le (sub_pos.mpr ht1) (add_sub_cancel t 1)
  convert h using 1
  have hxscale : t * (s * L) = x := by rw [mul_left_comm, htl, hsL]
  have hscale : t • ((s * L : ℝ) : ℂ) = (x : ℂ) := by
    rw [Complex.real_smul, ← Complex.ofReal_mul, hxscale]
  simp only [b, homothety, smul_add]
  rw [add_right_comm, hscale]

private noncomputable def thin : ℝ := 1 / 10 ^ 30
private noncomputable def stepSize : ℝ := 1 / 1000
private noncomputable def tallFraction : ℝ := 1 / 1000
private noncomputable def escapeHeight : ℝ := 1 / 24000

private theorem norm_mk_le_abs_add (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖ ≤ |x| + |y| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_mk]
  have h := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  have hx := sq_abs x
  have hy := sq_abs y
  nlinarith only [h, hx, hy]

-- The exact distance residual is a transverse square divided by the sum of two lengths.
private theorem quadratic_dist_bounds {u : ℂ} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    {x y : ℝ} (hw : 2 * (|x| + |y|) ≤ ρ) :
    let D := ‖ρ • u + (⟨x,y⟩ : ℂ)‖ - ρ - (u.re * x + u.im * y)
    let Q := (u.im * x - u.re * y) ^ 2 / ρ
    Q / 3 ≤ D ∧ D ≤ Q := by
  let w : ℂ := ⟨x,y⟩
  let m := u.re * x + u.im * y
  let n := u.im * x - u.re * y
  let d := ‖ρ • u + w‖
  have hUnit : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h : Complex.normSq u = 1 := by simp [Complex.normSq_eq_norm_sq, hu]
    simp only [Complex.normSq_apply, pow_two] at h ⊢
    exact h
  have hnm : m ^ 2 + n ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp [m,n]
    linear_combination (x ^ 2 + y ^ 2) * hUnit
  have hd : d ^ 2 = ρ ^ 2 + 2 * ρ * m + x ^ 2 + y ^ 2 := by
    simp only [d, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    dsimp [m,w]
    linear_combination ρ ^ 2 * hUnit
  have hm : |m| ≤ ‖w‖ := by
    have h := abs_rayProjection_le hu w
    convert h using 2
    dsimp [rayProjection,m,w]
    ring
  have hnorm := norm_mk_le_abs_add x y
  have hρu : ‖ρ • u‖ = ρ := by simp [Real.norm_eq_abs, abs_of_pos hρ, hu]
  have hdhi : d ≤ ρ + ‖w‖ := by simpa only [d, hρu] using norm_add_le (ρ • u) w
  have hdlo : ρ - ‖w‖ ≤ d := by
    have h := norm_add_le (ρ • u + w) (-w)
    simp only [add_neg_cancel_right, norm_neg, hρu] at h
    change ρ ≤ d + ‖w‖ at h
    linarith
  have hlo : ρ ≤ d + ρ + m := by
    linarith only [hdlo, (neg_le_abs m).trans hm, hnorm, hw]
  have hhi : d + ρ + m ≤ 3 * ρ := by
    linarith only [hdhi, (le_abs_self m).trans hm, hnorm, hw]
  have heq : (d - ρ - m) * (d + ρ + m) = n ^ 2 := by
    nlinarith only [hd, hnm]
  have hD : 0 ≤ d - ρ - m := by
    by_contra! h
    have ht := mul_neg_of_neg_of_pos h (hρ.trans_le hlo)
    nlinarith only [ht, heq, sq_nonneg n]
  change n ^ 2 / ρ / 3 ≤ d - ρ - m ∧ d - ρ - m ≤ n ^ 2 / ρ
  constructor
  · rw [div_div, div_le_iff₀ (mul_pos hρ (by norm_num : (0 : ℝ) < 3))]
    have h := mul_le_mul_of_nonneg_left hhi hD
    linarith
  · apply (le_div_iff₀ hρ).mpr
    exact (mul_le_mul_of_nonneg_left hlo hD).trans_eq heq

private noncomputable def focusDistance (f : Fin 3 → ℂ) (p : ℂ) (i : Fin 3) : ℝ :=
  dist p (f i)

private noncomputable def focusDirection (f : Fin 3 → ℂ) (p : ℂ) (i : Fin 3) : ℂ :=
  (focusDistance f p i)⁻¹ • (p - f i)

private theorem focusDirection_spec {f : Fin 3 → ℂ} {p : ℂ} {i : Fin 3}
    (h : 0 < focusDistance f p i) :
    ‖focusDirection f p i‖ = 1 ∧ focusDistance f p i • focusDirection f p i = p - f i := by
  constructor
  · rw [focusDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
    change (focusDistance f p i)⁻¹ * ‖p - f i‖ = 1
    rw [← dist_eq_norm]
    exact inv_mul_cancel₀ h.ne'
  · rw [focusDirection, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

private noncomputable def sumDirection (f : Fin 3 → ℂ) (p : ℂ) : ℂ :=
  ∑ i, focusDirection f p i

private noncomputable def focalXX (f : Fin 3 → ℂ) (p : ℂ) : ℝ :=
  ∑ i, (focusDirection f p i).im ^ 2 / focusDistance f p i

private noncomputable def focalYY (f : Fin 3 → ℂ) (p : ℂ) : ℝ :=
  ∑ i, (focusDirection f p i).re ^ 2 / focusDistance f p i

private theorem quadratic_focal_bounds {f : Fin 3 → ℂ} {p : ℂ}
    (hd : ∀ i, 0 < focusDistance f p i)
    {x y : ℝ} (hw : ∀ i, 2 * (|x| + |y|) ≤ focusDistance f p i) :
    let D := focalCost f (p + (⟨x,y⟩ : ℂ)) - focalCost f p -
      ((sumDirection f p).re * x + (sumDirection f p).im * y)
    let X := focalXX f p
    let Y := focalYY f p
    0 ≤ D ∧ X * x ^ 2 / 6 - Y * y ^ 2 / 3 ≤ D ∧
      D ≤ 2 * X * x ^ 2 + 2 * Y * y ^ 2 ∧
      (x = 0 → Y * y ^ 2 / 3 ≤ D ∧ D ≤ Y * y ^ 2) := by
  let u := focusDirection f p
  let ρ := focusDistance f p
  let X (i : Fin 3) := (u i).im ^ 2 / ρ i
  let Y (i : Fin 3) := (u i).re ^ 2 / ρ i
  let d (i : Fin 3) := dist (p + (⟨x,y⟩ : ℂ)) (f i) - ρ i - ((u i).re * x + (u i).im * y)
  have hb (i : Fin 3) :
      (0 ≤ d i) ∧ X i * x ^ 2 / 6 - Y i * y ^ 2 / 3 ≤ d i ∧
      d i ≤ 2 * X i * x ^ 2 + 2 * Y i * y ^ 2 ∧
      (x = 0 → Y i * y ^ 2 / 3 ≤ d i ∧ d i ≤ Y i * y ^ 2) := by
    obtain ⟨hu, hu'⟩ := focusDirection_spec (hd i)
    have he : dist (p + (⟨x,y⟩ : ℂ)) (f i) = ‖ρ i • u i + (⟨x,y⟩ : ℂ)‖ := by
      rw [dist_eq_norm]
      congr 1
      change ρ i • u i = p - f i at hu'
      rw [hu']
      abel
    have hbound := quadratic_dist_bounds hu (hd i) (hw i)
    have hlo : ((u i).im * x - (u i).re * y) ^ 2 / ρ i / 3 ≤ d i := by
      dsimp only [d]
      rw [he]
      exact hbound.1
    have hhi : d i ≤ ((u i).im * x - (u i).re * y) ^ 2 / ρ i := by
      dsimp only [d]
      rw [he]
      exact hbound.2
    have hp : 0 < ρ i := hd i
    have hlo' : X i * x ^ 2 / 6 - Y i * y ^ 2 / 3 ≤
        ((u i).im * x - (u i).re * y) ^ 2 / ρ i / 3 := by
      dsimp only [X,Y]
      field_simp
      nlinarith only [sq_nonneg ((u i).im * x - 2 * (u i).re * y), hp]
    have hhi' : ((u i).im * x - (u i).re * y) ^ 2 / ρ i ≤
        2 * X i * x ^ 2 + 2 * Y i * y ^ 2 := by
      dsimp only [X,Y]
      field_simp
      nlinarith only [sq_nonneg ((u i).im * x + (u i).re * y), hp]
    refine ⟨(by positivity : 0 ≤ ((u i).im * x - (u i).re * y) ^ 2 / ρ i / 3).trans hlo,
      hlo'.trans hlo, hhi.trans hhi', fun hx => ?_⟩
    subst x
    constructor
    · convert hlo using 1
      dsimp only [Y]
      ring
    · convert hhi using 1
      dsimp only [Y]
      ring
  simp only [focalCost_eq, sumDirection, focalXX, focalYY, Fin.sum_univ_three, Complex.add_re,
    Complex.add_im, focusDistance]
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  constructor
  · dsimp only [d,ρ,u,focusDistance] at h0 h1 h2
    linarith only [h0.1,h1.1,h2.1]
  constructor
  · dsimp only [d,X,Y,ρ,u,focusDistance] at h0 h1 h2
    linarith only [h0.2.1,h1.2.1,h2.2.1]
  constructor
  · dsimp only [d,X,Y,ρ,u,focusDistance] at h0 h1 h2
    linarith only [h0.2.2.1,h1.2.2.1,h2.2.2.1]
  · intro hx
    have h0' := h0.2.2.2 hx
    have h1' := h1.2.2.2 hx
    have h2' := h2.2.2.2 hx
    dsimp only [d,X,Y,ρ,u,focusDistance] at h0' h1' h2'
    constructor
    · linarith only [h0'.1,h1'.1,h2'.1]
    · linarith only [h0'.2,h1'.2,h2'.2]


private noncomputable def escapeShift : ℝ := 11 / 1000

-- A low chord and a tall slice force the vertical slope to be negative.
-- The two neighboring low slices also control the horizontal slope and curvature.
private theorem flat_slice_estimates {g : ℝ → ℝ → ℝ} {U A B X Y : ℝ}
    (hU : 0 ≤ U) (hY : 0 ≤ Y)
    (hquad : ∀ x t, |x| ≤ escapeShift → 0 ≤ t → t ≤ 2 →
      let D := g x t - U - (A * x + B * t)
      0 ≤ D ∧ X * x ^ 2 / 6 - Y * t ^ 2 / 3 ≤ D ∧
        D ≤ 2 * X * x ^ 2 + 2 * Y * t ^ 2 ∧
        (x = 0 → Y * t ^ 2 / 3 ≤ D ∧ D ≤ Y * t ^ 2))
    (hlo : ∀ x, |x| ≤ stepSize → ∃ t ∈ Icc 0 thin, g x t ≤ 0)
    (hpeak : ∃ t ∈ Icc tallFraction 1, g 0 t ≤ 0)
    (hup : 0 < g 0 2) :
    0 < Y ∧ |A| * stepSize ≤ 4 * thin * Y ∧
    -4 * Y < B ∧ B ≤ -(tallFraction / 3) * Y ∧ g escapeShift escapeHeight < 0 ∧ g (-escapeShift) escapeHeight < 0 := by
  have hthin : 0 < thin := by norm_num [thin]
  have hthin1 : thin ≤ 1 := by norm_num [thin]
  have hstep : 0 < stepSize := by norm_num [stepSize]
  have hstepEsc : stepSize ≤ escapeShift := by norm_num [stepSize,escapeShift]
  obtain ⟨t, ht, hgt⟩ := hpeak
  have htpos : 0 < t := (show 0 < tallFraction by norm_num [tallFraction]).trans_le ht.1
  have ht0 := (hquad 0 t (by norm_num [escapeShift]) htpos.le (ht.2.trans (by norm_num))).2.2.2 rfl
  have htY := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 hY) htpos.le
  have hBhi : B ≤ -(tallFraction / 3) * Y := by
    apply le_of_mul_le_mul_right _ htpos
    norm_num at ht0
    nlinarith only [hU, ht0.1, hgt, htY]
  have hB0 : B ≤ 0 := hBhi.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num [tallFraction]) hY)
  obtain ⟨t0, ht0mem, ht0lo⟩ := hlo 0 (by norm_num [stepSize])
  have ht0D := (hquad 0 t0 (by norm_num [escapeShift]) ht0mem.1 (ht0mem.2.trans (by linarith))).1
  have hUhi : U ≤ -B * thin := by
    have ht0mul := mul_le_mul_of_nonpos_left ht0mem.2 hB0
    norm_num at ht0D
    linarith
  have hUD := (hquad 0 2 (by norm_num [escapeShift]) (by norm_num) le_rfl).2.2.2 rfl
  have hBlo : -4 * Y < B := by
    have hUB := mul_le_mul_of_nonneg_left hthin1 (neg_nonneg.mpr hB0)
    norm_num at hUD
    linarith only [hup, hUD.2, hUhi, hUB]
  have hYpos : 0 < Y := by
    by_contra! hn
    have : Y = 0 := le_antisymm hn hY
    rw [this, mul_zero] at hBlo hBhi
    linarith
  have hUhi' : U ≤ 4 * thin * Y := by
    have hmul := mul_le_mul_of_nonneg_right (show -B ≤ 4 * Y by linarith) hthin.le
    linarith
  obtain ⟨tL, htL, hgL⟩ := hlo (-stepSize) (by simp [abs_of_pos hstep])
  obtain ⟨tR, htR, hgR⟩ := hlo stepSize (by simp [abs_of_pos hstep])
  have hDL := hquad (-stepSize) tL (by simpa [abs_of_pos hstep] using hstepEsc)
    htL.1 (htL.2.trans (by linarith))
  have hDR := hquad stepSize tR (by simpa [abs_of_pos hstep] using hstepEsc)
    htR.1 (htR.2.trans (by linarith))
  have hmul (t : ℝ) (ht : t ∈ Icc 0 thin) : -(4 * thin * Y) ≤ B * t := by
    have h1 := mul_le_mul_of_nonneg_right hBlo.le ht.1
    have h2 := mul_le_mul_of_nonpos_left ht.2 (show -4 * Y ≤ 0 by linarith)
    linarith
  have hAlo : -(4 * thin * Y) ≤ A * stepSize := by
    linarith only [hDL.1, hgL, hU, hmul tL htL]
  have hAhi : A * stepSize ≤ 4 * thin * Y := by
    linarith only [hDR.1, hgR, hU, hmul tR htR]
  have hAabs : |A| * stepSize ≤ 4 * thin * Y := by
    rw [← abs_of_pos hstep, ← abs_mul]
    exact abs_le.mpr ⟨hAlo,hAhi⟩
  have hsquare (t : ℝ) (ht : t ∈ Icc 0 thin) : Y * t ^ 2 ≤ thin * Y := by
    have h1 := mul_le_mul_of_nonneg_left (ht.2.trans hthin1) ht.1
    have h2 := mul_le_mul_of_nonneg_left (show t ^ 2 ≤ thin by nlinarith only [h1, ht.2]) hY
    linarith
  have hX : X * stepSize ^ 2 ≤ 30 * thin * Y := by
    have hls := hDL.2.1
    have hrs := hDR.2.1
    rw [neg_sq] at hls
    linarith only [hls, hrs, hgL, hgR, hU, hmul tL htL, hmul tR htR,
      hsquare tL htL, hsquare tR htR, mul_nonneg hthin.le hY]
  have hDend := (hquad escapeShift escapeHeight
    (by norm_num [escapeShift]) (by norm_num [escapeHeight]) (by norm_num [escapeHeight])).2.2.1
  have hBend := mul_le_mul_of_nonneg_right hBhi (show 0 ≤ escapeHeight by norm_num [escapeHeight])
  have hDneg := (hquad (-escapeShift) escapeHeight (by norm_num [escapeShift]) (by norm_num [escapeHeight]) (by norm_num [escapeHeight])).2.2.1
  refine ⟨hYpos,hAabs,hBlo,hBhi,?_,?_⟩
  all_goals norm_num [stepSize,escapeShift,escapeHeight,tallFraction,thin] at hUhi' hX hAhi hAlo hBend hDend hDneg ⊢
  · linarith only [hUhi', hX, hAhi, hBend, hDend, hYpos]
  · linarith only [hUhi', hX, hAlo, hBend, hDneg, hYpos]



private def thinWedge : Set ℂ :=
  {z | 0 ≤ z.im ∧ z.im ≤ thin * (1 - |z.re|)}

private theorem thin_pos : 0 < thin := by norm_num [thin]

private theorem convex_thinWedge : Convex ℝ thinWedge := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ x.im ∧ x.im ≤ thin * (1 - |x.re|) at hx
  change 0 ≤ y.im ∧ y.im ≤ thin * (1 - |y.re|) at hy
  change 0 ≤ (a • x + b • y).im ∧
    (a • x + b • y).im ≤ thin * (1 - |(a • x + b • y).re|)
  simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · have habs := abs_add_le (a * x.re) (b * y.re)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at habs
    have h := mul_le_mul_of_nonneg_left habs thin_pos.le
    have hsum := congrArg (fun x : ℝ => thin * x) hab
    nlinarith only [h, hsum, mul_le_mul_of_nonneg_left hx.2 ha,
      mul_le_mul_of_nonneg_left hy.2 hb]

private theorem thinWedge_bounds {z : ℂ} (hz : z ∈ thinWedge) : |z.re| ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ thin := by
  change 0 ≤ z.im ∧ z.im ≤ thin * (1 - |z.re|) at hz
  have h : 0 ≤ 1 - |z.re| := nonneg_of_mul_nonneg_right (hz.1.trans hz.2) thin_pos
  refine ⟨by linarith, hz.1, ?_⟩
  exact hz.2.trans (by nlinarith only [mul_nonneg thin_pos.le (abs_nonneg z.re)])

private theorem integral_abs_sin_half_turn :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) = 2 := by
  rw [show (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  norm_num [integral_sin, Real.cos_pi]

private theorem perimeter_le_rectangle {K : Set ℂ} (hK : IsCompact K) (hn : K.Nonempty)
    {a b H : ℝ} (h : ∀ z ∈ K, z.re ∈ Icc a b ∧ z.im ∈ Icc 0 H) :
    perimeter K ≤ 2 * (b - a + H) := by
  have hf : Continuous (fun θ => sSup (projection θ '' K) - sInf (projection θ '' K)) :=
    (hK.continuous_sSup continuous_projection).sub (hK.continuous_sInf continuous_projection)
  have hg : Continuous (fun θ : ℝ => (b-a) * |Real.cos θ| + H * |Real.sin θ|) := by fun_prop
  have hInt : (∫ θ in (0 : ℝ)..Real.pi, (b-a) * |Real.cos θ| + H * |Real.sin θ|) =
      2 * (b-a+H) := by
    have h1 : IntervalIntegrable (fun θ : ℝ => (b-a) * |Real.cos θ|) volume 0 Real.pi :=
      (continuous_const.mul Real.continuous_cos.abs).continuousOn.intervalIntegrable
    have h2 : IntervalIntegrable (fun θ : ℝ => H * |Real.sin θ|) volume 0 Real.pi :=
      (continuous_const.mul Real.continuous_sin.abs).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_abs_cos_half_turn, integral_abs_sin_half_turn]
    ring
  rw [← hInt]
  apply intervalIntegral.integral_mono_on Real.pi_pos.le hf.continuousOn.intervalIntegrable
    hg.continuousOn.intervalIntegrable
  intro θ _
  have hp : Continuous (projection θ) := continuous_projection.comp (continuous_const.prodMk continuous_id)
  obtain ⟨p,hpK,hpE⟩ := hK.exists_sSup_image_eq hn hp.continuousOn
  obtain ⟨q,hqK,hqE⟩ := hK.exists_sInf_image_eq hn hp.continuousOn
  rw [hpE,hqE]
  have hx : |p.re - q.re| ≤ b-a := abs_le.mpr ⟨by linarith [(h p hpK).1.1,(h q hqK).1.2],
    by linarith [(h p hpK).1.2,(h q hqK).1.1]⟩
  have hy : |p.im - q.im| ≤ H := abs_le.mpr ⟨by linarith [(h p hpK).2.1,(h q hqK).2.2],
    by linarith [(h p hpK).2.2,(h q hqK).2.1]⟩
  have hx' : (p.re - q.re) * Real.cos θ ≤ (b-a) * |Real.cos θ| :=
    (le_abs_self ((p.re - q.re) * Real.cos θ)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  have hy' : (p.im - q.im) * Real.sin θ ≤ H * |Real.sin θ| :=
    (le_abs_self ((p.im - q.im) * Real.sin θ)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hy (abs_nonneg _))
  unfold projection
  linarith only [hx',hy']

private theorem combo_vertical_column {K : Set ℂ} (hK : Convex ℝ K) {a b : ℂ}
    (ha : a ∈ K) (hb : b ∈ K) {x : ℝ} (hax : a.re ≤ x) (hxb : x ≤ b.re)
    (hab : a.re < b.re) :
    let t := (x - a.re) / (b.re - a.re)
    0 ≤ t ∧ t ≤ 1 ∧ (⟨x, (1-t)*a.im+t*b.im⟩ : ℂ) ∈ K := by
  let t := (x-a.re)/(b.re-a.re)
  change 0 ≤ t ∧ t ≤ 1 ∧ (⟨x, (1-t)*a.im+t*b.im⟩ : ℂ) ∈ K
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hxb _)
  have htc : t * (b.re-a.re) = x-a.re := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  refine ⟨ht0,ht1,?_⟩
  convert hK ha hb (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t) using 1
  apply Complex.ext <;> simp only [Complex.add_re,Complex.smul_re,Complex.add_im,Complex.smul_im,
    smul_eq_mul]
  nlinarith only [htc]

private structure ThinSlices (K : Set ℂ) (H : ℝ) : Prop where
  Hpos : 0 < H
  Hle : H ≤ thin
  bounds : ∀ z ∈ K, |z.re| ≤ 1 ∧ z.im ∈ Icc 0 H
  low : ∀ x, |x| ≤ 991 / 1000 → ∃ t ∈ Icc 0 thin, (⟨x,H*t⟩ : ℂ) ∈ K
  tall : ∀ x, |x| ≤ 99 / 100 → ∃ t ∈ Icc tallFraction 1, (⟨x,H*t⟩ : ℂ) ∈ K

private theorem thinSlices_of_perimeter {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hw : K ⊆ thinWedge) (hp : 4 ≤ perimeter K) :
    ∃ H : ℝ, ThinSlices K H := by
  have hn := hint.mono interior_subset
  obtain ⟨P,hPK,hP⟩ := hK.exists_isMaxOn hn Complex.continuous_im.continuousOn
  obtain ⟨a,haK,ha⟩ := hK.exists_isMinOn hn Complex.continuous_re.continuousOn
  obtain ⟨b,hbK,hb⟩ := hK.exists_isMaxOn hn Complex.continuous_re.continuousOn
  let H := P.im
  have hH : 0 < H := by
    obtain ⟨z,hz⟩ := hint
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hzin : z + (⟨0,δ/2⟩ : ℂ) ∈ K := hball (Metric.mem_ball.mpr (by
      rw [dist_eq_norm,add_sub_cancel_left]
      have hh := norm_mk_le_abs_add 0 (δ/2)
      rw [abs_zero, zero_add,abs_of_pos (by positivity : (0:ℝ)<δ/2)] at hh
      linarith))
    have hp' : (z + (⟨0,δ/2⟩ : ℂ)).im ≤ H := hP hzin
    simp only [Complex.add_im] at hp'
    linarith [(thinWedge_bounds (hw (interior_subset hz))).2.1]
  have hHle : H ≤ thin := (thinWedge_bounds (hw hPK)).2.2
  have hbox (z : ℂ) (hz : z ∈ K) : z.re ∈ Icc a.re b.re ∧ z.im ∈ Icc 0 H :=
    ⟨⟨ha hz,hb hz⟩,⟨(thinWedge_bounds (hw hz)).2.1,hP hz⟩⟩
  have hW := hp.trans (perimeter_le_rectangle hK hn hbox)
  have ha1 := abs_le.mp (thinWedge_bounds (hw haK)).1
  have hb1 := abs_le.mp (thinWedge_bounds (hw hbK)).1
  have hP1 := abs_le.mp (thinWedge_bounds (hw hPK)).1
  have haEnd : a.re ≤ -1 + H := by linarith only [hW,hb1.2]
  have hbEnd : 1 - H ≤ b.re := by linarith only [hW,ha1.1]
  have hHsmall : H ≤ 1 / 10000 := hHle.trans (by norm_num [thin])
  have hai : a.im ≤ thin * H := by
    have hh : a.im ≤ thin * (1 - |a.re|) := (hw haK).2
    have hm := mul_le_mul_of_nonneg_left (neg_le_abs a.re) thin_pos.le
    have hm' := mul_le_mul_of_nonneg_left haEnd thin_pos.le
    nlinarith only [hh,hm,hm']
  have hbi : b.im ≤ thin * H := by
    have hh : b.im ≤ thin * (1 - |b.re|) := (hw hbK).2
    have hm := mul_le_mul_of_nonneg_left (le_abs_self b.re) thin_pos.le
    have hm' := mul_le_mul_of_nonneg_left hbEnd thin_pos.le
    nlinarith only [hh,hm,hm']
  have convert_column (x y : ℝ) (hy : (⟨x,y⟩ : ℂ) ∈ K) :
      ∃ t ∈ Icc 0 1, (⟨x,H*t⟩ : ℂ) ∈ K ∧ H*t = y := by
    have hby : y ∈ Icc 0 H := (hbox _ hy).2
    refine ⟨y/H,⟨div_nonneg hby.1 hH.le,(div_le_one hH).mpr hby.2⟩,?_⟩
    have he : H * (y / H) = y := by rw [mul_comm,div_mul_cancel₀ _ hH.ne']
    exact ⟨by simpa only [he] using hy,he⟩
  refine ⟨H,hH,hHle,fun z hz => ⟨(thinWedge_bounds (hw hz)).1,(hbox z hz).2⟩,?_,?_⟩
  · intro x hx
    obtain ⟨hx1,hx2⟩ := abs_le.mp hx
    have hxa : a.re ≤ x := by linarith only [haEnd,hHsmall,hx1]
    have hxb : x ≤ b.re := by linarith only [hbEnd,hHsmall,hx2]
    have hab : a.re < b.re := by linarith only [haEnd,hbEnd,hHsmall]
    obtain ⟨ht0,ht1,hz⟩ := combo_vertical_column hc haK hbK hxa hxb hab
    let τ := (x-a.re)/(b.re-a.re)
    change 0 ≤ τ at ht0
    change τ ≤ 1 at ht1
    have hzi : (1-τ)*a.im+τ*b.im ≤ H*thin := by
      nlinarith only [mul_le_mul_of_nonneg_left hai (sub_nonneg.mpr ht1),
        mul_le_mul_of_nonneg_left hbi ht0]
    obtain ⟨t,ht,hzt,he⟩ := convert_column _ _ hz
    refine ⟨t,⟨ht.1,?_⟩,hzt⟩
    exact le_of_mul_le_mul_left (by rwa [he]) hH
  · intro x hx
    obtain ⟨hx1,hx2⟩ := abs_le.mp hx
    have hxa : a.re < x := by linarith only [haEnd,hHsmall,hx1]
    have hxb : x < b.re := by linarith only [hbEnd,hHsmall,hx2]
    by_cases hxP : x ≤ P.re
    · have haP := hxa.trans_le hxP
      obtain ⟨ht0,ht1,hz⟩ := combo_vertical_column hc haK hPK hxa.le hxP haP
      let τ := (x-a.re)/(P.re-a.re)
      change τ ≤ 1 at ht1
      have htall : tallFraction ≤ τ := by
        apply (le_div_iff₀ (sub_pos.mpr haP)).mpr
        dsimp [tallFraction]
        linarith only [haEnd,hHsmall,hx1,hP1.2,ha1.1]
      have hzi : H*tallFraction ≤ (1-τ)*a.im+τ*P.im := by
        have hh := mul_le_mul_of_nonneg_left htall hH.le
        have h0 := mul_nonneg (sub_nonneg.mpr ht1) (hbox _ haK).2.1
        change P.im * tallFraction ≤ P.im * τ at hh
        change P.im * tallFraction ≤ _
        nlinarith only [hh,h0]
      obtain ⟨t,ht,hzt,he⟩ := convert_column _ _ hz
      exact ⟨t,⟨le_of_mul_le_mul_left (by rwa [he]) hH,ht.2⟩,hzt⟩
    · have hPx : P.re ≤ x := le_of_not_ge hxP
      have hPb := hPx.trans_lt hxb
      obtain ⟨ht0,ht1,hz⟩ := combo_vertical_column hc hPK hbK hPx hxb.le hPb
      let τ := (x-P.re)/(b.re-P.re)
      change 0 ≤ τ at ht0
      have htall : tallFraction ≤ 1-τ := by
        have hτ : τ * (b.re-P.re) = x-P.re := div_mul_cancel₀ _ (sub_pos.mpr hPb).ne'
        apply le_of_mul_le_mul_right _ (sub_pos.mpr hPb)
        dsimp [tallFraction]
        nlinarith only [hτ,hbEnd,hHsmall,hx2,hb1.2,hP1.1]
      have hzi : H*tallFraction ≤ (1-τ)*P.im+τ*b.im := by
        have hh := mul_le_mul_of_nonneg_left htall hH.le
        have h0 := mul_nonneg ht0 (hbox _ hbK).2.1
        change P.im * tallFraction ≤ P.im * (1-τ) at hh
        change P.im * tallFraction ≤ _
        nlinarith only [hh,h0]
      obtain ⟨t,ht,hzt,he⟩ := convert_column _ _ hz
      exact ⟨t,⟨le_of_mul_le_mul_left (by rwa [he]) hH,ht.2⟩,hzt⟩


private theorem flat_base_cost {f : Fin 3 → ℂ} {r H x : ℝ} (S : ThinSlices (focalBody f r) H) :
    r ≤ focalCost f (x : ℂ) := by
  by_contra! h
  have hi := mem_interior_focalBody_of_lt h
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let z := (x : ℂ) + (⟨0,-δ/2⟩ : ℂ)
  have hz : z ∈ focalBody f r := hball (Metric.mem_ball.mpr (by
    rw [show dist z (x : ℂ) = ‖(⟨0,-δ/2⟩ : ℂ)‖ by
      rw [dist_eq_norm]; dsimp only [z]; rw [add_sub_cancel_left]]
    have h := norm_mk_le_abs_add 0 (-δ/2)
    rw [abs_zero,zero_add,abs_of_neg (by linarith : -δ/2 < 0)] at h
    linarith))
  have hz0 := (S.bounds z hz).2.1
  change 0 ≤ ((x : ℂ) + (⟨0,-δ/2⟩ : ℂ)).im at hz0
  simp only [Complex.add_im,Complex.ofReal_im, zero_add] at hz0
  change 0 ≤ -δ/2 at hz0
  linarith

private theorem thin_slice_direction {f : Fin 3 → ℂ} {r H x0 : ℝ}
    (S : ThinSlices (focalBody f r) H) (hx0 : |x0| ≤ 99 / 100)
    (hd : ∀ i, (1:ℝ) / 32 ≤ focusDistance f (x0 : ℂ) i) :
    |(sumDirection f (x0 : ℂ)).re| ≤ 1 / 16 ∧
      |(sumDirection f (x0 : ℂ)).im| ≤ 1 / 16 ∧
      (⟨x0+escapeShift,H*escapeHeight⟩ : ℂ) ∈ focalBody f r ∧
      (⟨x0-escapeShift,H*escapeHeight⟩ : ℂ) ∈ focalBody f r := by
  let p : ℂ := x0
  let g (x t : ℝ) := focalCost f (⟨x0+x,H*t⟩ : ℂ) - r
  let U := focalCost f p - r
  let A := (sumDirection f p).re
  let B := H * (sumDirection f p).im
  let X := focalXX f p
  let Y := H ^ 2 * focalYY f p
  have hH := S.Hpos
  have hHle := S.Hle
  have hp (i : Fin 3) : 0 < focusDistance f p i := (by norm_num : 0 < (1:ℝ)/32).trans_le (hd i)
  have hcap : 0 ≤ focalYY f p ∧ focalYY f p ≤ 96 := by
    have hb (i : Fin 3) : 0 ≤ (focusDirection f p i).re ^ 2 / focusDistance f p i ∧
        (focusDirection f p i).re ^ 2 / focusDistance f p i ≤ 32 := by
      refine ⟨div_nonneg (sq_nonneg _) (hp i).le, (div_le_iff₀ (hp i)).mpr ?_⟩
      have h := Complex.abs_re_le_norm (focusDirection f p i)
      rw [(focusDirection_spec (hp i)).1] at h
      have hsq := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr h
      rw [sq_abs, one_pow] at hsq
      linarith only [hsq, hd i]
    unfold focalYY
    rw [Fin.sum_univ_three]
    exact ⟨by linarith only [(hb 0).1,(hb 1).1,(hb 2).1],
      by linarith only [(hb 0).2,(hb 1).2,(hb 2).2]⟩
  have hU : 0 ≤ U := sub_nonneg.mpr (flat_base_cost (x := x0) S)
  have hY : 0 ≤ Y := mul_nonneg (sq_nonneg H) hcap.1
  have hquad (x t : ℝ) (hx : |x| ≤ escapeShift) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
      let D := g x t - U - (A*x+B*t)
      0 ≤ D ∧ X*x^2/6-Y*t^2/3 ≤ D ∧ D ≤ 2*X*x^2+2*Y*t^2 ∧
        (x=0 → Y*t^2/3 ≤ D ∧ D ≤ Y*t^2) := by
    have hw (i : Fin 3) : 2 * (|x| + |H*t|) ≤ focusDistance f p i := by
      rw [abs_of_nonneg (mul_nonneg hH.le ht0)]
      have hht := mul_le_mul_of_nonneg_left ht2 hH.le
      norm_num [escapeShift] at hx
      norm_num [thin] at hHle
      linarith only [hht,hx,hHle,hd i]
    have hb := quadratic_focal_bounds hp hw
    dsimp only at hb ⊢
    have hpt : p + (⟨x,H*t⟩ : ℂ) = ⟨x0+x,H*t⟩ := by
      apply Complex.ext <;> simp [p,Complex.add_re,Complex.add_im]
    have hYeq : focalYY f p * (H*t)^2 = Y*t^2 := by dsimp only [Y]; ring
    have hYeq' : 2*focalYY f p * (H*t)^2 = 2*Y*t^2 := by dsimp only [Y]; ring
    have hB : (sumDirection f p).im * (H*t) = B*t := by dsimp only [B]; ring
    have hD : focalCost f (p + (⟨x,H*t⟩ : ℂ)) - focalCost f p -
        ((sumDirection f p).re*x+(sumDirection f p).im*(H*t)) =
        g x t - U - (A*x+B*t) := by
      rw [hpt,hB]
      dsimp only [g,U,A]
      ring
    rw [hD,hYeq,hYeq'] at hb
    exact hb
  have hlo (x : ℝ) (hx : |x| ≤ stepSize) : ∃ t ∈ Icc 0 thin, g x t ≤ 0 := by
    have h : |x0+x| ≤ 991 / 1000 := (abs_add_le _ _).trans (by
      norm_num [stepSize] at hx
      linarith)
    obtain ⟨t,ht,hm⟩ := S.low (x0+x) h
    exact ⟨t,ht,sub_nonpos.mpr hm⟩
  have hpeak : ∃ t ∈ Icc tallFraction 1, g 0 t ≤ 0 := by
    obtain ⟨t,ht,hm⟩ := S.tall x0 hx0
    exact ⟨t,ht,by simpa only [g,add_zero] using sub_nonpos.mpr (show focalCost f _ ≤ r from hm)⟩
  have hup : 0 < g 0 2 := by
    apply lt_of_not_ge
    intro hn
    have hm : (⟨x0+0,H*2⟩ : ℂ) ∈ focalBody f r := sub_nonpos.mp hn
    have hh := (S.bounds _ hm).2.2
    change H*2 ≤ H at hh
    linarith
  obtain ⟨_,hA,hBlo,hBhi,hgpos,hgneg⟩ := flat_slice_estimates hU hY hquad hlo hpeak hup
  have hH1 : H ≤ 1 := hHle.trans (by norm_num [thin])
  have hYsmall : Y ≤ 96*H := by
    have hsq := mul_le_mul_of_nonneg_left hH1 hH.le
    have hh := mul_le_mul_of_nonneg_left hcap.2 (sq_nonneg H)
    dsimp only [Y]
    nlinarith only [hsq,hh]
  have hBneg : B ≤ 0 := hBhi.trans (by
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num [tallFraction]) hY)
  have hBabs : H * |(sumDirection f p).im| ≤ 4 * Y := by
    rw [← abs_of_nonneg hH.le, ← abs_mul, ← show B = H * (sumDirection f p).im from rfl,
      abs_of_nonpos hBneg]
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · change |A| ≤ 1/16
    norm_num [stepSize,thin] at hA hHle
    linarith only [hA,hYsmall,hHle]
  · apply le_of_mul_le_mul_left _ hH
    have hYsq : Y ≤ 96*H^2 := by
      rw [mul_comm 96]
      exact mul_le_mul_of_nonneg_left hcap.2 (sq_nonneg H)
    have hh := mul_le_mul_of_nonneg_left hHle hH.le
    norm_num [thin] at hh
    nlinarith only [hBabs,hYsq,hh]
  · exact sub_nonpos.mp hgpos.le
  · change focalCost f (⟨x0 + -escapeShift, H*escapeHeight⟩ : ℂ) ≤ r
    exact sub_nonpos.mp hgneg.le

-- Without a nearby focus, extrapolating the distance estimate puts a point beyond the base.
private theorem thin_slice_near_focus {f : Fin 3 → ℂ} {r H : ℝ}
    (S : ThinSlices (focalBody f r) H) :
    (∃ i, focusDistance f ((-99 / 100 : ℝ) : ℂ) i < 1 / 32) ∧
    (∃ j, focusDistance f ((99 / 100 : ℝ) : ℂ) j < 1 / 32) := by
  constructor
  · by_contra! h
    have hM := (thin_slice_direction S (x0 := -99/100) (by norm_num) h).2.2.2
    have hB := (S.bounds _ hM).1
    change |(-99/100:ℝ)-escapeShift| ≤ 1 at hB
    norm_num [escapeShift] at hB
  · by_contra! h
    have hM := (thin_slice_direction S (x0 := 99/100) (by norm_num) h).2.2.1
    have hB := (S.bounds _ hM).1
    change |(99/100:ℝ)+escapeShift| ≤ 1 at hB
    norm_num [escapeShift] at hB


private theorem near_focus_axes {f : Fin 3 → ℂ} {a : ℝ} {i : Fin 3}
    (h : focusDistance f (a : ℂ) i < 1 / 32) :
    |a - (f i).re| < 1 / 32 ∧ |(f i).im| < 1 / 32 := by
  have hr := Complex.abs_re_le_norm ((a : ℂ) - f i)
  have hi := Complex.abs_im_le_norm ((a : ℂ) - f i)
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,
    abs_neg, ← dist_eq_norm] at hr hi
  exact ⟨hr.trans_lt h,hi.trans_lt h⟩

private theorem focusDirection_near_horizontal {f : Fin 3 → ℂ} {a : ℝ} {i : Fin 3}
    (hx : 1/2 ≤ |a-(f i).re|) (hy : |(f i).im| ≤ 1/32) :
    let u := focusDirection f (a : ℂ) i
    (1/2 ≤ |u.re| ∧ |u.re| ≤ 1) ∧ |u.im| ≤ 1/8 ∧
    ((0 ≤ a - (f i).re → 0 ≤ u.re) ∧ (a - (f i).re ≤ 0 → u.re ≤ 0)) := by
  let ρ := focusDistance f (a : ℂ) i
  let u := focusDirection f (a : ℂ) i
  have hρ : 1/2 ≤ ρ := hx.trans (by
    have h := Complex.abs_re_le_norm ((a : ℂ) - f i)
    simpa only [ρ,focusDistance,Complex.sub_re,Complex.ofReal_re,← dist_eq_norm] using h)
  have hρp : 0 < ρ := (by norm_num : (0:ℝ) < 1/2).trans_le hρ
  have hu := (focusDirection_spec hρp).1
  change ‖u‖ = 1 at hu
  have hre : u.re = ρ⁻¹ * (a - (f i).re) := by
    simp only [u, ρ, focusDirection, Complex.smul_re,smul_eq_mul,Complex.sub_re,Complex.ofReal_re]
  have him : u.im = ρ⁻¹ * (-(f i).im) := by
    simp only [u, ρ, focusDirection, Complex.smul_im,smul_eq_mul,Complex.sub_im,Complex.ofReal_im,zero_sub]
  have hb : |u.im| ≤ 1/8 := by
    rw [him, abs_mul, abs_neg,abs_of_nonneg (inv_nonneg.mpr hρp.le), ← div_eq_inv_mul]
    apply (div_le_iff₀ hρp).mpr
    linarith only [hρ,hy]
  have hunit : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hs : Complex.normSq u = 1 := by simp only [Complex.normSq_eq_norm_sq,hu,one_pow]
    simpa only [Complex.normSq_apply,pow_two] using hs
  have hbig : 1/2 ≤ |u.re| := by
    by_contra! hsmall
    have hi := (sq_le_sq₀ (abs_nonneg u.im) (by norm_num)).mpr hb
    have hr := (sq_le_sq₀ (abs_nonneg u.re) (by norm_num : (0:ℝ) ≤ 1/2)).mpr hsmall.le
    rw [sq_abs] at hi hr
    nlinarith only [hunit,hi,hr]
  have hmax := Complex.abs_re_le_norm u
  rw [hu] at hmax
  refine ⟨⟨hbig,hmax⟩,hb,?_,?_⟩
  · intro h
    rw [hre]
    exact mul_nonneg (inv_nonneg.mpr hρp.le) h
  · intro h
    rw [hre]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hρp.le) h

private theorem norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| :=
  norm_mk_le_abs_add z.re z.im

private theorem three_indices {i j : Fin 3} (h : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  have hfinite : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide
  exact hfinite i j h

private theorem every_index_of_distinct {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

private theorem sum_of_distinct_fin3 {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (u : Fin 3 → ℂ) : ∑ l, u l = (u i + u j) + u k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at * <;> abel

-- A body with perimeter at least four forces one focus near each base endpoint.
-- At a central slice those two directions nearly cancel, leaving the third unit direction.
private theorem thinWedge_perimeter_lt_four {f : Fin 3 → ℂ} {r : ℝ}
    (hN : (interior (focalBody f r)).Nonempty) (hW : focalBody f r ⊆ thinWedge) :
    perimeter (focalBody f r) < 4 := by
  by_contra! hp
  obtain ⟨H,S⟩ := thinSlices_of_perimeter (isCompact_focalBody f r)
    (convex_focalBody f r) hN hW hp
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := thin_slice_near_focus S
  have hiAxes := near_focus_axes hi
  have hjAxes := near_focus_axes hj
  have hij : i ≠ j := by
    intro h
    subst j
    have h1 := neg_abs_le ((-99/100:ℝ)-(f i).re)
    have h2 := le_abs_self ((99/100:ℝ)-(f i).re)
    linarith only [h1,h2,hiAxes.1,hjAxes.1]
  obtain ⟨k,hki,hkj⟩ := three_indices hij
  have hex : ∃ a : ℝ, |a| ≤ 1/5 ∧ 1/32 ≤ focusDistance f (a : ℂ) k := by
    by_cases h : 1/32 ≤ focusDistance f ((1/5:ℝ):ℂ) k
    · exact ⟨1/5,by norm_num,h⟩
    · refine ⟨-1/5,by norm_num,?_⟩
      by_contra! hh
      have hd := (near_focus_axes (lt_of_not_ge h)).1
      have hd' := (near_focus_axes hh).1
      have h1 := le_abs_self ((1/5:ℝ)-(f k).re)
      have h2 := neg_abs_le ((-1/5:ℝ)-(f k).re)
      linarith only [hd,hd',h1,h2]
  obtain ⟨a,ha,hk⟩ := hex
  have ha' := abs_le.mp ha
  have hXi : 1/2 ≤ a-(f i).re := by
    have hh := neg_le_abs ((-99/100:ℝ)-(f i).re)
    linarith only [ha'.1,hiAxes.1,hh]
  have hXj : a-(f j).re ≤ -1/2 := by
    have hh := le_abs_self ((99/100:ℝ)-(f j).re)
    linarith only [ha'.2,hjAxes.1,hh]
  have hdist (l : Fin 3) : 1/32 ≤ focusDistance f (a : ℂ) l := by
    rcases every_index_of_distinct hij hki hkj l with hl | hl | hl
    · rw [hl]
      have h := Complex.re_le_norm ((a : ℂ)-f i)
      simp only [Complex.sub_re,Complex.ofReal_re,← dist_eq_norm] at h
      change a-(f i).re ≤ focusDistance f (a : ℂ) i at h
      linarith
    · rw [hl]
      have h := neg_le_abs (((a : ℂ)-f j).re)
      have hh := Complex.abs_re_le_norm ((a : ℂ)-f j)
      simp only [Complex.sub_re,Complex.ofReal_re,← dist_eq_norm] at h hh
      change |a-(f j).re| ≤ focusDistance f (a : ℂ) j at hh
      linarith
    · rwa [hl]
  have hiDir := focusDirection_near_horizontal
    (hXi.trans (le_abs_self (a-(f i).re))) hiAxes.2.le
  have hjDir := focusDirection_near_horizontal
    ((show 1/2 ≤ -(a-(f j).re) by linarith).trans (neg_le_abs (a-(f j).re))) hjAxes.2.le
  dsimp only at hiDir hjDir
  let p := focusDirection f (a : ℂ) i
  let q := focusDirection f (a : ℂ) j
  let s := focusDirection f (a : ℂ) k
  let D := sumDirection f (a : ℂ)
  have hpi : 0 ≤ p.re := hiDir.2.2.1 (by linarith)
  have hqi : q.re ≤ 0 := hjDir.2.2.2 (by linarith)
  have hpI : 1/2 ≤ p.re ∧ p.re ≤ 1 := by
    have h := hiDir.1
    change 1/2 ≤ |p.re| ∧ |p.re| ≤ 1 at h
    simpa only [abs_of_nonneg hpi] using h
  have hqI : 1/2 ≤ -q.re ∧ -q.re ≤ 1 := by
    have h := hjDir.1
    change 1/2 ≤ |q.re| ∧ |q.re| ≤ 1 at h
    simpa only [abs_of_nonpos hqi] using h
  have hPQx : |(p+q).re| ≤ 1/2 := by
    rw [Complex.add_re]
    exact abs_le.mpr ⟨by linarith only [hpI.1,hqI.2],by linarith only [hpI.2,hqI.1]⟩
  have hPQy : |(p+q).im| ≤ 1/4 := by
    rw [Complex.add_im]
    linarith only [abs_add_le p.im q.im,
      (show |p.im| ≤ 1/8 from hiDir.2.1), (show |q.im| ≤ 1/8 from hjDir.2.1)]
  have hPQ : ‖p+q‖ ≤ 3/4 := (norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hD := thin_slice_direction S (ha.trans (by norm_num)) hdist
  have hDsmall : ‖D‖ ≤ 1/8 := (norm_le_abs_re_add_abs_im _).trans
    (by linarith only [(show |D.re| ≤ 1/16 from hD.1),(show |D.im| ≤ 1/16 from hD.2.1)])
  have hsk : ‖s‖ = 1 := (focusDirection_spec ((by norm_num : (0:ℝ) < 1/32).trans_le hk)).1
  have hsum : D = (p+q)+s := sum_of_distinct_fin3 hij hki hkj _
  have heq : s = D - (p+q) := by rw [hsum]; abel
  have hnorm : ‖s‖ ≤ ‖D‖ + ‖p+q‖ := by rw [heq]; exact norm_sub_le _ _
  linarith


private noncomputable def thinVertices : Fin 3 → ℂ := ![-1,1,⟨0,thin⟩]

private theorem thinVertices_independent : AffineIndependent ℝ thinVertices := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum i
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hsum
  rw [Fin.sum_univ_three] at hw
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp [thinVertices,Complex.add_re] at hre
  simp [thinVertices,Complex.add_im,thin_pos.ne'] at him
  have h0 : w 0 = 0 := by linarith
  have h1 : w 1 = 0 := by linarith
  fin_cases i <;> assumption

private theorem thin_triangle_subset : triangle thinVertices ⊆ thinWedge := by
  apply convexHull_min _ convex_thinWedge
  rintro _ ⟨i,rfl⟩
  fin_cases i <;> simp [thinVertices,thinWedge,thin_pos.le]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403370.main) := by
  intro h
  obtain ⟨E,hE,hsub,hopt⟩ := (h thinVertices thinVertices_independent).2.2.2
  obtain ⟨f,r,_,rfl,hN⟩ := hE
  have hlt := thinWedge_perimeter_lt_four hN (hsub.trans thin_triangle_subset)
  let P := perimeter (focalBody f r)
  let l := (max 0 P + 4) / 4
  have hmax : max 0 P < 4 := max_lt (by norm_num) hlt
  have hl : 0 < l := by dsimp only [l]; linarith [le_max_left 0 P]
  have hl2 : l < 2 := by dsimp only [l]; linarith
  have ha : (-1 : ℂ) ∈ triangle thinVertices := by
    exact subset_convexHull ℝ (range thinVertices) ⟨0, by simp [thinVertices]⟩
  have hb : (-1 : ℂ) + ((2 : ℝ) : ℂ) ∈ triangle thinVertices := by
    exact subset_convexHull ℝ (range thinVertices) ⟨1, by norm_num [thinVertices]⟩
  obtain ⟨E,hE,hEsub,hper⟩ := inscribed_perimeter_ge_near_horizontal_side thinVertices_independent hl hl2 ha hb
  have hh := hopt E hE hEsub
  change perimeter E ≤ P at hh
  dsimp only [l] at hper
  linarith only [hper,hh,le_max_right 0 P,hmax]

