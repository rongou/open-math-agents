import OMAStatements.S_mo_286244
import Mathlib

/-! Disproof: an affine regular hexagon of area one has constant f_K equal to 7/3. -/

namespace OMA.P_mo_286244

open MeasureTheory Set
open scoped Pointwise

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The hexagon with vertices (1/3,0), (1/3,1), (0,1), (-1/3,0), (-1/3,-1), (0,-1). -/
def K : Set E := {p | |3 * p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧ |3 * p 0 - p 1| ≤ 1}

/-- The cross product with w. -/
def phi (w p : E) : ℝ := w 0 * p 1 - w 1 * p 0

def IsEllipsoid (K : Set E) : Prop :=
  ∃ A : E ≃ᵃ[ℝ] E, K = A '' Metric.closedBall 0 1


theorem cont0 : Continuous (fun p : E => p 0) := by fun_prop
theorem cont1 : Continuous (fun p : E => p 1) := by fun_prop

def U : Set E := {p | |3 * p 0| < 1 ∧ |p 1| < 1 ∧ |3 * p 0 - p 1| < 1}

theorem K_closed : IsClosed K := by
  have h0 := cont0
  have h1 := cont1
  refine IsClosed.inter (isClosed_le (f := fun p : E => |3 * p 0|) (by fun_prop) continuous_const)
    (IsClosed.inter (isClosed_le (f := fun p : E => |p 1|) (by fun_prop) continuous_const)
      (isClosed_le (f := fun p : E => |3 * p 0 - p 1|) (by fun_prop) continuous_const))

theorem U_open : IsOpen U := by
  have h0 := cont0
  have h1 := cont1
  refine IsOpen.inter (isOpen_lt (f := fun p : E => |3 * p 0|) (by fun_prop) continuous_const)
    (IsOpen.inter (isOpen_lt (f := fun p : E => |p 1|) (by fun_prop) continuous_const)
      (isOpen_lt (f := fun p : E => |3 * p 0 - p 1|) (by fun_prop) continuous_const))

theorem U_sub : U ⊆ K := fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

theorem zero_mem_U : (0 : E) ∈ U := by
  simp [U]

theorem U_sub_interior : U ⊆ interior K := interior_maximal U_sub U_open

theorem K_compact : IsCompact K := by
  refine Metric.isCompact_of_isClosed_isBounded K_closed ?_
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 2)).subset ?_
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn : ‖p‖ ^ 2 = ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hn
  rw [abs_le] at h1 h2
  nlinarith [norm_nonneg p]

theorem K_convex : Convex ℝ K := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  rw [abs_le] at x1 x2 x3 y1 y2 y3
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    rw [abs_le] <;> constructor <;> nlinarith

theorem K_interior : (interior K).Nonempty := ⟨0, U_sub_interior zero_mem_U⟩

theorem K_neg (p : E) (hp : p ∈ K) : -p ∈ K := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.neg_apply]
  · rw [mul_neg, abs_neg]; exact h1
  · rw [abs_neg]; exact h2
  · rw [show 3 * -p 0 - -p 1 = -(3 * p 0 - p 1) by ring, abs_neg]; exact h3

theorem K_frontier (x : E) (hx : x ∈ frontier K) :
    x ∈ K ∧ (|3 * x 0| = 1 ∨ |x 1| = 1 ∨ |3 * x 0 - x 1| = 1) := by
  rw [frontier, K_closed.closure_eq] at hx
  obtain ⟨hK, hI⟩ := hx
  refine ⟨hK, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  exact hI (U_sub_interior ⟨lt_of_le_of_ne hK.1 h1, lt_of_le_of_ne hK.2.1 h2,
    lt_of_le_of_ne hK.2.2 h3⟩)

theorem ne_zero_of_frontier (x : E) (hx : x ∈ frontier K) : (2 : ℝ) • x ≠ 0 := by
  intro h
  rw [smul_eq_zero] at h
  rcases h with h | h
  · norm_num at h
  · subst h
    exact hx.2 (U_sub_interior zero_mem_U)

theorem interior_lt (q : E) (hq : q ∈ interior K) : 3 * q 0 < 1 := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
  obtain ⟨ε, hε, hball⟩ := hq
  have hm : q + (ε / 2) • EuclideanSpace.single 0 1 ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have := (abs_le.mp hm.1).2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply] at this
  simp at this
  linarith

theorem K_not_ellipsoid : ¬ IsEllipsoid K := by
  rintro ⟨A, hA⟩
  have hopen : IsOpenMap A.toAffineMap :=
    (A.toContinuousAffineEquiv.toHomeomorph).isOpenMap
  have hsc : StrictConvex ℝ K := by
    rw [hA]
    exact (strictConvex_closedBall ℝ (0 : E) 1).affine_image hopen
  have hv1 : (!₂[1/3, 0] : E) ∈ K := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have hv2 : (!₂[1/3, 1] : E) ∈ K := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have hne : (!₂[1/3, 0] : E) ≠ !₂[1/3, 1] := by
    intro h
    have := congrArg (fun p : E => p 1) h
    norm_num at this
  have hm := hsc hv1 hv2 hne (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have := interior_lt _ hm
  norm_num at this

def Kp : Set (ℝ × ℝ) := {q | |3 * q.1| ≤ 1 ∧ |q.2| ≤ 1 ∧ |3 * q.1 - q.2| ≤ 1}

lemma Kp_closed : IsClosed Kp := by
  unfold Kp
  simp only [ofPred_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

lemma Kp_fiber (u : ℝ) : volume (Prod.mk u ⁻¹' Kp) =
    (Icc (-1/3 : ℝ) (1/3)).indicator (fun u => ENNReal.ofReal (2 - 3 * |u|)) u := by
  by_cases h : u ∈ Icc (-1/3 : ℝ) (1/3)
  · rw [indicator_of_mem h]
    have hs : Prod.mk u ⁻¹' Kp = Icc (max (-1) (3*u-1)) (min 1 (3*u+1)) := by
      ext v
      simp only [Kp, mem_preimage, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff, abs_le]
      obtain ⟨h1, h2⟩ := h
      constructor
      · rintro ⟨_, ⟨a, b⟩, c, d⟩
        refine ⟨⟨a, ?_⟩, b, ?_⟩ <;> linarith
      · rintro ⟨⟨a, b⟩, c, d⟩
        refine ⟨⟨?_, ?_⟩, ⟨a, c⟩, ?_, ?_⟩ <;> linarith
    rw [hs, Real.volume_Icc]
    congr 1
    obtain ⟨h1, h2⟩ := h
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h0, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [indicator_of_notMem h]
    have hs : Prod.mk u ⁻¹' Kp = ∅ := by
      ext v
      simp only [Kp, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨a, -, -⟩
      apply h
      rw [abs_le] at a
      constructor <;> linarith
    rw [hs, measure_empty]

lemma K_eq_preimage : K = (fun p : E => MeasurableEquiv.finTwoArrow (WithLp.ofLp p)) ⁻¹' Kp := by
  ext p
  exact Iff.rfl

lemma integral_tent : ∫ u in (-1/3 : ℝ)..(1/3), (2 - 3 * |u|) = 1 := by
  have hc : Continuous (fun u : ℝ => 2 - 3 * |u|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ u in (-1/3 : ℝ)..0, (2 - 3 * |u|) = ∫ u in (-1/3 : ℝ)..0, (2 + 3 * u) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    simp only
    rw [abs_of_nonpos hx.2]; ring
  have e2 : ∫ u in (0 : ℝ)..(1/3), (2 - 3 * |u|) = ∫ u in (0 : ℝ)..(1/3), (2 - 3 * u) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    simp only
    rw [abs_of_nonneg hx.1]
  rw [e1, e2]
  have hi : ∀ a b : ℝ, ∫ u in a..b, (3 * u) = 3 * ((b ^ 2 - a ^ 2) / 2) := by
    intro a b
    rw [intervalIntegral.integral_const_mul, integral_id]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), hi, hi]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

theorem K_volume : volume K = 1 := by
  have hmp : MeasurePreserving (fun p : E => MeasurableEquiv.finTwoArrow (WithLp.ofLp p))
      volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  rw [K_eq_preimage, hmp.measure_preimage Kp_closed.measurableSet.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply Kp_closed.measurableSet]
  simp_rw [Kp_fiber]
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      integral_tent, ENNReal.ofReal_one]
  · exact (Continuous.integrableOn_Icc (by fun_prop))
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall (fun u hu => ?_)
    have := abs_le.mpr (⟨by linarith [hu.1], hu.2⟩ : -(1/3 : ℝ) ≤ u ∧ u ≤ 1/3)
    simp only [Pi.zero_apply]
    linarith

lemma vol_image_equiv {α β : Type*} [MeasureSpace α] [MeasureSpace β] (e : α ≃ᵐ β)
    (he : MeasurePreserving e) (X : Set α) : volume (e '' X) = volume X := by
  rw [e.image_eq_preimage_symm]
  exact (he.symm e).measure_preimage_equiv X

lemma fiber_eq_Icc (F : Set ℝ) (hF : IsCompact F) (hc : Convex ℝ F) (hne : F.Nonempty) :
    F = Icc (sInf F) (sSup F) := by
  have ho := convex_iff_ordConnected.mp hc
  apply Subset.antisymm
  · intro y hy
    exact ⟨csInf_le hF.bddBelow hy, le_csSup hF.bddAbove hy⟩
  · exact ho.out (hF.sInf_mem hne) (hF.sSup_mem hne)

open Classical in
lemma vol_fiber_add (F : Set ℝ) (hF : IsCompact F) (hc : Convex ℝ F) :
    volume (F + Icc 0 1) = volume F + (if F.Nonempty then 1 else 0) := by
  rcases F.eq_empty_or_nonempty with h | h
  · subst h; simp
  rw [if_pos h]
  set a := sInf F
  set b := sSup F
  have hab : a ≤ b := csInf_le_csSup h hF.bddBelow hF.bddAbove
  have hFe := fiber_eq_Icc F hF hc h
  have : F + Icc 0 1 = Icc a (b + 1) := by
    rw [hFe]
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hx1, hx2⟩, t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro y ⟨hy1, hy2⟩
      by_cases hyb : y ≤ b
      · exact ⟨y, ⟨hy1, hyb⟩, 0, ⟨le_refl _, zero_le_one⟩, by simp⟩
      · push Not at hyb
        exact ⟨b, ⟨hab, le_refl _⟩, y - b, ⟨by linarith, by linarith⟩, by ring⟩
  rw [this, hFe, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by linarith) zero_le_one]
  congr 1; ring

lemma lemmaQ (B : Set (ℝ × ℝ)) (hB : IsCompact B) (hc : Convex ℝ B) :
    volume (B + (fun t : ℝ => ((0 : ℝ), t)) '' Icc 0 1) = volume B + volume (Prod.fst '' B) := by
  set V := (fun t : ℝ => ((0 : ℝ), t)) '' Icc 0 1
  have hV : IsCompact V := isCompact_Icc.image (by fun_prop)
  have hBV : MeasurableSet (B + V) := (hB.add hV).measurableSet
  have hBm : MeasurableSet B := hB.measurableSet
  have hP : MeasurableSet (Prod.fst '' B) := (hB.image continuous_fst).measurableSet
  have hfib : ∀ u : ℝ, Prod.mk u ⁻¹' (B + V) = Prod.mk u ⁻¹' B + Icc 0 1 := by
    intro u
    ext y
    simp only [mem_preimage, V]
    constructor
    · rintro ⟨b, hb, _, ⟨t, ht, rfl⟩, h⟩
      refine ⟨y - t, ?_, t, ht, by ring⟩
      have : b = (u, y - t) := by
        rw [Prod.ext_iff] at h ⊢; simp at h; constructor <;> linarith [h.1, h.2]
      show (u, y - t) ∈ B
      rw [← this]; exact hb
    · rintro ⟨x, hx, t, ht, rfl⟩
      exact ⟨(u, x), hx, _, ⟨t, ht, rfl⟩, by simp⟩
  have hfc : ∀ u : ℝ, IsCompact (Prod.mk u ⁻¹' B) := fun u =>
    (hB.image continuous_snd).of_isClosed_subset
      (hB.isClosed.preimage (by fun_prop)) (fun y hy => ⟨(u, y), hy, rfl⟩)
  have hfcv : ∀ u : ℝ, Convex ℝ (Prod.mk u ⁻¹' B) := by
    intro u x hx y hy s t hs ht hst
    have := hc hx hy hs ht hst
    simp only [mem_preimage]
    convert this using 1
    ext
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; rw [← add_mul, hst, one_mul]
    · simp
  have key : ∀ u : ℝ, volume (Prod.mk u ⁻¹' (B + V)) =
      volume (Prod.mk u ⁻¹' B) + (Prod.fst '' B).indicator 1 u := by
    intro u
    rw [hfib, vol_fiber_add _ (hfc u) (hfcv u)]
    congr 1
    by_cases h : (Prod.mk u ⁻¹' B).Nonempty
    · rw [if_pos h, indicator_of_mem]
      · rfl
      · obtain ⟨y, hy⟩ := h; exact ⟨(u, y), hy, rfl⟩
    · rw [if_neg h, indicator_of_notMem]
      rintro ⟨p, hp, rfl⟩
      exact h ⟨p.2, by simpa using hp⟩
  rw [Measure.volume_eq_prod, Measure.prod_apply hBV, Measure.prod_apply hBm]
  simp_rw [key]
  rw [lintegral_add_left (measurable_measure_prodMk_left hBm), lintegral_indicator_one hP]

noncomputable def Mw (w : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-w 1, w 0; w 0 / (w 0 ^ 2 + w 1 ^ 2), w 1 / (w 0 ^ 2 + w 1 ^ 2)]

noncomputable def Tw (w : E) : E → ℝ × ℝ := fun p =>
  MeasurableEquiv.finTwoArrow (Matrix.toLin' (Mw w) (WithLp.ofLp p))

lemma Tw_apply (w p : E) : Tw w p =
    (phi w p, (w 0 * p 0 + w 1 * p 1) / (w 0 ^ 2 + w 1 ^ 2)) := by
  simp [Tw, Mw, phi, MeasurableEquiv.finTwoArrow, dotProduct, Fin.sum_univ_two]
  constructor <;> ring

lemma vol_Tw (w : E) (hw : w ≠ 0) (X : Set E) : volume (Tw w '' X) = volume X := by
  have hN : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    intro h
    apply hw
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    ext i; fin_cases i <;> simp [h0, h1]
  have hdet : LinearMap.det (Matrix.toLin' (Mw w)) = -1 := by
    rw [LinearMap.det_toLin', Mw, Matrix.det_fin_two_of]
    field_simp
    ring
  have : Tw w '' X = MeasurableEquiv.finTwoArrow ''
      (Matrix.toLin' (Mw w) '' ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm '' X)) := by
    rw [image_image, image_image]; rfl
  rw [this, vol_image_equiv _ (volume_preserving_finTwoArrow ℝ),
    MeasureTheory.Measure.addHaar_image_linearMap, hdet,
    vol_image_equiv _ (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)]
  simp

lemma Tw_map_add (w p q : E) : Tw w (p + q) = Tw w p + Tw w q := by
  simp only [Tw_apply, phi, PiLp.add_apply, Prod.mk_add_mk]
  congr 1 <;> ring

lemma Tw_map_smul (w p : E) (c : ℝ) : Tw w (c • p) = c • Tw w p := by
  simp only [Tw_apply, phi, PiLp.smul_apply, Prod.smul_mk, smul_eq_mul]
  congr 1 <;> ring

lemma Tw_add (w : E) (S X : Set E) : Tw w '' (S + X) = Tw w '' S + Tw w '' X := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (Tw_map_add w a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Tw_map_add w a b⟩

lemma Tw_seg (w : E) (hw : w ≠ 0) :
    Tw w '' segment ℝ 0 w = (fun t : ℝ => ((0 : ℝ), t)) '' Icc 0 1 := by
  have hN : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    intro h
    apply hw
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    ext i; fin_cases i <;> simp [h0, h1]
  rw [segment_eq_image, image_image]
  apply image_congr
  intro t _
  simp only [smul_zero, zero_add, Tw_apply, phi]
  ext
  · simp; ring
  · simp; field_simp

theorem vol_add_segment (A : Set E) (hA : IsCompact A) (hc : Convex ℝ A) (w : E) (hw : w ≠ 0) :
    volume (A + segment ℝ 0 w) = volume A + volume (phi w '' A) := by
  have hT : Tw w = fun p => (phi w p, (w 0 * p 0 + w 1 * p 1) / (w 0 ^ 2 + w 1 ^ 2)) :=
    funext (Tw_apply w)
  have hcont : Continuous (Tw w) := by
    rw [hT]; unfold phi; fun_prop
  have hlin : IsLinearMap ℝ (Tw w) := ⟨Tw_map_add w, fun c p => Tw_map_smul w p c⟩
  rw [← vol_Tw w hw (A + _), Tw_add, Tw_seg w hw,
    lemmaQ _ (hA.image hcont) (hc.is_linear_image hlin), vol_Tw w hw, image_image]
  congr 2
  apply image_congr
  intro p _
  rw [Tw_apply]

theorem hull_eq (x : E) :
    convexHull ℝ (K ∪ (fun y => (2 : ℝ) • x - y) '' K) = K + segment ℝ 0 ((2 : ℝ) • x) := by
  apply le_antisymm
  · have hsub : K ∪ (fun y => (2 : ℝ) • x - y) '' K ⊆ K + {0, (2 : ℝ) • x} := by
      rintro z (hz | ⟨p, hp, rfl⟩)
      · exact ⟨z, hz, 0, by simp, by simp⟩
      · exact ⟨-p, K_neg p hp, (2 : ℝ) • x, by simp, by simp; abel⟩
    calc convexHull ℝ (K ∪ (fun y => (2 : ℝ) • x - y) '' K)
        ⊆ convexHull ℝ (K + {0, (2 : ℝ) • x}) := convexHull_mono hsub
      _ = K + segment ℝ 0 ((2 : ℝ) • x) := by
        rw [convexHull_add, K_convex.convexHull_eq, convexHull_pair]
  · rintro z ⟨p, hp, q, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    have h1 : p ∈ K ∪ (fun y => (2 : ℝ) • x - y) '' K := Or.inl hp
    have h2 : p + (2 : ℝ) • x ∈ K ∪ (fun y => (2 : ℝ) • x - y) '' K :=
      Or.inr ⟨-p, K_neg p hp, by simp; abel⟩
    apply segment_subset_convexHull h1 h2
    refine ⟨a, b, ha, hb, hab, ?_⟩
    simp only [smul_add, smul_zero, zero_add]
    rw [← add_assoc, ← add_smul, hab, one_smul]

theorem abs_aux (a b u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |a * v - b * u| ≤ |a| + |b| := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hv
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu

theorem key (x p : E) (hx : x ∈ K) (hp : p ∈ K) : |x 0 * p 1 - x 1 * p 0| ≤ 1 / 3 := by
  obtain ⟨k1, k2, k3⟩ := hx
  obtain ⟨l1, l2, l3⟩ := hp
  have h1 := abs_aux (3 * x 0) (x 1) (3 * p 0) (p 1) l1 l2
  have h2 := abs_aux (3 * x 0 - x 1) (x 1) (3 * p 0 - p 1) (p 1) l3 l2
  have h3 := abs_aux (3 * x 0 - x 1) (3 * x 0) (3 * p 0 - p 1) (3 * p 0) l3 l1
  have e1 : 3 * x 0 * p 1 - x 1 * (3 * p 0) = 3 * (x 0 * p 1 - x 1 * p 0) := by ring
  have e2 : (3 * x 0 - x 1) * p 1 - x 1 * (3 * p 0 - p 1) = 3 * (x 0 * p 1 - x 1 * p 0) := by ring
  have e3 : (3 * x 0 - x 1) * (3 * p 0) - 3 * x 0 * (3 * p 0 - p 1) =
      3 * (x 0 * p 1 - x 1 * p 0) := by ring
  rw [e1, abs_mul] at h1
  rw [e2, abs_mul] at h2
  rw [e3, abs_mul] at h3
  rw [abs_of_pos (by norm_num : (0:ℝ) < 3)] at h1 h2 h3
  rcases abs_cases (3 * x 0) with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
  rcases abs_cases (x 1) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
  rcases abs_cases (3 * x 0 - x 1) with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;>
  linarith

theorem phi_neg (w p : E) : phi w (-p) = -phi w p := by
  simp only [phi, PiLp.neg_apply]; ring

theorem phi_two (x p : E) : phi ((2 : ℝ) • x) p = 2 * (x 0 * p 1 - x 1 * p 0) := by
  simp only [phi, PiLp.smul_apply, smul_eq_mul]; ring

theorem phi_lin (w : E) : IsLinearMap ℝ (phi w) := by
  constructor
  · intro p q; simp only [phi, PiLp.add_apply]; ring
  · intro c p; simp only [phi, PiLp.smul_apply, smul_eq_mul]; ring

theorem exists_extreme (x : E) (hx : x ∈ frontier K) :
    ∃ p ∈ K, |phi ((2 : ℝ) • x) p| = 2 / 3 := by
  obtain ⟨hxK, h | h | h⟩ := K_frontier x hx
  · refine ⟨!₂[0, 1], ?_, ?_⟩
    · simp [K]
    · rw [phi_two]; simp
      rw [abs_mul] at h; norm_num at h; linarith
  · refine ⟨!₂[-(1/3), 0], ?_, ?_⟩
    · simp [K]
    · rw [phi_two]; simp
      rw [h]; norm_num
  · refine ⟨!₂[1/3, 1], ?_, ?_⟩
    · simp [K]
    · rw [phi_two]; simp
      rw [show x 0 - x 1 * 3⁻¹ = (3 * x 0 - x 1) / 3 by ring, abs_div, h]
      norm_num

theorem phi_range (x : E) (hx : x ∈ frontier K) :
    phi ((2 : ℝ) • x) '' K = Icc (-(2 / 3)) (2 / 3) := by
  have hxK : x ∈ K := (K_frontier x hx).1
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    have := key x p hxK hp
    rw [abs_le] at this
    rw [phi_two]
    constructor <;> linarith [this.1, this.2]
  · obtain ⟨p, hp, hpv⟩ := exists_extreme x hx
    have hconv : Convex ℝ (phi ((2 : ℝ) • x) '' K) := K_convex.is_linear_image (phi_lin _)
    have hA : (2 / 3 : ℝ) ∈ phi ((2 : ℝ) • x) '' K ∧ (-(2 / 3) : ℝ) ∈ phi ((2 : ℝ) • x) '' K := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2 / 3) |>.1 hpv with h | h
      · exact ⟨⟨p, hp, h⟩, ⟨-p, K_neg p hp, by rw [phi_neg, h]⟩⟩
      · exact ⟨⟨-p, K_neg p hp, by rw [phi_neg, h]; norm_num⟩, ⟨p, hp, h⟩⟩
    exact (convex_iff_ordConnected.1 hconv).out hA.2 hA.1

end OMA.P_mo_286244

open scoped Pointwise in
open OMA.P_mo_286244 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286244.main) := by
  intro h
  apply K_not_ellipsoid
  refine h 2 (by norm_num) K K_compact K_convex K_interior K_volume
    ⟨1 + ENNReal.ofReal (4 / 3), fun x hx => ?_⟩
  unfold OMA.S_mo_286244.f
  rw [hull_eq, vol_add_segment K K_compact K_convex _ (ne_zero_of_frontier x hx), K_volume,
    phi_range x hx, Real.volume_Icc]
  norm_num
