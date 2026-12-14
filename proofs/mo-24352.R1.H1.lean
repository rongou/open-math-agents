import OMAReductions.R_mo_24352_R1

/-!
Proof of `OMA.R_mo_24352_R1.H1` (Nandakumar–Ramana Rao, n = 2): for every compact convex planar
body with nonempty interior, a line cut splits it into two convex pieces of equal area and equal
boundary length. For each direction `s`, `T s` is the unique area-bisecting level (continuous in
`s`, `T (s + π) = -T s`); the boundary length on one side is continuous in `s` because the
bisecting line meets the boundary in at most two points and the boundary has finite length
(radial gauge parametrisation). The intermediate value theorem on `[0, π]` finishes.
-/

open MeasureTheory Set Filter Topology

namespace W3B

open OMA.S_mo_24352 (Plane circumference)

/-! ## Level functions -/

noncomputable def lev (s : ℝ) : Plane →L[ℝ] ℝ :=
  Real.cos s • EuclideanSpace.proj (0 : Fin 2) + Real.sin s • EuclideanSpace.proj (1 : Fin 2)

lemma lev_apply (s : ℝ) (x : Plane) : lev s x = Real.cos s * x 0 + Real.sin s * x 1 := by
  simp [lev]

lemma lev_add_pi (s : ℝ) (x : Plane) : lev (s + Real.pi) x = - lev s x := by
  simp only [lev_apply, Real.cos_add_pi, Real.sin_add_pi]; ring

noncomputable def dir (s : ℝ) : Plane := WithLp.toLp 2 ![Real.cos s, Real.sin s]

lemma lev_dir (s : ℝ) : lev s (dir s) = 1 := by
  simp [lev_apply, dir]
  nlinarith [Real.cos_sq_add_sin_sq s]

lemma continuous_lev : Continuous fun p : ℝ × Plane => lev p.1 p.2 := by
  simp only [lev_apply]; fun_prop

lemma abs_lev_le (s : ℝ) (x : Plane) : |lev s x| ≤ ‖x‖ := by
  rw [lev_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.abs_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (Real.cos s * x 1 - Real.sin s * x 0), Real.cos_sq_add_sin_sq s]

lemma lev_ne_zero (s : ℝ) : lev s ≠ 0 := by
  intro h
  have := lev_dir s
  rw [h] at this
  simp at this

lemma lev_interior_le (s t : ℝ) : interior {x : Plane | lev s x ≤ t} = {x | lev s x < t} := by
  have ho : IsOpenMap (lev s) := (lev s).isOpenMap_of_ne_zero (lev_ne_zero s)
  have := ho.preimage_interior_eq_interior_preimage (lev s).continuous (Iic t)
  rw [interior_Iic] at this
  exact this.symm

lemma lev_convex_le (s t : ℝ) : Convex ℝ {x : Plane | lev s x ≤ t} :=
  (convex_Iic t).linear_preimage (lev s).toLinearMap

lemma lev_isClosed_le (s t : ℝ) : IsClosed {x : Plane | lev s x ≤ t} :=
  isClosed_le (lev s).continuous continuous_const

lemma volume_level (s t : ℝ) : volume {x : Plane | lev s x = t} = 0 := by
  apply measure_mono_null _ ((lev_convex_le s t).addHaar_frontier volume)
  intro x hx
  simp only [mem_setOf_eq] at hx
  rw [frontier, (lev_isClosed_le s t).closure_eq, lev_interior_le]
  simp [hx]

/-! ## Continuity of half-plane measures -/

lemma cont_lt (ν : Measure Plane) [IsFiniteMeasure ν] (s0 t0 : ℝ)
    (h0 : ν {x | lev s0 x = t0} = 0) :
    ContinuousAt (fun p : ℝ × ℝ => ν {x | lev p.1 x < p.2}) (s0, t0) := by
  unfold ContinuousAt
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
  · exact measurableSet_lt (lev s0).continuous.measurable measurable_const
  · intro p
    exact measurableSet_lt (lev p.1).continuous.measurable measurable_const
  · have hae : ∀ᵐ x ∂ν, lev s0 x ≠ t0 := by
      rw [ae_iff]; simpa using h0
    filter_upwards [hae] with x hx
    have hc : Continuous fun p : ℝ × ℝ => lev p.1 x := by
      simp only [lev_apply]; fun_prop
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [(hc.continuousAt (x := (s0, t0))).eventually_lt
        (continuous_snd.continuousAt (x := (s0, t0))) h] with p hp
      show lev p.1 x < p.2 ↔ lev s0 x < t0
      exact ⟨fun _ => h, fun _ => hp⟩
    · filter_upwards [(continuous_snd.continuousAt (x := (s0, t0))).eventually_lt
        (hc.continuousAt (x := (s0, t0))) h] with p hp
      show lev p.1 x < p.2 ↔ lev s0 x < t0
      have hp' : p.2 < lev p.1 x := hp
      constructor <;> intro h' <;> linarith

lemma cont_le (ν : Measure Plane) [IsFiniteMeasure ν] (s0 t0 : ℝ)
    (h0 : ν {x | lev s0 x = t0} = 0) :
    ContinuousAt (fun p : ℝ × ℝ => ν {x | lev p.1 x ≤ p.2}) (s0, t0) := by
  unfold ContinuousAt
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
  · exact measurableSet_le (lev s0).continuous.measurable measurable_const
  · intro p
    exact measurableSet_le (lev p.1).continuous.measurable measurable_const
  · have hae : ∀ᵐ x ∂ν, lev s0 x ≠ t0 := by
      rw [ae_iff]; simpa using h0
    filter_upwards [hae] with x hx
    have hc : Continuous fun p : ℝ × ℝ => lev p.1 x := by
      simp only [lev_apply]; fun_prop
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [(hc.continuousAt (x := (s0, t0))).eventually_lt
        (continuous_snd.continuousAt (x := (s0, t0))) h] with p hp
      show lev p.1 x ≤ p.2 ↔ lev s0 x ≤ t0
      have hp' : lev p.1 x < p.2 := hp
      constructor <;> intro _ <;> linarith
    · filter_upwards [(continuous_snd.continuousAt (x := (s0, t0))).eventually_lt
        (hc.continuousAt (x := (s0, t0))) h] with p hp
      show lev p.1 x ≤ p.2 ↔ lev s0 x ≤ t0
      have hp' : p.2 < lev p.1 x := hp
      constructor <;> intro h' <;> linarith

lemma meas_lt_eq_le (ν : Measure Plane) {s t : ℝ} (h0 : ν {x | lev s x = t} = 0) :
    ν {x | lev s x < t} = ν {x | lev s x ≤ t} := by
  refine le_antisymm (measure_mono ?_) ?_
  · intro x (hx : lev s x < t)
    show lev s x ≤ t
    exact hx.le
  calc ν {x | lev s x ≤ t} ≤ ν ({x | lev s x < t} ∪ {x | lev s x = t}) :=
        measure_mono fun x hx => (lt_or_eq_of_le hx).elim Or.inl Or.inr
    _ ≤ ν {x | lev s x < t} + ν {x | lev s x = t} := measure_union_le _ _
    _ = ν {x | lev s x < t} := by rw [h0, add_zero]

/-! ## The frontier of a cut -/

lemma frontier_cut {C : Set Plane} (hC : IsClosed C) (s t : ℝ) :
    frontier (C ∩ {x | lev s x ≤ t}) =
      (frontier C ∩ {x | lev s x < t}) ∪ (C ∩ {x | lev s x = t}) := by
  rw [frontier, (hC.inter (lev_isClosed_le s t)).closure_eq, interior_inter, lev_interior_le,
    hC.frontier_eq]
  ext x
  simp only [mem_diff, mem_inter_iff, mem_setOf_eq, mem_union, not_and]
  constructor
  · rintro ⟨⟨hxC, hle⟩, hn⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨⟨hxC, fun hi => hn hi hlt⟩, hlt⟩
    · exact Or.inr ⟨hxC, heq⟩
  · rintro (⟨⟨hxC, hni⟩, hlt⟩ | ⟨hxC, heq⟩)
    · exact ⟨⟨hxC, hlt.le⟩, fun hi _ => hni hi⟩
    · exact ⟨⟨hxC, heq.le⟩, fun _ hlt => by linarith⟩

/-! ## Lines through an interior point -/

lemma line_decomp (s : ℝ) (m x : Plane) (h : lev s x = lev s m) :
    x = m + (lev (s + Real.pi / 2) (x - m)) • dir (s + Real.pi / 2) := by
  have h' : Real.cos s * (x 0 - m 0) + Real.sin s * (x 1 - m 1) = 0 := by
    rw [lev_apply, lev_apply] at h; linarith
  ext i
  fin_cases i
  · simp [lev_apply, dir, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination (Real.cos s) * h' - (x 0 - m 0) * Real.cos_sq_add_sin_sq s
  · simp [lev_apply, dir, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination (Real.sin s) * h' - (x 1 - m 1) * Real.cos_sq_add_sin_sq s

lemma seg_aux (m v : Plane) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    m + a • v ∈ openSegment ℝ m (m + b • v) := by
  have hb : 0 < b := ha.trans hab
  refine ⟨1 - a / b, a / b, ?_, div_pos ha hb, by ring, ?_⟩
  · rw [sub_pos, div_lt_one hb]; exact hab
  · calc (1 - a / b) • m + (a / b) • (m + b • v)
        = ((1 - a / b) + a / b) • m + ((a / b) * b) • v := by
          rw [smul_add, smul_smul, add_smul]; abel
      _ = m + a • v := by rw [sub_add_cancel, one_smul, div_mul_cancel₀ a hb.ne']

/-! ## Main construction -/

lemma level_frontier_null {C : Set Plane} (hconv : Convex ℝ C) {s t : ℝ} {m : Plane}
    (hm : m ∈ interior C) (hmt : lev s m = t) :
    Measure.hausdorffMeasure 1 (frontier C ∩ {x | lev s x = t}) = 0 := by
  haveI := Measure.nullSingletonClass_hausdorff Plane (d := 1) one_pos
  set S := frontier C ∩ {x | lev s x = t} with hSdef
  set v := dir (s + Real.pi / 2)
  set α : Plane → ℝ := fun x => lev (s + Real.pi / 2) (x - m)
  have hdec : ∀ x ∈ S, x = m + α x • v := fun x hx =>
    line_decomp s m x (by rw [show lev s x = t from hx.2, hmt])
  have notint : ∀ x ∈ S, x ∉ interior C := fun x hx => hx.1.2
  -- two points on the same side of `m`
  have key : ∀ x ∈ S, ∀ y ∈ S, ∀ w : Plane, ∀ a b : ℝ, x = m + a • w → y = m + b • w →
      0 < a → a < b → False := by
    intro x hx y hy w a b hxa hyb ha hab
    have hseg : x ∈ openSegment ℝ m y := by rw [hxa, hyb]; exact seg_aux m w ha hab
    have hyC : y ∈ closure C := frontier_subset_closure hy.1
    exact notint x hx (hconv.openSegment_interior_closure_subset_interior hm hyC hseg)
  have hpos : {x | x ∈ S ∧ 0 < α x}.Subsingleton := by
    rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩
    rcases lt_trichotomy (α x) (α y) with h | h | h
    · exact (key x hx y hy v _ _ (hdec x hx) (hdec y hy) hx0 h).elim
    · rw [hdec x hx, hdec y hy, h]
    · exact (key y hy x hx v _ _ (hdec y hy) (hdec x hx) hy0 h).elim
  have hneg : {x | x ∈ S ∧ α x < 0}.Subsingleton := by
    have hdec' : ∀ x ∈ S, x = m + (-α x) • (-v) := fun x hx => by
      rw [neg_smul_neg]; exact hdec x hx
    rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩
    rcases lt_trichotomy (α x) (α y) with h | h | h
    · exact (key y hy x hx (-v) _ _ (hdec' y hy) (hdec' x hx) (by linarith) (by linarith)).elim
    · rw [hdec x hx, hdec y hy, h]
    · exact (key x hx y hy (-v) _ _ (hdec' x hx) (hdec' y hy) (by linarith) (by linarith)).elim
  have hsub : S ⊆ {x | x ∈ S ∧ 0 < α x} ∪ {x | x ∈ S ∧ α x < 0} := by
    intro x hx
    rcases lt_trichotomy (α x) 0 with h | h | h
    · exact Or.inr ⟨hx, h⟩
    · exfalso
      have : x = m := by rw [hdec x hx, h, zero_smul, add_zero]
      exact notint x hx (this ▸ hm)
    · exact Or.inl ⟨hx, h⟩
  apply measure_mono_null hsub
  exact measure_union_null (hpos.measure_zero _) (hneg.measure_zero _)

section Bisect

variable {C : Set Plane}

lemma restrict_level_null (s t : ℝ) : (volume.restrict C) {x : Plane | lev s x = t} = 0 :=
  nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans (volume_level s t).le)

lemma exists_interior_of_pos (hconv : Convex ℝ C) (hC : IsClosed C) {S : Set Plane}
    (hS : MeasurableSet S) (h : 0 < volume.restrict C S) : ∃ x ∈ interior C, x ∈ S := by
  by_contra hne
  push_neg at hne
  have h0 : volume.restrict C S = 0 := by
    rw [Measure.restrict_apply hS]
    apply measure_mono_null _ (hconv.addHaar_frontier volume)
    intro x ⟨hxS, hxC⟩
    rw [hC.frontier_eq]
    exact ⟨hxC, fun hi => hne x hi hxS⟩
  rw [h0] at h
  exact lt_irrefl _ h

lemma exists_interior_level (hconv : Convex ℝ C) {a b : Plane} (ha : a ∈ interior C)
    (hb : b ∈ interior C) {s t : ℝ} (hat : lev s a ≤ t) (hbt : t ≤ lev s b) :
    ∃ m ∈ interior C, lev s m = t := by
  rcases eq_or_lt_of_le hat with h | h
  · exact ⟨a, ha, h⟩
  have hd : 0 < lev s b - lev s a := by linarith
  have hθ0 : 0 ≤ (t - lev s a) / (lev s b - lev s a) := div_nonneg (by linarith) hd.le
  have hθ1 : (t - lev s a) / (lev s b - lev s a) ≤ 1 := (div_le_one hd).2 (by linarith)
  refine ⟨(1 - (t - lev s a) / (lev s b - lev s a)) • a +
      ((t - lev s a) / (lev s b - lev s a)) • b,
    hconv.interior ha hb (by linarith) hθ0 (by ring), ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [show (1 - (t - lev s a) / (lev s b - lev s a)) * lev s a +
      (t - lev s a) / (lev s b - lev s a) * lev s b =
      lev s a + (t - lev s a) / (lev s b - lev s a) * (lev s b - lev s a) by ring,
    div_mul_cancel₀ _ hd.ne']
  ring

lemma exists_bisect (hcpt : IsCompact C) (hne : C.Nonempty) (s : ℝ) :
    ∃ t, volume.restrict C {x | lev s x ≤ t} = volume C / 2 := by
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_ball (0 : Plane)
  have hR0 : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hne
    have := hR hx
    rw [Metric.mem_ball] at this
    linarith [dist_nonneg (x := x) (y := 0)]
  haveI : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.2 hcpt.measure_lt_top.ne
  have hlev : ∀ x ∈ C, -R < lev s x ∧ lev s x < R := by
    intro x hx
    have h1 := hR hx
    rw [Metric.mem_ball, dist_zero_right] at h1
    have h2 := abs_lev_le s x
    constructor <;> [linarith [neg_abs_le (lev s x)]; linarith [le_abs_self (lev s x)]]
  let F : ℝ → ℝ := fun t => (volume.restrict C {x | lev s x ≤ t}).toReal
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t
    have h1 := cont_le (volume.restrict C) s t (restrict_level_null s t)
    have h2 : ContinuousAt (fun p : ℝ × ℝ => (volume.restrict C {x | lev p.1 x ≤ p.2}).toReal)
        (s, t) := ContinuousAt.comp (g := ENNReal.toReal) (x := (s, t))
          (f := fun p : ℝ × ℝ => volume.restrict C {x | lev p.1 x ≤ p.2})
          (ENNReal.continuousAt_toReal (measure_ne_top _ _)) h1
    exact h2.comp (f := fun u => (s, u)) (continuousAt_const.prodMk continuousAt_id)
  have hlo : F (-R) = 0 := by
    simp only [F]
    rw [Measure.restrict_apply (measurableSet_le (lev s).continuous.measurable measurable_const)]
    have : {x | lev s x ≤ -R} ∩ C = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro h hx
      linarith [(hlev x hx).1]
    rw [this, measure_empty, ENNReal.toReal_zero]
  have hhi : F R = (volume C).toReal := by
    simp only [F]
    rw [Measure.restrict_apply (measurableSet_le (lev s).continuous.measurable measurable_const)]
    have : {x | lev s x ≤ R} ∩ C = C := by
      ext x
      simp only [mem_inter_iff, mem_setOf_eq, and_iff_right_iff_imp]
      intro hx
      exact (hlev x hx).2.le
    rw [this]
  have hiv := intermediate_value_Icc (show -R ≤ R by linarith) hF.continuousOn
  rw [hlo, hhi] at hiv
  obtain ⟨t, -, ht⟩ := hiv (show (volume C).toReal / 2 ∈ Icc 0 (volume C).toReal from
    ⟨div_nonneg ENNReal.toReal_nonneg (by norm_num),
      by linarith [ENNReal.toReal_nonneg (a := volume C)]⟩)
  refine ⟨t, ?_⟩
  have hfin : volume C ≠ ⊤ := hcpt.measure_lt_top.ne
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.div_ne_top hfin two_ne_zero)]
  rw [ENNReal.toReal_div]
  simpa [F] using ht

end Bisect

section Main

variable {C : Set Plane}

lemma norm_dir (a : ℝ) : ‖dir a‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [dir, Real.cos_sq_add_sin_sq]

lemma dist_dir_le (a b : ℝ) : ‖dir a - dir b‖ ≤ 2 * |a - b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 := Real.abs_cos_sub_cos_le a b
  have h1 := Real.abs_sin_sub_sin_le a b
  have e0 : ‖(dir a - dir b) 0‖ = |Real.cos a - Real.cos b| := by simp [dir]
  have e1 : ‖(dir a - dir b) 1‖ = |Real.sin a - Real.sin b| := by simp [dir]
  rw [e0, e1]
  calc √(|Real.cos a - Real.cos b| ^ 2 + |Real.sin a - Real.sin b| ^ 2)
      ≤ √((2 * |a - b|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have := abs_nonneg (Real.cos a - Real.cos b)
        have := abs_nonneg (Real.sin a - Real.sin b)
        nlinarith
    _ = 2 * |a - b| := Real.sqrt_sq (by positivity)

lemma perimeter_finite (hconv : Convex ℝ C) (hcpt : IsCompact C) (hint : (interior C).Nonempty) :
    Measure.hausdorffMeasure 1 (frontier C) < ⊤ := by
  obtain ⟨c, hc⟩ := hint
  set K : Set Plane := (fun x => x + c) ⁻¹' C with hKdef
  have hKconv : Convex ℝ K := hconv.translate_preimage_left c
  have hK0 : K ∈ 𝓝 (0 : Plane) := by
    have hCc : C ∈ 𝓝 c := mem_interior_iff_mem_nhds.1 hc
    have : C ∈ 𝓝 ((fun x : Plane => x + c) 0) := by simpa using hCc
    exact (continuous_add_right c).continuousAt.preimage_mem_nhds this
  obtain ⟨r, hr0, hrK⟩ := Metric.mem_nhds_iff.1 hK0
  obtain ⟨R0, hR0⟩ := hcpt.isBounded.subset_ball (0 : Plane)
  set R : ℝ := R0 + ‖c‖ with hRdef
  have hKR : ∀ y ∈ K, ‖y‖ < R := by
    intro y hy
    have h1 := hR0 (show y + c ∈ C from hy)
    rw [Metric.mem_ball, dist_zero_right] at h1
    have h2 : ‖y‖ ≤ ‖y + c‖ + ‖c‖ := by
      calc ‖y‖ = ‖(y + c) - c‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖y + c‖ + ‖c‖ := norm_sub_le _ _
    linarith
  have hRpos : 0 < R := by
    have h0K : (0 : Plane) ∈ K := mem_of_mem_nhds hK0
    have := hKR 0 h0K
    rw [norm_zero] at this
    exact this
  have h0K : (0 : Plane) ∈ K := mem_of_mem_nhds hK0
  have habs : Absorbent ℝ K := absorbent_nhds_zero hK0
  -- lower bound for the gauge on unit vectors
  have hglow : ∀ a : ℝ, R⁻¹ ≤ gauge K (dir a) := by
    intro a
    by_contra hlt
    push_neg at hlt
    have hlt' : gauge K (R • dir a) < 1 := by
      rw [gauge_smul_of_nonneg hRpos.le, smul_eq_mul]
      calc R * gauge K (dir a) < R * R⁻¹ := mul_lt_mul_of_pos_left hlt hRpos
        _ = 1 := mul_inv_cancel₀ hRpos.ne'
    have hmem : R • dir a ∈ K := setOfPred_gauge_lt_one_subset_self hKconv h0K habs hlt'
    have := hKR _ hmem
    rw [norm_smul, norm_dir, Real.norm_eq_abs, abs_of_pos hRpos, mul_one] at this
    exact lt_irrefl _ this
  have hgpos : ∀ a : ℝ, 0 < gauge K (dir a) := fun a =>
    lt_of_lt_of_le (inv_pos.2 hRpos) (hglow a)
  have hginv : ∀ a : ℝ, (gauge K (dir a))⁻¹ ≤ R := by
    intro a
    have := inv_anti₀ (inv_pos.2 hRpos) (hglow a)
    rwa [inv_inv] at this
  -- Lipschitz bound for the gauge
  set ρ : NNReal := ⟨r, hr0.le⟩ with hρ
  have hρr : (ρ : ℝ) = r := rfl
  have hlipg : LipschitzWith ρ⁻¹ (gauge K) := hKconv.lipschitzWith_gauge hr0 hrK
  have hgdist : ∀ a b : ℝ, |gauge K (dir a) - gauge K (dir b)| ≤ r⁻¹ * ‖dir a - dir b‖ := by
    intro a b
    have := hlipg.dist_le_mul (dir a) (dir b)
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_inv, hρr] at this
    exact this
  -- the radial map
  set Ψ : ℝ → Plane := fun a => c + (gauge K (dir a))⁻¹ • dir a with hΨ
  set L : ℝ := 2 * (R + R * R * r⁻¹) with hL
  have hRR : 0 ≤ R + R * R * r⁻¹ :=
    add_nonneg hRpos.le (mul_nonneg (mul_nonneg hRpos.le hRpos.le) (inv_nonneg.2 hr0.le))
  have hL0 : 0 ≤ L := by rw [hL]; exact mul_nonneg zero_le_two hRR
  have hΨlip : LipschitzWith (Real.toNNReal L) Ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.coe_toNNReal _ hL0, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    simp only [hΨ]
    rw [add_sub_add_left_eq_sub]
    set ga := gauge K (dir a)
    set gb := gauge K (dir b)
    have hga := hgpos a
    have hgb := hgpos b
    have e : ga⁻¹ • dir a - gb⁻¹ • dir b =
        ga⁻¹ • (dir a - dir b) + (ga⁻¹ * gb⁻¹ * (gb - ga)) • dir b := by
      have : ga⁻¹ * gb⁻¹ * (gb - ga) = ga⁻¹ - gb⁻¹ := by
        rw [show ga⁻¹ * gb⁻¹ * (gb - ga) = ga⁻¹ * (gb⁻¹ * gb) - gb⁻¹ * (ga⁻¹ * ga) by ring,
          inv_mul_cancel₀ hgb.ne', inv_mul_cancel₀ hga.ne', mul_one, mul_one]
      rw [this, smul_sub, sub_smul]; abel
    rw [e]
    have hd := dist_dir_le a b
    calc ‖ga⁻¹ • (dir a - dir b) + (ga⁻¹ * gb⁻¹ * (gb - ga)) • dir b‖
        ≤ ‖ga⁻¹ • (dir a - dir b)‖ + ‖(ga⁻¹ * gb⁻¹ * (gb - ga)) • dir b‖ := norm_add_le _ _
      _ = ga⁻¹ * ‖dir a - dir b‖ + ga⁻¹ * gb⁻¹ * |gb - ga| := by
        rw [norm_smul, norm_smul, norm_dir, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
          abs_mul, abs_mul, abs_of_pos (inv_pos.2 hga), abs_of_pos (inv_pos.2 hgb)]
      _ ≤ R * ‖dir a - dir b‖ + R * R * (r⁻¹ * ‖dir a - dir b‖) := by
        have h1 : |gb - ga| ≤ r⁻¹ * ‖dir a - dir b‖ := by
          rw [abs_sub_comm]; exact hgdist a b
        exact add_le_add (mul_le_mul_of_nonneg_right (hginv a) (norm_nonneg _))
          (mul_le_mul (mul_le_mul (hginv a) (hginv b) (inv_pos.2 hgb).le hRpos.le) h1
            (abs_nonneg _) (mul_nonneg hRpos.le hRpos.le))
      _ = (R + R * R * r⁻¹) * ‖dir a - dir b‖ := by ring
      _ ≤ (R + R * R * r⁻¹) * (2 * |a - b|) := mul_le_mul_of_nonneg_left hd hRR
      _ = L * |a - b| := by rw [hL]; ring
  -- the frontier is covered by the radial map on [-π, π]
  have hcover : frontier C ⊆ Ψ '' Icc (-Real.pi) Real.pi := by
    intro y hy
    set w : Plane := y - c with hw
    have hwK : w ∈ frontier K := by
      have h1 : w ∈ (Homeomorph.addRight c) ⁻¹' frontier C := by
        simp only [mem_preimage, Homeomorph.coe_addRight, hw, sub_add_cancel]; exact hy
      rw [Homeomorph.preimage_frontier, Homeomorph.coe_addRight] at h1
      exact h1
    have hgw : gauge K w = 1 := (gauge_eq_one_iff_mem_frontier hKconv hK0).2 hwK
    have hw0 : w ≠ 0 := by
      intro h; rw [h, gauge_zero] at hgw; exact zero_ne_one hgw
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    set z : ℂ := ⟨w 0, w 1⟩ with hz
    have hzn : ‖z‖ = ‖w‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [hz]
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hzn; linarith
    refine ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    have hre : z.re = w 0 := rfl
    have him : z.im = w 1 := rfl
    have hdir : dir (Complex.arg z) = ‖w‖⁻¹ • w := by
      ext i
      fin_cases i
      · simp [dir, Complex.cos_arg hz0, hzn, hre, div_eq_inv_mul]
      · simp [dir, Complex.sin_arg, hzn, him, div_eq_inv_mul]
    simp only [hΨ]
    rw [hdir, gauge_smul_of_nonneg (inv_nonneg.2 (norm_nonneg w)), hgw, smul_eq_mul, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hwn.ne', one_smul, hw, add_sub_cancel]
  -- conclude
  calc Measure.hausdorffMeasure 1 (frontier C)
      ≤ Measure.hausdorffMeasure 1 (Ψ '' Icc (-Real.pi) Real.pi) := measure_mono hcover
    _ ≤ (Real.toNNReal L : ENNReal) ^ (1 : ℝ) *
          Measure.hausdorffMeasure 1 (Icc (-Real.pi) Real.pi) :=
        (hΨlip.lipschitzOnWith (s := Icc (-Real.pi) Real.pi)).hausdorffMeasure_image_le zero_le_one
    _ < ⊤ := by
        rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

end Main

theorem h1_holds : OMA.R_mo_24352_R1.H1 := by
  intro C hconv hcpt hint
  have hC : IsClosed C := hcpt.isClosed
  have hne : C.Nonempty := hint.mono interior_subset
  choose T hT using fun s => exists_bisect hcpt hne s
  have hVfin : volume C ≠ ⊤ := hcpt.measure_lt_top.ne
  have hVpos : 0 < volume C :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hint) (measure_mono interior_subset)
  haveI : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.2 hVfin
  have hνuniv : volume.restrict C univ = volume C := by rw [Measure.restrict_apply_univ]
  have hmeasle : ∀ s t, MeasurableSet {x : Plane | lev s x ≤ t} := fun s t =>
    measurableSet_le (lev s).continuous.measurable measurable_const
  have hmeaslt : ∀ s t, MeasurableSet {x : Plane | lev s x < t} := fun s t =>
    measurableSet_lt (lev s).continuous.measurable measurable_const
  have hmeasgt : ∀ s t, MeasurableSet {x : Plane | t < lev s x} := fun s t =>
    measurableSet_lt measurable_const (lev s).continuous.measurable
  have hV2fin : volume C / 2 ≠ ⊤ := ENNReal.div_ne_top hVfin two_ne_zero
  have hV2pos : 0 < volume C / 2 := ENNReal.div_pos hVpos.ne' ENNReal.ofNat_ne_top
  have hge : ∀ s t, volume.restrict C {x | lev s x ≤ t} = volume C / 2 →
      volume.restrict C {x | t < lev s x} = volume C / 2 := by
    intro s t h
    have : {x : Plane | t < lev s x} = {x | lev s x ≤ t}ᶜ := by ext x; simp
    rw [this, measure_compl (hmeasle s t) (measure_ne_top _ _), hνuniv, h,
      ENNReal.sub_half hVfin]
  -- uniqueness of the bisecting level
  have huniq : ∀ s t1 t2, volume.restrict C {x | lev s x ≤ t1} = volume C / 2 →
      volume.restrict C {x | lev s x ≤ t2} = volume C / 2 → t1 = t2 := by
    have key : ∀ s t1 t2, t1 < t2 → volume.restrict C {x | lev s x ≤ t1} = volume C / 2 →
        volume.restrict C {x | lev s x ≤ t2} = volume C / 2 → False := by
      intro s t1 t2 hlt h1 h2
      obtain ⟨a, ha, hat⟩ := exists_interior_of_pos hconv hC (hmeasle s t1)
        (by rw [h1]; exact hV2pos)
      obtain ⟨b, hb, hbt⟩ := exists_interior_of_pos hconv hC (hmeasgt s t2)
        (by rw [hge s t2 h2]; exact hV2pos)
      simp only [mem_setOf_eq] at hat hbt
      obtain ⟨m, hm, hmt⟩ := exists_interior_level hconv ha hb (s := s) (t := (t1 + t2) / 2)
        (by linarith) (by linarith)
      have hO : IsOpen (interior C ∩ ({x | t1 < lev s x} ∩ {x | lev s x < t2})) :=
        isOpen_interior.inter ((isOpen_lt continuous_const (lev s).continuous).inter
          (isOpen_lt (lev s).continuous continuous_const))
      have hmO : m ∈ interior C ∩ ({x | t1 < lev s x} ∩ {x | lev s x < t2}) := by
        refine ⟨hm, ?_, ?_⟩ <;> simp only [mem_setOf_eq] <;> linarith
      have hOpos := hO.measure_pos volume ⟨m, hmO⟩
      have hνO : volume.restrict C (interior C ∩ ({x | t1 < lev s x} ∩ {x | lev s x < t2})) =
          volume (interior C ∩ ({x | t1 < lev s x} ∩ {x | lev s x < t2})) := by
        rw [Measure.restrict_apply hO.measurableSet]
        congr 1
        exact inter_eq_left.2 (fun x hx => interior_subset hx.1)
      have hsum : volume.restrict C {x | lev s x ≤ t1} +
          volume.restrict C (interior C ∩ ({x | t1 < lev s x} ∩ {x | lev s x < t2})) ≤
          volume.restrict C {x | lev s x ≤ t2} := by
        rw [← measure_union _ hO.measurableSet]
        · apply measure_mono
          apply union_subset
          · intro x (hx : lev s x ≤ t1)
            show lev s x ≤ t2
            linarith
          · intro x hx
            exact (show lev s x < t2 from hx.2.2).le
        · rw [Set.disjoint_left]
          intro x (hx : lev s x ≤ t1) hxO
          have : t1 < lev s x := hxO.2.1
          linarith
      rw [h1, h2, hνO] at hsum
      have : volume (interior C ∩ ({x | t1 < lev s x} ∩ {x | lev s x < t2})) ≤ 0 :=
        ENNReal.le_of_add_le_add_left hV2fin (hsum.trans (add_zero _).symm.le)
      exact absurd hOpos (not_lt.2 this)
    intro s t1 t2 h1 h2
    rcases lt_trichotomy t1 t2 with h | h | h
    · exact (key s t1 t2 h h1 h2).elim
    · exact h
    · exact (key s t2 t1 h h2 h1).elim
  -- continuity of the bisecting level
  have hTcont : Continuous T := by
    rw [continuous_iff_continuousAt]
    intro s0
    rw [ContinuousAt, tendsto_order]
    have hcA : ∀ a, ContinuousAt (fun s => volume.restrict C {x | lev s x ≤ a}) s0 := fun a =>
      (cont_le (volume.restrict C) s0 a (restrict_level_null s0 a)).comp (f := fun u => (u, a))
        (continuousAt_id.prodMk continuousAt_const)
    constructor
    · intro a ha
      have hle : volume.restrict C {x | lev s0 x ≤ a} ≤ volume C / 2 :=
        (measure_mono fun x (hx : lev s0 x ≤ a) =>
          (le_trans hx ha.le : lev s0 x ≤ T s0)).trans_eq (hT s0)
      have hlt : volume.restrict C {x | lev s0 x ≤ a} < volume C / 2 :=
        lt_of_le_of_ne hle (fun h => (ne_of_lt ha) (huniq s0 _ _ h (hT s0)))
      filter_upwards [(hcA a).eventually_lt continuousAt_const hlt] with s hs
      by_contra hcon
      push_neg at hcon
      have : volume C / 2 ≤ volume.restrict C {x | lev s x ≤ a} :=
        (hT s).symm.trans_le (measure_mono fun x (hx : lev s x ≤ T s) =>
          (le_trans hx hcon : lev s x ≤ a))
      exact absurd hs (not_lt.2 this)
    · intro a ha
      have hle : volume C / 2 ≤ volume.restrict C {x | lev s0 x ≤ a} :=
        (hT s0).symm.trans_le (measure_mono fun x (hx : lev s0 x ≤ T s0) =>
          (le_trans hx ha.le : lev s0 x ≤ a))
      have hlt : volume C / 2 < volume.restrict C {x | lev s0 x ≤ a} :=
        lt_of_le_of_ne hle (fun h => (ne_of_gt ha) (huniq s0 _ _ h.symm (hT s0)))
      filter_upwards [continuousAt_const.eventually_lt (hcA a) hlt] with s hs
      by_contra hcon
      push_neg at hcon
      have : volume.restrict C {x | lev s x ≤ a} ≤ volume C / 2 :=
        (measure_mono fun x (hx : lev s x ≤ a) =>
          (le_trans hx hcon : lev s x ≤ T s)).trans_eq (hT s)
      exact absurd hs (not_lt.2 this)
  -- the level for the opposite direction
  have hTpi : ∀ s, T (s + Real.pi) = - T s := by
    intro s
    have h1 : volume.restrict C {x | lev (s + Real.pi) x ≤ -T s} = volume C / 2 := by
      have e : {x : Plane | lev (s + Real.pi) x ≤ -T s} = {x | lev s x < T s}ᶜ := by
        ext x; simp only [mem_setOf_eq, mem_compl_iff, lev_add_pi, not_lt]
        constructor <;> intro h <;> linarith
      rw [e, measure_compl (hmeaslt s (T s)) (measure_ne_top _ _), hνuniv,
        meas_lt_eq_le _ (restrict_level_null s (T s)), hT s, ENNReal.sub_half hVfin]
    exact huniq _ _ _ (hT (s + Real.pi)) h1
  -- each bisecting line meets the interior
  have hmeet : ∀ s, ∃ m ∈ interior C, lev s m = T s := by
    intro s
    obtain ⟨a, ha, hat⟩ := exists_interior_of_pos hconv hC (hmeasle s (T s))
      (by rw [hT s]; exact hV2pos)
    obtain ⟨b, hb, hbt⟩ := exists_interior_of_pos hconv hC (hmeasgt s (T s))
      (by rw [hge s (T s) (hT s)]; exact hV2pos)
    exact exists_interior_level hconv ha hb hat (le_of_lt hbt)
  -- the boundary length measure
  have hperim := perimeter_finite hconv hcpt hint
  haveI : IsFiniteMeasure ((Measure.hausdorffMeasure 1 : Measure Plane).restrict (frontier C)) :=
    isFiniteMeasure_restrict.2 hperim.ne
  have hμline : ∀ s, (Measure.hausdorffMeasure 1 : Measure Plane).restrict (frontier C)
      {x | lev s x = T s} = 0 := by
    intro s
    obtain ⟨m, hm, hmt⟩ := hmeet s
    rw [Measure.restrict_apply (measurableSet_eq_fun (lev s).continuous.measurable
      measurable_const), inter_comm]
    exact level_frontier_null hconv hm hmt
  let g1 : ℝ → ℝ := fun s =>
    ((Measure.hausdorffMeasure 1 : Measure Plane).restrict (frontier C) {x | lev s x < T s}).toReal
  have hg1 : Continuous g1 := by
    rw [continuous_iff_continuousAt]
    intro s
    have h1 := cont_lt ((Measure.hausdorffMeasure 1 : Measure Plane).restrict (frontier C))
      s (T s) (hμline s)
    have h2 : ContinuousAt (fun p : ℝ × ℝ => ((Measure.hausdorffMeasure 1 : Measure Plane).restrict
        (frontier C) {x | lev p.1 x < p.2}).toReal) (s, T s) :=
      ContinuousAt.comp (g := ENNReal.toReal) (x := (s, T s))
        (f := fun p : ℝ × ℝ => (Measure.hausdorffMeasure 1 : Measure Plane).restrict
          (frontier C) {x | lev p.1 x < p.2})
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)) h1
    exact h2.comp (f := fun u => (u, T u)) (continuousAt_id.prodMk hTcont.continuousAt)
  have hper : ∀ s, g1 (s + Real.pi + Real.pi) = g1 s := by
    intro s
    simp only [g1, hTpi, lev_add_pi, neg_neg]
  obtain ⟨s, hs⟩ : ∃ s, g1 s = g1 (s + Real.pi) := by
    have hg : Continuous fun s => g1 s - g1 (s + Real.pi) :=
      hg1.sub (hg1.comp (continuous_add_right Real.pi))
    have hgpi : g1 Real.pi - g1 (Real.pi + Real.pi) = -(g1 0 - g1 (0 + Real.pi)) := by
      rw [show Real.pi + Real.pi = 0 + Real.pi + Real.pi by ring, hper, zero_add]
      ring
    rcases le_total (g1 0 - g1 (0 + Real.pi)) 0 with h0 | h0
    · obtain ⟨s, -, hs⟩ := intermediate_value_Icc Real.pi_pos.le hg.continuousOn
        (show (0 : ℝ) ∈ Icc (g1 0 - g1 (0 + Real.pi)) (g1 Real.pi - g1 (Real.pi + Real.pi)) from
          ⟨h0, by rw [hgpi]; linarith⟩)
      exact ⟨s, by have hs' : g1 s - g1 (s + Real.pi) = 0 := hs; linarith⟩
    · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' Real.pi_pos.le hg.continuousOn
        (show (0 : ℝ) ∈ Icc (g1 Real.pi - g1 (Real.pi + Real.pi)) (g1 0 - g1 (0 + Real.pi)) from
          ⟨by rw [hgpi]; linarith, h0⟩)
      exact ⟨s, by have hs' : g1 s - g1 (s + Real.pi) = 0 := hs; linarith⟩
  -- the two pieces
  refine ⟨C ∩ {x | lev s x ≤ T s}, C ∩ {x | lev (s + Real.pi) x ≤ T (s + Real.pi)},
    hconv.inter (lev_convex_le _ _), hconv.inter (lev_convex_le _ _), ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 := interior_mono inter_subset_right hx1
    have h2 := interior_mono inter_subset_right hx2
    rw [lev_interior_le] at h1 h2
    simp only [mem_setOf_eq, lev_add_pi, hTpi] at h1 h2
    linarith
  · ext x
    simp only [mem_union, mem_inter_iff, mem_setOf_eq, lev_add_pi, hTpi]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases le_total (lev s x) (T s) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, by linarith⟩
  · have e : ∀ s', volume (C ∩ {x : Plane | lev s' x ≤ T s'}) = volume C / 2 := by
      intro s'
      rw [← hT s', Measure.restrict_apply (hmeasle _ _), inter_comm]
    rw [e, e]
  · unfold OMA.S_mo_24352.circumference
    rw [frontier_cut hC, frontier_cut hC]
    have hdisj : ∀ s' t', Disjoint (frontier C ∩ {x : Plane | lev s' x < t'})
        (C ∩ {x | lev s' x = t'}) := by
      intro s' t'
      rw [Set.disjoint_left]
      rintro x ⟨-, h1⟩ ⟨-, h2⟩
      simp only [mem_setOf_eq] at h1 h2
      linarith
    have hmeasEq : ∀ s' t', MeasurableSet (C ∩ {x : Plane | lev s' x = t'}) := fun s' t' =>
      hC.measurableSet.inter (measurableSet_eq_fun (lev s').continuous.measurable measurable_const)
    rw [measure_union (hdisj _ _) (hmeasEq _ _), measure_union (hdisj _ _) (hmeasEq _ _)]
    have hline : C ∩ {x : Plane | lev (s + Real.pi) x = T (s + Real.pi)} =
        C ∩ {x | lev s x = T s} := by
      ext x
      simp only [mem_inter_iff, mem_setOf_eq, lev_add_pi, hTpi, neg_inj]
    rw [hline]
    congr 1
    have c : ∀ s', (Measure.hausdorffMeasure 1 : Measure Plane) (frontier C ∩ {x | lev s' x < T s'})
        = (Measure.hausdorffMeasure 1 : Measure Plane).restrict (frontier C)
          {x | lev s' x < T s'} := by
      intro s'
      rw [Measure.restrict_apply (hmeaslt _ _), inter_comm]
    rw [c, c]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hs

end W3B

theorem OMA.solution : OMA.R_mo_24352_R1.H1 := W3B.h1_holds
