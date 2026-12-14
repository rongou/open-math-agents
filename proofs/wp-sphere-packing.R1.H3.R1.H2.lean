import OMAReductions.R_wp_sphere_packing_R1_H3_R1

-- Transfer a uniform cube count to upper density by averaging over cube translations.

namespace CubeAveraging

open MeasureTheory Set Function
open scoped ENNReal NNReal

abbrev E := EuclideanSpace ℝ (Fin 6)

private def cube (L : ℝ) : Set E :=
  (WithLp.ofLp : E → Fin 6 → ℝ) ⁻¹' Set.Icc (0 : Fin 6 → ℝ) (fun _ => L)

private lemma mem_cube {L : ℝ} {x : E} :
    x ∈ cube L ↔ ∀ i : Fin 6, x i ∈ Set.Icc (0 : ℝ) L := by
  constructor
  · intro ⟨ha, hb⟩ i
    exact ⟨ha i, hb i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

private lemma measurableSet_cube (L : ℝ) : MeasurableSet (cube L) :=
  measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 6)).measurable

private lemma volume_cube (L : ℝ) (hL : 0 ≤ L) :
    volume (cube L) = ENNReal.ofReal (L ^ 6) := by
  unfold cube
  rw [(PiLp.volume_preserving_ofLp (Fin 6)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [← ENNReal.ofReal_pow hL]

private lemma norm_le_of_mem_cube {L : ℝ} (hL : 0 ≤ L) {x : E} (hx : x ∈ cube L) :
    ‖x‖ ≤ 6 * L := by
  rw [PiLp.norm_eq_of_L2]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  calc
    ∑ i : Fin 6, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 6, L ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs, abs_of_nonneg ((mem_cube.mp hx i).1)]
      exact pow_le_pow_left₀ ((mem_cube.mp hx i).1) ((mem_cube.mp hx i).2) _
    _ ≤ (6 * L) ^ 2 := by
      simp
      nlinarith [sq_nonneg L]

private lemma finite_centers (C : Set E) (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y)
    (R : ℝ) : (C ∩ Metric.closedBall (0 : E) R).Finite := by
  let S := C ∩ Metric.closedBall (0 : E) R
  let A (x : S) : Set E := Metric.ball x.val 1
  have hdisj : Pairwise (fun x y => Disjoint (A x) (A y)) := by
    intro x y hxy
    apply Metric.ball_disjoint_ball
    simpa only [one_add_one_eq_two] using
      hC _ x.property.1 _ y.property.1 (fun h => hxy (Subtype.ext h))
  have hsub : (⋃ x : S, A x) ⊆ Metric.ball (0 : E) (R + 1) := by
    intro y hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
    have hyx : dist y x.val < 1 := hx
    have hx0 : dist x.val 0 ≤ R := x.property.2
    have h := dist_triangle y x.val 0
    exact Metric.mem_ball.mpr (by linarith)
  have hfin := Measure.finite_const_le_meas_of_disjoint_iUnion volume
    (Metric.measure_ball_pos volume (0 : E) one_pos) (fun _ : S => measurableSet_ball)
    hdisj ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have hu : (Set.univ : Set S).Finite := hfin.subset (fun x _ => by
    change volume (Metric.ball (0 : E) 1) ≤ volume (Metric.ball x.val 1)
    simp only [Measure.addHaar_ball_center, le_refl])
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hu)

private lemma count_bound_in_ball (L D : ℝ) (hL : 0 < L) (hD : 0 ≤ D)
    (hcard : ∀ F : Finset E,
      (∀ x ∈ (F : Set E), ∀ y ∈ (F : Set E), x ≠ y → 2 ≤ dist x y) →
      (∀ x ∈ F, ∀ i : Fin 6, x i ∈ Set.Icc (0 : ℝ) L) →
      (F.card : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal ≤ D * L ^ 6)
    (F : Finset E)
    (hF : ∀ x ∈ (F : Set E), ∀ y ∈ (F : Set E), x ≠ y → 2 ≤ dist x y)
    (R : ℝ) (hR : ∀ x ∈ F, ‖x‖ ≤ R) :
    (F.card : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal ≤
      D * (volume (Metric.closedBall (0 : E) (R + 6 * L))).toReal := by
  classical
  let B := Metric.closedBall (0 : E) (R + 6 * L)
  let W (x : E) := (fun y : E => x - y) ⁻¹' cube L
  let V := (volume (Metric.ball (0 : E) 1)).toReal
  have hWV (x : E) : volume (W x) = ENNReal.ofReal (L ^ 6) := by
    change volume ((fun y : E => x + -y) ⁻¹' cube L) = _
    rw [show ((fun y : E => x + -y) ⁻¹' cube L) =
      Neg.neg ⁻¹' ((fun y : E => x + y) ⁻¹' cube L) from rfl]
    have hmeas : MeasurableSet ((fun y : E => x + y) ⁻¹' cube L) :=
      (measurableSet_cube L).preimage (measurable_const.add measurable_id)
    rw [(Measure.measurePreserving_neg (volume : Measure E)).measure_preimage
      hmeas.nullMeasurableSet, measure_preimage_add, volume_cube L hL.le]
  have hWm (x : E) : MeasurableSet (W x) :=
    (measurableSet_cube L).preimage (measurable_const.sub measurable_id)
  have hWB (x : E) (hx : x ∈ F) : W x ⊆ B := by
    intro y hy
    have hxy : ‖x - y‖ ≤ 6 * L := norm_le_of_mem_cube hL.le hy
    have h := norm_sub_le x (x - y)
    rw [sub_sub_cancel] at h
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [hR x hx])
  let w (x y : E) : ℝ≥0∞ := (W x).indicator (fun _ => ENNReal.ofReal V) y
  have hwm (x : E) : Measurable (w x) := measurable_const.indicator (hWm x)
  have hpoint (y : E) : ∑ x ∈ F, w x y ≤ ENNReal.ofReal (D * L ^ 6) := by
    let F' := F.filter fun x => y ∈ W x
    let emb : E ↪ E := ⟨fun x => x - y, sub_left_injective⟩
    let G := F'.map emb
    have hG : ∀ x ∈ (G : Set E), ∀ z ∈ (G : Set E), x ≠ z → 2 ≤ dist x z := by
      intro x hx z hz hxz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
      change 2 ≤ dist (u - y) (v - y)
      rw [dist_sub_right]
      exact hF u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 (by
        intro he
        exact hxz (congrArg emb he))
    have hGcube : ∀ x ∈ G, ∀ i : Fin 6, x i ∈ Set.Icc (0 : ℝ) L := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      exact mem_cube.mp (Finset.mem_filter.mp hu).2
    have H := ENNReal.ofReal_le_ofReal (hcard G hG hGcube)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Finset.card_map] at H
    calc
      ∑ x ∈ F, w x y = ∑ _x ∈ F', ENNReal.ofReal V := by
        dsimp only [F']
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : y ∈ W x <;> simp [w, hx]
      _ = (F'.card : ℝ≥0∞) * ENNReal.ofReal V := by simp
      _ ≤ _ := H
  have hI (x : E) (hx : x ∈ F) :
      ∫⁻ y in B, w x y = ENNReal.ofReal V * ENNReal.ofReal (L ^ 6) := by
    rw [lintegral_indicator_const (hWm x), Measure.restrict_apply (hWm x),
      Set.inter_eq_left.mpr (hWB x hx), hWV]
  have htotal : ((F.card : ℝ≥0∞) * ENNReal.ofReal V) * ENNReal.ofReal (L ^ 6) ≤
      ENNReal.ofReal (D * L ^ 6) * volume B := by
    calc
      _ = ∑ x ∈ F, ENNReal.ofReal V * ENNReal.ofReal (L ^ 6) := by simp [mul_assoc]
      _ = ∑ x ∈ F, ∫⁻ y in B, w x y := Finset.sum_congr rfl (fun x hx => (hI x hx).symm)
      _ = ∫⁻ y in B, ∑ x ∈ F, w x y := (lintegral_finsetSum _ (fun x _ => hwm x)).symm
      _ ≤ ∫⁻ _y in B, ENNReal.ofReal (D * L ^ 6) := lintegral_mono hpoint
      _ = _ := by simp
  have ht := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) htotal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ V),
    ENNReal.toReal_ofReal (pow_nonneg hL.le 6),
    ENNReal.toReal_ofReal (mul_nonneg hD (pow_nonneg hL.le 6))] at ht
  change (F.card : ℝ) * V ≤ D * (volume B).toReal
  refine le_of_mul_le_mul_right ?_ (pow_pos hL 6)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using ht

theorem upperDensity_le_of_cube_card_bound
    (L D : ℝ) (hL : 0 < L) (hD : 0 ≤ D)
    (hcard : ∀ F : Finset E,
      (∀ x ∈ (F : Set E), ∀ y ∈ (F : Set E), x ≠ y → 2 ≤ dist x y) →
      (∀ x ∈ F, ∀ i : Fin 6, x i ∈ Set.Icc (0 : ℝ) L) →
      (F.card : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal ≤ D * L ^ 6)
    (C : Set E) (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y) :
    Filter.limsup (fun R : ℝ =>
      (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : E) R)).toReal /
        (volume (Metric.ball (0 : E) R)).toReal) Filter.atTop ≤ D := by
  classical
  let V := (volume (Metric.ball (0 : E) 1)).toReal
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hvol (r : ℝ) (hr : 0 < r) :
      (volume (Metric.ball (0 : E) r)).toReal = r ^ 6 * V := by
    rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le 6)]
  have hlim' : Filter.Tendsto (fun R : ℝ => (R + 1 + 6 * L) / R) Filter.atTop (nhds 1) := by
    have h : Filter.Tendsto (fun R : ℝ => 1 + (1 + 6 * L) / R) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp
    ring
  have hlim : Filter.Tendsto (fun R : ℝ => D * ((R + 1 + 6 * L) / R) ^ 6)
      Filter.atTop (nhds D) := by
    simpa using (hlim'.pow 6).const_mul D
  rw [← hlim.limsup_eq]
  refine Filter.limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    let F := (finite_centers C hC (R + 1)).toFinset
    have hF (x : E) : x ∈ F ↔ x ∈ C ∧ dist x 0 ≤ R + 1 := by
      simp [F]
    have hsub : ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : E) R) ⊆
        ⋃ x ∈ F, Metric.ball x 1 := by
      intro y hy
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy.1
      obtain ⟨hxC, hyx⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨(hF x).2 ⟨hxC, ?_⟩, hyx⟩⟩
      have hxy' : dist y x < 1 := Metric.mem_ball.mp hyx
      have hy0 : dist y 0 < R := Metric.mem_ball.mp hy.2
      have hxy := dist_triangle x y 0
      rw [dist_comm x y] at hxy
      linarith
    have hμ : volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : E) R) ≤
        (F.card : ℝ≥0∞) * volume (Metric.ball (0 : E) 1) := by
      calc
        _ ≤ volume (⋃ x ∈ F, Metric.ball x 1) := measure_mono hsub
        _ ≤ ∑ x ∈ F, volume (Metric.ball x 1) := measure_biUnion_finset_le _ _
        _ = _ := by simp [Measure.addHaar_ball_center]
    have hcount := count_bound_in_ball L D hL hD hcard F
      (fun x hx y hy hxy => hC x ((hF x).1 hx).1 y ((hF y).1 hy).1 hxy)
      (R + 1) (fun x hx => by simpa using ((hF x).1 hx).2)
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, hvol (R + 1 + 6 * L) (by linarith)] at hcount
    have hμ' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top F.card) measure_ball_lt_top.ne) hμ
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hμ'
    change _ ≤ (F.card : ℝ) * V at hμ'
    rw [hvol R hR, div_pow]
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ _ := hμ'.trans hcount
      _ = _ := by field_simp
  · exact Filter.isCoboundedUnder_le_of_le _ (x := 0) fun R => by positivity

end CubeAveraging

theorem OMA.solution : OMA.R_wp_sphere_packing_R1_H3_R1.H2 := by
  exact CubeAveraging.upperDensity_le_of_cube_card_bound
