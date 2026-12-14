import OMAStatements.S_mo_377320

/-
The crux is the following local statement.

{d : ℕ} {Ω : Set (E (d + 1))} {q : E (d + 1)}
shifted_graph_weakSobolev (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hg : MemLp (gradientMaximal Ω u ∘ chartGraph c) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius)))
    {r : ℝ} (hr : 0 < r) (hr' : r < c.radius) {w : E d → ℝ}
    (hw : ∀ᵐ z ∂(volume : Measure (E d)).restrict (Metric.ball 0 r),
      Tendsto (fun t => u (chartPoint c z (c.graph z + t))) (𝓝[>] 0) (𝓝 (w z))) :
    WeakSobolevOn p (Metric.ball 0 r) w

The proof bounds the pairings of the shifted traces against derivatives of
smooth compactly supported tests. The bound passes to the vertical limit
and yields an Lᵖ weak gradient by a scaled L² representation.
-/

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Pointwise Distributions ContDiff
open OMA.S_mo_377320

namespace OMA.Mo377320

noncomputable section

private def horizontal {d : ℕ} (x : E (d + 1)) : E d :=
  WithLp.toLp 2 (Fin.init (fun i => x i))

private def vertical {d : ℕ} (x : E (d + 1)) : ℝ := x (Fin.last d)

@[simp] private theorem withHeight_castSucc {d : ℕ} (z : E d) (t : ℝ) (i : Fin d) :
    withHeight z t i.castSucc = z i := by
  change (@Fin.snoc d (fun _ => ℝ) (fun j => z j) t) i.castSucc = z i
  rw [Fin.snoc_castSucc]

@[simp] private theorem withHeight_last {d : ℕ} (z : E d) (t : ℝ) :
    withHeight z t (Fin.last d) = t := by
  change (@Fin.snoc d (fun _ => ℝ) (fun j => z j) t) (Fin.last d) = t
  rw [Fin.snoc_last]

@[simp] private theorem withHeight_horizontal_vertical {d : ℕ} (x : E (d + 1)) :
    withHeight (horizontal x) (vertical x) = x := by
  apply (WithLp.ofLp_injective 2)
  exact Fin.snoc_init_self _

@[simp] private theorem horizontal_withHeight {d : ℕ} (z : E d) (t : ℝ) :
    horizontal (withHeight z t) = z := by
  apply (WithLp.ofLp_injective 2)
  funext i
  exact withHeight_castSucc z t i

@[simp] private theorem vertical_withHeight {d : ℕ} (z : E d) (t : ℝ) :
    vertical (withHeight z t) = t :=
  withHeight_last z t

private theorem dist_withHeight_sq {d : ℕ} (z w : E d) (s t : ℝ) :
    dist (withHeight z s) (withHeight w t) ^ 2 = dist z w ^ 2 + dist s t ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_castSucc, PiLp.dist_sq_eq_of_L2]
  simp only [withHeight_castSucc, withHeight_last]

private theorem dist_withHeight_le {d : ℕ} (z w : E d) (s t : ℝ) :
    dist (withHeight z s) (withHeight w t) ≤ dist z w + dist s t := by
  nlinarith only [dist_withHeight_sq z w s t, dist_nonneg (x := z) (y := w),
    dist_nonneg (x := s) (y := t), dist_nonneg (x := withHeight z s) (y := withHeight w t)]

private theorem dist_horizontal_le {d : ℕ} (x y : E (d + 1)) :
    dist (horizontal x) (horizontal y) ≤ dist x y := by
  have h := dist_withHeight_sq (horizontal x) (horizontal y) (vertical x) (vertical y)
  rw [withHeight_horizontal_vertical, withHeight_horizontal_vertical] at h
  nlinarith only [h, dist_nonneg (x := horizontal x) (y := horizontal y),
    dist_nonneg (x := x) (y := y), sq_nonneg (dist (vertical x) (vertical y))]

private theorem dist_vertical_le {d : ℕ} (x y : E (d + 1)) :
    dist (vertical x) (vertical y) ≤ dist x y :=
  PiLp.dist_apply_le x y _

private theorem withHeight_continuous {d : ℕ} :
    Continuous (fun z : E d × ℝ => withHeight z.1 z.2) := by
  apply LipschitzWith.continuous (K := 2)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_ofNat, Prod.dist_eq]
  have h₁ := le_max_left (dist x.1 y.1) (dist x.2 y.2)
  have h₂ := le_max_right (dist x.1 y.1) (dist x.2 y.2)
  linarith only [dist_withHeight_le x.1 y.1 x.2 y.2, h₁, h₂]

private theorem horizontal_lipschitz {d : ℕ} : LipschitzWith 1 (@horizontal d) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_horizontal_le x y

private theorem vertical_lipschitz {d : ℕ} : LipschitzWith 1 (@vertical d) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_vertical_le x y

variable {d : ℕ} {Ω : Set (E (d + 1))} {q : E (d + 1)}

private def chartPoint (c : BoundaryChart Ω q) (z : E d) (t : ℝ) : E (d + 1) :=
  q + c.axes (withHeight z t)

private def chartBase (c : BoundaryChart Ω q) (x : E (d + 1)) : E d :=
  horizontal (c.axes.symm (x - q))

private def chartHeight (c : BoundaryChart Ω q) (x : E (d + 1)) : ℝ :=
  vertical (c.axes.symm (x - q))

@[simp] private theorem chartBase_point (c : BoundaryChart Ω q) (z : E d) (t : ℝ) :
    chartBase c (chartPoint c z t) = z := by
  simp [chartBase, chartPoint]

@[simp] private theorem chartHeight_point (c : BoundaryChart Ω q) (z : E d) (t : ℝ) :
    chartHeight c (chartPoint c z t) = t := by
  simp [chartHeight, chartPoint]

@[simp] private theorem chartPoint_base_height (c : BoundaryChart Ω q) (x : E (d + 1)) :
    chartPoint c (chartBase c x) (chartHeight c x) = x := by
  simp [chartPoint, chartBase, chartHeight]

private theorem chartPoint_dist_sq (c : BoundaryChart Ω q) (z w : E d) (s t : ℝ) :
    dist (chartPoint c z s) (chartPoint c w t) ^ 2 = dist z w ^ 2 + dist s t ^ 2 := by
  simpa [chartPoint] using dist_withHeight_sq z w s t

private theorem chartPoint_dist_le (c : BoundaryChart Ω q) (z w : E d) (s t : ℝ) :
    dist (chartPoint c z s) (chartPoint c w t) ≤ dist z w + dist s t := by
  simpa [chartPoint] using dist_withHeight_le z w s t

private theorem chartPoint_dist_same (c : BoundaryChart Ω q) (z : E d) (s t : ℝ) :
    dist (chartPoint c z s) (chartPoint c z t) = dist s t := by
  have h := chartPoint_dist_sq c z z s t
  rw [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at h
  nlinarith only [h, dist_nonneg (x := chartPoint c z s) (y := chartPoint c z t),
    dist_nonneg (x := s) (y := t)]

private theorem chartPoint_continuous (c : BoundaryChart Ω q) :
    Continuous (fun z : E d × ℝ => chartPoint c z.1 z.2) :=
  (c.axes.continuous.comp withHeight_continuous).const_add q

private theorem chartBase_lipschitz (c : BoundaryChart Ω q) : LipschitzWith 1 (chartBase c) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [chartBase] using dist_horizontal_le (c.axes.symm (x - q)) (c.axes.symm (y - q))

private theorem chartHeight_lipschitz (c : BoundaryChart Ω q) : LipschitzWith 1 (chartHeight c) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [chartHeight] using dist_vertical_le (c.axes.symm (x - q)) (c.axes.symm (y - q))

private def chartGraph (c : BoundaryChart Ω q) (z : E d) : E (d + 1) :=
  chartPoint c z (c.graph z)

private def chartGap (c : BoundaryChart Ω q) (x : E (d + 1)) : ℝ :=
  chartHeight c x - c.graph (chartBase c x)

private theorem chartGraph_lipschitz (c : BoundaryChart Ω q) {K : ℝ≥0}
    (hK : LipschitzWith K c.graph) : LipschitzWith (1 + K) (chartGraph c) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have h := (LipschitzWith.dist_le_mul hK z w)
  simp only [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  exact (chartPoint_dist_le c z w (c.graph z) (c.graph w)).trans (add_le_add_right h _)

private theorem chartGap_lipschitz (c : BoundaryChart Ω q) {K : ℝ≥0}
    (hK : LipschitzWith K c.graph) : LipschitzWith (1 + K) (chartGap c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ := (chartHeight_lipschitz c).dist_le_mul x y
  have h₂ := hK.dist_le_mul (chartBase c x) (chartBase c y)
  have h₃ := (chartBase_lipschitz c).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul] at h₁ h₃
  have h₄ : dist (c.graph (chartBase c x)) (c.graph (chartBase c y)) ≤ (K : ℝ) * dist x y :=
    h₂.trans (mul_le_mul_of_nonneg_left h₃ K.coe_nonneg)
  simp only [chartGap, Real.dist_eq, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul] at *
  calc
    _ = |(chartHeight c x - chartHeight c y) - (c.graph (chartBase c x) - c.graph (chartBase c y))| :=
      congrArg abs (by ring)
    _ ≤ _ := by
      have hh := abs_sub_le (chartHeight c x - chartHeight c y) 0
        (c.graph (chartBase c x) - c.graph (chartBase c y))
      simp only [sub_zero, zero_sub, abs_neg] at hh
      exact hh.trans (add_le_add h₁ h₄)

@[simp] private theorem chartBase_graph (c : BoundaryChart Ω q) (z : E d) :
    chartBase c (chartGraph c z) = z := by
  simp [chartGraph]

@[simp] private theorem chartGap_point (c : BoundaryChart Ω q) (z : E d) (t : ℝ) :
    chartGap c (chartPoint c z t) = t - c.graph z := by
  simp [chartGap]

@[simp] private theorem chartGap_graph (c : BoundaryChart Ω q) (z : E d) :
    chartGap c (chartGraph c z) = 0 := by
  simp [chartGraph]


private def chartCylinder (c : BoundaryChart Ω q) : Set (E (d + 1)) :=
  (chartBase c) ⁻¹' Metric.ball 0 c.radius ∩ (chartHeight c) ⁻¹' Ioo (-c.height) c.height

private theorem isOpen_chartCylinder (c : BoundaryChart Ω q) : IsOpen (chartCylinder c) :=
  (Metric.isOpen_ball.preimage (chartBase_lipschitz c).continuous).inter
    (isOpen_Ioo.preimage (chartHeight_lipschitz c).continuous)

@[simp] private theorem chartPoint_mem_cylinder (c : BoundaryChart Ω q) (z : E d) (t : ℝ) :
    chartPoint c z t ∈ chartCylinder c ↔
      z ∈ Metric.ball 0 c.radius ∧ t ∈ Ioo (-c.height) c.height := by
  simp [chartCylinder]

private theorem chartGraph_mem_cylinder (c : BoundaryChart Ω q) {z : E d}
    (hz : z ∈ Metric.ball 0 c.radius) : chartGraph c z ∈ chartCylinder c :=
  (chartPoint_mem_cylinder c z _).mpr ⟨hz, c.graph_inside z hz⟩

private theorem mem_domain_iff_gap_pos (c : BoundaryChart Ω q) {x : E (d + 1)}
    (hx : x ∈ chartCylinder c) : x ∈ Ω ↔ 0 < chartGap c x := by
  have h := c.domain_above _ hx.1 _ hx.2
  change chartPoint c (chartBase c x) (chartHeight c x) ∈ Ω ↔ _ at h
  rwa [chartPoint_base_height, ← sub_pos] at h

private theorem mem_frontier_iff_gap_zero (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {K : ℝ≥0} (hK : LipschitzWith K c.graph) {x : E (d + 1)} (hx : x ∈ chartCylinder c) :
    x ∈ frontier Ω ↔ chartGap c x = 0 := by
  rw [frontier, hΩ.interior_eq, Set.mem_diff]
  have hpos := mem_domain_iff_gap_pos c hx
  constructor
  · rintro ⟨hc, hn⟩
    refine le_antisymm (le_of_not_gt fun h => hn (hpos.mpr h)) ?_
    by_contra! h
    let U := chartCylinder c ∩ (chartGap c) ⁻¹' Iio 0
    have hU : IsOpen U :=
      (isOpen_chartCylinder c).inter (isOpen_Iio.preimage (chartGap_lipschitz c hK).continuous)
    obtain ⟨y, hy, hyΩ⟩ := mem_closure_iff_nhds.mp hc U (hU.mem_nhds ⟨hx, h⟩)
    exact (not_lt_of_ge (le_of_lt hy.2)) ((mem_domain_iff_gap_pos c hy.1).mp hyΩ)
  · intro h
    refine ⟨?_, fun hxΩ => (ne_of_gt (hpos.mp hxΩ)) h⟩
    let z := chartBase c x
    let t := chartHeight c x
    have hlim : Tendsto (fun s : ℝ => chartPoint c z s) (𝓝[>] t) (𝓝 x) := by
      have hc : Continuous (fun s : ℝ => chartPoint c z s) :=
        (chartPoint_continuous c).comp (continuous_const.prodMk continuous_id)
      have ht : chartPoint c z t = x := chartPoint_base_height c x
      rw [← ht]
      exact hc.continuousAt.continuousWithinAt
    apply mem_closure_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (s := Ioi t),
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.2.1 hx.2.2)] with s hs hs'
    exact (c.domain_above z hx.1 s hs').mpr (by
      have ht : t = c.graph z := sub_eq_zero.mp h
      simpa [← ht] using hs)

private theorem chartGraph_mem_frontier (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {K : ℝ≥0} (hK : LipschitzWith K c.graph) {z : E d} (hz : z ∈ Metric.ball 0 c.radius) :
    chartGraph c z ∈ frontier Ω :=
  (mem_frontier_iff_gap_zero c hΩ hK (chartGraph_mem_cylinder c hz)).mpr (chartGap_graph c z)

private theorem chartGraph_cylinder_margin (c : BoundaryChart Ω q) {K : ℝ≥0}
    (hK : LipschitzWith K c.graph) {r : ℝ} (hr : r < c.radius) :
    ∃ ρ > 0, ∀ z ∈ Metric.closedBall (0 : E d) r,
      Metric.ball (chartGraph c z) ρ ⊆ chartCylinder c := by
  have hc : IsCompact (chartGraph c '' Metric.closedBall (0 : E d) r) :=
    (isCompact_closedBall _ _).image (chartGraph_lipschitz c hK).continuous
  obtain ⟨ρ, hρ, hsub⟩ := hc.exists_thickening_subset_open (isOpen_chartCylinder c) (by
    rintro _ ⟨z, hz, rfl⟩
    apply chartGraph_mem_cylinder
    exact (Metric.closedBall_subset_ball hr) hz)
  refine ⟨ρ, hρ, fun z hz x hx => hsub ?_⟩
  exact Metric.mem_thickening_iff.mpr ⟨chartGraph c z, ⟨z, hz, rfl⟩, hx⟩

private theorem vertical_cap (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {r : ℝ} (hr : r < c.radius) :
    ∃ ε > 0, ∃ a > 0, ∀ z ∈ Metric.ball (0 : E d) r, ∀ t ∈ Ioo (0 : ℝ) ε,
      let x := chartPoint c z (c.graph z + t)
      let δ := Metric.infDist x (frontier Ω)
      x ∈ Ω ∧ a * t ≤ δ ∧ δ ≤ t ∧
        ∃ y : E d, Metric.ball y (a * t) ⊆ Metric.ball z (2 * t) ∧
          ∀ w ∈ Metric.ball y (a * t),
            chartGraph c w ∈ frontier Ω ∧ x ∈ approachRegion Ω (chartGraph c w) := by
  obtain ⟨K, hK⟩ := c.lipschitz
  obtain ⟨ρ, hρ, hmargin⟩ := chartGraph_cylinder_margin c hK hr
  let L : ℝ := 1 + (K : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right K.coe_nonneg
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let a : ℝ := 1 / (2 * L * L)
  have ha : 0 < a := by dsimp [a]; positivity
  have haL : a * L = (2 * L)⁻¹ := by dsimp [a]; field_simp
  refine ⟨ρ / 4, by positivity, a, ha, ?_⟩
  intro z hz t ht
  let Q := chartGraph c z
  let x := chartPoint c z (c.graph z + t)
  let δ := Metric.infDist x (frontier Ω)
  have ht₀ : 0 < t := ht.1
  have htρ : 4 * t < ρ := by linarith only [ht.2]
  have hQ : Q ∈ frontier Ω := chartGraph_mem_frontier c hΩ hK (Metric.ball_subset_ball hr.le hz)
  have hdist : dist x Q = t := by
    simp [x, Q, chartGraph, chartPoint_dist_same, Real.dist_eq, abs_of_pos ht₀]
  have hball : Metric.ball Q ρ ⊆ chartCylinder c := hmargin z (Metric.ball_subset_closedBall hz)
  have hxC : x ∈ chartCylinder c := hball (by
    rw [Metric.mem_ball, hdist]; linarith)
  have hxgap : chartGap c x = t := by simp [x]
  have hx : x ∈ Ω := (mem_domain_iff_gap_pos c hxC).mpr (hxgap.symm ▸ ht₀)
  have hδt : δ ≤ t := hdist ▸ Metric.infDist_le_dist_of_mem hQ
  obtain ⟨Y, hY, hdistY⟩ := Metric.exists_mem_closure_infDist_eq_dist ⟨Q, hQ⟩ x
  rw [isClosed_frontier.closure_eq] at hY
  have hdXY : dist x Y = δ := by simpa [δ, dist_comm] using hdistY.symm
  have hYQ : dist Y Q ≤ 2 * t := by
    have h := dist_triangle_left Y Q x
    rw [hdXY, hdist] at h
    linarith
  have hYC : Y ∈ chartCylinder c := hball (by
    rw [Metric.mem_ball]; linarith)
  have hYgap := (mem_frontier_iff_gap_zero c hΩ hK hYC).mp hY
  let y := chartBase c Y
  have hYgraph : chartGraph c y = Y := by
    have h := sub_eq_zero.mp hYgap
    simp [chartGraph, y, ← h]
  have hgdist := (chartGap_lipschitz c hK).dist_le_mul x Y
  have htδ : t ≤ L * δ := by
    simpa [Real.dist_eq, hxgap, hYgap, abs_of_pos ht₀, hdXY, L] using hgdist
  have hδpos : 0 < δ := by
    by_contra! h
    exact (not_lt_of_ge (htδ.trans (mul_nonpos_of_nonneg_of_nonpos hLpos.le h))) ht₀
  have haδ : a * t ≤ δ / 2 := by
    calc
      a * t ≤ a * (L * δ) := mul_le_mul_of_nonneg_left htδ ha.le
      _ = (2 * L)⁻¹ * δ := by rw [← mul_assoc, haL]
      _ ≤ δ / 2 := by
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hδpos.le (by norm_num) (by linarith)
  have hyz : dist y z ≤ δ := by
    have h := (chartBase_lipschitz c).dist_le_mul Y x
    rw [dist_comm Y x, hdXY] at h
    simpa [y, x] using h
  refine ⟨hx, haδ.trans (by linarith), hδt, y, ?_, ?_⟩
  · intro w hw
    rw [Metric.mem_ball] at hw ⊢
    linarith only [dist_triangle w y z, hw, hyz, hδt, haδ, ht₀]
  · intro w hw
    have hGw : dist (chartGraph c w) Y < δ / 2 := by
      have hh := (chartGraph_lipschitz c hK).dist_le_mul w y
      rw [hYgraph] at hh
      change dist w y < a * t at hw
      have hh' : dist (chartGraph c w) Y ≤ L * dist w y := by
        simpa [L] using hh
      apply lt_of_le_of_lt hh'
      calc
        L * dist w y < L * (a * t) := mul_lt_mul_of_pos_left hw hLpos
        _ = t / (2 * L) := by rw [← mul_assoc, mul_comm L a, haL, inv_mul_eq_div]
        _ ≤ (L * δ) / (2 * L) := div_le_div_of_nonneg_right htδ (by positivity)
        _ = δ / 2 := by field_simp
    have hGC : chartGraph c w ∈ chartCylinder c := hball (by
      rw [Metric.mem_ball]
      linarith only [dist_triangle (chartGraph c w) Y Q, hGw, hYQ, hδt, htρ, ht₀])
    refine ⟨(mem_frontier_iff_gap_zero c hΩ hK hGC).mpr (chartGap_graph c w), hx, ?_⟩
    have hh := dist_triangle_right x (chartGraph c w) Y
    rw [hdXY] at hh
    linarith only [hh, hGw, hδpos]


private theorem chartGraph_image (c : BoundaryChart Ω q) (s : Set (E d)) :
    chartGraph c '' s = chartBase c ⁻¹' s ∩ chartGap c ⁻¹' {0} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨by simpa using hz, by simp⟩
  · rintro ⟨hx, hx'⟩
    have h := sub_eq_zero.mp (show chartGap c x = 0 from hx')
    exact ⟨chartBase c x, hx, by simp [chartGraph, ← h]⟩

private theorem chartGraph_embedding (c : BoundaryChart Ω q) : MeasurableEmbedding (chartGraph c) := by
  obtain ⟨K, hK⟩ := c.lipschitz
  refine ⟨?_, (chartGraph_lipschitz c hK).continuous.measurable, ?_⟩
  · intro x y h
    simpa using congrArg (chartBase c) h
  · intro s hs
    rw [chartGraph_image]
    exact (hs.preimage (chartBase_lipschitz c).continuous.measurable).inter
      ((measurableSet_singleton 0).preimage (chartGap_lipschitz c hK).continuous.measurable)

private theorem chart_patch (c : BoundaryChart Ω q) (hΩ : IsOpen Ω) {r : ℝ} (hr : r ≤ c.radius) :
    chartGraph c '' Metric.ball 0 r =
      frontier Ω ∩ (chartCylinder c ∩ chartBase c ⁻¹' Metric.ball 0 r) := by
  obtain ⟨K, hK⟩ := c.lipschitz
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := Metric.ball_subset_ball hr hz
    exact ⟨chartGraph_mem_frontier c hΩ hK hz', chartGraph_mem_cylinder c hz', by simpa using hz⟩
  · rintro ⟨hxF, hxC, hxB⟩
    rw [chartGraph_image]
    exact ⟨hxB, (mem_frontier_iff_gap_zero c hΩ hK hxC).mp hxF⟩

private theorem chart_measure_comparison (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {r : ℝ} (hr : r ≤ c.radius) :
    let D := Metric.ball (0 : E d) r
    let μ := Measure.map (chartGraph c) (volume.restrict D)
    let ν := (surfaceMeasure Ω).restrict (chartGraph c '' D)
    ∃ C₁ C₂ : ℝ≥0∞, C₁ ≠ ⊤ ∧ C₂ ≠ ⊤ ∧ μ ≤ C₁ • ν ∧ ν ≤ C₂ • μ := by
  intro D μ ν
  obtain ⟨K, hK⟩ := c.lipschitz
  let H : Measure (E d) := Measure.hausdorffMeasure (d : ℝ)
  let H' : Measure (E (d + 1)) := Measure.hausdorffMeasure (d : ℝ)
  have hd : Module.finrank ℝ (E d) = d := by simp
  letI : H.IsAddHaarMeasure := by
    simpa only [hd] using (inferInstance :
      (Measure.hausdorffMeasure (Module.finrank ℝ (E d) : ℝ) : Measure (E d)).IsAddHaarMeasure)
  let α := Measure.addHaarScalarFactor (volume : Measure (E d)) H
  let β := Measure.addHaarScalarFactor H (volume : Measure (E d))
  have hα : (volume : Measure (E d)) = α • H := Measure.isAddLeftInvariant_eq_smul _ _
  have hβ : H = β • (volume : Measure (E d)) := Measure.isAddLeftInvariant_eq_smul _ _
  let C : ℝ≥0∞ := ((1 + K : ℝ≥0) : ℝ≥0∞) ^ d
  have hC : C ≠ ⊤ := (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne
  have hμ (A : Set (E (d + 1))) (hA : MeasurableSet A) :
      μ A = volume (chartGraph c ⁻¹' A ∩ D) := by
    rw [show μ = _ from rfl, Measure.map_apply (chartGraph_embedding c).measurable hA,
      Measure.restrict_apply (hA.preimage (chartGraph_embedding c).measurable)]
  have hν (A : Set (E (d + 1))) (hA : MeasurableSet A) :
      ν A = H' (chartGraph c '' (chartGraph c ⁻¹' A ∩ D)) := by
    rw [show ν = _ from rfl, Measure.restrict_apply hA, surfaceMeasure,
      Measure.restrict_apply (hA.inter ((chartGraph_embedding c).measurableSet_image.mpr
        Metric.isOpen_ball.measurableSet))]
    congr 1
    rw [show chartGraph c '' (chartGraph c ⁻¹' A ∩ D) = A ∩ chartGraph c '' D by
      ext x
      constructor
      · rintro ⟨z, ⟨hzA, hzD⟩, rfl⟩
        exact ⟨hzA, ⟨z, hzD, rfl⟩⟩
      · rintro ⟨hxA, z, hzD, rfl⟩
        exact ⟨z, ⟨hxA, hzD⟩, rfl⟩]
    exact inter_eq_left.mpr (inter_subset_right.trans (by
      rw [chart_patch c hΩ hr]
      exact inter_subset_left))
  refine ⟨α, C * (β : ℝ≥0∞), ENNReal.coe_ne_top,
    ENNReal.mul_ne_top hC ENNReal.coe_ne_top, ?_, ?_⟩
  · refine Measure.le_iff.mpr fun A hA => ?_
    rw [hμ A hA, Measure.smul_apply, hν A hA, hα, Measure.smul_apply]
    change (α : ℝ≥0∞) * H (chartGraph c ⁻¹' A ∩ D) ≤
      (α : ℝ≥0∞) * H' (chartGraph c '' (chartGraph c ⁻¹' A ∩ D))
    gcongr
    let S := chartGraph c ⁻¹' A ∩ D
    have h := (chartBase_lipschitz c).hausdorffMeasure_image_le
      (Nat.cast_nonneg d) (chartGraph c '' S)
    simpa [Set.image_image, Function.comp_def, H, H'] using h
  · refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.smul_apply, hμ A hA, hν A hA]
    let S := chartGraph c ⁻¹' A ∩ D
    have h : H' (chartGraph c '' S) ≤ C * H S := by
      simpa [H, H', C, ENNReal.rpow_natCast] using
        (chartGraph_lipschitz c hK).hausdorffMeasure_image_le (Nat.cast_nonneg d) S
    simpa [hβ, Measure.smul_apply, mul_assoc, smul_eq_mul] using h


private def region (Ω : Set (E (d + 1))) (q : E (d + 1)) (A : ℝ) : Set (E (d + 1)) :=
  {x ∈ Ω | dist x q < A * Metric.infDist x (frontier Ω)}

private def wideTrace (Ω : Set (E (d + 1))) (u : E (d + 1) → ℝ)
    (q : E (d + 1)) (v : ℝ) : Prop :=
  ∀ A : ℝ, Tendsto u (𝓝[region Ω q A] q) (𝓝 v)

@[simp] private theorem chartGraph_zero (c : BoundaryChart Ω q) : chartGraph c 0 = q := by
  simp only [chartGraph, c.graph_zero, chartPoint]
  have h : withHeight (0 : E d) 0 = 0 := by
    apply (WithLp.ofLp_injective 2)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [h, map_zero, add_zero]

private theorem wideTrace_unique (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} {a b : ℝ} (ha : wideTrace Ω u q a) (hb : wideTrace Ω u q b) :
    a = b := by
  let r := c.radius / 2
  have hr : 0 < r := by dsimp [r]; positivity [c.radius_pos]
  have hr' : r < c.radius := by dsimp [r]; linarith [c.radius_pos]
  obtain ⟨ε, hε, k, hk, hcap⟩ := vertical_cap c hΩ hr'
  let x := fun t => chartPoint c 0 (c.graph 0 + t)
  have hx₀ : x 0 = q := by simpa [x, chartGraph] using chartGraph_zero c
  have hxlim : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    rw [← hx₀]
    have hc : Continuous x :=
      (chartPoint_continuous c).comp (continuous_const.prodMk (continuous_id.const_add _))
    exact hc.continuousAt.continuousWithinAt
  have hreg : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝[region Ω q (2 / k)] q) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hxlim, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    have hc := hcap 0 (Metric.mem_ball_self hr) t ht
    refine ⟨hc.1, ?_⟩
    have hdist : dist (x t) q = t := by
      rw [← hx₀]
      simp [x, chartPoint_dist_same, Real.dist_eq, abs_of_pos ht.1]
    change dist (x t) q < 2 / k * Metric.infDist (x t) (frontier Ω)
    rw [hdist]
    have h := mul_le_mul_of_nonneg_left hc.2.1 (show 0 ≤ 2 / k by positivity)
    change 2 / k * (k * t) ≤ _ at h
    have heq : 2 / k * (k * t) = 2 * t := by field_simp
    rw [heq] at h
    exact (lt_two_mul_self ht.1).trans_le h
  exact tendsto_nhds_unique ((ha (2 / k)).comp hreg) ((hb (2 / k)).comp hreg)

private theorem weakSobolev_congr {p : ℝ} {D : Set (E d)} {v w : E d → ℝ}
    (hv : WeakSobolevOn p D v)
    (h : v =ᵐ[(volume : Measure (E d)).restrict D] w) : WeakSobolevOn p D w := by
  obtain ⟨hv, g, hg, hweak⟩ := hv
  refine ⟨MemLp.ae_eq h hv, g, hg, fun i φ hφ hs hD => ?_⟩
  rw [← hweak i φ hφ hs hD]
  exact integral_congr_ae (h.symm.mono fun x hx => by dsimp; rw [hx])

private theorem measurable_gradientMaximal (u : E (d + 1) → ℝ) :
    Measurable (gradientMaximal Ω u) := by
  apply measurable_of_Ioi
  intro C
  suffices IsOpen (gradientMaximal Ω u ⁻¹' Ioi C) from this.measurableSet
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hy' : C < gradientMaximal Ω u y := hy
  obtain ⟨x, hx⟩ := lt_iSup_iff.mp hy'
  have hball : y ∈ Metric.ball (x : E (d + 1)) (2 * Metric.infDist (x : E (d + 1)) (frontier Ω)) := by
    simpa only [Metric.mem_ball, dist_comm y] using x.property.2
  apply Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hball)
  intro w hw
  have hw' : (x : E (d + 1)) ∈ approachRegion Ω w := by
    exact ⟨x.property.1, by simpa only [Metric.mem_ball, dist_comm w] using hw⟩
  exact hx.trans_le (le_iSup (fun v : approachRegion Ω w =>
    ENNReal.ofReal ‖gradient u (v : E (d + 1))‖) ⟨x, hw'⟩)

private def chartMax (c : BoundaryChart Ω q) (u : E (d + 1) → ℝ) (z : E d) : ℝ :=
  (Metric.ball (0 : E d) c.radius).indicator
    (fun w => (gradientMaximal Ω u (chartGraph c w)).toReal) z

private theorem chartMax_nonneg (c : BoundaryChart Ω q) (u : E (d + 1) → ℝ) (z : E d) :
    0 ≤ chartMax c u z :=
  indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _

private theorem chartMax_measurable (c : BoundaryChart Ω q) (u : E (d + 1) → ℝ) :
    Measurable (chartMax c u) :=
  (((measurable_gradientMaximal u).comp (chartGraph_embedding c).measurable).ennreal_toReal).indicator
    Metric.isOpen_ball.measurableSet

private theorem chartMax_memLp (c : BoundaryChart Ω q) {u : E (d + 1) → ℝ} {p : ℝ}
    (hg : MemLp (gradientMaximal Ω u ∘ chartGraph c) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius))) :
    MemLp (chartMax c u) (ENNReal.ofReal p) volume := by
  apply (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr
  apply hg.mono'_enorm
    ((((measurable_gradientMaximal u).comp (chartGraph_embedding c).measurable).ennreal_toReal).aestronglyMeasurable)
  filter_upwards with z
  change ‖(gradientMaximal Ω u (chartGraph c z)).toReal‖ₑ ≤ _
  rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private theorem chartMax_integrable (c : BoundaryChart Ω q) {u : E (d + 1) → ℝ} {p : ℝ}
    (hp : 1 ≤ p)
    (hg : MemLp (gradientMaximal Ω u ∘ chartGraph c) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius))) :
    Integrable (chartMax c u) := by
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
  have h : MemLp (fun z => (gradientMaximal Ω u (chartGraph c z)).toReal) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius)) :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mp (chartMax_memLp c hg)
  letI : IsFiniteMeasure ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact h.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)

private theorem volume_real_ball (z : E d) {t : ℝ} (ht : 0 < t) :
    (volume : Measure (E d)).real (Metric.ball z t) =
      t ^ d * (volume : Measure (E d)).real (Metric.ball 0 1) := by
  simp [measureReal_def, Measure.addHaar_ball_of_pos (volume : Measure (E d)) z ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]

private theorem volume_real_ball_pos (z : E d) {t : ℝ} (ht : 0 < t) :
    0 < (volume : Measure (E d)).real (Metric.ball z t) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume z ht).ne'
    measure_ball_lt_top.ne

private theorem vertical_average_bound (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hg : MemLp (gradientMaximal Ω u ∘ chartGraph c) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius)))
    {r : ℝ} (hr : r < c.radius) :
    ∃ ε > 0, ∃ a > 0, ∀ z ∈ Metric.ball (0 : E d) r, ∀ t ∈ Ioo (0 : ℝ) ε,
      let x := chartPoint c z (c.graph z + t)
      x ∈ Ω ∧ a * t ≤ Metric.infDist x (frontier Ω) ∧
        Metric.infDist x (frontier Ω) ≤ t ∧
        ∀ (w : E d) (R : ℝ), Metric.ball z (2 * t) ⊆ Metric.ball w R →
          (a * t) ^ d * (volume : Measure (E d)).real (Metric.ball 0 1) *
          ‖gradient u x‖ ≤ ∫ v in Metric.ball w R, chartMax c u v := by
  obtain ⟨ε, hε, a, ha, hcap⟩ := vertical_cap c hΩ hr
  have hsmall : 0 < (c.radius - r) / 2 := by linarith
  refine ⟨min ε ((c.radius - r) / 2), lt_min hε hsmall, a, ha, ?_⟩
  intro z hz t ht x
  have htε : t ∈ Ioo (0 : ℝ) ε := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hx, hlow, hhigh, y, hsub, hR⟩ := hcap z hz t htε
  refine ⟨hx, hlow, hhigh, fun w R hball => ?_⟩
  let B := Metric.ball y (a * t)
  let D := Metric.ball (0 : E d) c.radius
  have hBD : B ⊆ D := by
    intro v hv
    have hvz := Metric.mem_ball.mp (hsub hv)
    have hz₀ := Metric.mem_ball.mp hz
    have ht' := ht.2.trans_le (min_le_right _ _)
    exact Metric.mem_ball.mpr (by linarith [dist_triangle v z (0 : E d)])
  have hfin : ∀ᵐ v ∂(volume : Measure (E d)).restrict D,
      (gradientMaximal Ω u (chartGraph c v)) ≠ ⊤ := by
    have hp₀ : 0 < p := zero_lt_one.trans_le hp
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_ne_zero_iff.mpr hp₀ : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top hg.2
    simp only [enorm_eq_self, ENNReal.toReal_ofReal hp₀.le] at h
    have hm := (measurable_gradientMaximal (Ω := Ω) u).comp (chartGraph_embedding c).measurable
    filter_upwards [ae_lt_top (hm.pow_const p) h.ne] with v hv
    intro hv'
    simp only [Function.comp_apply, hv', ENNReal.top_rpow_of_pos hp₀, lt_self_iff_false] at hv
  have hG := chartMax_integrable c hp hg
  have hle : ∫ _ in B, ‖gradient u x‖ ≤ ∫ v in B, chartMax c u v := by
    apply setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
      hG.integrableOn
    filter_upwards [(ae_mono (Measure.restrict_mono hBD le_rfl)) hfin,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv hB
    rw [chartMax, indicator_of_mem (hBD hB)]
    have h := le_iSup (fun X : approachRegion Ω (chartGraph c v) =>
      ENNReal.ofReal ‖gradient u (X : E (d + 1))‖) ⟨x, (hR v hB).2⟩
    simpa using ENNReal.toReal_mono hv h
  rw [← volume_real_ball y (mul_pos ha ht.1)]
  refine (le_of_eq ?_).trans (hle.trans (setIntegral_mono_set hG.integrableOn
    (ae_restrict_of_ae (ae_of_all _ (chartMax_nonneg c u))) (ae_of_all _ (hsub.trans hball))))
  rw [setIntegral_const, smul_eq_mul]

private theorem ballAverage_ae {G : E d → ℝ} (hG : Integrable G) :
    ∀ᵐ z ∂(volume : Measure (E d)),
      Tendsto (fun t : ℝ => ⨍ w in Metric.ball z t, G w) (𝓝[>] 0) (𝓝 (G z)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average
    (volume : Measure (E d)) hG.locallyIntegrable 1] with z hz
  have h := hz (fun _ : ℝ => z) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (le_of_lt (show (0 : ℝ) < t from ht)))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have he : (volume : Measure (E d)).restrict (Metric.closedBall z t) =
      volume.restrict (Metric.ball z t) := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set, Metric.closedBall_sdiff_ball, Measure.addHaar_sphere_of_ne_zero _ _ hp.ne',
      sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty, and_self]
  change (⨍ w in Metric.closedBall z t, G w) = _
  rw [he]

private theorem vertical_cone_bound (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hg : MemLp (gradientMaximal Ω u ∘ chartGraph c) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius)))
    {r : ℝ} (hr : r < c.radius) :
    ∃ ε > 0, (∀ z ∈ Metric.ball (0 : E d) r, ∀ t ∈ Ioo (0 : ℝ) ε,
      chartPoint c z (c.graph z + t) ∈ Ω) ∧
    ∀ᵐ z ∂(volume : Measure (E d)), ∀ A : ℝ, 0 ≤ A →
      ∃ η > 0, ∃ M > 0, ∀ w ∈ Metric.ball (0 : E d) r,
        ∀ t ∈ Ioo (0 : ℝ) η, dist w z ≤ A * t →
        ‖gradient u (chartPoint c w (c.graph w + t))‖ ≤ M := by
  obtain ⟨ε, hε, a, ha, hcap⟩ := vertical_average_bound c hΩ hp hg hr
  refine ⟨ε, hε, fun z hz t ht => (hcap z hz t ht).1, ?_⟩
  filter_upwards [ballAverage_ae (chartMax_integrable c hp hg)] with z hz
  intro A hA
  let C := A + 2
  have hC : 0 < C := by dsimp [C]; linarith
  let M := (C / a) ^ d * (chartMax c u z + 1)
  have hM : 0 < M := by
    dsimp [M]
    exact mul_pos (pow_pos (div_pos hC ha) _) (by linarith [chartMax_nonneg c u z])
  have havg : ∀ᶠ R : ℝ in 𝓝[>] 0, (⨍ w in Metric.ball z R, chartMax c u w) <
      chartMax c u z + 1 := hz.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδavg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp havg
  refine ⟨min ε (δ / C), lt_min hε (div_pos hδ hC), M, hM, ?_⟩
  intro w hw t ht hzdist
  have htε : t ∈ Ioo (0 : ℝ) ε := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hCt : 0 < C * t := mul_pos hC ht.1
  have htδ : C * t < δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (ht.2.trans_le (min_le_right _ _))
  have hs : Metric.ball w (2 * t) ⊆ Metric.ball z (C * t) := by
    intro x hx
    rw [Metric.mem_ball] at hx ⊢
    dsimp [C]
    linarith only [dist_triangle x w z, hx, hzdist]
  have hc := (hcap w hw t htε).2.2.2 z (C * t) hs
  have hav : (⨍ v in Metric.ball z (C * t), chartMax c u v) ≤ chartMax c u z + 1 :=
    le_of_lt (show (⨍ v in Metric.ball z (C * t), chartMax c u v) < _ from hδavg ⟨hCt, htδ⟩)
  have hvol := volume_real_ball_pos z hCt
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul] at hav
  have hh := (div_le_iff₀ hvol).mp hav
  rw [volume_real_ball z hCt] at hh
  have hunit := volume_real_ball_pos (0 : E d) zero_lt_one
  have hfactor := mul_pos (pow_pos (mul_pos ha ht.1) d) hunit
  apply le_of_mul_le_mul_left _ hfactor
  calc
    _ ≤ _ := hc
    _ ≤ _ := hh
    _ = _ := by
      dsimp [M]
      rw [div_pow, mul_pow, mul_pow]
      have han : a ^ d ≠ 0 := (pow_pos ha _).ne'
      field_simp

private theorem chartPoint_lineMap (c : BoundaryChart Ω q)
    (z w : E d) (s t a : ℝ) :
    chartPoint c (AffineMap.lineMap z w a) (AffineMap.lineMap s t a) =
      AffineMap.lineMap (chartPoint c z s) (chartPoint c w t) a := by
  simp only [AffineMap.lineMap_apply_module, chartPoint]
  have hh : withHeight ((1 - a) • z + a • w) ((1 - a) • s + a • t) =
      (1 - a) • withHeight z s + a • withHeight w t := by
    apply (WithLp.ofLp_injective 2)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change withHeight _ _ (Fin.last d) = (_ : E (d + 1)) (Fin.last d)
      simp only [withHeight_last, PiLp.add_apply, PiLp.smul_apply]
    · change withHeight _ _ j.castSucc = (_ : E (d + 1)) j.castSucc
      simp only [withHeight_castSucc, PiLp.add_apply, PiLp.smul_apply]
  rw [hh]
  simp only [map_add, map_smul, smul_add]
  rw [add_add_add_comm, ← add_smul, sub_add_cancel, one_smul]

private theorem chartLift_lineMap (c : BoundaryChart Ω q) (z : E d) (s t a : ℝ) :
    chartPoint c z (c.graph z + AffineMap.lineMap s t a) =
      AffineMap.lineMap (chartPoint c z (c.graph z + s)) (chartPoint c z (c.graph z + t)) a := by
  rw [← chartPoint_lineMap, AffineMap.lineMap_same_apply]
  congr 1
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
  ring

private theorem norm_fderiv_eq_gradient (u : E (d + 1) → ℝ) (x : E (d + 1)) :
    ‖fderiv ℝ u x‖ = ‖gradient u x‖ := by
  rw [← toDual_gradient, LinearIsometryEquiv.norm_map]

private theorem gradient_mvt (hΩ : IsOpen Ω) {u : E (d + 1) → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) {s : Set (E (d + 1))} (hs : Convex ℝ s)
    (hsub : s ⊆ Ω) {M : ℝ} (hM : ∀ x ∈ s, ‖gradient u x‖ ≤ M)
    {x y : E (d + 1)} (hx : x ∈ s) (hy : y ∈ s) :
    dist (u y) (u x) ≤ M * dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hu.differentiableOn (by norm_num) z (hsub hz)).differentiableAt (hΩ.mem_nhds (hsub hz)))
    (fun z hz => (norm_fderiv_eq_gradient u z).symm ▸ hM z hz) hs hx hy

private theorem exists_vertical_limit (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (z : E d)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (h : ∀ t ∈ Ioo (0 : ℝ) ε, chartPoint c z (c.graph z + t) ∈ Ω ∧
      ‖gradient u (chartPoint c z (c.graph z + t))‖ ≤ M) :
    ∃ v : ℝ, Tendsto (fun t => u (chartPoint c z (c.graph z + t))) (𝓝[>] 0) (𝓝 v) := by
  let x := fun t => chartPoint c z (c.graph z + t)
  have hseg {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) ε) (ht : t ∈ Ioo (0 : ℝ) ε)
      {y : E (d + 1)} (hy : y ∈ segment ℝ (x s) (x t)) :
      ∃ r ∈ Ioo (0 : ℝ) ε, y = x r := by
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    refine ⟨AffineMap.lineMap s t a, ?_, (chartLift_lineMap c z s t a).symm⟩
    exact (convex_Ioo (0 : ℝ) ε).segment_subset hs ht (lineMap_mem_segment ℝ s t ha)
  have hLip : LipschitzOnWith ⟨M, hM⟩ (u ∘ x) (Ioo 0 ε) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have hh := gradient_mvt hΩ hu (convex_segment (𝕜 := ℝ) (x t) (x s))
      (by intro y hy; obtain ⟨r, hr, rfl⟩ := hseg ht hs hy; exact (h r hr).1)
      (by intro y hy; obtain ⟨r, hr, rfl⟩ := hseg ht hs hy; exact (h r hr).2)
      (left_mem_segment ℝ (x t) (x s)) (right_mem_segment ℝ (x t) (x s))
    change dist (u (x s)) (u (x t)) ≤ M * dist s t
    simpa [x, chartPoint_dist_same] using hh
  obtain ⟨g, hg, he⟩ := hLip.extend_real
  refine ⟨g 0, (hg.continuous.continuousAt.continuousWithinAt (s := Ioi 0)).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  exact (he ht).symm

private theorem vertical_limit_is_wide (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    {r : ℝ} (hr : r < c.radius) {z : E d} (hz : z ∈ Metric.ball (0 : E d) r)
    {ε : ℝ} (hε : 0 < ε)
    (hΩ' : ∀ w ∈ Metric.ball (0 : E d) r, ∀ t ∈ Ioo (0 : ℝ) ε,
      chartPoint c w (c.graph w + t) ∈ Ω)
    (hG : ∀ A : ℝ, 0 ≤ A → ∃ η > 0, ∃ M > 0,
      ∀ w ∈ Metric.ball (0 : E d) r, ∀ t ∈ Ioo (0 : ℝ) η, dist w z ≤ A * t →
      ‖gradient u (chartPoint c w (c.graph w + t))‖ ≤ M)
    {v : ℝ} (hv : Tendsto (fun t => u (chartPoint c z (c.graph z + t))) (𝓝[>] 0) (𝓝 v)) :
    wideTrace Ω u (chartGraph c z) v := by
  intro A
  obtain ⟨K, hK⟩ := c.lipschitz
  let Q := chartGraph c z
  let F := 1 + (K : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  have hQ := chartGraph_mem_frontier c hΩ hK (Metric.ball_subset_ball hr.le hz)
  by_cases hA : 0 < A
  · obtain ⟨η, hη, M, hM, hbound⟩ := hG A hA.le
    let D := fun x : E (d + 1) => dist x Q
    let s := fun x => chartHeight c x + F * D x - c.graph z
    let Y := fun x => chartPoint c z (c.graph z + s x)
    let l := 𝓝[region Ω Q A] Q
    have hD : Tendsto D l (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp nhdsWithin_le_nhds
    have hcond : ∀ᶠ x in l, x ∈ region Ω Q A ∧ x ∈ chartCylinder c ∧
        chartBase c x ∈ Metric.ball (0 : E d) r ∧
        (F + F + K) * D x < min ε η := by
      have hC : chartCylinder c ∈ 𝓝 Q :=
        (isOpen_chartCylinder c).mem_nhds
          (chartGraph_mem_cylinder c (Metric.ball_subset_ball hr.le hz))
      have hb : chartBase c ⁻¹' Metric.ball (0 : E d) r ∈ 𝓝 Q := by
        apply ((chartBase_lipschitz c).continuous.isOpen_preimage _ Metric.isOpen_ball).mem_nhds
        simpa [Q] using hz
      have hDD : Tendsto (fun x => (F + F + K) * D x) l (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := F + F + (K : ℝ))).mul hD
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hC,
        mem_nhdsWithin_of_mem_nhds hb, hDD.eventually (gt_mem_nhds (lt_min hε hη))] with x hx hxC hxb hxs
      exact ⟨hx, hxC, hxb, hxs⟩
    have hpath : ∀ᶠ x in l, 0 < s x ∧
        dist (u x) (u (Y x)) ≤ M * (1 + F) * D x := by
      filter_upwards [hcond] with x hx
      rcases hx with ⟨hxR, hxC, hxB, hxsmall⟩
      let w := chartBase c x
      let H := chartHeight c x
      let g := chartGap c x
      have hg : 0 < g := (mem_domain_iff_gap_pos c hxC).mp hxR.1
      have hg' : g = H - c.graph w := rfl
      have hDz : dist w z ≤ D x := by
        simpa [D, Q, w] using (chartBase_lipschitz c).dist_le_mul x Q
      have hgD : g ≤ F * D x := by
        simpa [Q, D, g, F, Real.dist_eq, abs_of_pos hg, chartGap_graph] using
          (chartGap_lipschitz c hK).dist_le_mul x Q
      have hdg : D x ≤ A * g := by
        have hW := chartGraph_mem_frontier c hΩ hK (Metric.ball_subset_ball hr.le hxB)
        have hδ := Metric.infDist_le_dist_of_mem (x := x) hW
        have heq : dist x (chartGraph c w) = g := by
          calc
            _ = dist (chartPoint c w H) (chartPoint c w (c.graph w)) :=
              congrArg (fun X => dist X (chartGraph c w)) (chartPoint_base_height c x).symm
            _ = g := by rw [chartPoint_dist_same, Real.dist_eq, ← hg', abs_of_pos hg]
        rw [heq] at hδ
        exact le_of_lt (hxR.2.trans_le (mul_le_mul_of_nonneg_left hδ hA.le))
      have hseg : ∀ P ∈ segment ℝ x (Y x), P ∈ Ω ∧ ‖gradient u P‖ ≤ M ∧
          0 < chartGap c P := by
        intro P hP
        rw [segment_eq_image_lineMap] at hP
        obtain ⟨a, ha, rfl⟩ := hP
        have hXY : Y x = chartPoint c z (H + F * D x) := by
          dsimp [Y, s, H]
          congr 1
          ring
        have hX : x = chartPoint c w H := (chartPoint_base_height c x).symm
        let y := AffineMap.lineMap w z a
        let k := AffineMap.lineMap H (H + F * D x) a
        have hk : k = H + a * (F * D x) := by
          simp [k, AffineMap.lineMap_apply_module', smul_eq_mul]
          ring
        have he : AffineMap.lineMap x (Y x) a = chartPoint c y k := by
          rw [hXY]
          exact (congrArg (fun X => AffineMap.lineMap X (chartPoint c z (H + F * D x)) a) hX).trans
            (chartPoint_lineMap c w z H (H + F * D x) a).symm
        have hy : y ∈ Metric.ball (0 : E d) r :=
          (convex_ball (0 : E d) r).segment_subset hxB hz (lineMap_mem_segment ℝ w z ha)
        have hyw : dist y w = a * dist w z := by
          simp [y, AffineMap.lineMap_apply_module', dist_eq_norm, norm_smul,
            Real.norm_of_nonneg ha.1, norm_sub_rev]
        have hyz : dist y z ≤ dist w z := by
          have he' : y - z = (1 - a) • (w - z) := by
            rw [show y = _ from AffineMap.lineMap_apply_module w z a]
            module
          rw [dist_eq_norm, he', norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha.2), ← dist_eq_norm]
          nlinarith only [mul_nonneg ha.1 (dist_nonneg (x := w) (y := z))]
        have hyG := hK.dist_le_mul y w
        rw [hyw, Real.dist_eq, abs_le] at hyG
        let t := k - c.graph y
        have hD₀ : 0 ≤ D x := dist_nonneg
        have hF' : (K : ℝ) * dist w z ≤ F * D x := by
          calc
            _ ≤ (K : ℝ) * D x := mul_le_mul_of_nonneg_left hDz K.coe_nonneg
            _ ≤ _ := by dsimp [F]; nlinarith
        have hgt : g ≤ t := by
          dsimp only [t]
          rw [hk, hg']
          have hp := mul_le_mul_of_nonneg_left hF' ha.1
          linarith only [hyG.2, hp]
        have hKbound : a * ((K : ℝ) * dist w z) ≤ (K : ℝ) * D x :=
          (mul_le_mul_of_nonneg_right ha.2 (by positivity)).trans
            (by simpa using mul_le_mul_of_nonneg_left hDz K.coe_nonneg)
        have hFbound : a * (F * D x) ≤ F * D x := by
          simpa using mul_le_mul_of_nonneg_right ha.2 (mul_nonneg hF.le hD₀)
        have htupper : t ≤ (F + F + K) * D x := by
          dsimp only [t]
          rw [hk]
          linarith only [hgD, hg', hyG.1, hKbound, hFbound]
        have ht₀ : 0 < t := hg.trans_le hgt
        have htε : t ∈ Ioo (0 : ℝ) ε := ⟨ht₀, (htupper.trans_lt hxsmall).trans_le (min_le_left _ _)⟩
        have htη : t ∈ Ioo (0 : ℝ) η := ⟨ht₀, (htupper.trans_lt hxsmall).trans_le (min_le_right _ _)⟩
        have hyt : dist y z ≤ A * t :=
          (hyz.trans (hDz.trans hdg)).trans (mul_le_mul_of_nonneg_left hgt hA.le)
        have htEq : c.graph y + t = k := by dsimp [t]; ring
        rw [he, ← htEq, chartGap_point]
        exact ⟨hΩ' y hy t htε, hbound y hy t htη hyt, by linarith⟩
      have hxseg := left_mem_segment ℝ x (Y x)
      have hYseg := right_mem_segment ℝ x (Y x)
      have hs : 0 < s x := by
        simpa [Y] using (hseg (Y x) hYseg).2.2
      have hdist : dist x (Y x) ≤ (1 + F) * D x := by
        have he' : c.graph z + s x = H + F * D x := by dsimp [s, H]; ring
        have he'' := chartPoint_dist_le c w z H (H + F * D x)
        rw [chartPoint_base_height c x] at he''
        dsimp [Y]
        rw [he']
        have hzdist : dist H (H + F * D x) = F * D x := by
          rw [Real.dist_eq, show H - (H + F * D x) = -(F * D x) by ring,
            abs_neg, abs_of_nonneg (mul_nonneg hF.le dist_nonneg)]
        rw [hzdist] at he''
        linarith only [he'', hDz]
      refine ⟨hs, ?_⟩
      have hm := gradient_mvt hΩ hu (convex_segment (𝕜 := ℝ) x (Y x))
        (fun P hP => (hseg P hP).1) (fun P hP => (hseg P hP).2.1) hxseg hYseg
      rw [dist_comm (u (Y x)), dist_comm (Y x)] at hm
      exact hm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdist hM.le)
    have hist : Tendsto s l (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, hpath.mono fun x hx => hx.1⟩
      have hh : Tendsto (chartHeight c) l (𝓝 (c.graph z)) := by
        rw [← show chartHeight c Q = c.graph z by simp [Q, chartGraph]]
        exact ((chartHeight_lipschitz c).continuous.tendsto Q).mono_left nhdsWithin_le_nhds
      have hD' : Tendsto (fun x => F * D x) l (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := F)).mul hD
      simpa [s] using (hh.add hD').sub (tendsto_const_nhds (x := c.graph z))
    have hval : Tendsto (u ∘ Y) l (𝓝 v) := hv.comp hist
    apply hval.congr_dist
    refine squeeze_zero' (g := fun x => M * (1 + F) * D x)
      (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
    · exact hpath.mono fun x hx => by simpa [dist_comm] using hx.2
    · simpa using (tendsto_const_nhds (x := M * (1 + F))).mul hD
  · have hempty : region Ω Q A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_lt_of_ge (dist_nonneg (x := x) (y := Q)))
        (hx.2.trans_le (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hA) Metric.infDist_nonneg))
    change Tendsto u (𝓝[region Ω Q A] Q) (𝓝 v)
    rw [hempty, nhdsWithin_empty]
    exact tendsto_bot

private theorem integrable_shift_prod {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {G : E d → ℝ} (hG : Measurable G) (hi : Integrable G)
    {h : α → E d} (hh : Measurable h) :
    Integrable (fun xy : E d × α => G (xy.1 + h xy.2)) ((volume : Measure (E d)).prod ν) := by
  have hm : Measurable (fun xy : E d × α => G (xy.1 + h xy.2)) :=
    hG.comp (measurable_fst.add (hh.comp measurable_snd))
  apply (integrable_prod_iff' hm.aestronglyMeasurable).2
  constructor
  · filter_upwards with y
    exact (measurePreserving_add_right volume (h y)).integrable_comp hi.1 |>.mpr hi
  · simpa only [integral_add_right_eq_self (fun x => ‖G x‖)] using
      (integrable_const (μ := ν) (∫ x, ‖G x‖))

private theorem memLp_shift_average {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {G : E d → ℝ} (hG : Measurable G) (hnon : ∀ x, 0 ≤ G x)
    (hi : Integrable G) {p : ℝ} (hp : 1 ≤ p) (hpG : MemLp G (ENNReal.ofReal p) volume)
    {h : α → E d} (hh : Measurable h) :
    MemLp (fun x => ∫ y, G (x + h y) ∂ν) (ENNReal.ofReal p) (volume : Measure (E d)) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hpne := ENNReal.ofReal_ne_zero_iff.mpr hp₀
  have hGG := integrable_shift_prod ν hG hi hh
  have hmeas : AEStronglyMeasurable (fun x => ∫ y, G (x + h y) ∂ν)
      (volume : Measure (E d)) := hGG.integral_prod_left.1
  apply (integrable_norm_rpow_iff hmeas hpne ENNReal.ofReal_ne_top).mp
  have he : Integrable (fun x => G x ^ p) (volume : Measure (E d)) := by
    simpa only [ENNReal.toReal_ofReal hp₀.le, Real.norm_of_nonneg (hnon _)] using
      hpG.integrable_norm_rpow hpne ENNReal.ofReal_ne_top
  have hrpow : Measurable (fun x => G x ^ p) := hG.pow_const p
  have hGG' := integrable_shift_prod ν hrpow he hh
  refine hGG'.integral_prod_left.mono' ((hmeas.norm.aemeasurable.pow_const _).aestronglyMeasurable) ?_
  filter_upwards [hGG.prod_right_ae, hGG'.prod_right_ae] with x hx hx'
  have hnonavg : 0 ≤ ∫ y, G (x + h y) ∂ν := integral_nonneg fun y => hnon _
  simp only [ENNReal.toReal_ofReal hp₀.le, Real.norm_of_nonneg hnonavg,
    Real.norm_of_nonneg (Real.rpow_nonneg hnonavg _)]
  exact (convexOn_rpow hp).map_integral_le
    (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hp₀.le) isClosed_Ici
    (Eventually.of_forall fun _ => hnon _) hx hx'

private def unitBallProbability (d : ℕ) : Measure (E d) :=
  ((volume : Measure (E d)) (Metric.ball 0 1))⁻¹ • volume.restrict (Metric.ball 0 1)

private theorem unitBallProbability_isProbability (d : ℕ) :
    IsProbabilityMeasure (unitBallProbability d) := by
  rw [isProbabilityMeasure_iff, unitBallProbability, Measure.smul_apply,
    Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel]
  · exact (Metric.measure_ball_pos volume (0 : E d) zero_lt_one).ne'
  · exact measure_ball_lt_top.ne

private theorem shift_average_eq_ball (G : E d → ℝ) (z : E d) {t : ℝ} (ht : 0 < t) :
    (∫ y, G (z + t • y) ∂unitBallProbability d) = ⨍ w in Metric.ball z t, G w := by
  let B := Metric.ball (0 : E d) 1
  let μ : Measure (E d) := volume
  have hB : 0 < μ.real B := volume_real_ball_pos _ zero_lt_one
  have h : t • B = Metric.ball (0 : E d) t := by
    simpa [B, Real.norm_of_nonneg ht.le] using (smul_ball ht.ne' (0 : E d) (1 : ℝ))
  have hshift :
      (∫ x in Metric.ball (0 : E d) t, G (z + x) ∂μ) =
        ∫ x in Metric.ball z t, G x ∂μ := by
    have he : (fun x : E d => z + x) ⁻¹' Metric.ball z t = Metric.ball 0 t := by
      ext x
      simp only [mem_preimage, Metric.mem_ball, dist_zero_right, dist_eq_norm,
        add_sub_cancel_left, sub_zero]
    rw [← he, (measurePreserving_add_left μ z).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft z).measurableEmbedding]
  change (∫ y, G (z + t • y) ∂(μ B)⁻¹ • μ.restrict B) = _
  rw [integral_smul_measure, ENNReal.toReal_inv,
    μ.setIntegral_comp_smul (fun x => G (z + x)) B ht.ne', h, hshift,
    setAverage_eq, volume_real_ball z ht]
  have ht' : 0 < t ^ d := pow_pos ht _
  simp [← measureReal_def, B, μ, finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.mpr ht'.le),
    smul_eq_mul, mul_inv, mul_assoc, mul_left_comm]

private theorem centered_average_bound (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hg : MemLp (gradientMaximal Ω u ∘ chartGraph c) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius)))
    {r : ℝ} (hr : r < c.radius) :
    ∃ ε > 0, ∃ C > 0, ∀ z ∈ Metric.ball (0 : E d) r, ∀ t ∈ Ioo (0 : ℝ) ε,
      let x := chartPoint c z (c.graph z + t)
      x ∈ Ω ∧ ‖gradient u x‖ ≤ C * ∫ y, chartMax c u (z + (2 * t) • y) ∂unitBallProbability d := by
  obtain ⟨ε, hε, a, ha, hcap⟩ := vertical_average_bound c hΩ hp hg hr
  refine ⟨ε, hε, (2 / a) ^ d, pow_pos (div_pos (by norm_num) ha) _, ?_⟩
  intro z hz t ht x
  refine ⟨(hcap z hz t ht).1, ?_⟩
  have hT : 0 < 2 * t := mul_pos (by norm_num) ht.1
  have hV := volume_real_ball_pos (0 : E d) zero_lt_one
  have hfactor := mul_pos (pow_pos (mul_pos ha ht.1) d) hV
  rw [shift_average_eq_ball _ _ hT]
  apply le_of_mul_le_mul_left _ hfactor
  refine ((hcap z hz t ht).2.2.2 z (2 * t) (Subset.rfl)).trans_eq ?_
  rw [setAverage_eq, smul_eq_mul, volume_real_ball z hT, div_pow, mul_pow, mul_pow]
  have han : a ^ d ≠ 0 := (pow_pos ha _).ne'
  have htn : t ^ d ≠ 0 := (pow_pos ht.1 _).ne'
  have h2n : (2 : ℝ) ^ d ≠ 0 := (pow_pos (by norm_num) _).ne'
  field_simp

private theorem time_integral_shift {G : E d → ℝ} (hG : Measurable G)
    (hpos : ∀ x, 0 ≤ G x) (hi : Integrable G) {p T : ℝ} (hp : 1 ≤ p)
    (hpG : MemLp G (ENNReal.ofReal p) volume) (hT : 0 < T) :
    let U := fun z : E d => ∫ t in Ioo 0 T, ∫ y, G (z + (2 * t) • y) ∂unitBallProbability d
    MemLp U (ENNReal.ofReal p) volume ∧
      ∀ᵐ z : E d ∂volume, IntegrableOn
        (fun t : ℝ => ∫ y, G (z + (2 * t) • y) ∂unitBallProbability d) (Ioo 0 T) := by
  let τ : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)
  letI : IsProbabilityMeasure τ := by
    rw [isProbabilityMeasure_iff]
    simp only [τ, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hT) ENNReal.ofReal_ne_top
  letI := unitBallProbability_isProbability d
  let ν := τ.prod (unitBallProbability d)
  have hshift : Measurable (fun ty : ℝ × E d => (2 * ty.1) • ty.2) :=
    (measurable_const.mul measurable_fst).smul measurable_snd
  have hF := integrable_shift_prod ν hG hi hshift
  have hM := memLp_shift_average ν hG hpos hi hp hpG hshift
  have hgood : ∀ᵐ z : E d ∂volume,
      IntegrableOn (fun t : ℝ => ∫ y, G (z + (2 * t) • y) ∂unitBallProbability d) (Ioo 0 T) ∧
      (∫ t in Ioo 0 T, ∫ y, G (z + (2 * t) • y) ∂unitBallProbability d) =
        T * ∫ ty, G (z + (2 * ty.1) • ty.2) ∂ν := by
    filter_upwards [hF.prod_right_ae] with z hz
    have hInt := hz.integral_prod_left
    change Integrable _ ((ENNReal.ofReal T)⁻¹ • volume.restrict (Ioo 0 T)) at hInt
    refine ⟨(integrable_smul_measure (by simp) (by simpa using hT)).mp hInt, ?_⟩
    rw [show ν = τ.prod (unitBallProbability d) from rfl, integral_prod _ hz]
    change _ = T * ∫ t, (∫ y, G (z + (2 * t) • y) ∂unitBallProbability d) ∂τ
    dsimp only [τ]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  exact ⟨(hM.const_mul T).ae_eq (hgood.mono fun _ hz => hz.2.symm), hgood.mono fun _ hz => hz.1⟩

private theorem vertical_FTC_bound (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (z : E d)
    {ε T t : ℝ} (ht : 0 < t) (htT : t ≤ T) (hT : T < ε)
    (hin : ∀ s ∈ Ioo 0 ε, chartPoint c z (c.graph z + s) ∈ Ω)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Ioo 0 T)) (hFn : ∀ s, 0 ≤ F s)
    (hbound : ∀ s ∈ Ioo 0 ε, ‖gradient u (chartPoint c z (c.graph z + s))‖ ≤ F s) :
    ‖u (chartPoint c z (c.graph z + t)) - u (chartPoint c z (c.graph z + T))‖ ≤
      ∫ s in Ioo 0 T, F s := by
  let x := fun s => chartPoint c z (c.graph z + s)
  let V := x 1 - x 0
  have hV : ‖V‖ = 1 := by
    rw [← dist_eq_norm, chartPoint_dist_same]
    simp [Real.dist_eq]
  have he (s : ℝ) : x s = s • V + x 0 := by
    simpa [x, V, AffineMap.lineMap_apply] using chartLift_lineMap c z 0 1 s
  have hdx (s : ℝ) : HasDerivAt x V s := by
    rw [show x = (fun r => r • V + x 0) from funext he]
    simpa using (((hasDerivAt_id s).smul_const V).add_const (x 0))
  let D := fun s => fderiv ℝ u (x s) V
  have hc : ContinuousOn D (Ioo 0 ε) :=
    ((hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp
      (fun s hs => (hdx s).continuousAt.continuousWithinAt) hin).clm_apply continuousOn_const
  have hs : uIcc t T ⊆ Ioo 0 ε := by
    rw [uIcc_of_le htT]
    exact fun s hs => ⟨ht.trans_le hs.1, hs.2.trans_lt hT⟩
  have hiD := (hc.mono hs).intervalIntegrable (μ := volume)
  have hFTC : (∫ s in t..T, D s) = u (x T) - u (x t) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hiD
    intro s hmem
    exact (((hu.differentiableOn (by norm_num)) (x s) (hin s (hs hmem))).differentiableAt
      (hΩ.mem_nhds (hin s (hs hmem)))).hasFDerivAt.comp_hasDerivAt s (hdx s)
  change ‖u (x t) - u (x T)‖ ≤ _
  rw [norm_sub_rev, ← hFTC]
  refine (intervalIntegral.norm_integral_le_integral_norm htT).trans ?_
  rw [intervalIntegral.integral_of_le htT, integral_Ioc_eq_integral_Ioo]
  have htT' : Ioo t T ⊆ Ioo 0 T := fun s hs => ⟨ht.trans hs.1, hs.2⟩
  refine (setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioo_of_le htT).mp hiD.norm) (hF.mono_set htT')
    measurableSet_Ioo ?_).trans (setIntegral_mono_set hF
      (ae_restrict_of_ae (ae_of_all _ hFn)) (ae_of_all _ htT'))
  intro s hmem
  have hs' : s ∈ Ioo 0 ε := ⟨ht.trans hmem.1, hmem.2.trans hT⟩
  calc
    ‖D s‖ ≤ ‖fderiv ℝ u (x s)‖ * ‖V‖ := (fderiv ℝ u (x s)).le_opNorm V
    _ = ‖gradient u (x s)‖ := by rw [norm_fderiv_eq_gradient, hV, mul_one]
    _ ≤ F s := hbound s hs'

private theorem chart_approximation_dominated (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {p : ℝ} (hp : 1 ≤ p)
    (hg : MemLp (gradientMaximal Ω u ∘ chartGraph c) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius)))
    {r : ℝ} (hr : 0 < r) (hr' : r < c.radius) {w : E d → ℝ}
    (hw : ∀ᵐ z ∂(volume : Measure (E d)).restrict (Metric.ball 0 r),
      Tendsto (fun t => u (chartPoint c z (c.graph z + t))) (𝓝[>] 0) (𝓝 (w z))) :
    let μ := (volume : Measure (E d)).restrict (Metric.ball 0 r)
    ∃ T > 0, ∃ C > 0, ∃ H : E d → ℝ, MemLp H (ENNReal.ofReal p) μ ∧
      MemLp w (ENNReal.ofReal p) μ ∧
      (∀ z ∈ Metric.ball (0 : E d) ((r + c.radius) / 2), ∀ t ∈ Ioc (0 : ℝ) T,
        let x := chartPoint c z (c.graph z + t)
        x ∈ Ω ∧ ‖gradient u x‖ ≤ C * ∫ y, chartMax c u (z + (2 * t) • y) ∂unitBallProbability d) ∧
      ∀ᵐ z ∂μ, ∀ t ∈ Ioc (0 : ℝ) T, ‖u (chartPoint c z (c.graph z + t))‖ ≤ H z := by
  let B := Metric.ball (0 : E d) r
  let μ := (volume : Measure (E d)).restrict B
  let r' := (r + c.radius) / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'c : r' < c.radius := by dsimp [r']; linarith
  obtain ⟨ε, hε, C, hC, hcap⟩ := centered_average_bound c hΩ hp hg hr'c
  let T := ε / 2
  have hT : 0 < T := half_pos hε
  have hTε : T < ε := half_lt_self hε
  let F := fun t : ℝ => fun z : E d => u (chartPoint c z (c.graph z + t))
  let A := fun z : E d => fun t : ℝ => ∫ y, chartMax c u (z + (2 * t) • y) ∂unitBallProbability d
  let U := fun z => ∫ t in Ioo 0 T, A z t
  have hA : ∀ z t, 0 ≤ A z t := fun z t => integral_nonneg fun y => chartMax_nonneg c u _
  have hU : MemLp U (ENNReal.ofReal p) volume ∧ ∀ᵐ z : E d ∂volume,
      IntegrableOn (A z) (Ioo 0 T) :=
    time_integral_shift (chartMax_measurable c u) (chartMax_nonneg c u)
      (chartMax_integrable c hp hg) hp (chartMax_memLp c hg) hT
  obtain ⟨K, hK⟩ := c.lipschitz
  have hcont (t : ℝ) (ht : t ∈ Ioo 0 ε) : ContinuousOn (F t) (Metric.closedBall 0 r) := by
    apply hu.continuousOn.comp ((chartPoint_continuous c).comp
      (continuous_id.prodMk (hK.continuous.add continuous_const))).continuousOn
    intro z hz
    exact (hcap z (Metric.closedBall_subset_ball hrr' hz) t ht).1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E d) r).bddAbove_image
    (hcont T ⟨hT, hTε⟩).norm
  let H := fun z => M + C * U z
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hH : MemLp H (ENNReal.ofReal p) μ :=
    (memLp_const M).add ((hU.1.restrict B).const_mul C)
  have hdom : ∀ᵐ z ∂μ, ∀ t ∈ Ioc (0 : ℝ) T, ‖F t z‖ ≤ H z := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (E d))) (s := B) Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (s := B) hU.2] with z hz hi t ht
    have hz' := Metric.ball_subset_ball hrr'.le hz
    have hh := vertical_FTC_bound c hΩ hu z ht.1 ht.2 hTε
      (fun s hs => (hcap z hz' s hs).1) (hi.const_mul C)
      (fun s => mul_nonneg hC.le (hA z s)) (fun s hs => (hcap z hz' s hs).2)
    change ‖F t z - F T z‖ ≤ _ at hh
    rw [integral_const_mul] at hh
    have hm := hM (mem_image_of_mem (fun z => ‖F T z‖)
      ((Metric.ball_subset_closedBall : B ⊆ Metric.closedBall 0 r) hz))
    calc
      ‖F t z‖ = ‖F t z - F T z + F T z‖ := by rw [sub_add_cancel]
      _ ≤ ‖F t z - F T z‖ + ‖F T z‖ := norm_add_le _ _
      _ ≤ H z := by rw [add_comm]; exact add_le_add hm hh
  let t := fun n : ℕ => T * (1 / ((n : ℝ) + 1))
  have ht (n : ℕ) : t n ∈ Ioc (0 : ℝ) T := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [t]
    exact ⟨by positivity, mul_le_of_le_one_right hT.le
      ((div_le_one (by positivity)).mpr (by linarith))⟩
  have hlim : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (ht n).1⟩
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  have hae : ∀ᵐ z ∂μ, Tendsto (fun n => F (t n) z) atTop (𝓝 (w z)) :=
    hw.mono fun _ hz => hz.comp hlim
  have hm : AEStronglyMeasurable w μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n =>
      ContinuousOn.aestronglyMeasurable
        ((hcont (t n) ⟨(ht n).1, (ht n).2.trans_lt hTε⟩).mono Metric.ball_subset_closedBall)
        Metric.isOpen_ball.measurableSet) hae
  have hpw : MemLp w (ENNReal.ofReal p) μ := hH.mono' hm (by
    filter_upwards [hae, hdom] with z hlim' hdom'
    exact le_of_tendsto' hlim'.norm fun n => hdom' (t n) (ht n))
  exact ⟨T, hT, C, hC, H, hH, hpw, fun z hz s hs =>
    hcap z hz s ⟨hs.1, hs.2.trans_lt hTε⟩, hdom⟩

private theorem shift_average_pairing_tendsto {G : E d → ℝ} (hG : Measurable G)
    (hi : Integrable G) {ψ : E d → ℝ} (hψ : Continuous ψ)
    {M : ℝ} (hMb : ∀ z, ‖ψ z‖ ≤ M)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n =>
      ∫ z, (∫ y, G (z + (2 * t n) • y) ∂unitBallProbability d) * ψ z)
      atTop (𝓝 (∫ z, G z * ψ z)) := by
  let ν := unitBallProbability d
  let : IsProbabilityMeasure ν := unitBallProbability_isProbability d
  let μ : Measure (E d) := volume
  let S := fun n (y : E d) => (2 * t n) • y
  let F := fun n (zy : E d × E d) => G (zy.1 + S n zy.2) * ψ zy.1
  let H := fun n (zy : E d × E d) => G zy.1 * ψ (zy.1 - S n zy.2)
  have hm (n : ℕ) : Measurable (S n) := (continuous_id.const_smul (2 * t n)).measurable
  have iF (n : ℕ) : Integrable (F n) (μ.prod ν) := by
    have hi' := integrable_shift_prod ν hG hi (hm n)
    apply (hi'.norm.const_mul M).mono'
    · exact ((hG.comp (measurable_fst.add ((hm n).comp measurable_snd))).mul
        (hψ.measurable.comp measurable_fst)).aestronglyMeasurable
    · exact ae_of_all _ (fun zy => by
        dsimp [F]
        rw [abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hMb zy.1) (abs_nonneg _))
  have hbound : Integrable (fun zy : E d × E d => ‖G zy.1‖ * M) (μ.prod ν) :=
    hi.norm.mul_prod (integrable_const M)
  have hmH (n : ℕ) : AEStronglyMeasurable (H n) (μ.prod ν) :=
    ((hG.comp measurable_fst).mul
      (hψ.measurable.comp (measurable_fst.sub ((hm n).comp measurable_snd)))).aestronglyMeasurable
  have hbH (n : ℕ) : ∀ᵐ zy ∂(μ.prod ν), ‖H n zy‖ ≤ ‖G zy.1‖ * M :=
    ae_of_all _ fun zy => by
      dsimp [H]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hMb _) (abs_nonneg _)
  have iH (n : ℕ) := hbound.mono' (hmH n) (hbH n)
  have he (n : ℕ) : (∫ z, (∫ y, G (z + S n y) ∂ν) * ψ z ∂μ) =
      (∫ zy, H n zy ∂(μ.prod ν)) := by
    calc
      _ = ∫ zy, F n zy ∂(μ.prod ν) := by
        rw [integral_prod _ (iF n)]
        exact integral_congr_ae (ae_of_all _ fun z => by
          simp only [F, integral_mul_const])
      _ = _ := by
        rw [integral_prod_symm _ (iF n), integral_prod_symm _ (iH n)]
        apply integral_congr_ae
        filter_upwards with y
        calc
          (∫ z, F n (z,y) ∂μ) = ∫ z, H n (z + S n y,y) ∂μ := by
            apply integral_congr_ae
            exact ae_of_all _ fun z => by simp [F, H]
          _ = _ := integral_add_right_eq_self (fun z => H n (z,y)) _
  have hf : ∀ᵐ zy ∂(μ.prod ν), Tendsto (fun n => H n zy) atTop (𝓝 (G zy.1 * ψ zy.1)) := by
    filter_upwards with zy
    have hs : Tendsto (fun n => S n zy.2) atTop (𝓝 (0 : E d)) := by
      simpa [S] using ((ht.const_mul 2).smul_const zy.2)
    simpa [H] using (hψ.continuousAt.tendsto.comp (hs.const_sub zy.1)).const_mul (G zy.1)
  have hlim := tendsto_integral_of_dominated_convergence _ hmH hbound hbH hf
  have hnorm : (∫ zy : E d × E d, G zy.1 * ψ zy.1 ∂(μ.prod ν)) =
      ∫ z, G z * ψ z ∂μ := by
    have hp : Integrable (fun z => G z * ψ z) μ := by
      apply (hi.norm.const_mul M).mono' (hG.mul hψ.measurable).aestronglyMeasurable
      exact ae_of_all _ fun z => by
        change ‖G z * ψ z‖ ≤ M * ‖G z‖
        rw [norm_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hMb _) (norm_nonneg _)
    have hp' : Integrable (fun zy : E d × E d => G zy.1 * ψ zy.1) (μ.prod ν) := by
      simpa only [mul_one] using hp.mul_prod (integrable_const (μ := ν) (1 : ℝ))
    rw [integral_prod _ hp']
    simp
  rw [hnorm] at hlim
  exact hlim.congr (fun n => (he n).symm)

private theorem shifted_chart_extension (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {K : ℝ≥0} (hK : LipschitzWith K c.graph) {r t : ℝ}
    (hin : ∀ z ∈ Metric.closedBall (0 : E d) r, chartPoint c z (c.graph z + t) ∈ Ω) :
    ∃ U : E d → ℝ, (∃ M : ℝ≥0, LipschitzWith M U) ∧
      EqOn U (fun z => u (chartPoint c z (c.graph z + t))) (Metric.closedBall 0 r) ∧
      ∀ᵐ z ∂((volume : Measure (E d)).restrict (Metric.ball 0 r)),
        ‖fderiv ℝ U z‖ ≤ (1 + K : ℝ≥0) * ‖gradient u (chartPoint c z (c.graph z + t))‖ := by
  let S := Metric.closedBall (0 : E d) r
  let X := fun z => chartPoint c z (c.graph z + t)
  have hX : LipschitzWith (1 + K) X := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    have h := hK.dist_le_mul z w
    simp only [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    refine (chartPoint_dist_le c z w (c.graph z + t) (c.graph w + t)).trans ?_
    simpa only [dist_add_right] using add_le_add_right h (dist z w)
  have hloc : LocallyLipschitzOn S (u ∘ X) := by
    intro z hz
    obtain ⟨M, D, hD, huD⟩ :=
      ((hu (X z) (hin z hz)).contDiffAt (hΩ.mem_nhds (hin z hz))).exists_lipschitzOnWith
    refine ⟨M * (1 + K), X ⁻¹' D, ?_, huD.comp hX.lipschitzOnWith (mapsTo_preimage X D)⟩
    exact mem_nhdsWithin_of_mem_nhds (hX.continuous.continuousAt.preimage_mem_nhds hD)
  obtain ⟨M, hM⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 r)
  obtain ⟨U, hU, he⟩ := hM.extend_real
  refine ⟨U, ⟨M, hU⟩, he.symm, ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (E d)))
      (s := Metric.ball 0 r) Metric.isOpen_ball.measurableSet,
    ae_restrict_of_ae (s := Metric.ball 0 r) (hX.ae_differentiableAt (μ := volume))] with z hz hzX
  have hzS : z ∈ S := Metric.ball_subset_closedBall hz
  have huX := ((hu.differentiableOn (by norm_num) (X z) (hin z hzS)).differentiableAt
    (hΩ.mem_nhds (hin z hzS))).hasFDerivAt
  have he' : U =ᶠ[𝓝 z] u ∘ X := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact (he (Metric.ball_subset_closedBall hy)).symm
  rw [((huX.comp z hzX.hasFDerivAt).congr_of_eventuallyEq he').fderiv]
  calc
    _ ≤ ‖fderiv ℝ u (X z)‖ * ‖fderiv ℝ X z‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ u (X z)‖ * ((1 + K : ℝ≥0) : ℝ) :=
      mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hX) (norm_nonneg _)
    _ = _ := by rw [norm_fderiv_eq_gradient, mul_comm]

private theorem shifted_pairing_bound {r : ℝ} {F U A φ : E d → ℝ} {v : E d}
    {M : ℝ≥0} (hU : LipschitzWith M U) (he : EqOn U F (Metric.closedBall 0 r))
    (hA : Integrable (fun z => A z * ‖φ z‖) (volume.restrict (Metric.ball 0 r)))
    (hder : ∀ᵐ z ∂(volume.restrict (Metric.ball 0 r)), ‖fderiv ℝ U z‖ ≤ A z)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hb : tsupport φ ⊆ Metric.ball 0 r) :
    ‖∫ z in Metric.ball 0 r, F z * fderiv ℝ φ z v‖ ≤
      ‖v‖ * ∫ z in Metric.ball 0 r, A z * ‖φ z‖ := by
  let B := Metric.ball (0 : E d) r
  let μ := (volume : Measure (E d)).restrict B
  let D := fun z => fderiv ℝ φ z v
  obtain ⟨N, hN⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  have eqU : (∫ z, F z * D z ∂μ) = ∫ z, U z * D z ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (E d))) Metric.isOpen_ball.measurableSet]
      with z hz
    rw [he (Metric.ball_subset_closedBall hz)]
  have eqD : (∫ z, U z * D z ∂μ) = ∫ z, U z * D z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hz' : z ∉ tsupport φ := fun hz' => hz (hb hz')
    simp [D, fderiv_of_notMem_tsupport ℝ hz']
  have eqL : (∫ z, lineDeriv ℝ U z v * φ z ∂μ) = ∫ z, lineDeriv ℝ U z v * φ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hz' : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun hz' => hz (hb hz'))
    simp [hz']
  have hIBP := hU.integral_lineDeriv_mul_eq (μ := volume) hN hc v
  have hdφ (z : E d) : lineDeriv ℝ φ z (-v) = -D z := by
    rw [(hφ.differentiable (by simp) z).lineDeriv_eq_fderiv, map_neg]
  simp only [hdφ, mul_neg, integral_neg, mul_comm _ (U _)] at hIBP
  change ‖∫ z, F z * D z ∂μ‖ ≤ _
  rw [eqU, eqD, ← norm_neg (∫ z, U z * D z), ← hIBP, ← eqL, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hA.const_mul ‖v‖)
  filter_upwards [ae_restrict_of_ae (s := B) (hU.ae_differentiableAt (μ := volume)), hder]
    with z hz hdz
  rw [norm_mul, hz.lineDeriv_eq_fderiv]
  calc
    _ ≤ (‖fderiv ℝ U z‖ * ‖v‖) * ‖φ z‖ :=
      mul_le_mul_of_nonneg_right ((fderiv ℝ U z).le_opNorm v) (norm_nonneg _)
    _ ≤ (A z * ‖v‖) * ‖φ z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdz (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

private theorem chart_trace_pairing_bound (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {p : ℝ} (hp : 1 ≤ p)
    (hg : MemLp (gradientMaximal Ω u ∘ chartGraph c) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius)))
    {r : ℝ} (hr : 0 < r) (hr' : r < c.radius) {w : E d → ℝ}
    (hw : ∀ᵐ z ∂(volume : Measure (E d)).restrict (Metric.ball 0 r),
      Tendsto (fun t => u (chartPoint c z (c.graph z + t))) (𝓝[>] 0) (𝓝 (w z))) :
    let B := Metric.ball (0 : E d) r
    MemLp w (ENNReal.ofReal p) (volume.restrict B) ∧
      ∃ C ≥ (0 : ℝ), ∀ (v : E d) (φ : E d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ B →
        ‖∫ z in B, w z * fderiv ℝ φ z v‖ ≤ C * ‖v‖ * ∫ z in B, chartMax c u z * ‖φ z‖ := by
  let B := Metric.ball (0 : E d) r
  let μ := (volume : Measure (E d)).restrict B
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨T, hT, C, hC, H, hH, hpw, hcap, hdom⟩ := chart_approximation_dominated c hΩ hu hp hg hr hr' hw
  obtain ⟨K, hK⟩ := c.lipschitz
  let L := ((1 + K : ℝ≥0) : ℝ) * C
  have hL : 0 ≤ L := mul_nonneg (NNReal.coe_nonneg _) hC.le
  refine ⟨hpw, L, hL, ?_⟩
  intro v φ hφ hc hB
  let t := fun n : ℕ => T * (1 / ((n : ℝ) + 1))
  have ht (n : ℕ) : t n ∈ Ioc (0 : ℝ) T := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [t]
    exact ⟨by positivity, mul_le_of_le_one_right hT.le
      ((div_le_one (by positivity)).mpr (by linarith))⟩
  have hlim : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  have hlim' : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => (ht n).1⟩
  let X := fun t (z : E d) => chartPoint c z (c.graph z + t)
  let F := fun n z => u (X (t n) z)
  let D := fun z => fderiv ℝ φ z v
  let G := chartMax c u
  let ν := unitBallProbability d
  let : IsProbabilityMeasure ν := unitBallProbability_isProbability d
  let A := fun n (z : E d) => ∫ y, G (z + (2 * t n) • y) ∂ν
  have hx : ∀ n (z : E d), z ∈ Metric.closedBall 0 r → X (t n) z ∈ Ω := by
    intro n z hz
    have hrr' : r < (r + c.radius) / 2 := by linarith
    exact (hcap z (Metric.closedBall_subset_ball hrr' hz) (t n) (ht n)).1
  have hDX : Continuous D :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨N, hN⟩ := (hc.fderiv_apply ℝ v).exists_bound_of_continuous hDX
  have hIntH : Integrable H μ := hH.integrable (by simpa using hp)
  have hcont (n : ℕ) : ContinuousOn (F n) B :=
    hu.continuousOn.comp ((chartPoint_continuous c).comp
      (continuous_id.prodMk (hK.continuous.add continuous_const))).continuousOn
      (fun z hz => hx n z (Metric.ball_subset_closedBall hz))
  have hLeft : Tendsto (fun n => ∫ z, F n z * D z ∂μ) atTop
      (𝓝 (∫ z, w z * D z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => H z * N)
    · exact fun n => ((hcont n).aestronglyMeasurable Metric.isOpen_ball.measurableSet).mul
        hDX.aestronglyMeasurable
    · exact hIntH.mul_const N
    · intro n
      filter_upwards [hdom] with z hz
      rw [norm_mul]
      exact mul_le_mul (hz (t n) (ht n)) (hN z) (norm_nonneg _) ((norm_nonneg _).trans (hz (t n) (ht n)))
    · filter_upwards [hw] with z hz
      exact (hz.comp hlim').mul tendsto_const_nhds
  obtain ⟨P, hP⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hRight : Tendsto (fun n => ∫ z, A n z * ‖φ z‖ ∂μ) atTop
      (𝓝 (∫ z, G z * ‖φ z‖ ∂μ)) := by
    have e (J : E d → ℝ) : (∫ z, J z * ‖φ z‖ ∂μ) = ∫ z, J z * ‖φ z‖ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun hz' => hz (hB hz'))
      simp [hzero]
    simp only [e]
    exact shift_average_pairing_tendsto (chartMax_measurable c u) (chartMax_integrable c hp hg)
      hφ.continuous.norm (fun z => by simpa using hP z) hlim
  apply le_of_tendsto_of_tendsto' hLeft.norm (hRight.const_mul (L * ‖v‖))
  intro n
  obtain ⟨U, ⟨M, hU⟩, he, hder⟩ := shifted_chart_extension c hΩ hu hK (hx n)
  have hA : Integrable (A n) (volume : Measure (E d)) :=
    (integrable_shift_prod ν (chartMax_measurable c u) (chartMax_integrable c hp hg)
      (continuous_id.const_smul (2 * t n)).measurable).integral_prod_left
  have hAp : Integrable (fun z => (L * A n z) * ‖φ z‖) μ := by
    refine (((hA.restrict (s := B)).norm.const_mul L).mul_const P).mono' ?_ ?_
    · exact ((hA.restrict (s := B)).aestronglyMeasurable.const_mul L).mul
        hφ.continuous.norm.aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hL, norm_norm]
      exact mul_le_mul_of_nonneg_left (hP z) (mul_nonneg hL (norm_nonneg _))
  have hb : ∀ᵐ z ∂μ, ‖fderiv ℝ U z‖ ≤ L * A n z := by
    filter_upwards [hder, ae_restrict_mem (μ := (volume : Measure (E d))) Metric.isOpen_ball.measurableSet]
      with z hz hzB
    have hrr' : r < (r + c.radius) / 2 := by linarith
    have hz' := hcap z (Metric.ball_subset_ball hrr'.le hzB) (t n) (ht n)
    exact hz.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz'.2 (NNReal.coe_nonneg _))
  have h := shifted_pairing_bound hU he hAp hb hφ hc hB (v := v)
  simp only [mul_assoc L, integral_const_mul] at h
  rwa [← mul_assoc, mul_comm ‖v‖ L] at h

private theorem hilbert_representation_on_range {V H : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (J : V →ₗ[ℝ] H) (T : V →ₗ[ℝ] ℝ)
    {C : ℝ} (hT : ∀ v, ‖T v‖ ≤ C * ‖J v‖) :
    ∃ h : H, ∀ v, T v = inner ℝ h (J v) := by
  have hker : LinearMap.ker J ≤ LinearMap.ker T := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hb := hT v
    rw [hv, norm_zero, mul_zero, norm_le_zero_iff] at hb
    exact hb
  let S := LinearMap.range J
  let F : S →ₗ[ℝ] ℝ :=
    ((LinearMap.ker J).liftQ T hker).comp J.quotKerEquivRange.symm.toLinearMap
  have hF (v : V) : F (J.rangeRestrict v) = T v := by
    change (LinearMap.ker J).liftQ T hker
      (J.quotKerEquivRange.symm ⟨J v, LinearMap.mem_range_self _ _⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hbd (x : S) : ‖F x‖ ≤ C * ‖x‖ := by
    obtain ⟨v, rfl⟩ := J.surjective_rangeRestrict x
    rw [hF]
    exact hT v
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq S (F.mkContinuous C hbd)
  let h := (InnerProductSpace.toDual ℝ H).symm L
  refine ⟨h, fun v => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply,
    (InnerProductSpace.toDual ℝ H).apply_symm_apply]
  exact (hL (J.rangeRestrict v)).trans (hF v) |>.symm

private theorem scaled_L2_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → ℝ} (hA : AEStronglyMeasurable A μ) (hpos : ∀ x, 1 ≤ A x)
    {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2)
    (hAp : Integrable (fun x => A x ^ p) μ) (h : Lp ℝ 2 μ) :
    MemLp (fun x => h x * A x ^ ((2 - p) / 2)) (ENNReal.ofReal p) μ := by
  have hB : AEStronglyMeasurable (fun x => A x ^ ((2 - p) / 2)) μ :=
    (hA.aemeasurable.pow_const _).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x => h x * A x ^ ((2 - p) / 2)) μ :=
    (Lp.aestronglyMeasurable h).mul hB
  refine (integrable_norm_rpow_iff hm (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top).mp ?_
  have hi := (Lp.memLp h).integrable_sq.add hAp
  refine hi.mono' (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards with x
  have ha : 0 ≤ A x := zero_le_one.trans (hpos x)
  have hnon : 0 ≤ A x ^ ((2 - p) / 2) := Real.rpow_nonneg ha _
  have he :
      ‖h x * A x ^ ((2 - p) / 2)‖ ^ p =
        (h x ^ 2) ^ (p / 2) * (A x ^ p) ^ (1 - p / 2) := by
    have h₂ : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [norm_mul, Real.norm_of_nonneg hnon, Real.mul_rpow (norm_nonneg _) hnon,
      ← Real.rpow_mul ha, ← Real.rpow_mul ha, ← sq_abs, ← Real.rpow_natCast, ← h₂,
      ← Real.rpow_mul (abs_nonneg _), Real.norm_eq_abs]
    congr 2 <;> ring
  change ‖‖h x * A x ^ ((2 - p) / 2)‖ ^ (ENNReal.ofReal p).toReal‖ ≤ h x ^ 2 + A x ^ p
  rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), he]
  calc
    _ ≤ (p / 2) * h x ^ 2 + (1 - p / 2) * A x ^ p :=
      Real.geom_mean_le_arith_mean2_weighted (by linarith) (by linarith)
        (sq_nonneg _) (Real.rpow_nonneg ha _) (by ring)
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
      (mul_le_of_le_one_left (Real.rpow_nonneg ha _) (by linarith))

private theorem represent_weighted_tests {d : ℕ} {μ : Measure (E d)} [IsFiniteMeasure μ]
    {D : TopologicalSpace.Opens (E d)} {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    {G : E d → ℝ} (hG : MemLp G (ENNReal.ofReal p) μ) (hGn : ∀ z, 0 ≤ G z)
    (T : 𝓓(D, ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ φ : 𝓓(D, ℝ), ‖T φ‖ ≤ C * ∫ z, G z * ‖φ z‖ ∂μ) :
    ∃ g : E d → ℝ, MemLp g (ENNReal.ofReal p) μ ∧
      ∀ φ : 𝓓(D, ℝ), T φ = ∫ z, g z * φ z ∂μ := by
  -- Scale the tests so that the original majorant is bounded by the product P * B.
  let A := fun z => 1 + G z
  let B := fun z => A z ^ ((2 - p) / 2)
  let P := fun z => A z ^ (p / 2)
  have hOne : MemLp (fun _ : E d => (1 : ℝ)) (ENNReal.ofReal p) μ := memLp_const 1
  have hA : MemLp A (ENNReal.ofReal p) μ := hOne.add hG
  have hpos : ∀ z, 1 ≤ A z := fun z => le_add_of_nonneg_right (hGn z)
  have hA₀ (z : E d) : 0 < A z := zero_lt_one.trans_le (hpos z)
  have hAp : Integrable (fun z => A z ^ p) μ := by
    have hp₀ : 0 < p := zero_lt_one.trans_le hp
    simpa only [ENNReal.toReal_ofReal hp₀.le, Real.norm_of_nonneg (hA₀ _).le] using
      hA.integrable_norm_rpow (by simp [hp₀]) ENNReal.ofReal_ne_top
  have hsq (a : ℝ) (z : E d) : (A z ^ a) ^ 2 = A z ^ (a * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hA₀ z).le]
    norm_num
  have hP : MemLp P 2 μ := by
    apply (memLp_two_iff_integrable_sq (hA.1.aemeasurable.pow_const (p / 2)).aestronglyMeasurable).mpr
    simpa only [P, hsq, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hAp
  have hBm : AEStronglyMeasurable B μ := (hA.1.aemeasurable.pow_const _).aestronglyMeasurable
  have hB : MemLp B 2 μ := by
    apply (memLp_two_iff_integrable_sq hBm).mpr
    refine hAp.mono' (hBm.pow 2) (ae_of_all _ fun z => ?_)
    dsimp [B]
    rw [hsq, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      abs_of_nonneg (Real.rpow_nonneg (hA₀ z).le _)]
    exact Real.rpow_le_rpow_of_exponent_le (hpos z) (by linarith)
  have hPB (z : E d) : P z * B z = A z := by
    dsimp [P, B]
    rw [← Real.rpow_add (hA₀ z), show p / 2 + (2 - p) / 2 = 1 by ring, Real.rpow_one]
  have hW (φ : 𝓓(D, ℝ)) : MemLp (fun z => B z * φ z) 2 μ := by
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    have hφ : MemLp (φ : E d → ℝ) ∞ μ :=
      memLp_top_of_bound φ.continuous.aestronglyMeasurable M (ae_of_all _ hM)
    exact hφ.mul' hB
  let J : 𝓓(D, ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun φ => (hW φ).toLp _
      map_add' := fun φ ψ => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        apply ae_of_all
        intro z
        change B z * (φ z + ψ z) = B z * φ z + B z * ψ z
        exact mul_add _ _ _
      map_smul' := fun a φ => by
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        apply ae_of_all
        intro z
        change B z * (a * φ z) = a * (B z * φ z)
        ring }
  have hJ (φ : 𝓓(D, ℝ)) : J φ =ᵐ[μ] fun z => B z * φ z := (hW φ).coeFn_toLp
  have hbd (φ : 𝓓(D, ℝ)) : ‖T φ‖ ≤ (C * ‖hP.toLp P‖) * ‖J φ‖ := by
    have hAbs : MemLp (fun z => ‖B z * φ z‖) 2 μ := (hW φ).norm
    have hnorm : ‖hAbs.toLp _‖ = ‖J φ‖ := by
      change ‖hAbs.toLp _‖ = ‖(hW φ).toLp _‖
      rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm]
    have hProd : Integrable (fun z => A z * ‖φ z‖) μ := by
      have hAi := hA.integrable (by simpa using hp)
      obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
      exact (hAi.norm.mul_const M).mono' (hA.1.mul φ.continuous.norm.aestronglyMeasurable)
        (ae_of_all _ fun z => by
          rw [norm_mul, norm_norm]
          exact mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _))
    have hEq :
        (∫ z, A z * ‖φ z‖ ∂μ) = inner ℝ (hP.toLp P) (hAbs.toLp _) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hP.coeFn_toLp, hAbs.coeFn_toLp] with z hz hz'
      rw [Real.inner_apply, hz, hz', norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hA₀ z).le _ : 0 ≤ B z),
        ← mul_assoc, hPB]
    calc
      _ ≤ C * ∫ z, G z * ‖φ z‖ ∂μ := hT φ
      _ ≤ C * ∫ z, A z * ‖φ z‖ ∂μ := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (hGn z) (norm_nonneg _)) hProd
        exact ae_of_all _ fun z => mul_le_mul_of_nonneg_right
          (show G z ≤ A z from le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
      _ ≤ _ := by
        rw [hEq, mul_assoc, ← hnorm]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hC
  obtain ⟨h, hh⟩ := hilbert_representation_on_range J T hbd
  refine ⟨fun z => h z * B z, scaled_L2_memLp hA.1 hpos (zero_lt_one.trans_le hp) hp₂ hAp h, ?_⟩
  intro φ
  rw [hh, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hJ φ] with z hz
  rw [Real.inner_apply, hz, mul_assoc]

private theorem weakSobolev_of_weighted_pairing {d : ℕ} {D : Set (E d)} (hD : IsOpen D)
    [IsFiniteMeasure ((volume : Measure (E d)).restrict D)]
    {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    {w G : E d → ℝ} (hw : MemLp w (ENNReal.ofReal p) (volume.restrict D))
    (hG : MemLp G (ENNReal.ofReal p) (volume.restrict D)) (hGn : ∀ z, 0 ≤ G z)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (v : E d) (φ : E d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D →
      ‖∫ z in D, w z * fderiv ℝ φ z v‖ ≤ C * ‖v‖ * ∫ z in D, G z * ‖φ z‖) :
    WeakSobolevOn p D w := by
  let μ := (volume : Measure (E d)).restrict D
  let O : TopologicalSpace.Opens (E d) := ⟨D, hD⟩
  have hw₁ : Integrable w μ := hw.integrable (by simpa using hp)
  let F : 𝓓(O, ℝ) →L[ℝ] ℝ := TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) μ w
  let v := fun i : Fin d => EuclideanSpace.single i (1 : ℝ)
  let T : Fin d → (𝓓(O, ℝ) →ₗ[ℝ] ℝ) := fun i => (-(F.comp (TestFunction.lineDerivCLM ℝ (v i)))).toLinearMap
  have hEq (i : Fin d) (φ : 𝓓(O, ℝ)) :
      T i φ = -(∫ z, w z * fderiv ℝ φ z (v i) ∂μ) := by
    change -(F (TestFunction.lineDerivCLM ℝ (v i) φ)) = _
    rw [show F (TestFunction.lineDerivCLM ℝ (v i) φ) = _ from
      TestFunction.integralAgainstBilinCLM_eq_integral (hw₁.locallyIntegrable.locallyIntegrableOn _)]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv]
    exact mul_comm _ _
  have H (i : Fin d) := represent_weighted_tests hp hp₂ hG hGn (T i)
    (mul_nonneg hC (norm_nonneg (v i))) (fun φ => by
      rw [hEq, norm_neg]
      exact h (v i) φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset)
  choose g hg hgr using H
  refine ⟨hw, fun z => WithLp.toLp 2 (fun i => g i z),
    memLp_piLp_iff.mpr hg, ?_⟩
  intro i φ hφ hc hsub
  let ψ : 𝓓(O, ℝ) := ⟨φ, hφ.of_le le_top, hc, hsub⟩
  have he := hgr i ψ
  rw [hEq] at he
  exact neg_eq_iff_eq_neg.mp he

private theorem shifted_graph_weakSobolev (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hg : MemLp (gradientMaximal Ω u ∘ chartGraph c) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius)))
    {r : ℝ} (hr : 0 < r) (hr' : r < c.radius) {w : E d → ℝ}
    (hw : ∀ᵐ z ∂(volume : Measure (E d)).restrict (Metric.ball 0 r),
      Tendsto (fun t => u (chartPoint c z (c.graph z + t))) (𝓝[>] 0) (𝓝 (w z))) :
    WeakSobolevOn p (Metric.ball 0 r) w := by
  let μ := (volume : Measure (E d)).restrict (Metric.ball 0 r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨hw', C, hC, hpair⟩ := chart_trace_pairing_bound c hΩ hu hp.le hg hr hr' hw
  exact weakSobolev_of_weighted_pairing Metric.isOpen_ball hp.le hp₂ hw'
    ((chartMax_memLp c hg).restrict _) (chartMax_nonneg c u) hC hpair

private theorem local_graph_trace (c : BoundaryChart Ω q) (hΩ : IsOpen Ω)
    {u : E (d + 1) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hg : MemLp (gradientMaximal Ω u ∘ chartGraph c) (ENNReal.ofReal p)
      ((volume : Measure (E d)).restrict (Metric.ball 0 c.radius)))
    {r : ℝ} (hr : 0 < r) (hr' : r < c.radius) :
    ∃ w : E d → ℝ, WeakSobolevOn p (Metric.ball 0 r) w ∧
      ∀ᵐ z ∂(volume : Measure (E d)).restrict (Metric.ball 0 r),
        wideTrace Ω u (chartGraph c z) (w z) := by
  classical
  let μ := (volume : Measure (E d)).restrict (Metric.ball 0 r)
  let HasLimit := fun z : E d => ∃ v : ℝ,
    Tendsto (fun t => u (chartPoint c z (c.graph z + t))) (𝓝[>] 0) (𝓝 v)
  let w := fun z => if h : HasLimit z then h.choose else 0
  obtain ⟨ε, hε, hin, hbound⟩ := vertical_cone_bound c hΩ hp.le hg hr'
  have hgood : ∀ᵐ z ∂μ,
      Tendsto (fun t => u (chartPoint c z (c.graph z + t))) (𝓝[>] 0) (𝓝 (w z)) ∧
      wideTrace Ω u (chartGraph c z) (w z) := by
    filter_upwards [ae_restrict_of_ae hbound,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hG hz
    obtain ⟨η, hη, M, hM, hlocal⟩ := hG 0 le_rfl
    have h : HasLimit z := exists_vertical_limit c hΩ hu z (lt_min hε hη) hM.le fun t ht =>
      ⟨hin z hz t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
        hlocal z hz t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ (by simp)⟩
    have hw : Tendsto (fun t => u (chartPoint c z (c.graph z + t))) (𝓝[>] 0) (𝓝 (w z)) := by
      change Tendsto _ _ (𝓝 (if h' : HasLimit z then h'.choose else 0))
      rw [dif_pos h]
      exact h.choose_spec
    exact ⟨hw, vertical_limit_is_wide c hΩ hu hr' hz hε hin hG hw⟩
  exact ⟨w, shifted_graph_weakSobolev c hΩ hu hp hp₂ hg hr hr' (hgood.mono fun _ hz => hz.1),
    hgood.mono fun _ hz => hz.2⟩

private theorem memLp_restrict_union {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {f : X → ℝ} {S T : Set X}
    (hS : MemLp f p (μ.restrict S)) (hT : MemLp f p (μ.restrict T)) :
    MemLp f p (μ.restrict (S ∪ T)) := by
  apply MemLp.mono_measure (Measure.restrict_union_le _ _)
  rw [← integrable_norm_rpow_iff (aestronglyMeasurable_add_measure_iff.mpr ⟨hS.1, hT.1⟩) hp hp']
  exact (hS.integrable_norm_rpow hp hp').add_measure (hT.integrable_norm_rpow hp hp')

private theorem trace_from_charts (Ω : Set (E (d + 1))) (hΩ : IsBoundedLipschitzDomain Ω)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) {u : E (d + 1) → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω)
    (hmax : MemLp (gradientMaximal Ω u) (ENNReal.ofReal p) (surfaceMeasure Ω)) :
    ∃ v : E (d + 1) → ℝ,
      (∀ᵐ q ∂surfaceMeasure Ω, Tendsto u (𝓝[approachRegion Ω q] q) (𝓝 (v q))) ∧
      BoundarySobolev Ω p v := by
  classical
  let σ := surfaceMeasure Ω
  let v := fun y : E (d + 1) => if h : ∃ a, wideTrace Ω u y a then h.choose else 0
  have hv (y : E (d + 1)) (a : ℝ) (hy : y ∈ frontier Ω) (h : wideTrace Ω u y a) :
      v y = a := by
    obtain ⟨c⟩ := hΩ.2.2.2 y hy
    have h' : ∃ b, wideTrace Ω u y b := ⟨a, h⟩
    simpa [v, dif_pos h'] using wideTrace_unique c hΩ.1 h'.choose_spec h
  have hlocal (y : E (d + 1)) (c : BoundaryChart Ω y) (r : ℝ) (hr : 0 < r)
      (hr' : r < c.radius) :
      WeakSobolevOn p (Metric.ball 0 r) (v ∘ chartGraph c) ∧
      MemLp v (ENNReal.ofReal p) (σ.restrict (chartGraph c '' Metric.ball 0 r)) ∧
      ∀ᵐ x ∂σ.restrict (chartGraph c '' Metric.ball 0 r), wideTrace Ω u x (v x) := by
    obtain ⟨C₁, _, hC₁, _, hmap, _⟩ := chart_measure_comparison c hΩ.1 (le_refl c.radius)
    have hm := ((hmax.restrict (chartGraph c '' Metric.ball 0 c.radius)).of_measure_le_smul
      hC₁ hmap).comp_of_map (chartGraph_embedding c).measurable.aemeasurable
    obtain ⟨w, hw, htrace⟩ := local_graph_trace c hΩ.1 hu hp hp₂ hm hr hr'
    obtain ⟨K, hK⟩ := c.lipschitz
    have heq : w =ᵐ[(volume : Measure (E d)).restrict (Metric.ball 0 r)] v ∘ chartGraph c := by
      filter_upwards [htrace, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzr
      exact (hv _ _ (chartGraph_mem_frontier c hΩ.1 hK
        (Metric.ball_subset_ball hr'.le hzr)) hz).symm
    have hs := weakSobolev_congr hw heq
    obtain ⟨_, C₂, _, hC₂, _, hpatch⟩ := chart_measure_comparison c hΩ.1 hr'.le
    refine ⟨hs, ?_, ?_⟩
    · exact ((chartGraph_embedding c).memLp_map_measure_iff.mpr hs.1).of_measure_le_smul hC₂ hpatch
    · apply (Measure.absolutelyContinuous_of_le_smul hpatch).ae_le
      apply (chartGraph_embedding c).ae_map_iff.mpr
      filter_upwards [htrace, heq] with z hz he
      change w z = v (chartGraph c z) at he
      rwa [← he]
  let c : ∀ y : frontier Ω, BoundaryChart Ω y := fun y => (hΩ.2.2.2 y y.2).some
  let P : frontier Ω → Set (E (d + 1)) := fun y => chartGraph (c y) '' Metric.ball 0 ((c y).radius / 2)
  have hcompact : IsCompact (frontier Ω) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier,
      hΩ.2.2.1.closure.subset frontier_subset_closure⟩
  obtain ⟨s, hs⟩ := hcompact.elim_nhdsWithin_subcover' (fun y hy => P ⟨y, hy⟩) (by
    intro y hy
    let a : frontier Ω := ⟨y, hy⟩
    change P a ∈ 𝓝[frontier Ω] y
    have hr : 0 < (c a).radius / 2 := by positivity [(c a).radius_pos]
    dsimp [P]
    rw [chart_patch (c a) hΩ.1 (by linarith [(c a).radius_pos])]
    apply inter_mem self_mem_nhdsWithin
    apply mem_nhdsWithin_of_mem_nhds
    apply ((isOpen_chartCylinder (c a)).inter
      (Metric.isOpen_ball.preimage (chartBase_lipschitz (c a)).continuous)).mem_nhds
    change y ∈ chartCylinder (c a) ∧ chartBase (c a) y ∈ Metric.ball 0 ((c a).radius / 2)
    rw [show y = chartGraph (c a) 0 from (chartGraph_zero (c a)).symm, chartBase_graph]
    exact ⟨chartGraph_mem_cylinder (c a) (Metric.mem_ball_self (c a).radius_pos),
      Metric.mem_ball_self hr⟩)
  change frontier Ω ⊆ ⋃ y ∈ s, P y at hs
  have hCover : (∀ᵐ x ∂σ, x ∈ ⋃ y ∈ s, P y) :=
    (ae_restrict_mem isClosed_frontier.measurableSet).mono hs
  have hP (y : frontier Ω) :
      MemLp v (ENNReal.ofReal p) (σ.restrict (P y)) ∧
      ∀ᵐ x ∂σ.restrict (P y), wideTrace Ω u x (v x) :=
    (hlocal y (c y) _ (by positivity [(c y).radius_pos]) (by linarith [(c y).radius_pos])).2
  have hall (t : Finset (frontier Ω)) :
      MemLp v (ENNReal.ofReal p) (σ.restrict (⋃ y ∈ t, P y)) ∧
      ∀ᵐ x ∂σ.restrict (⋃ y ∈ t, P y), wideTrace Ω u x (v x) := by
    induction t using Finset.induction_on with
    | empty => simp [MemLp]
    | insert a t hat ih =>
      rw [Finset.set_biUnion_insert, ae_restrict_union_iff]
      exact ⟨memLp_restrict_union (by simp [hp.trans' zero_lt_one]) ENNReal.ofReal_ne_top (hP a).1 ih.1,
        (hP a).2, ih.2⟩
  have hS := hall s
  rw [Measure.restrict_eq_self_of_ae_mem hCover] at hS
  exact ⟨v, hS.2.mono (fun x hx => hx 2), hS.1,
    fun y _ c r hr hr' => (hlocal y c r hr hr').1⟩

end
end OMA.Mo377320

open OMA.S_mo_377320 OMA.Mo377320 in
theorem OMA.solution : type_of% @OMA.S_mo_377320.main := by
  intro d Ω p u b f hd hΩ hconn hp hp₂ hb hf hu hRobin hmax
  exact trace_from_charts Ω hΩ hp hp₂ (hu.contDiffOn.of_le (by decide)) hmax
