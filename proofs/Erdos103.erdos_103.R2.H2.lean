import OMAReductions.R_Erdos103_erdos_103_R2
import Mathlib

/-!
Proof of `OMA.R_Erdos103_erdos_103_R2.H2`.

For `B : Finset ℝ²` let `c = |B|⁻¹ • ∑ z ∈ B, z` be the centroid.  Expanding
`‖x - z‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, z - c⟫ + ‖z - c‖ ^ 2` and using `∑ z ∈ B, (z - c) = 0`
gives the exact decomposition
  `∑ z ∈ B, dist x z ^ 2 = |B| * dist x c ^ 2 + K`,  `K = ∑ z ∈ B, dist z c ^ 2`,
so two points of `B` have the same second moment iff they are at the same distance from `c`.

A circle of radius `r` carries at most `8 * r + 4` points that are pairwise at distance at least `1`:
the half-discs around the points are disjoint, they are contained in the annulus between the discs of
radius `r - 1/2` and `r + 1/2`, and their total area `|T| * π/4` is at most the area `2 * π * r` of that
annulus (for `r < 1/2`, they all lie in the disc of radius `1`, so `|T| ≤ 4`).

Since the centroid is a convex combination of the points, every point of `B` is at distance at most
`diam B ≤ √(2n)` from it.  Hence, splitting `B` into the fibres of the radius map and writing `k` for
the number of distinct radii,
  `n + 1 = |B| = ∑ fibres ≤ ∑ (8 r + 4) ≤ k * (8 √(2n) + 4)`,
so `k ≥ (n+1)/(8 √(2n) + 4) ≥ m` once `n ≥ 400 * (m+1)^2 + 1`.  Taking one point of `B` on each of
the `k` circles and using the equivalence above gives the required injective `S` of size `k ≥ m`.
-/

open Filter EuclideanGeometry MeasureTheory
open scoped Classical Topology EuclideanGeometry ENNReal

private lemma volume_ball_ne_top (x : ℝ²) (s : ℝ) : volume (Metric.ball x s) ≠ ⊤ := by
  rw [EuclideanSpace.volume_ball (ι := Fin 2) x s]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

private lemma volume_real_ball (x : ℝ²) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (Metric.ball x s) = s ^ 2 * Real.pi := by
  rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball (ι := Fin 2) x s]
  simp only [Fintype.card_fin]
  have hG : Real.sqrt Real.pi ^ 2 / Real.Gamma (↑(2 : ℕ) / 2 + 1) = Real.pi := by
    have h2 : (↑(2 : ℕ) : ℝ) / 2 + 1 = 2 := by norm_num
    rw [h2, Real.Gamma_two, div_one, Real.sq_sqrt Real.pi_pos.le]
  rw [hG, ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

private lemma card_sphere_le {c : ℝ²} {r : ℝ} (hr : 0 ≤ r) {T : Finset ℝ²}
    (hT : ∀ x ∈ T, dist x c = r)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ dist x y) :
    (T.card : ℝ) ≤ 8 * r + 4 := by
  classical
  have hpd : (T : Set ℝ²).PairwiseDisjoint (fun x => Metric.ball x (1 / 2)) := by
    intro x hx y hy hxy
    refine Metric.ball_disjoint_ball ?_
    have h := hsep x hx y hy hxy
    linarith
  have hmeas : ∀ x ∈ T, MeasurableSet (Metric.ball x (1 / 2)) := fun x _ => measurableSet_ball
  have hfin : ∀ x ∈ T, volume (Metric.ball x (1 / 2)) ≠ ⊤ := fun x _ => volume_ball_ne_top x _
  have hUvol : volume.real (⋃ x ∈ T, Metric.ball x (1 / 2)) = (T.card : ℝ) * (Real.pi / 4) := by
    rw [MeasureTheory.measureReal_biUnion_finset hpd hmeas hfin]
    have h1 : ∀ x ∈ T, volume.real (Metric.ball x (1 / 2)) = Real.pi / 4 := by
      intro x _
      rw [volume_real_ball x (by norm_num)]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  -- every half-ball around a point of `T` lies in the disc of radius `r + 1/2` about `c`
  have hsub : (⋃ x ∈ T, Metric.ball x (1 / 2)) ⊆ Metric.ball c (r + 1 / 2) := by
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    rw [Metric.mem_ball] at hyx ⊢
    have h1 : dist x c = r := hT x hx
    have hyx' : dist x y < 1 / 2 := by rwa [dist_comm] at hyx
    have h2 : dist y c ≤ dist x y + dist x c := by
      have h3 := dist_triangle y x c
      rwa [dist_comm y x] at h3
    linarith
  have hfinU : volume (⋃ x ∈ T, Metric.ball x (1 / 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top c (r + 1 / 2)) (measure_mono hsub)
  by_cases hr2 : (1 / 2 : ℝ) ≤ r
  · -- away from the origin: the union sits in the annulus of inner radius `r - 1/2`
    have hdisj : Disjoint (⋃ x ∈ T, Metric.ball x (1 / 2)) (Metric.ball c (r - 1 / 2)) := by
      rw [Set.disjoint_left]
      intro y hy hyc
      simp only [Set.mem_iUnion, exists_prop] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      rw [Metric.mem_ball] at hyx hyc
      have h1 : dist x c = r := hT x hx
      have h2 : dist x c ≤ dist x y + dist y c := dist_triangle x y c
      have h3 : dist x y = dist y x := dist_comm x y
      linarith
    have hstep : volume.real (⋃ x ∈ T, Metric.ball x (1 / 2))
          + volume.real (Metric.ball c (r - 1 / 2))
        ≤ volume.real (Metric.ball c (r + 1 / 2)) := by
      rw [← MeasureTheory.measureReal_union hdisj measurableSet_ball hfinU
        (volume_ball_ne_top c _)]
      refine MeasureTheory.measureReal_mono ?_ (volume_ball_ne_top c _)
      refine Set.union_subset hsub ?_
      exact Metric.ball_subset_ball (by linarith)
    rw [volume_real_ball c (by linarith : (0 : ℝ) ≤ r - 1 / 2),
      volume_real_ball c (by linarith : (0 : ℝ) ≤ r + 1 / 2), hUvol] at hstep
    have hpi := Real.pi_pos
    have hkey : (T.card : ℝ) ≤ 8 * r := by nlinarith
    linarith
  · -- close to the origin: everything lies in the disc of radius `1`
    push Not at hr2
    have hsub1 : (⋃ x ∈ T, Metric.ball x (1 / 2)) ⊆ Metric.ball c 1 := by
      intro y hy
      simp only [Set.mem_iUnion, exists_prop] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      rw [Metric.mem_ball] at hyx ⊢
      have h1 : dist x c = r := hT x hx
      have hyx' : dist x y < 1 / 2 := by rwa [dist_comm] at hyx
      have h2 : dist y c ≤ dist x y + dist x c := by
        have h3 := dist_triangle y x c
        rwa [dist_comm y x] at h3
      linarith
    have hstep : volume.real (⋃ x ∈ T, Metric.ball x (1 / 2)) ≤ volume.real (Metric.ball c 1) :=
      MeasureTheory.measureReal_mono hsub1 (volume_ball_ne_top c 1)
    rw [volume_real_ball c (by norm_num : (0 : ℝ) ≤ 1), hUvol] at hstep
    have hkey : (T.card : ℝ) ≤ 4 := by
      have hpi := Real.pi_pos
      nlinarith
    linarith

private lemma center_ne_zero {B : Finset ℝ²} (hB : B.Nonempty) : (B.card : ℝ) ≠ 0 := by
  have h : 0 < B.card := Finset.card_pos.mpr hB
  exact_mod_cast h.ne'

private lemma sum_sub_center_eq_zero {B : Finset ℝ²} (hB : B.Nonempty) :
    ∑ z ∈ B, (z - (B.card : ℝ)⁻¹ • ∑ w ∈ B, w) = 0 := by
  have hN := center_ne_zero hB
  have h1 : ∑ z ∈ B, (z - (B.card : ℝ)⁻¹ • ∑ w ∈ B, w)
      = (∑ z ∈ B, z) - B.card • ((B.card : ℝ)⁻¹ • ∑ w ∈ B, w) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const]
  have h2 : B.card • ((B.card : ℝ)⁻¹ • ∑ w ∈ B, w) = ∑ w ∈ B, w := by
    rw [← Nat.cast_smul_eq_nsmul ℝ (B.card) ((B.card : ℝ)⁻¹ • ∑ w ∈ B, w), ← mul_smul,
      mul_inv_cancel₀ hN, one_smul]
  rw [h1, h2, sub_self]

private lemma moment_eq_center {B : Finset ℝ²} (hB : B.Nonempty) (x : ℝ²) :
    ∑ z ∈ B, dist x z ^ 2
      = (B.card : ℝ) * ‖x - (B.card : ℝ)⁻¹ • ∑ z ∈ B, z‖ ^ 2
        + ∑ z ∈ B, dist z ((B.card : ℝ)⁻¹ • ∑ z ∈ B, z) ^ 2 := by
  set c : ℝ² := (B.card : ℝ)⁻¹ • ∑ z ∈ B, z with hc
  have hcross : ∑ z ∈ B, inner ℝ (x - c) (z - c) = 0 := by
    rw [← inner_sum, sum_sub_center_eq_zero hB, inner_zero_right]
  have hterm : ∀ z : ℝ², dist x z ^ 2 = ‖x - c‖ ^ 2 - 2 * inner ℝ (x - c) (z - c) + dist z c ^ 2 := by
    intro z
    rw [dist_eq_norm x z, dist_eq_norm z c, show x - z = (x - c) - (z - c) from by abel,
      norm_sub_sq (𝕜 := ℝ) (x - c) (z - c)]
    simp
  calc ∑ z ∈ B, dist x z ^ 2
      = ∑ z ∈ B, (‖x - c‖ ^ 2 - 2 * inner ℝ (x - c) (z - c) + dist z c ^ 2) :=
        Finset.sum_congr rfl (fun z _ => hterm z)
    _ = (B.card : ℝ) * ‖x - c‖ ^ 2 - 2 * (∑ z ∈ B, inner ℝ (x - c) (z - c))
          + ∑ z ∈ B, dist z c ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ = (B.card : ℝ) * ‖x - c‖ ^ 2 + ∑ z ∈ B, dist z c ^ 2 := by
        rw [hcross]
        ring

lemma dist_cen_eq_of_moment_eq {B : Finset ℝ²} (hB : B.Nonempty) {x y : ℝ²}
    (h : ∑ z ∈ B, dist x z ^ 2 = ∑ z ∈ B, dist y z ^ 2) :
    dist x ((B.card : ℝ)⁻¹ • ∑ z ∈ B, z) = dist y ((B.card : ℝ)⁻¹ • ∑ z ∈ B, z) := by
  set c : ℝ² := (B.card : ℝ)⁻¹ • ∑ z ∈ B, z with hc
  have hN := center_ne_zero hB
  have hx := moment_eq_center hB x
  have hy := moment_eq_center hB y
  have h2 : (B.card : ℝ) * ‖x - c‖ ^ 2 = (B.card : ℝ) * ‖y - c‖ ^ 2 := by linarith
  have h3 : ‖x - c‖ ^ 2 = ‖y - c‖ ^ 2 := mul_left_cancel₀ hN h2
  have h4 : ‖x - c‖ = ‖y - c‖ := by
    nlinarith [norm_nonneg (x - c), norm_nonneg (y - c)]
  rw [dist_eq_norm, dist_eq_norm]
  exact h4

private lemma dist_cen_le_diam {B : Finset ℝ²} (hB : B.Nonempty) {x : ℝ²} (hx : x ∈ B) :
    dist x ((B.card : ℝ)⁻¹ • ∑ z ∈ B, z) ≤ Metric.diam (B : Set ℝ²) := by
  set c : ℝ² := (B.card : ℝ)⁻¹ • ∑ z ∈ B, z with hc
  have hN := center_ne_zero hB
  have hNpos : (0 : ℝ) < (B.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN)
  have hxsub : x - c = ∑ z ∈ B, (B.card : ℝ)⁻¹ • (x - z) := by
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ (B.card) x, smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul,
      hc]
  calc dist x c = ‖x - c‖ := dist_eq_norm x c
    _ = ‖∑ z ∈ B, (B.card : ℝ)⁻¹ • (x - z)‖ := by rw [hxsub]
    _ ≤ ∑ z ∈ B, ‖(B.card : ℝ)⁻¹ • (x - z)‖ := norm_sum_le _ _
    _ = ∑ z ∈ B, (B.card : ℝ)⁻¹ * ‖x - z‖ := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    _ ≤ ∑ _z ∈ B, (B.card : ℝ)⁻¹ * Metric.diam (B : Set ℝ²) := by
        refine Finset.sum_le_sum (fun z hz => ?_)
        have hzd : ‖x - z‖ = dist x z := (dist_eq_norm x z).symm
        have hle : dist x z ≤ Metric.diam (B : Set ℝ²) :=
          Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hx hz
        nlinarith [inv_pos.mpr hNpos, hle, hzd]
    _ = (B.card : ℝ) * ((B.card : ℝ)⁻¹ * Metric.diam (B : Set ℝ²)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = Metric.diam (B : Set ℝ²) := by
        field_simp

private lemma one_le_dist_of_separated {k : ℕ} {B : Finset ℝ²}
    (hB : B ∈ Erdos103.separatedSets k) {x : ℝ²} (hx : x ∈ B) {y : ℝ²} (hy : y ∈ B)
    (hxy : x ≠ y) : 1 ≤ dist x y := by
  have h : (1 : ℝ≥0∞) ≤ edist x y := hB.2 hx hy hxy
  rwa [edist_dist, ENNReal.one_le_ofReal] at h

/-- `m * (8 √(2n) + 4) ≤ n + 1` once `n ≥ 400 (m+1)^2 + 1`. -/
private lemma threshold {m n : ℕ} (hn : 400 * (m + 1) ^ 2 + 1 ≤ n) :
    (m : ℝ) * (8 * Real.sqrt (2 * (n : ℝ)) + 4) ≤ (n : ℝ) + 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hsq2 : Real.sqrt 2 ≤ 17 / 12 := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    nlinarith [Real.sq_sqrt h2, Real.sqrt_nonneg (2 : ℝ)]
  have hsqrt2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hbig : (20 * ((m : ℝ) + 1)) ^ 2 ≤ (n : ℝ) := by
    have : 400 * (m + 1) ^ 2 + 1 ≤ n := hn
    have : ((400 * (m + 1) ^ 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    push_cast at this
    nlinarith
  have h20 : 20 * ((m : ℝ) + 1) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hbig
  have hmp : (0 : ℝ) < 20 * ((m : ℝ) + 1) := by positivity
  have hsqt : Real.sqrt (n : ℝ) ≤ (n : ℝ) / (20 * ((m : ℝ) + 1)) := by
    rw [le_div_iff₀ hmp]
    have hnne : (0 : ℝ) ≤ (n : ℝ) := by linarith
    nlinarith [Real.sq_sqrt hnne]
  have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have ht1 : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt h2n
  have hstep : (m : ℝ) * (8 * Real.sqrt (2 * (n : ℝ)) + 4)
      ≤ 12 * (m : ℝ) * Real.sqrt (2 * (n : ℝ)) := by
    nlinarith [hmnn, ht1, Real.sqrt_nonneg (2 * (n : ℝ))]
  have hstep2 : 12 * (m : ℝ) * Real.sqrt (2 * (n : ℝ))
      ≤ 17 * ((m : ℝ) + 1) * Real.sqrt (n : ℝ) := by
    rw [hsqrt2n]
    have hs2 : Real.sqrt 2 ≤ 17 / 12 := hsq2
    nlinarith [hmnn, Real.sqrt_nonneg 2, Real.sqrt_nonneg (n : ℝ), hs2, mul_nonneg hmnn (Real.sqrt_nonneg 2)]
  have hstep3 : 17 * ((m : ℝ) + 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
    have h1 : 17 * ((m : ℝ) + 1) * Real.sqrt (n : ℝ)
        ≤ 17 * ((m : ℝ) + 1) * ((n : ℝ) / (20 * ((m : ℝ) + 1))) := by
      have hpos : (0 : ℝ) < 17 * ((m : ℝ) + 1) := by positivity
      nlinarith [hsqt, hpos]
    have h2 : 17 * ((m : ℝ) + 1) * ((n : ℝ) / (20 * ((m : ℝ) + 1))) = 17 / 20 * (n : ℝ) := by
      field_simp
      try ring
    rw [h2] at h1
    linarith
  linarith

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2.H2 := by
  intro m
  rw [eventually_atTop]
  refine ⟨400 * (m + 1) ^ 2 + 1, fun n hn => ?_⟩
  intro B hB hdiam
  have hcard : B.card = n + 1 := hB.1
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  set c : ℝ² := (B.card : ℝ)⁻¹ • ∑ z ∈ B, z with hc
  set g : ℝ² → ℝ := fun x => dist x c with hg
  set R : Finset ℝ := B.image g with hR
  set k : ℕ := R.card with hk
  -- all radii are nonnegative and bounded by sqrt (2n)
  have hrad : ∀ r ∈ R, 0 ≤ r := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr
    rw [← hxr]
    exact dist_nonneg
  have hradle : ∀ r ∈ R, r ≤ Real.sqrt (2 * (n : ℝ)) := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr
    have h1 : dist x c ≤ Metric.diam (B : Set ℝ²) := dist_cen_le_diam hBne hx
    rw [← hxr, hg]
    exact h1.trans hdiam
  -- each radius fibre is small
  have hfib : ∀ r ∈ R, ((B.filter (fun x => g x = r)).card : ℝ) ≤ 8 * r + 4 := by
    intro r hr
    have hT : ∀ x ∈ B.filter (fun x => g x = r), dist x c = r := by
      intro x hx
      have hxg := (Finset.mem_filter.mp hx).2
      rw [hg] at hxg
      exact hxg
    have hsep : ∀ x ∈ B.filter (fun x => g x = r), ∀ y ∈ B.filter (fun x => g x = r),
        x ≠ y → 1 ≤ dist x y := by
      intro x hx y hy hxy
      exact one_le_dist_of_separated hB (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    exact card_sphere_le (hrad r hr) hT hsep
  have hsum : ((n : ℝ) + 1) = ∑ r ∈ R, ((B.filter (fun x => g x = r)).card : ℝ) := by
    have h0 := Finset.card_eq_sum_card_fiberwise (s := B) (t := R) (f := g)
      (fun x hx => Finset.mem_image_of_mem g hx)
    have h1 : (B.card : ℝ) = ∑ r ∈ R, ((B.filter (fun x => g x = r)).card : ℝ) := by
      rw [h0]
      push_cast
      rfl
    rw [hcard] at h1
    push_cast at h1
    exact h1
  have hle : (n : ℝ) + 1 ≤ (k : ℝ) * (8 * Real.sqrt (2 * (n : ℝ)) + 4) := by
    have h1 : ∑ r ∈ R, ((B.filter (fun x => g x = r)).card : ℝ) ≤ ∑ r ∈ R, (8 * r + 4) :=
      Finset.sum_le_sum hfib
    rw [← hsum] at h1
    have h2 : ∑ r ∈ R, (8 * r + 4) = 8 * (∑ r ∈ R, r) + 4 * (k : ℝ) := by
      have h8 : ∑ r ∈ R, (8 : ℝ) * r = 8 * ∑ r ∈ R, r := (Finset.mul_sum R (fun r => r) 8).symm
      have h4 : ∑ _r ∈ R, (4 : ℝ) = 4 * (k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hk]
        ring
      rw [Finset.sum_add_distrib, h8, h4]
    have h3 : ∑ r ∈ R, r ≤ (k : ℝ) * Real.sqrt (2 * (n : ℝ)) := by
      have := Finset.sum_le_card_nsmul R (fun r => r) (Real.sqrt (2 * (n : ℝ))) hradle
      rw [← hk, nsmul_eq_mul] at this
      linarith
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hDnn : (0 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_nonneg _
    nlinarith [h1, h2, h3, hknn, hDnn]
  have hmk : (m : ℝ) ≤ (k : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hthr := threshold hn
    have hpos : 0 < 8 * Real.sqrt (2 * (n : ℝ)) + 4 := by
      have := Real.sqrt_nonneg (2 * (n : ℝ))
      linarith
    nlinarith [hle, hthr, hlt, hpos]
  -- one representative per radius
  have hex : ∀ r ∈ R, ∃ x ∈ B, g x = r := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr
    exact ⟨x, hx, hxr⟩
  set repf : {r // r ∈ R} → ℝ² := fun r => (hex r.1 r.2).choose with hrepf
  have hrepf_mem : ∀ r : {r // r ∈ R}, repf r ∈ B := fun r => (hex r.1 r.2).choose_spec.1
  have hrepf_g : ∀ r : {r // r ∈ R}, g (repf r) = r.1 := fun r => (hex r.1 r.2).choose_spec.2
  refine ⟨R.attach.image repf, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    exact hrepf_mem r
  · have hinj : Set.InjOn repf (R.attach : Set {r // r ∈ R}) := by
      intro r1 _ r2 _ he
      have h1 := hrepf_g r1
      have h2 := hrepf_g r2
      rw [he, h2] at h1
      exact Subtype.ext h1.symm
    rw [Finset.card_image_iff.mpr hinj, Finset.card_attach, ← hk]
    exact_mod_cast hmk
  · intro x hx y hy hxy
    obtain ⟨r1, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r2, -, rfl⟩ := Finset.mem_image.mp hy
    have hdist : dist (repf r1) c = dist (repf r2) c := dist_cen_eq_of_moment_eq hBne hxy
    have hgg : g (repf r1) = g (repf r2) := hdist
    rw [hrepf_g r1, hrepf_g r2] at hgg
    exact congrArg repf (Subtype.ext hgg)
