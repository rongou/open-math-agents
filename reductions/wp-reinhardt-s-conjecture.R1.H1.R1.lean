import OMAReductions.R_wp_reinhardt_s_conjecture_R1
import Mathlib

-- Reduction wp-reinhardt-s-conjecture.R1.H1.R1 of Reinhardt conjecture (boundary-segment regime)

/-!
Reinhardt conjecture on the minimum lattice packing density of centrally symmetric planar convex
bodies whose boundary `frontier K` contains a nontrivial line segment
(`wp-reinhardt-s-conjecture.R1.H1`), step R1:
1. Unconditional geometric certification (`parallelogram_boundary_segment_body` and
   `hexagon_boundary_segment_body`) that for every continuous linear equivalence `T : E ≃L[ℝ] E`,
   both centered parallelograms `T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` and centered affine-regular
   hexagons `T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}` are compact, convex,
   have nonempty interior (`Metric.ball (0 : E) (1 / 3) ⊆ H₀ ⊆ Q₀`), are origin-symmetric, and
   contain a nontrivial line segment in their topological frontier.
2. Unconditional `BddAbove` bounds for the lattice packing density sets of the reference square
   `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` and reference hexagon
   `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}`, together with `GL(2, ℝ)` pullback of
   `BddAbove` along `T : E ≃L[ℝ] E`.
3. `GL(2, ℝ)`-invariant split of the boundary-segment regime into:
   * `H1`: Centered planar parallelograms and centered affine-regular hexagons (Fedorov planar
     space-tiling centrally symmetric polygons, which achieve exact lattice packing density `1`).
   * `H2`: Remaining centrally symmetric planar convex bodies whose boundary contains a nontrivial
     line segment (including non-affine-regular symmetric hexagons, symmetric octagons, and
     Reinhardt smoothed octagon).
-/

open MeasureTheory OMA.S_wp_reinhardt_s_conjecture

namespace OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1

/-- Squared Euclidean norm on `E = EuclideanSpace ℝ (Fin 2)`. -/
lemma norm_sq_eq (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq x, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, sq]

/-- Norm of a scalar multiple of a standard basis vector in `E`. -/
lemma norm_smul_single (c : ℝ) (i : Fin 2) :
    ‖c • EuclideanSpace.single i (1 : ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    fin_cases i <;> simp
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
  rw [h1, mul_one]

/-- Area of any coordinate rectangle `[a, b] × [c, d]` in `E = EuclideanSpace ℝ (Fin 2)`. -/
lemma volume_rect (a b c d : ℝ) :
    volume {x : E | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  have hpre : WithLp.toLp 2 ⁻¹' {x : E | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d} =
      Set.univ.pi ![Set.Icc a b, Set.Icc c d] := by
    ext x
    simp [Fin.forall_fin_two]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage]
  · rw [hpre, MeasureTheory.volume_pi_pi]
    simp [Fin.prod_univ_two, Real.volume_Icc]
  · exact ((measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)).nullMeasurableSet

/-- Right-translation image `(· + v) '' A` equals preimage `(· + (-v)) ⁻¹' A`. -/
lemma image_add_eq_preimage (v : E) (A : Set E) :
    (fun x : E => x + v) '' A = (fun x : E => x + -v) ⁻¹' A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨y + -v, hy, by abel⟩

/-- Translation invariance of planar Lebesgue measure on arbitrary subsets `A : Set E`. -/
lemma volume_image_add_right (v : E) (A : Set E) :
    volume ((fun x : E => x + v) '' A) = volume A := by
  rw [image_add_eq_preimage, measure_preimage_add_right]

/-- Interior commutes with any continuous linear equivalence `T : E ≃L[ℝ] E`. -/
lemma interior_image_cle (T : E ≃L[ℝ] E) (S : Set E) :
    interior (T '' S) = T '' interior S :=
  (T.toHomeomorph.image_interior S).symm

/-- Frontier commutes with any continuous linear equivalence `T : E ≃L[ℝ] E`. -/
lemma frontier_image_cle (T : E ≃L[ℝ] E) (S : Set E) :
    frontier (T '' S) = T '' frontier S :=
  (T.toHomeomorph.image_frontier S).symm

/-- Interior commutes with right translation `x ↦ x + v`. -/
lemma interior_image_add_right (v : E) (S : Set E) :
    interior ((fun x : E => x + v) '' S) = (fun x : E => x + v) '' interior S :=
  ((Homeomorph.addRight v).image_interior S).symm

/-- Transporting a nontrivial boundary line segment along any `T : E ≃L[ℝ] E`. -/
private lemma exists_boundary_segment_image (T : E ≃L[ℝ] E) {S : Set E}
    (h : ∃ p ∈ frontier S, ∃ q ∈ frontier S, p ≠ q ∧ segment ℝ p q ⊆ frontier S) :
    ∃ p ∈ frontier (T '' S), ∃ q ∈ frontier (T '' S),
      p ≠ q ∧ segment ℝ p q ⊆ frontier (T '' S) := by
  rcases h with ⟨p, hp, q, hq, hpq, hsub⟩
  rw [frontier_image_cle]
  refine ⟨T p, ⟨p, hp, rfl⟩, T q, ⟨q, hq, rfl⟩, fun heq => hpq (T.injective heq), ?_⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨a • p + b • q, hsub ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
  rw [map_add, map_smul, map_smul]

/-- Open Euclidean ball of radius `1 / 3` around the origin lies inside the reference hexagon
(and therefore inside the reference square). -/
lemma ball_subset_hexagon :
    Metric.ball (0 : E) (1 / 3) ⊆ {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hnn : 0 ≤ ‖x‖ := norm_nonneg x
  have hsq : x 0 ^ 2 + x 1 ^ 2 < 1 / 9 := by
    have h := norm_sq_eq x
    nlinarith
  have hsum_sq : (x 0 + x 1) ^ 2 ≤ 2 / 9 := by
    nlinarith [sq_nonneg (x 0 - x 1)]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 1 + 1), sq_nonneg (x 0)]
  · nlinarith [sq_nonneg (x 1 - 1), sq_nonneg (x 0)]
  · nlinarith [sq_nonneg (x 0 + x 1 + 1)]
  · nlinarith [sq_nonneg (x 0 + x 1 - 1)]

/-- Reference square `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` is closed. -/
private lemma isClosed_square : IsClosed {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} :=
  (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
    (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)

/-- Reference square `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` is compact. -/
private lemma isCompact_square : IsCompact {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  have hsub : {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} ⊆ Metric.closedBall (0 : E) 2 := by
    intro x ⟨hx0, hx1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases abs_le.mp hx0 with ⟨hx0a, hx0b⟩
    rcases abs_le.mp hx1 with ⟨hx1a, hx1b⟩
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := norm_sq_eq x
    nlinarith [norm_nonneg x]
  exact Metric.isCompact_of_isClosed_isBounded isClosed_square
    (Metric.isBounded_closedBall.subset hsub)

/-- Reference square `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` is convex. -/
private lemma convex_square : Convex ℝ {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  intro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
  rcases abs_le.mp hx0 with ⟨hx0a, hx0b⟩
  rcases abs_le.mp hx1 with ⟨hx1a, hx1b⟩
  rcases abs_le.mp hy0 with ⟨hy0a, hy0b⟩
  rcases abs_le.mp hy1 with ⟨hy1a, hy1b⟩
  constructor
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Reference hexagon `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}` is closed. -/
private lemma isClosed_hexagon :
    IsClosed {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} :=
  (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
    ((isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const).inter
      (isClosed_le (continuous_abs.comp ((PiLp.continuous_apply 2 _ 0).add
        (PiLp.continuous_apply 2 _ 1))) continuous_const))

/-- Reference hexagon `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}` is compact. -/
private lemma isCompact_hexagon :
    IsCompact {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} :=
  IsCompact.of_isClosed_subset isCompact_square isClosed_hexagon
    (fun _ hx => ⟨hx.1, hx.2.1⟩)

/-- Reference hexagon `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}` is convex. -/
private lemma convex_hexagon :
    Convex ℝ {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} := by
  intro x ⟨hx0, hx1, hxs⟩ y ⟨hy0, hy1, hys⟩ a b ha hb hab
  rcases convex_square ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ ha hb hab with ⟨hz0, hz1⟩
  refine ⟨hz0, hz1, ?_⟩
  rcases abs_le.mp hxs with ⟨hxsa, hxsb⟩
  rcases abs_le.mp hys with ⟨hysa, hysb⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Reference square `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` has the nontrivial boundary segment from
`(1, 0)` to `(1, 1)`. -/
private lemma square_boundary_segment :
    ∃ p ∈ frontier {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1},
    ∃ q ∈ frontier {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1},
      p ≠ q ∧ segment ℝ p q ⊆ frontier {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  let Q : Set E := {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}
  let p : E := EuclideanSpace.single 0 1
  let q : E := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hpq : p ≠ q := by
    intro heq
    have h1 : p 1 = q 1 := congrArg (fun x : E => x 1) heq
    simp [p, q] at h1
  have hsub : segment ℝ p q ⊆ frontier Q := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hz0 : (a • p + b • q) 0 = 1 := by
      simp [p, q]
      linarith
    have hz1 : (a • p + b • q) 1 = b := by
      simp [p, q]
    have hzQ : a • p + b • q ∈ Q := by
      refine ⟨?_, ?_⟩
      · rw [hz0]
        norm_num
      · rw [hz1]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨subset_closure hzQ, ?_⟩
    intro hz_int
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int) with ⟨r, hr, hball⟩
    let w : E := (a • p + b • q) + (r / 2) • EuclideanSpace.single 0 (1 : ℝ)
    have hw_mem : w ∈ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_single,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hw0 : w 0 = 1 + r / 2 := by
      simp [w, hz0]
    have hw_le : w 0 ≤ 1 := (abs_le.mp hw_mem.1).2
    linarith
  exact ⟨p, hsub (left_mem_segment ℝ p q), q, hsub (right_mem_segment ℝ p q), hpq, hsub⟩

/-- Reference hexagon `{x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}` has the nontrivial
boundary segment from `(1, 0)` to `(1, -1)`. -/
private lemma hexagon_boundary_segment :
    ∃ p ∈ frontier {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1},
    ∃ q ∈ frontier {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1},
      p ≠ q ∧ segment ℝ p q ⊆ frontier {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} := by
  let S : Set E := {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}
  let p : E := EuclideanSpace.single 0 1
  let q : E := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
  have hpq : p ≠ q := by
    intro heq
    have h1 : p 1 = q 1 := congrArg (fun x : E => x 1) heq
    simp [p, q] at h1
  have hsub : segment ℝ p q ⊆ frontier S := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hz0 : (a • p + b • q) 0 = 1 := by
      simp [p, q]
      linarith
    have hz1 : (a • p + b • q) 1 = -b := by
      simp [p, q]
    have hzs : (a • p + b • q) 0 + (a • p + b • q) 1 = a := by
      rw [hz0, hz1]
      linarith
    have hzS : a • p + b • q ∈ S := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hz0]
        norm_num
      · rw [hz1]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [hzs]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨subset_closure hzS, ?_⟩
    intro hz_int
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int) with ⟨r, hr, hball⟩
    let w : E := (a • p + b • q) + (r / 2) • EuclideanSpace.single 0 (1 : ℝ)
    have hw_mem : w ∈ S := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_single,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hw0 : w 0 = 1 + r / 2 := by
      simp [w, hz0]
    have hw_le : w 0 ≤ 1 := (abs_le.mp hw_mem.1).2
    linarith
  exact ⟨p, hsub (left_mem_segment ℝ p q), q, hsub (right_mem_segment ℝ p q), hpq, hsub⟩

/-- Every centered planar parallelogram `T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` satisfies all
geometric hypotheses of the centrally symmetric boundary-segment convex body class. -/
lemma parallelogram_boundary_segment_body (T : E ≃L[ℝ] E) :
    IsCompact (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}) ∧
    Convex ℝ (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}) ∧
    (interior (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1})).Nonempty ∧
    (∀ x ∈ T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1},
      -x ∈ T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}) ∧
    (∃ p ∈ frontier (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}),
      ∃ q ∈ frontier (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}),
      p ≠ q ∧ segment ℝ p q ⊆ frontier (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1})) := by
  refine ⟨isCompact_square.image T.continuous,
    convex_square.linear_image T.toLinearMap, ?_, ?_,
    exists_boundary_segment_image T square_boundary_segment⟩
  · rw [interior_image_cle]
    refine ⟨T 0, 0, mem_interior.mpr ⟨Metric.ball (0 : E) (1 / 3), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩, rfl⟩
    exact fun x hx => ⟨(ball_subset_hexagon hx).1, (ball_subset_hexagon hx).2.1⟩
  · rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨-x, ⟨?_, ?_⟩, map_neg T x⟩
    · simpa [abs_neg] using hx0
    · simpa [abs_neg] using hx1

/-- Every centered affine-regular hexagon `T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}`
satisfies all geometric hypotheses of the centrally symmetric boundary-segment convex body class. -/
lemma hexagon_boundary_segment_body (T : E ≃L[ℝ] E) :
    IsCompact (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}) ∧
    Convex ℝ (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}) ∧
    (interior (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1})).Nonempty ∧
    (∀ x ∈ T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1},
      -x ∈ T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}) ∧
    (∃ p ∈ frontier (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}),
      ∃ q ∈ frontier (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}),
      p ≠ q ∧ segment ℝ p q ⊆
        frontier (T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1})) := by
  refine ⟨isCompact_hexagon.image T.continuous,
    convex_hexagon.linear_image T.toLinearMap, ?_, ?_,
    exists_boundary_segment_image T hexagon_boundary_segment⟩
  · rw [interior_image_cle]
    exact ⟨T 0, 0, mem_interior.mpr ⟨Metric.ball (0 : E) (1 / 3), ball_subset_hexagon,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩, rfl⟩
  · rintro _ ⟨x, ⟨hx0, hx1, hxs⟩, rfl⟩
    refine ⟨-x, ⟨?_, ?_, ?_⟩, map_neg T x⟩
    · simpa [abs_neg] using hx0
    · simpa [abs_neg] using hx1
    · have hneg : (-x) 0 + (-x) 1 = -(x 0 + x 1) := by simp; ring
      rw [hneg, abs_neg]
      exact hxs

/-- Scaling of `covol` under any continuous linear equivalence `T : E ≃L[ℝ] E`. -/
private lemma covol_map (T : E ≃L[ℝ] E) (b₁ b₂ : E) :
    covol (T b₁) (T b₂) = |LinearMap.det T.toLinearMap| * covol b₁ b₂ := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have hdec : ∀ v : E, v = v 0 • e₀ + v 1 • e₁ := by
    intro v
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have hdet : LinearMap.det T.toLinearMap =
      (T e₀) 0 * (T e₁) 1 - (T e₁) 0 * (T e₀) 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis T.toLinearMap,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, e₀, e₁]
  unfold covol
  rw [hdet, ← abs_mul]
  have hb₁ : T b₁ = b₁ 0 • T e₀ + b₁ 1 • T e₁ := by
    conv_lhs => rw [hdec b₁]
    rw [map_add, map_smul, map_smul]
  have hb₂ : T b₂ = b₂ 0 • T e₀ + b₂ 1 • T e₁ := by
    conv_lhs => rw [hdec b₂]
    rw [map_add, map_smul, map_smul]
  have hb₁0 : (T b₁) 0 = b₁ 0 * (T e₀) 0 + b₁ 1 * (T e₁) 0 := by rw [hb₁]; simp
  have hb₁1 : (T b₁) 1 = b₁ 0 * (T e₀) 1 + b₁ 1 * (T e₁) 1 := by rw [hb₁]; simp
  have hb₂0 : (T b₂) 0 = b₂ 0 * (T e₀) 0 + b₂ 1 * (T e₁) 0 := by rw [hb₂]; simp
  have hb₂1 : (T b₂) 1 = b₂ 0 * (T e₀) 1 + b₂ 1 * (T e₁) 1 := by rw [hb₂]; simp
  rw [hb₁0, hb₁1, hb₂0, hb₂1]
  congr 1
  ring

/-- Every `T : E ≃L[ℝ] E` has strictly positive absolute determinant. -/
private lemma abs_det_pos (T : E ≃L[ℝ] E) :
    0 < |LinearMap.det T.toLinearMap| := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have h1 : covol (T (T.symm e₀)) (T (T.symm e₁)) =
      |LinearMap.det T.toLinearMap| * covol (T.symm e₀) (T.symm e₁) :=
    covol_map T (T.symm e₀) (T.symm e₁)
  rw [T.apply_symm_apply, T.apply_symm_apply] at h1
  have hcov_std : covol e₀ e₁ = 1 := by
    unfold covol
    simp [e₀, e₁]
  rw [hcov_std] at h1
  have hne : |LinearMap.det T.toLinearMap| ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    norm_num at h1
  exact lt_of_le_of_ne (abs_nonneg _) hne.symm

/-- Lattice packing equivariance under `T : E ≃L[ℝ] E`. -/
private lemma packs_image_iff (T : E ≃L[ℝ] E) (K : Set E) (b₁ b₂ : E) :
    Packs (T '' K) (T b₁) (T b₂) ↔ Packs K b₁ b₂ := by
  constructor
  · intro h v hv hv0
    rcases hv with ⟨m, n, rfl⟩
    have hTv_mem : T ((m : ℝ) • b₁ + (n : ℝ) • b₂) ∈ lattice (T b₁) (T b₂) :=
      ⟨m, n, by rw [map_add, map_smul, map_smul]⟩
    have hTv_ne : T ((m : ℝ) • b₁ + (n : ℝ) • b₂) ≠ 0 :=
      fun h0 => hv0 (T.injective (h0.trans (map_zero T).symm))
    have hdisj := h _ hTv_mem hTv_ne
    have hshift :
        (fun x => x + T ((m : ℝ) • b₁ + (n : ℝ) • b₂)) '' (T '' K) =
          T '' ((fun x => x + ((m : ℝ) • b₁ + (n : ℝ) • b₂)) '' K) := by
      ext y
      simp only [Set.mem_image, exists_exists_and_eq_and, ← map_add]
    rw [hshift, interior_image_cle, interior_image_cle] at hdisj
    exact (Set.disjoint_image_iff T.injective).mp hdisj
  · intro h w hw hw0
    rcases hw with ⟨m, n, rfl⟩
    let v : E := (m : ℝ) • b₁ + (n : ℝ) • b₂
    have hTw : (m : ℝ) • T b₁ + (n : ℝ) • T b₂ = T v := by
      simp [v, map_add, map_smul]
    rw [hTw] at hw0 ⊢
    have hv0 : v ≠ 0 := fun hv => hw0 (by rw [hv, map_zero])
    have hdisj := h v ⟨m, n, rfl⟩ hv0
    have hshift :
        (fun x => x + T v) '' (T '' K) = T '' ((fun x => x + v) '' K) := by
      ext y
      simp only [Set.mem_image, exists_exists_and_eq_and, ← map_add]
    rw [hshift, interior_image_cle, interior_image_cle]
    exact (Set.disjoint_image_iff T.injective).mpr hdisj

/-- Pulling back `BddAbove` of lattice packing densities from `K = T '' S` to `S`. -/
lemma bddAbove_of_image_cle (T : E ≃L[ℝ] E) {K S : Set E}
    (hKT : K = T '' S)
    (hbdd : BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂}) :
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs S b₁ b₂ ∧
      δ = (volume S).toReal / covol b₁ b₂} := by
  refine hbdd.mono ?_
  rintro δ ⟨b₁, b₂, hcov, hpack, rfl⟩
  subst hKT
  have hdet_pos : 0 < |LinearMap.det T.toLinearMap| := abs_det_pos T
  have hvol : (volume (T '' S)).toReal =
      |LinearMap.det T.toLinearMap| * (volume S).toReal := by
    have hm : volume (T '' S) =
        ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume S :=
      Measure.addHaar_image_linearMap volume T.toLinearMap S
    rw [hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdet_pos.le]
  refine ⟨T b₁, T b₂, ?_, (packs_image_iff T S b₁ b₂).mpr hpack, ?_⟩
  · rw [covol_map]
    exact mul_ne_zero hdet_pos.ne' hcov
  · rw [hvol, covol_map, mul_div_mul_left _ _ hdet_pos.ne']

/-- Cramer `2 × 2` linear equivalence mapping `(e₀, e₁)` to any `(b₁, b₂)` with `covol b₁ b₂ ≠ 0`. -/
private lemma exists_cle_of_covol_ne_zero {b₁ b₂ : E} (hcov : covol b₁ b₂ ≠ 0) :
    ∃ T : E ≃L[ℝ] E,
      T (EuclideanSpace.single 0 1) = b₁ ∧ T (EuclideanSpace.single 1 1) = b₂ := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  let d : ℝ := b₁ 0 * b₂ 1 - b₁ 1 * b₂ 0
  have hd : d ≠ 0 := by
    intro h0
    apply hcov
    unfold covol
    dsimp only [d] at h0
    rw [h0, abs_zero]
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have he₁0 : e₁ 0 = 0 := by simp [e₁]
  have he₁1 : e₁ 1 = 1 := by simp [e₁]
  let L : E ≃ₗ[ℝ] E :=
    { toFun := fun x => x 0 • b₁ + x 1 • b₂
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
      invFun := fun y =>
        ((b₂ 1 * y 0 - b₂ 0 * y 1) / d) • e₀ + ((-b₁ 1 * y 0 + b₁ 0 * y 1) / d) • e₁
      left_inv := fun x => by
        ext i
        revert i
        rw [Fin.forall_fin_two]
        constructor
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₁0,
            mul_one, mul_zero, add_zero]
          rw [div_eq_iff hd]
          dsimp only [d]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀1, he₁1,
            mul_one, mul_zero, zero_add]
          rw [div_eq_iff hd]
          dsimp only [d]
          ring
      right_inv := fun y => by
        ext i
        revert i
        rw [Fin.forall_fin_two]
        constructor
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₀1, he₁0, he₁1,
            mul_one, mul_zero, add_zero, zero_add]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
          dsimp only [d]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, he₀1, he₁0, he₁1,
            mul_one, mul_zero, add_zero, zero_add]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
          dsimp only [d]
          ring }
  refine ⟨L.toContinuousLinearEquiv, ?_, ?_⟩
  · change (e₀ 0) • b₁ + (e₀ 1) • b₂ = b₁
    simp [e₀]
  · change (e₁ 0) • b₁ + (e₁ 1) • b₂ = b₂
    simp [e₁]

/-- Every compact convex planar set packed by the standard integer lattice `ℤ²` has area `≤ 1`. -/
private lemma unit_lattice_volume_le_one {U : Set E}
    (hcomp : IsCompact U) (hconv : Convex ℝ U)
    (hpack : Packs U (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) :
    (volume U).toReal ≤ 1 := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have hvol_eq : volume U = volume (interior U) := by
    apply le_antisymm
    · have hcl : U = interior U ∪ frontier U := by
        rw [← closure_eq_interior_union_frontier, hcomp.isClosed.closure_eq]
      calc
        volume U = volume (interior U ∪ frontier U) := congrArg volume hcl
        _ ≤ volume (interior U) + volume (frontier U) := measure_union_le _ _
        _ = volume (interior U) := by rw [Convex.addHaar_frontier volume hconv, add_zero]
    · exact measure_mono interior_subset
  rcases (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hcomp.isBounded with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hcoord_le : ∀ x ∈ U, -R ≤ x 0 ∧ x 0 ≤ R ∧ -R ≤ x 1 ∧ x 1 ≤ R := by
    intro x hx
    have hnorm : ‖x‖ ≤ R := by
      have hM : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
      exact hM.trans (le_max_left R₀ 0)
    have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := (norm_sq_eq x).symm
    have hRsq : x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hgrid : ∀ M : ℕ, 1 ≤ M → ((M * M : ℕ) : ℝ) * (volume U).toReal ≤ (M + 2 * R) ^ 2 := by
    intro M _
    let I : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M
    let S : ℕ × ℕ → Set E := fun p =>
      (fun x : E => x + ((p.1 : ℝ) • e₀ + (p.2 : ℝ) • e₁)) '' interior U
    have hmeas : ∀ p ∈ I, MeasurableSet (S p) := by
      intro p _
      have hopen : IsOpen (S p) := by
        dsimp only [S]
        rw [image_add_eq_preimage]
        exact isOpen_interior.preimage (continuous_id.add continuous_const)
      exact hopen.measurableSet
    have hpdisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint S := by
      intro p _ q _ hpq
      change Disjoint (S p) (S q)
      rw [Set.disjoint_left]
      intro y hyp hyq
      rcases hyp with ⟨x₁, hx₁, rfl⟩
      rcases hyq with ⟨x₂, hx₂, heq⟩
      let v : E := (((q.1 : ℤ) - (p.1 : ℤ) : ℤ) : ℝ) • e₀ +
        (((q.2 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) • e₁
      have hv_lat : v ∈ lattice e₀ e₁ := ⟨(q.1 : ℤ) - (p.1 : ℤ), (q.2 : ℤ) - (p.2 : ℤ), rfl⟩
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hv00 : v 0 = 0 := by rw [hv0]; simp
        have hv01 : v 1 = 0 := by rw [hv0]; simp
        simp [v, e₀, e₁] at hv00 hv01
        have hpq1 : p.1 = q.1 := by
          have hreal : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
          exact_mod_cast hreal
        have hpq2 : p.2 = q.2 := by
          have hreal : (p.2 : ℝ) = (q.2 : ℝ) := by linarith
          exact_mod_cast hreal
        exact hpq (Prod.ext hpq1 hpq2)
      have hdisj := hpack v hv_lat hv_ne
      have hx₁_mem : x₁ ∈ interior ((fun x : E => x + v) '' U) := by
        rw [interior_image_add_right]
        refine ⟨x₂, hx₂, ?_⟩
        ext i
        fin_cases i
        · have hi := congrArg (fun z : E => z 0) heq
          simp [v, e₀, e₁] at hi ⊢
          linarith
        · have hi := congrArg (fun z : E => z 1) heq
          simp [v, e₀, e₁] at hi ⊢
          linarith
      exact Set.disjoint_left.mp hdisj hx₁ hx₁_mem
    have hsub_box : (⋃ p ∈ I, S p) ⊆
        {y : E | y 0 ∈ Set.Icc (-R) ((M : ℝ) + R) ∧ y 1 ∈ Set.Icc (-R) ((M : ℝ) + R)} := by
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨p, hpI, x, hx_int, rfl⟩
      rcases Finset.mem_product.mp hpI with ⟨hp1, hp2⟩
      have hp1_lt : (p.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hp1).le
      have hp2_lt : (p.2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hp2).le
      have hp1_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hp2_nn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      rcases hcoord_le x (interior_subset hx_int) with ⟨hx0a, hx0b, hx1a, hx1b⟩
      constructor
      · simp [Set.mem_Icc, e₀, e₁]
        exact ⟨by linarith, by linarith⟩
      · simp [Set.mem_Icc, e₀, e₁]
        exact ⟨by linarith, by linarith⟩
    have hsum_vol :
        ((M * M : ℕ) : ENNReal) * volume U ≤ ENNReal.ofReal ((M + 2 * R) ^ 2) := by
      have hu := measure_biUnion_finset (μ := volume) hpdisj hmeas
      have hterm : ∀ p ∈ I, volume (S p) = volume U := by
        intro p _
        dsimp only [S]
        rw [volume_image_add_right, ← hvol_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product,
        Finset.card_range, nsmul_eq_mul] at hu
      have hbox_vol :
          volume {y : E | y 0 ∈ Set.Icc (-R) ((M : ℝ) + R) ∧ y 1 ∈ Set.Icc (-R) ((M : ℝ) + R)} =
            ENNReal.ofReal ((M + 2 * R) ^ 2) := by
        rw [volume_rect, ← ENNReal.ofReal_mul (by linarith [hR_nn, Nat.cast_nonneg (α := ℝ) M])]
        congr 1
        ring
      calc
        ((M * M : ℕ) : ENNReal) * volume U = volume (⋃ p ∈ I, S p) := hu.symm
        _ ≤ volume {y : E | y 0 ∈ Set.Icc (-R) ((M : ℝ) + R) ∧
              y 1 ∈ Set.Icc (-R) ((M : ℝ) + R)} := measure_mono hsub_box
        _ = ENNReal.ofReal ((M + 2 * R) ^ 2) := hbox_vol
    have htoReal := ENNReal.toReal_mono (ENNReal.ofReal_lt_top.ne) hsum_vol
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at htoReal
    exact htoReal
  by_contra hgt1
  have hpos_eps : 0 < (volume U).toReal - 1 := by linarith
  let ε : ℝ := (volume U).toReal - 1
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 1 ((4 * R + 4 * R ^ 2 + 1) / ε))
  have hM_ge1_real : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hM1 : 1 ≤ M := by
    have : 0 < M := by exact_mod_cast (lt_trans zero_lt_one hM_ge1_real)
    omega
  have hM_bound : (4 * R + 4 * R ^ 2 + 1) / ε < (M : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hM_gt
  have hmul_eps : 4 * R + 4 * R ^ 2 + 1 < (M : ℝ) * ε :=
    (div_lt_iff₀ hpos_eps).mp hM_bound
  have hineq := hgrid M hM1
  push_cast at hineq
  have hvol_eps : (volume U).toReal = 1 + ε := by dsimp [ε]; ring
  rw [hvol_eps] at hineq
  nlinarith

/-- Universal density upper bound `≤ 1` for every lattice packing of any compact convex planar set. -/
private lemma packing_density_le_one {K : Set E} (hcomp : IsCompact K) (hconv : Convex ℝ K)
    {b₁ b₂ : E} (hcov : covol b₁ b₂ ≠ 0) (hpack : Packs K b₁ b₂) :
    (volume K).toReal / covol b₁ b₂ ≤ 1 := by
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  rcases exists_cle_of_covol_ne_zero hcov with ⟨T, hTe0, hTe1⟩
  let U : Set E := T.symm '' K
  have hTU : T '' U = K := by
    ext x
    simp [U]
  have hU_comp : IsCompact U := hcomp.image T.symm.continuous
  have hU_conv : Convex ℝ U := hconv.linear_image T.symm.toLinearMap
  have hpack_U : Packs U e₀ e₁ := by
    apply (packs_image_iff T U e₀ e₁).mp
    rwa [hTU, hTe0, hTe1]
  have hdet_pos : 0 < |LinearMap.det T.toLinearMap| := abs_det_pos T
  have hvolK : (volume K).toReal = |LinearMap.det T.toLinearMap| * (volume U).toReal := by
    have hm : volume (T '' U) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume U :=
      Measure.addHaar_image_linearMap volume T.toLinearMap U
    rw [← hTU, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdet_pos.le]
  have hcov_eq : covol b₁ b₂ = |LinearMap.det T.toLinearMap| := by
    rw [← hTe0, ← hTe1, covol_map]
    have hcov_std : covol e₀ e₁ = 1 := by
      unfold covol
      simp [e₀, e₁]
    rw [hcov_std, mul_one]
  rw [hvolK, hcov_eq, mul_div_cancel_left₀ _ hdet_pos.ne']
  exact unit_lattice_volume_le_one hU_comp hU_conv hpack_U

/-- Unconditional `BddAbove` for the packing-density set of the reference square. -/
private lemma bddAbove_square :
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧
      Packs {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} b₁ b₂ ∧
      δ = (volume {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}).toReal / covol b₁ b₂} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨b₁, b₂, hcov, hpack, rfl⟩
  exact packing_density_le_one isCompact_square convex_square hcov hpack

/-- Unconditional `BddAbove` for the packing-density set of the reference hexagon. -/
private lemma bddAbove_hexagon :
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧
      Packs {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} b₁ b₂ ∧
      δ = (volume {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}).toReal / covol b₁ b₂} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨b₁, b₂, hcov, hpack, rfl⟩
  exact packing_density_le_one isCompact_hexagon convex_hexagon hcov hpack

/-- Centered planar parallelograms and centered affine-regular hexagons (Fedorov planar
space-tiling centrally symmetric polygons). -/
def H1 : Prop :=
  ∀ K : Set E,
    (0 < smoothedOctagonDensity ∧ smoothedOctagonDensity < 1) →
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧
      Packs {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1} b₁ b₂ ∧
      δ = (volume {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}).toReal / covol b₁ b₂} →
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧
      Packs {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1} b₁ b₂ ∧
      δ = (volume {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}).toReal / covol b₁ b₂} →
    (∀ T : E ≃L[ℝ] E, latticePackingDensity (T '' K) = latticePackingDensity K) →
    ((∃ T : E ≃L[ℝ] E, K = T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}) ∨
      (∃ T : E ≃L[ℝ] E, K = T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1})) →
    smoothedOctagonDensity ≤ latticePackingDensity K

/-- Remaining centrally symmetric planar convex bodies whose boundary `frontier K` contains a
nontrivial line segment (including non-affine-regular symmetric hexagons, symmetric octagons, and
Reinhardt smoothed octagon). -/
def H2 : Prop :=
  ∀ K : Set E,
    IsCompact K →
    Convex ℝ K →
    (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) →
    (0 < smoothedOctagonDensity ∧ smoothedOctagonDensity < 1) →
    BddAbove {δ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂} →
    latticePackingDensity K ≤ 1 →
    (∀ T : E ≃L[ℝ] E, latticePackingDensity (T '' K) = latticePackingDensity K) →
    (∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧ segment ℝ p q ⊆ frontier K) →
    ¬ ((∃ T : E ≃L[ℝ] E, K = T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}) ∨
      (∃ T : E ≃L[ℝ] E, K = T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1})) →
    smoothedOctagonDensity ≤ latticePackingDensity K

theorem main : H1 → H2 → OMA.R_wp_reinhardt_s_conjecture_R1.H1 := by
  intro h1 h2 K hcomp hconv hne hsymm hbounds hbdd hle1 hgl2 hseg
  by_cases hfed : (∃ T : E ≃L[ℝ] E, K = T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1}) ∨
      (∃ T : E ≃L[ℝ] E, K = T '' {x : E | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1})
  · exact h1 K hbounds bddAbove_square bddAbove_hexagon hgl2 hfed
  · exact h2 K hcomp hconv hne hsymm hbounds hbdd hle1 hgl2 hseg hfed

end OMA.R_wp_reinhardt_s_conjecture_R1_H1_R1
