import OMAReductions.R_opg_edge_unfolding_convex_polyhedra_R1

/-!
# Complete Tetrahedron Star-Unfolding Discharge for `opg-edge-unfolding-convex-polyhedra.R1.H1`

This reduction unconditionally resolves Dürer's edge-unfolding conjecture for all
three-dimensional tetrahedra (`P.vertices.card = 4`) inside the simplicial regime
`OMA.R_opg_edge_unfolding_convex_polyhedra_R1.H1`, and splits the remaining simplicial
convex polyhedra (`5 ≤ P.vertices.card`) into triangular bipyramids (`P.vertices.card = 5`,
`H1`) and simplicial polyhedra with at least `6` vertices (`H2`).

Key components of the tetrahedron proof:
1. **Affine independence and complete face/edge structure**: From nonemptiness of
   `interior (convexHull ℝ P.vertices)` and `P.vertices.card = 4`, the three edge vectors
   from any vertex are linearly independent in `ℝ³`. Consequently every 3-element subset of
   `P.vertices` is a facet (`IsFacet P`) and every 2-element subset is an edge (`IsEdge P`).
2. **Star spanning tree**: Cutting the three edges `{D, A}, {D, B}, {D, C}` incident to one
   vertex `D` forms a spanning tree `IsSpanningTree P C`.
3. **Rigid Gram–Schmidt hinge unfolding**: We embed the base triangle `{A, B, C}`
   counterclockwise in `ℝ²` and rigidly hinge each lateral face `{A, B, D}`, `{B, C, D}`,
   `{C, A, D}` outward across the corresponding base edge using orthonormal 2-frames.
   Agreement across all uncut edges and `IsometryOn` follow directly from frame orthonormality.
4. **Strict trihedral angle sum `< 2π` and linear half-plane separation**: Using strict
   Cauchy–Schwarz on orthogonal projections in `ℝ³`, we prove `∠BAC + ∠BAD + ∠CAD < 2π`
   at every base vertex. This produces an explicit separating line `θ = max 0 (α₀ + α₂ - π)`
   between every pair of adjacent lateral triangles, while base-vs-lateral pairs are separated
   by their shared edge lines. Hence all `6` pairs of unfolded triangle interiors are disjoint.
-/

namespace OMA.R_opg_edge_unfolding_convex_polyhedra_R1_H1_R1

open OMA.S_opg_edge_unfolding_convex_polyhedra
open scoped BigOperators RealInnerProductSpace

/-! ### Part 1: 2D Half-Plane Separation and Linear-Algebra Primitives -/

/-- Counterclockwise 90° rotation in `Point2 = ℝ²`. -/
private def rotCCW (v : Point2) : Point2 :=
  WithLp.toLp 2 ![-v 1, v 0]

/-- Clockwise 90° rotation in `Point2 = ℝ²`. -/
private def rotCW (v : Point2) : Point2 :=
  WithLp.toLp 2 ![v 1, -v 0]

private lemma rotCW_eq_neg_rotCCW (v : Point2) : rotCW v = -rotCCW v := by
  ext i; fin_cases i <;> simp [rotCW, rotCCW]

private lemma inner_self_rotCCW (v : Point2) : ⟪v, rotCCW v⟫ = 0 := by
  simp [rotCCW, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private lemma inner_self_rotCW (v : Point2) : ⟪v, rotCW v⟫ = 0 := by
  rw [rotCW_eq_neg_rotCCW, inner_neg_right, inner_self_rotCCW, neg_zero]

private lemma norm_rotCCW (v : Point2) : ‖rotCCW v‖ = ‖v‖ := by
  have hsq : ‖rotCCW v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [rotCCW, Fin.sum_univ_two, add_comm]
  nlinarith [norm_nonneg (rotCCW v), norm_nonneg v]

private lemma norm_rotCW (v : Point2) : ‖rotCW v‖ = ‖v‖ := by
  rw [rotCW_eq_neg_rotCCW, norm_neg, norm_rotCCW]

private lemma rotCCW_rotCCW (v : Point2) : rotCCW (rotCCW v) = -v := by
  ext i; fin_cases i <;> simp [rotCCW]

private lemma rotCW_neg (v : Point2) : rotCW (-v) = rotCCW v := by
  ext i; fin_cases i <;> simp [rotCW, rotCCW]

private lemma rotCCW_smul (c : ℝ) (v : Point2) : rotCCW (c • v) = c • rotCCW v := by
  ext i; fin_cases i <;> simp [rotCCW]

private lemma rotCCW_add (u v : Point2) : rotCCW (u + v) = rotCCW u + rotCCW v := by
  ext i; fin_cases i <;> simp [rotCCW]; ring

/-- Two sets in `Point2` separated by a nonzero linear functional have disjoint convex-hull
interiors. -/
private lemma disjoint_interior_convexHull_of_sep {T₁ T₂ : Set Point2} {n : Point2} {c : ℝ}
    (hn : n ≠ 0) (h1 : ∀ x ∈ T₁, ⟪n, x⟫ ≤ c) (h2 : ∀ y ∈ T₂, c ≤ ⟪n, y⟫) :
    Disjoint (interior (convexHull ℝ T₁)) (interior (convexHull ℝ T₂)) := by
  have hconv1 : ∀ x ∈ convexHull ℝ T₁, ⟪n, x⟫ ≤ c := by
    have hsub : convexHull ℝ T₁ ⊆ {x : Point2 | ⟪n, x⟫ ≤ c} := by
      refine convexHull_min h1 ?_
      intro x hx y hy a b ha hb hab
      change ⟪n, a • x + b • y⟫ ≤ c
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hx' : ⟪n, x⟫ ≤ c := hx
      have hy' : ⟪n, y⟫ ≤ c := hy
      have ha' : a * ⟪n, x⟫ ≤ a * c := mul_le_mul_of_nonneg_left hx' ha
      have hb' : b * ⟪n, y⟫ ≤ b * c := mul_le_mul_of_nonneg_left hy' hb
      have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
    exact fun x hx => hsub hx
  have hconv2 : ∀ y ∈ convexHull ℝ T₂, c ≤ ⟪n, y⟫ := by
    have hsub : convexHull ℝ T₂ ⊆ {y : Point2 | c ≤ ⟪n, y⟫} := by
      refine convexHull_min h2 ?_
      intro x hx y hy a b ha hb hab
      change c ≤ ⟪n, a • x + b • y⟫
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hx' : c ≤ ⟪n, x⟫ := hx
      have hy' : c ≤ ⟪n, y⟫ := hy
      have ha' : a * c ≤ a * ⟪n, x⟫ := mul_le_mul_of_nonneg_left hx' ha
      have hb' : b * c ≤ b * ⟪n, y⟫ := mul_le_mul_of_nonneg_left hy' hb
      have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
    exact fun y hy => hsub hy
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp1 hp2
  obtain ⟨ε₁, hε₁, hball1⟩ := hp1
  obtain ⟨ε₂, hε₂, hball2⟩ := hp2
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  let q₁ : Point2 := p + (ε₁ / (2 * ‖n‖)) • n
  have hq₁_ball : q₁ ∈ Metric.ball p ε₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hrew : q₁ - p = (ε₁ / (2 * ‖n‖)) • n := by simp [q₁]
    rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ε₁ / (2 * ‖n‖) * ‖n‖ = ε₁ / 2 := by field_simp [ne_of_gt hn_pos]
    linarith
  have hq₁_le : ⟪n, q₁⟫ ≤ c := hconv1 q₁ (hball1 hq₁_ball)
  have hp_lt : ⟪n, p⟫ < c := by
    have hcalc : ⟪n, q₁⟫ = ⟪n, p⟫ + (ε₁ / (2 * ‖n‖)) * ‖n‖ ^ 2 := by
      simp only [q₁, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < (ε₁ / (2 * ‖n‖)) * ‖n‖ ^ 2 := by positivity
    linarith
  let q₂ : Point2 := p - (ε₂ / (2 * ‖n‖)) • n
  have hq₂_ball : q₂ ∈ Metric.ball p ε₂ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hrew : q₂ - p = -((ε₂ / (2 * ‖n‖)) • n) := by simp [q₂, sub_eq_add_neg]
    rw [hrew, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ε₂ / (2 * ‖n‖) * ‖n‖ = ε₂ / 2 := by field_simp [ne_of_gt hn_pos]
    linarith
  have hq₂_ge : c ≤ ⟪n, q₂⟫ := hconv2 q₂ (hball2 hq₂_ball)
  have hp_gt : c < ⟪n, p⟫ := by
    have hcalc : ⟪n, q₂⟫ = ⟪n, p⟫ - (ε₂ / (2 * ‖n‖)) * ‖n‖ ^ 2 := by
      simp only [q₂, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < (ε₂ / (2 * ‖n‖)) * ‖n‖ ^ 2 := by positivity
    linarith
  linarith

/-! ### Part 2: Strict Trihedral Angle Sum `< 2π` and Vertex-Sector Separation -/

/-- Angle between two vectors in `ℝ³` via `Real.arccos`. -/
private noncomputable def ang3 (x y : Point3) : ℝ :=
  Real.arccos (⟪x, y⟫ / (‖x‖ * ‖y‖))

/-- Two linearly independent vectors in `ℝ³` have strict angle in `(0, π)`. -/
private lemma ang3_mem_Ioo {x y : Point3}
    (hind : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    0 < ang3 x y ∧ ang3 x y < Real.pi := by
  have hx : x ≠ 0 := fun h => by have := (hind 1 0 (by simp [h])).1; norm_num at this
  have hy : y ≠ 0 := fun h => by have := (hind 0 1 (by simp [h])).2; norm_num at this
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsub_ne : ‖y‖ • x - ‖x‖ • y ≠ 0 := by
    intro h
    have h' : ‖y‖ • x + (-‖x‖) • y = 0 := by simpa [sub_eq_add_neg] using h
    have := (hind ‖y‖ (-‖x‖) h').1
    linarith
  have hadd_ne : ‖y‖ • x + ‖x‖ • y ≠ 0 := by
    intro h
    have := (hind ‖y‖ ‖x‖ h).1
    linarith
  have hsq_sub : 0 < ‖‖y‖ • x - ‖x‖ • y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hsub_ne) 2
  have hsq_add : 0 < ‖‖y‖ • x + ‖x‖ • y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hadd_ne) 2
  have hexp_sub : ‖‖y‖ • x - ‖x‖ • y‖ ^ 2 = 2 * ‖x‖ * ‖y‖ * (‖x‖ * ‖y‖ - ⟪x, y⟫) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
    simp only [RCLike.conj_to_real]; ring
  have hexp_add : ‖‖y‖ • x + ‖x‖ • y‖ ^ 2 = 2 * ‖x‖ * ‖y‖ * (‖x‖ * ‖y‖ + ⟪x, y⟫) := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
    simp only [RCLike.conj_to_real]; ring
  have h2xy : 0 < 2 * ‖x‖ * ‖y‖ := by positivity
  have hlt1 : ⟪x, y⟫ < ‖x‖ * ‖y‖ := by nlinarith
  have hgt1 : -(‖x‖ * ‖y‖) < ⟪x, y⟫ := by nlinarith
  have hdiv_lt : ⟪x, y⟫ / (‖x‖ * ‖y‖) < 1 := (div_lt_one (mul_pos hnx hny)).mpr hlt1
  have hdiv_gt : -1 < ⟪x, y⟫ / (‖x‖ * ‖y‖) := by
    rw [lt_div_iff₀ (mul_pos hnx hny)]; linarith
  unfold ang3
  constructor
  · rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (le_of_lt hdiv_gt) hdiv_lt le_rfl
  · rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos le_rfl hdiv_gt (le_of_lt hdiv_lt)

/-- Strict trihedral angle sum `< 2π` for three linearly independent vectors in `ℝ³`. -/
private lemma trihedral_angle_sum_lt_two_pi {u v w : Point3}
    (hind : ∀ a b c : ℝ, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    ang3 u v + ang3 u w + ang3 v w < 2 * Real.pi := by
  have hu : u ≠ 0 := fun h => by have := (hind 1 0 0 (by simp [h])).1; norm_num at this
  have hv : v ≠ 0 := fun h => by have := (hind 0 1 0 (by simp [h])).2.1; norm_num at this
  have hw : w ≠ 0 := fun h => by have := (hind 0 0 1 (by simp [h])).2.2; norm_num at this
  let u' : Point3 := ‖u‖⁻¹ • u
  let v' : Point3 := ‖v‖⁻¹ • v
  let w' : Point3 := ‖w‖⁻¹ • w
  have hu' : ‖u'‖ = 1 := by simp [u', norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hv' : ‖v'‖ = 1 := by simp [v', norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hw' : ‖w'‖ = 1 := by simp [w', norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hind' : ∀ a b c : ℝ, a • u' + b • v' + c • w' = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h
    have h' : (a * ‖u‖⁻¹) • u + (b * ‖v‖⁻¹) • v + (c * ‖w‖⁻¹) • w = 0 := by
      simpa [u', v', w', smul_smul] using h
    obtain ⟨ha, hb, hc⟩ := hind _ _ _ h'
    exact ⟨(mul_eq_zero.mp ha).resolve_right (inv_ne_zero (norm_ne_zero_iff.mpr hu)),
      (mul_eq_zero.mp hb).resolve_right (inv_ne_zero (norm_ne_zero_iff.mpr hv)),
      (mul_eq_zero.mp hc).resolve_right (inv_ne_zero (norm_ne_zero_iff.mpr hw))⟩
  have hang_uv : ang3 u v = Real.arccos ⟪u', v'⟫ := by
    unfold ang3; congr 1
    simp only [u', v', inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]
  have hang_uw : ang3 u w = Real.arccos ⟪u', w'⟫ := by
    unfold ang3; congr 1
    simp only [u', w', inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hw]
  have hang_vw : ang3 v w = Real.arccos ⟪v', w'⟫ := by
    unfold ang3; congr 1
    simp only [v', w', inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [norm_ne_zero_iff.mpr hv, norm_ne_zero_iff.mpr hw]
  have h1 := ang3_mem_Ioo (x := u) (y := v) fun a b h => by
    have := hind a b 0 (by simpa using h); exact ⟨this.1, this.2.1⟩
  have h2 := ang3_mem_Ioo (x := u) (y := w) fun a c h => by
    have := hind a 0 c (by simpa using h); exact ⟨this.1, this.2.2⟩
  have h3 := ang3_mem_Ioo (x := v) (y := w) fun b c h => by
    have := hind 0 b c (by simpa using h); exact ⟨this.2.1, this.2.2⟩
  set α₀ := ang3 u v
  set α₁ := ang3 u w
  set α₂ := ang3 v w
  set a := Real.pi - α₀
  set b := Real.pi - α₁
  suffices hlt : α₂ < a + b by linarith
  by_cases hpi : Real.pi ≤ a + b
  · linarith [h3.2]
  · push Not at hpi
    have hunit_inner : ∀ {x y : Point3}, ‖x‖ = 1 → ‖y‖ = 1 → -1 ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ 1 := by
      intro x y hx hy
      have habs := abs_real_inner_le_norm x y
      rw [hx, hy, mul_one] at habs
      exact abs_le.mp habs
    have hcos_uv : Real.cos α₀ = ⟪u', v'⟫ := by
      rw [show α₀ = Real.arccos ⟪u', v'⟫ from hang_uv]
      have hb := hunit_inner hu' hv'
      exact Real.cos_arccos hb.1 hb.2
    have hcos_uw : Real.cos α₁ = ⟪u', w'⟫ := by
      rw [show α₁ = Real.arccos ⟪u', w'⟫ from hang_uw]
      have hb := hunit_inner hu' hw'
      exact Real.cos_arccos hb.1 hb.2
    have hcos_vw : Real.cos α₂ = ⟪v', w'⟫ := by
      rw [show α₂ = Real.arccos ⟪v', w'⟫ from hang_vw]
      have hb := hunit_inner hv' hw'
      exact Real.cos_arccos hb.1 hb.2
    have hcos_a : Real.cos a = -⟪u', v'⟫ := by rw [show a = Real.pi - α₀ from rfl, Real.cos_pi_sub, hcos_uv]
    have hcos_b : Real.cos b = -⟪u', w'⟫ := by rw [show b = Real.pi - α₁ from rfl, Real.cos_pi_sub, hcos_uw]
    let vP : Point3 := v' - ⟪u', v'⟫ • u'
    let wP : Point3 := w' - ⟪u', w'⟫ • u'
    have hvP_sq : ‖vP‖ ^ 2 = Real.sin a ^ 2 := by
      have h1' : ‖vP‖ ^ 2 = 1 - ⟪u', v'⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [vP, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu', hv', real_inner_comm u' v']
        ring
      have hsc := Real.sin_sq_add_cos_sq a
      rw [hcos_a] at hsc; linarith
    have hwP_sq : ‖wP‖ ^ 2 = Real.sin b ^ 2 := by
      have h1' : ‖wP‖ ^ 2 = 1 - ⟪u', w'⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [wP, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu', hw', real_inner_comm u' w']
        ring
      have hsc := Real.sin_sq_add_cos_sq b
      rw [hcos_b] at hsc; linarith
    have hsin_a_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.2]) (by linarith [h1.1])
    have hsin_b_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith [h2.2]) (by linarith [h2.1])
    have hvP_norm : ‖vP‖ = Real.sin a := by nlinarith [norm_nonneg vP]
    have hwP_norm : ‖wP‖ = Real.sin b := by nlinarith [norm_nonneg wP]
    have hinner_vwP : ⟪vP, wP⟫ = ⟪v', w'⟫ - ⟪u', v'⟫ * ⟪u', w'⟫ := by
      simp only [vP, wP, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu', real_inner_comm u' v']
      ring
    have hcomb_ne : ‖wP‖ • vP + ‖vP‖ • wP ≠ 0 := by
      intro h0
      have hlin : (-(‖wP‖ * ⟪u', v'⟫ + ‖vP‖ * ⟪u', w'⟫)) • u' + ‖wP‖ • v' + ‖vP‖ • w' = 0 := by
        have hrew : (-(‖wP‖ * ⟪u', v'⟫ + ‖vP‖ * ⟪u', w'⟫)) • u' + ‖wP‖ • v' + ‖vP‖ • w' =
            ‖wP‖ • vP + ‖vP‖ • wP := by
          simp only [vP, wP, smul_sub, smul_smul, neg_add, add_smul, neg_smul]; abel
        rw [hrew, h0]
      have hw0 := (hind' _ _ _ hlin).2.1
      rw [hwP_norm] at hw0; linarith
    have hsq_pos : 0 < ‖‖wP‖ • vP + ‖vP‖ • wP‖ ^ 2 := pow_pos (norm_pos_iff.mpr hcomb_ne) 2
    have hexp : ‖‖wP‖ • vP + ‖vP‖ • wP‖ ^ 2 = 2 * ‖vP‖ * ‖wP‖ * (‖vP‖ * ‖wP‖ + ⟪vP, wP⟫) := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm vP wP]
      simp only [RCLike.conj_to_real]; ring
    have hstrict : -(‖vP‖ * ‖wP‖) < ⟪vP, wP⟫ := by
      have hpos : 0 < 2 * ‖vP‖ * ‖wP‖ := by rw [hvP_norm, hwP_norm]; positivity
      nlinarith
    have hcos_lt : Real.cos (a + b) < Real.cos α₂ := by
      rw [Real.cos_add, hcos_a, hcos_b, hcos_vw]
      rw [hvP_norm, hwP_norm, hinner_vwP] at hstrict
      linarith
    by_contra hge
    push Not at hge
    have hle := Real.strictAntiOn_cos.antitoneOn
      (⟨by linarith [h1.2, h2.2], le_of_lt hpi⟩ : a + b ∈ Set.Icc 0 Real.pi)
      (⟨le_of_lt h3.1, le_of_lt h3.2⟩ : α₂ ∈ Set.Icc 0 Real.pi) hge
    linarith

/-- Generic vertex-sector separation lemma: two triangles sharing vertex `O` on opposite sides
of a base angle `α₀` with `α₀ + α₁ + α₂ < 2π` have disjoint interiors. -/
private lemma sep_triangles_at_vertex {O P Q R₁ R₂ f₁ f₂ : Point2}
    {lP lQ l₁ l₂ α₀ α₁ α₂ : ℝ}
    (hf1 : ‖f₁‖ = 1) (hf2 : ‖f₂‖ = 1) (h12 : ⟪f₁, f₂⟫ = 0)
    (hlP : 0 < lP) (hlQ : 0 < lQ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hα₀ : 0 < α₀ ∧ α₀ < Real.pi) (hα₁ : 0 < α₁ ∧ α₁ < Real.pi) (hα₂ : 0 < α₂ ∧ α₂ < Real.pi)
    (hsum : α₀ + α₁ + α₂ < 2 * Real.pi)
    (hP : P - O = lP • f₁)
    (hQ : Q - O = lQ • (Real.cos α₀ • f₁ + Real.sin α₀ • f₂))
    (hR₁ : R₁ - O = l₁ • (Real.cos α₁ • f₁ - Real.sin α₁ • f₂))
    (hR₂ : R₂ - O = l₂ • (Real.cos (α₀ + α₂) • f₁ + Real.sin (α₀ + α₂) • f₂)) :
    Disjoint (interior (convexHull ℝ ({O, P, R₁} : Set Point2)))
             (interior (convexHull ℝ ({O, Q, R₂} : Set Point2))) := by
  let θ : ℝ := max 0 (α₀ + α₂ - Real.pi)
  have hθ0 : 0 ≤ θ := le_max_left _ _
  have hθα₀ : θ ≤ α₀ := max_le (le_of_lt hα₀.1) (by linarith [hα₂.2])
  have hθpi1 : θ ≤ Real.pi - α₁ := max_le (by linarith [hα₁.2]) (by linarith)
  have hθge2 : α₀ + α₂ - Real.pi ≤ θ := le_max_right _ _
  have h21 : ⟪f₂, f₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  let n : Point2 := (-Real.sin θ) • f₁ + Real.cos θ • f₂
  have hn_ne : n ≠ 0 := by
    intro h0
    have hsq : ‖n‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [n, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf1, hf2, h12, h21]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h0, norm_zero] at hsq; norm_num at hsq
  have hinner_basis : ∀ x y : ℝ, ⟪n, x • f₁ + y • f₂⟫ = y * Real.cos θ - x * Real.sin θ := by
    intro x y
    simp only [n, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf1, hf2, h12, h21]
    ring
  refine disjoint_interior_convexHull_of_sep (c := ⟪n, O⟫) hn_ne ?_ ?_
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxO | hxP | hxR
    · rw [hxO]
    · rw [hxP]
      have hcalc : ⟪n, P - O⟫ = -lP * Real.sin θ := by
        rw [hP, show lP • f₁ = lP • f₁ + (0 : ℝ) • f₂ by simp, hinner_basis]; ring
      rw [inner_sub_right] at hcalc
      have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [hα₀.2])
      nlinarith
    · rw [hxR]
      have hcalc : ⟪n, R₁ - O⟫ = -l₁ * Real.sin (θ + α₁) := by
        rw [hR₁, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, hinner_basis,
          Real.sin_add]; ring
      rw [inner_sub_right] at hcalc
      have hsin : 0 ≤ Real.sin (θ + α₁) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα₁.1]) (by linarith)
      nlinarith
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hyO | hyQ | hyR
    · rw [hyO]
    · rw [hyQ]
      have hcalc : ⟪n, Q - O⟫ = lQ * Real.sin (α₀ - θ) := by
        rw [hQ, smul_add, smul_smul, smul_smul, hinner_basis, Real.sin_sub]; ring
      rw [inner_sub_right] at hcalc
      have hsin : 0 ≤ Real.sin (α₀ - θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hα₀.2])
      nlinarith
    · rw [hyR]
      have hcalc : ⟪n, R₂ - O⟫ = l₂ * Real.sin (α₀ + α₂ - θ) := by
        rw [hR₂, smul_add, smul_smul, smul_smul, hinner_basis, Real.sin_sub]; ring
      rw [inner_sub_right] at hcalc
      have hsin : 0 ≤ Real.sin (α₀ + α₂ - θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα₂.1]) (by linarith)
      nlinarith

/-! ### Part 3: Rigid Gram–Schmidt Plane Embedding -/

/-- Rigid affine map from the plane of three noncollinear points `P₃, Q₃, R₃ ∈ ℝ³`
into `ℝ²`, sending `P₃ ↦ P₂`, `Q₃ - P₃ ↦ ‖Q₃ - P₃‖ • f₁`, and placing `R₃` in the
`+f₂` half-plane relative to `(f₁, f₂)`. -/
private noncomputable def placeTri (P₃ Q₃ R₃ : Point3) (P₂ f₁ f₂ : Point2) (x : Point3) : Point2 :=
  let e₁ : Point3 := ‖Q₃ - P₃‖⁻¹ • (Q₃ - P₃)
  let u : Point3 := (R₃ - P₃) - ⟪e₁, R₃ - P₃⟫ • e₁
  let e₂ : Point3 := ‖u‖⁻¹ • u
  P₂ + ⟪e₁, x - P₃⟫ • f₁ + ⟪e₂, x - P₃⟫ • f₂

private lemma placeTri_isometryOn {P₃ Q₃ R₃ : Point3} {P₂ f₁ f₂ : Point2}
    (hind : ∀ a b : ℝ, a • (Q₃ - P₃) + b • (R₃ - P₃) = 0 → a = 0 ∧ b = 0)
    (hf1 : ‖f₁‖ = 1) (hf2 : ‖f₂‖ = 1) (h12 : ⟪f₁, f₂⟫ = 0) :
    IsometryOn (placeTri P₃ Q₃ R₃ P₂ f₁ f₂) (convexHull ℝ ({P₃, Q₃, R₃} : Set Point3)) := by
  have hQP : Q₃ - P₃ ≠ 0 := fun h => by have := (hind 1 0 (by simp [h])).1; norm_num at this
  let e₁ : Point3 := ‖Q₃ - P₃‖⁻¹ • (Q₃ - P₃)
  let u : Point3 := (R₃ - P₃) - ⟪e₁, R₃ - P₃⟫ • e₁
  let e₂ : Point3 := ‖u‖⁻¹ • u
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hQP)]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hlin : (-(⟪e₁, R₃ - P₃⟫ * ‖Q₃ - P₃‖⁻¹)) • (Q₃ - P₃) + (1 : ℝ) • (R₃ - P₃) = 0 := by
      have hrew : (-(⟪e₁, R₃ - P₃⟫ * ‖Q₃ - P₃‖⁻¹)) • (Q₃ - P₃) + (1 : ℝ) • (R₃ - P₃) = u := by
        simp only [u, e₁, smul_smul, one_smul, neg_smul]; abel
      rw [hrew, hu0]
    have := (hind _ _ hlin).2; norm_num at this
  have he2_norm : ‖e₂‖ = 1 := by simp [e₂, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have he12 : ⟪e₁, e₂⟫ = 0 := by
    simp only [e₂, u, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, he1_norm]
    ring
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he12
  have hf21 : ⟪f₂, f₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hspan_mem : ∀ x ∈ convexHull ℝ ({P₃, Q₃, R₃} : Set Point3),
      ∃ α β : ℝ, x - P₃ = α • e₁ + β • e₂ := by
    intro x hx
    have hsub : convexHull ℝ ({P₃, Q₃, R₃} : Set Point3) ⊆
        {z : Point3 | ∃ α β : ℝ, z - P₃ = α • e₁ + β • e₂} := by
      refine convexHull_min ?_ ?_
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hzP | hzQ | hzR
        · rw [hzP]; exact ⟨0, 0, by simp⟩
        · rw [hzQ]; exact ⟨‖Q₃ - P₃‖, 0, by simp [e₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hQP)]⟩
        · rw [hzR]; exact ⟨⟪e₁, R₃ - P₃⟫, ‖u‖, by
            simp only [e₂, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_ne), one_smul, u]
            abel⟩
      · rintro z₁ ⟨α₁, β₁, h1⟩ z₂ ⟨α₂, β₂, h2⟩ a b _ _ hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, ?_⟩
        have hrew : a • z₁ + b • z₂ - P₃ = a • (z₁ - P₃) + b • (z₂ - P₃) := by
          rw [smul_sub, smul_sub]
          have : a • P₃ + b • P₃ = P₃ := by rw [← add_smul, hab, one_smul]
          calc a • z₁ + b • z₂ - P₃ = a • z₁ + b • z₂ - (a • P₃ + b • P₃) := by rw [this]
            _ = (a • z₁ - a • P₃) + (b • z₂ - b • P₃) := by abel
        rw [hrew, h1, h2]
        simp only [smul_add, smul_smul, add_smul]; abel
    exact hsub hx
  intro x hx y hy
  obtain ⟨α₁, β₁, hx_eq⟩ := hspan_mem x hx
  obtain ⟨α₂, β₂, hy_eq⟩ := hspan_mem y hy
  have hxy_eq : x - y = (α₁ - α₂) • e₁ + (β₁ - β₂) • e₂ := by
    calc x - y = (x - P₃) - (y - P₃) := by abel
      _ = (α₁ • e₁ + β₁ • e₂) - (α₂ • e₁ + β₂ • e₂) := by rw [hx_eq, hy_eq]
      _ = (α₁ - α₂) • e₁ + (β₁ - β₂) • e₂ := by simp only [sub_smul]; abel
  have hdiff : placeTri P₃ Q₃ R₃ P₂ f₁ f₂ x - placeTri P₃ Q₃ R₃ P₂ f₁ f₂ y =
      (α₁ - α₂) • f₁ + (β₁ - β₂) • f₂ := by
    have h1 : ⟪e₁, x - P₃⟫ - ⟪e₁, y - P₃⟫ = α₁ - α₂ := by
      rw [hx_eq, hy_eq]
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he1_norm, he12]
      ring
    have h2 : ⟪e₂, x - P₃⟫ - ⟪e₂, y - P₃⟫ = β₁ - β₂ := by
      rw [hx_eq, hy_eq]
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he2_norm, he21]
      ring
    change (P₂ + ⟪e₁, x - P₃⟫ • f₁ + ⟪e₂, x - P₃⟫ • f₂) -
        (P₂ + ⟪e₁, y - P₃⟫ • f₁ + ⟪e₂, y - P₃⟫ • f₂) = _
    rw [← h1, ← h2]
    simp only [sub_smul]; abel
  rw [dist_eq_norm, dist_eq_norm]
  have hsq1 : ‖placeTri P₃ Q₃ R₃ P₂ f₁ f₂ x - placeTri P₃ Q₃ R₃ P₂ f₁ f₂ y‖ ^ 2 =
      (α₁ - α₂) ^ 2 + (β₁ - β₂) ^ 2 := by
    rw [hdiff, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf1, hf2, h12, hf21]
    ring
  have hsq2 : ‖x - y‖ ^ 2 = (α₁ - α₂) ^ 2 + (β₁ - β₂) ^ 2 := by
    rw [hxy_eq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, he1_norm, he2_norm, he12, he21]
    ring
  nlinarith [norm_nonneg (placeTri P₃ Q₃ R₃ P₂ f₁ f₂ x - placeTri P₃ Q₃ R₃ P₂ f₁ f₂ y),
    norm_nonneg (x - y)]

private lemma placeTri_P (P₃ Q₃ R₃ : Point3) (P₂ f₁ f₂ : Point2) :
    placeTri P₃ Q₃ R₃ P₂ f₁ f₂ P₃ = P₂ := by
  simp [placeTri]

private lemma placeTri_Q {P₃ Q₃ R₃ : Point3} (P₂ f₁ f₂ : Point2)
    (hind : ∀ a b : ℝ, a • (Q₃ - P₃) + b • (R₃ - P₃) = 0 → a = 0 ∧ b = 0) :
    placeTri P₃ Q₃ R₃ P₂ f₁ f₂ Q₃ = P₂ + ‖Q₃ - P₃‖ • f₁ := by
  have hQP : Q₃ - P₃ ≠ 0 := fun h => by have := (hind 1 0 (by simp [h])).1; norm_num at this
  have hQPn : ‖Q₃ - P₃‖ ≠ 0 := norm_ne_zero_iff.mpr hQP
  let e₁ : Point3 := ‖Q₃ - P₃‖⁻¹ • (Q₃ - P₃)
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ hQPn]
  have h1 : ⟪e₁, Q₃ - P₃⟫ = ‖Q₃ - P₃‖ := by
    simp only [e₁, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    field_simp [hQPn]
  have h2 : ⟪(R₃ - P₃) - ⟪e₁, R₃ - P₃⟫ • e₁, Q₃ - P₃⟫ = 0 := by
    set w : Point3 := R₃ - P₃
    have he1_qp : Q₃ - P₃ = ‖Q₃ - P₃‖ • e₁ := by
      simp [e₁, smul_smul, mul_inv_cancel₀ hQPn]
    rw [he1_qp]
    simp only [inner_sub_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he1_norm, real_inner_comm e₁ w]
    ring
  change P₂ + ⟪e₁, Q₃ - P₃⟫ • f₁ +
    ⟪‖(R₃ - P₃) - ⟪e₁, R₃ - P₃⟫ • e₁‖⁻¹ • ((R₃ - P₃) - ⟪e₁, R₃ - P₃⟫ • e₁), Q₃ - P₃⟫ • f₂ = _
  rw [h1, inner_smul_left, RCLike.conj_to_real, h2, mul_zero, zero_smul, add_zero]

private lemma placeTri_R_polar {P₃ Q₃ R₃ : Point3} (P₂ f₁ f₂ : Point2)
    (hind : ∀ a b : ℝ, a • (Q₃ - P₃) + b • (R₃ - P₃) = 0 → a = 0 ∧ b = 0) :
    placeTri P₃ Q₃ R₃ P₂ f₁ f₂ R₃ - P₂ =
      ‖R₃ - P₃‖ • (Real.cos (ang3 (Q₃ - P₃) (R₃ - P₃)) • f₁ +
        Real.sin (ang3 (Q₃ - P₃) (R₃ - P₃)) • f₂) := by
  have hQP : Q₃ - P₃ ≠ 0 := fun h => by have := (hind 1 0 (by simp [h])).1; norm_num at this
  have hRP : R₃ - P₃ ≠ 0 := fun h => by have := (hind 0 1 (by simp [h])).2; norm_num at this
  have hQPn : ‖Q₃ - P₃‖ ≠ 0 := norm_ne_zero_iff.mpr hQP
  have hRPn : ‖R₃ - P₃‖ ≠ 0 := norm_ne_zero_iff.mpr hRP
  let e₁ : Point3 := ‖Q₃ - P₃‖⁻¹ • (Q₃ - P₃)
  let u : Point3 := (R₃ - P₃) - ⟪e₁, R₃ - P₃⟫ • e₁
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ hQPn]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hlin : (-(⟪e₁, R₃ - P₃⟫ * ‖Q₃ - P₃‖⁻¹)) • (Q₃ - P₃) + (1 : ℝ) • (R₃ - P₃) = 0 := by
      have hrew : (-(⟪e₁, R₃ - P₃⟫ * ‖Q₃ - P₃‖⁻¹)) • (Q₃ - P₃) + (1 : ℝ) • (R₃ - P₃) = u := by
        simp only [u, e₁, smul_smul, one_smul, neg_smul]; abel
      rw [hrew, hu0]
    have := (hind _ _ hlin).2; norm_num at this
  have hα := ang3_mem_Ioo hind
  have hcos : Real.cos (ang3 (Q₃ - P₃) (R₃ - P₃)) = ⟪Q₃ - P₃, R₃ - P₃⟫ / (‖Q₃ - P₃‖ * ‖R₃ - P₃‖) := by
    unfold ang3
    have habs : |⟪Q₃ - P₃, R₃ - P₃⟫| ≤ ‖Q₃ - P₃‖ * ‖R₃ - P₃‖ := abs_real_inner_le_norm _ _
    have hpos : 0 < ‖Q₃ - P₃‖ * ‖R₃ - P₃‖ := mul_pos (norm_pos_iff.mpr hQP) (norm_pos_iff.mpr hRP)
    exact Real.cos_arccos (by rw [le_div_iff₀ hpos]; linarith [neg_le_of_abs_le habs])
      (by rw [div_le_iff₀ hpos]; linarith [le_trans (le_abs_self _) habs])
  have hc1 : ⟪e₁, R₃ - P₃⟫ = ‖R₃ - P₃‖ * Real.cos (ang3 (Q₃ - P₃) (R₃ - P₃)) := by
    rw [hcos]; simp only [e₁, inner_smul_left, RCLike.conj_to_real]
    field_simp [hQPn, hRPn]
  have hu_sq : ‖u‖ ^ 2 = (‖R₃ - P₃‖ * Real.sin (ang3 (Q₃ - P₃) (R₃ - P₃))) ^ 2 := by
    have h1 : ‖u‖ ^ 2 = ‖R₃ - P₃‖ ^ 2 - ⟪e₁, R₃ - P₃⟫ ^ 2 := by
      set w : Point3 := R₃ - P₃
      change ‖w - ⟪e₁, w⟫ • e₁‖ ^ 2 = ‖w‖ ^ 2 - ⟪e₁, w⟫ ^ 2
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he1_norm, real_inner_comm e₁ w]
      ring
    rw [h1, hc1]
    have hsc := Real.sin_sq_add_cos_sq (ang3 (Q₃ - P₃) (R₃ - P₃))
    nlinarith
  have hsin_pos : 0 < Real.sin (ang3 (Q₃ - P₃) (R₃ - P₃)) :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hu_norm : ‖u‖ = ‖R₃ - P₃‖ * Real.sin (ang3 (Q₃ - P₃) (R₃ - P₃)) := by
    have hnn : 0 ≤ ‖R₃ - P₃‖ * Real.sin (ang3 (Q₃ - P₃) (R₃ - P₃)) :=
      mul_nonneg (norm_nonneg _) (le_of_lt hsin_pos)
    nlinarith [norm_nonneg u]
  have hc2 : ⟪‖u‖⁻¹ • u, R₃ - P₃⟫ = ‖u‖ := by
    have hu_inner : ⟪u, R₃ - P₃⟫ = ‖u‖ ^ 2 := by
      set w : Point3 := R₃ - P₃
      change ⟪w - ⟪e₁, w⟫ • e₁, w⟫ = ‖w - ⟪e₁, w⟫ • e₁‖ ^ 2
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he1_norm, real_inner_comm e₁ w]
      ring
    rw [inner_smul_left, RCLike.conj_to_real, hu_inner]
    field_simp [norm_ne_zero_iff.mpr hu_ne]
  change (P₂ + ⟪e₁, R₃ - P₃⟫ • f₁ + ⟪‖u‖⁻¹ • u, R₃ - P₃⟫ • f₂) - P₂ = _
  rw [hc1, hc2, hu_norm, smul_add, smul_smul, smul_smul]
  abel

/-- Polar expansion of a CCW base triangle at any of its three vertices. -/
private lemma polar_base_vertex {P₃ Q₃ S₃ : Point3} {P₂ Q₂ S₂ u : Point2}
    (hi : ∀ a b : ℝ, a • (Q₃ - P₃) + b • (S₃ - P₃) = 0 → a = 0 ∧ b = 0)
    (hq : ‖Q₂ - P₂‖ = ‖Q₃ - P₃‖) (hs : ‖S₂ - P₂‖ = ‖S₃ - P₃‖) (hsq : ‖S₂ - Q₂‖ = ‖S₃ - Q₃‖)
    (hu : u = ‖Q₂ - P₂‖⁻¹ • (Q₂ - P₂)) (hpos : 0 < ⟪rotCCW (Q₂ - P₂), S₂ - P₂⟫) :
    S₂ - P₂ = ‖S₃ - P₃‖ • (Real.cos (ang3 (Q₃ - P₃) (S₃ - P₃)) • u +
      Real.sin (ang3 (Q₃ - P₃) (S₃ - P₃)) • rotCCW u) := by
  have hQP_ne : Q₃ - P₃ ≠ 0 := fun h => by have := (hi 1 0 (by simp [h])).1; norm_num at this
  have hSP_ne : S₃ - P₃ ≠ 0 := fun h => by have := (hi 0 1 (by simp [h])).2; norm_num at this
  have hQ2_ne : Q₂ - P₂ ≠ 0 := fun h => hQP_ne (norm_eq_zero.mp (hq ▸ (by rw [h, norm_zero])))
  have hu_n : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hQ2_ne)]
  have horth_exp : ∀ v : Point2, v = ⟪u, v⟫ • u + ⟪rotCCW u, v⟫ • rotCCW u := by
    intro v
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_n]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
    ext i; fin_cases i
    · simp only [rotCCW, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta]
      linear_combination -(v.ofLp 0) * hu2
    · simp only [rotCCW, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.mk_one]
      linear_combination -(v.ofLp 1) * hu2
  have hinner_eq : ⟪Q₂ - P₂, S₂ - P₂⟫ = ⟪Q₃ - P₃, S₃ - P₃⟫ := by
    have h1 : ‖S₂ - Q₂‖ ^ 2 = ‖S₂ - P₂‖ ^ 2 + ‖Q₂ - P₂‖ ^ 2 - 2 * ⟪Q₂ - P₂, S₂ - P₂⟫ := by
      have hrew : S₂ - Q₂ = (S₂ - P₂) - (Q₂ - P₂) := by abel
      rw [hrew, norm_sub_sq_real, real_inner_comm (Q₂ - P₂) (S₂ - P₂)]; ring
    have h2 : ‖S₃ - Q₃‖ ^ 2 = ‖S₃ - P₃‖ ^ 2 + ‖Q₃ - P₃‖ ^ 2 - 2 * ⟪Q₃ - P₃, S₃ - P₃⟫ := by
      have hrew : S₃ - Q₃ = (S₃ - P₃) - (Q₃ - P₃) := by abel
      rw [hrew, norm_sub_sq_real, real_inner_comm (Q₃ - P₃) (S₃ - P₃)]; ring
    rw [hq, hs, hsq] at h1; linarith
  have hcos : Real.cos (ang3 (Q₃ - P₃) (S₃ - P₃)) = ⟪Q₃ - P₃, S₃ - P₃⟫ / (‖Q₃ - P₃‖ * ‖S₃ - P₃‖) := by
    unfold ang3
    have habs := abs_real_inner_le_norm (Q₃ - P₃) (S₃ - P₃)
    have hp : 0 < ‖Q₃ - P₃‖ * ‖S₃ - P₃‖ := mul_pos (norm_pos_iff.mpr hQP_ne) (norm_pos_iff.mpr hSP_ne)
    exact Real.cos_arccos (by rw [le_div_iff₀ hp]; linarith [neg_le_of_abs_le habs])
      (by rw [div_le_iff₀ hp]; linarith [le_trans (le_abs_self _) habs])
  have hc1 : ⟪u, S₂ - P₂⟫ = ‖S₃ - P₃‖ * Real.cos (ang3 (Q₃ - P₃) (S₃ - P₃)) := by
    rw [hu, inner_smul_left, RCLike.conj_to_real, hinner_eq, hq, hcos]
    field_simp [norm_ne_zero_iff.mpr hQP_ne, norm_ne_zero_iff.mpr hSP_ne]
  have hc2_pos : 0 < ⟪rotCCW u, S₂ - P₂⟫ := by
    rw [hu, rotCCW_smul, inner_smul_left, RCLike.conj_to_real]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hQ2_ne)) hpos
  have hrot_u_comm : ⟪rotCCW u, u⟫ = 0 := by rw [real_inner_comm]; exact inner_self_rotCCW u
  have hc2_sq : ⟪rotCCW u, S₂ - P₂⟫ ^ 2 = (‖S₃ - P₃‖ * Real.sin (ang3 (Q₃ - P₃) (S₃ - P₃))) ^ 2 := by
    have hnorm_exp : ‖S₂ - P₂‖ ^ 2 = ⟪u, S₂ - P₂⟫ ^ 2 + ⟪rotCCW u, S₂ - P₂⟫ ^ 2 := by
      conv_lhs => rw [horth_exp (S₂ - P₂)]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu_n, norm_rotCCW,
        inner_self_rotCCW, hrot_u_comm]
      ring
    rw [hs, hc1] at hnorm_exp
    have hsc := Real.sin_sq_add_cos_sq (ang3 (Q₃ - P₃) (S₃ - P₃))
    nlinarith
  have hα := ang3_mem_Ioo hi
  have hsin_pos : 0 < Real.sin (ang3 (Q₃ - P₃) (S₃ - P₃)) := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hc2 : ⟪rotCCW u, S₂ - P₂⟫ = ‖S₃ - P₃‖ * Real.sin (ang3 (Q₃ - P₃) (S₃ - P₃)) := by
    have hnn : 0 ≤ ‖S₃ - P₃‖ * Real.sin (ang3 (Q₃ - P₃) (S₃ - P₃)) :=
      mul_nonneg (norm_nonneg _) (le_of_lt hsin_pos)
    nlinarith
  conv_lhs => rw [horth_exp (S₂ - P₂)]
  rw [hc1, hc2, smul_add, smul_smul, smul_smul]

/-- Polar position of the apex `D` placed across the incoming CCW edge `S → P` in the frame `(u, rotCCW u)` at `P`. -/
private lemma polar_incoming_lateral {P₃ Q₃ S₃ D : Point3} {P₂ S₂ u v : Point2}
    (hi0 : ∀ a b : ℝ, a • (Q₃ - P₃) + b • (S₃ - P₃) = 0 → a = 0 ∧ b = 0)
    (hi_in : ∀ a b : ℝ, a • (P₃ - S₃) + b • (D - S₃) = 0 → a = 0 ∧ b = 0)
    (hi_at : ∀ a b : ℝ, a • (S₃ - P₃) + b • (D - P₃) = 0 → a = 0 ∧ b = 0)
    (hs : ‖S₂ - P₂‖ = ‖S₃ - P₃‖)
    (hv : v = ‖P₂ - S₂‖⁻¹ • (P₂ - S₂))
    (hSP_pol : S₂ - P₂ = ‖S₃ - P₃‖ • (Real.cos (ang3 (Q₃ - P₃) (S₃ - P₃)) • u +
      Real.sin (ang3 (Q₃ - P₃) (S₃ - P₃)) • rotCCW u)) :
    placeTri S₃ P₃ D S₂ v (rotCW v) D - P₂ =
      ‖D - P₃‖ • (Real.cos (ang3 (Q₃ - P₃) (S₃ - P₃) + ang3 (S₃ - P₃) (D - P₃)) • u +
        Real.sin (ang3 (Q₃ - P₃) (S₃ - P₃) + ang3 (S₃ - P₃) (D - P₃)) • rotCCW u) := by
  have hSP_ne : S₃ - P₃ ≠ 0 := fun h => by have := (hi0 0 1 (by simp [h])).2; norm_num at this
  have hSPn : ‖S₃ - P₃‖ ≠ 0 := norm_ne_zero_iff.mpr hSP_ne
  have hPS_norm : ‖P₂ - S₂‖ = ‖S₃ - P₃‖ := by rw [norm_sub_rev, hs]
  have hPS3_norm : ‖P₃ - S₃‖ = ‖S₃ - P₃‖ := norm_sub_rev P₃ S₃
  set α₀ := ang3 (Q₃ - P₃) (S₃ - P₃)
  set α₂ := ang3 (S₃ - P₃) (D - P₃)
  let g₁ : Point2 := Real.cos α₀ • u + Real.sin α₀ • rotCCW u
  have hv_eq : v = -g₁ := by
    have h1 : P₂ - S₂ = -(S₂ - P₂) := (neg_sub S₂ P₂).symm
    rw [hv, hPS_norm, h1, hSP_pol, smul_neg, smul_smul, inv_mul_cancel₀ hSPn, one_smul]
  have hrotCW_v : rotCW v = -Real.sin α₀ • u + Real.cos α₀ • rotCCW u := by
    rw [hv_eq, rotCW_neg]
    simp only [g₁, rotCCW_add, rotCCW_smul, rotCCW_rotCCW, smul_neg, neg_smul]; abel
  have hR_S := placeTri_R_polar (P₃ := S₃) (Q₃ := P₃) (R₃ := D) S₂ v (rotCW v) hi_in
  have hdiff_S : placeTri S₃ P₃ D S₂ v (rotCW v) D - P₂ =
      (placeTri S₃ P₃ D S₂ v (rotCW v) D - S₂) - (P₂ - S₂) := by abel
  have hPS_vec : P₂ - S₂ = ‖S₃ - P₃‖ • v := by
    rw [hv, hPS_norm, smul_smul, mul_inv_cancel₀ hSPn, one_smul]
  have hDP_ne : D - P₃ ≠ 0 := fun h => by have := (hi_at 0 1 (by simp [h])).2; norm_num at this
  have hDS_ne : D - S₃ ≠ 0 := fun h => by have := (hi_in 0 1 (by simp [h])).2; norm_num at this
  have hcos_in : Real.cos (ang3 (P₃ - S₃) (D - S₃)) =
      ⟪P₃ - S₃, D - S₃⟫ / (‖P₃ - S₃‖ * ‖D - S₃‖) := by
    unfold ang3
    have habs := abs_real_inner_le_norm (P₃ - S₃) (D - S₃)
    have hp : 0 < ‖P₃ - S₃‖ * ‖D - S₃‖ :=
      mul_pos (by rw [hPS3_norm]; exact norm_pos_iff.mpr hSP_ne) (norm_pos_iff.mpr hDS_ne)
    exact Real.cos_arccos (by rw [le_div_iff₀ hp]; linarith [neg_le_of_abs_le habs])
      (by rw [div_le_iff₀ hp]; linarith [le_trans (le_abs_self _) habs])
  have hcos_at : Real.cos α₂ = ⟪S₃ - P₃, D - P₃⟫ / (‖S₃ - P₃‖ * ‖D - P₃‖) := by
    unfold α₂ ang3
    have habs := abs_real_inner_le_norm (S₃ - P₃) (D - P₃)
    have hp : 0 < ‖S₃ - P₃‖ * ‖D - P₃‖ := mul_pos (norm_pos_iff.mpr hSP_ne) (norm_pos_iff.mpr hDP_ne)
    exact Real.cos_arccos (by rw [le_div_iff₀ hp]; linarith [neg_le_of_abs_le habs])
      (by rw [div_le_iff₀ hp]; linarith [le_trans (le_abs_self _) habs])
  have hc_v : ‖D - S₃‖ * Real.cos (ang3 (P₃ - S₃) (D - S₃)) - ‖S₃ - P₃‖ =
      -(‖D - P₃‖ * Real.cos α₂) := by
    rw [hcos_in, hcos_at, hPS3_norm]
    have hrel : ⟪P₃ - S₃, D - S₃⟫ - ‖S₃ - P₃‖ ^ 2 = -⟪S₃ - P₃, D - P₃⟫ := by
      have h1 : P₃ - S₃ = -(S₃ - P₃) := (neg_sub S₃ P₃).symm
      have h2 : D - S₃ = (D - P₃) - (S₃ - P₃) := by abel
      rw [h1, h2, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]; ring
    field_simp [hSPn, norm_ne_zero_iff.mpr hDS_ne, norm_ne_zero_iff.mpr hDP_ne]
    linarith
  have hs_v : ‖D - S₃‖ * Real.sin (ang3 (P₃ - S₃) (D - S₃)) = ‖D - P₃‖ * Real.sin α₂ := by
    have hsq_eq : (‖D - S₃‖ * Real.sin (ang3 (P₃ - S₃) (D - S₃))) ^ 2 =
        (‖D - P₃‖ * Real.sin α₂) ^ 2 := by
      have hsc1 := Real.sin_sq_add_cos_sq (ang3 (P₃ - S₃) (D - S₃))
      have hsc2 := Real.sin_sq_add_cos_sq α₂
      have hlaw : ‖D - S₃‖ ^ 2 = ‖D - P₃‖ ^ 2 + ‖S₃ - P₃‖ ^ 2 - 2 * ⟪S₃ - P₃, D - P₃⟫ := by
        have h2 : D - S₃ = (D - P₃) - (S₃ - P₃) := by abel
        rw [h2, norm_sub_sq_real, real_inner_comm (S₃ - P₃) (D - P₃)]; ring
      have hdot : ⟪S₃ - P₃, D - P₃⟫ = ‖S₃ - P₃‖ * (‖D - P₃‖ * Real.cos α₂) := by
        rw [hcos_at]; field_simp [hSPn, norm_ne_zero_iff.mpr hDP_ne]
      have hs1_eq : (‖D - S₃‖ * Real.sin (ang3 (P₃ - S₃) (D - S₃))) ^ 2 =
          ‖D - S₃‖ ^ 2 - (‖D - S₃‖ * Real.cos (ang3 (P₃ - S₃) (D - S₃))) ^ 2 := by
        linear_combination ‖D - S₃‖ ^ 2 * hsc1
      have hs2_eq : (‖D - P₃‖ * Real.sin α₂) ^ 2 =
          ‖D - P₃‖ ^ 2 - (‖D - P₃‖ * Real.cos α₂) ^ 2 := by
        linear_combination ‖D - P₃‖ ^ 2 * hsc2
      have hsq_c : (‖D - S₃‖ * Real.cos (ang3 (P₃ - S₃) (D - S₃)) - ‖S₃ - P₃‖) ^ 2 =
          (-(‖D - P₃‖ * Real.cos α₂)) ^ 2 := congrArg (· ^ 2) hc_v
      linear_combination hs1_eq - hs2_eq + hlaw - 2 * hdot - hsq_c - 2 * ‖S₃ - P₃‖ * hc_v
    have h1 := ang3_mem_Ioo hi_in
    have h2 := ang3_mem_Ioo hi_at
    have hs1 : 0 < Real.sin (ang3 (P₃ - S₃) (D - S₃)) := Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2
    have hs2 : 0 < Real.sin α₂ := Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2
    have hnn1 : 0 ≤ ‖D - S₃‖ * Real.sin (ang3 (P₃ - S₃) (D - S₃)) := mul_nonneg (norm_nonneg _) (le_of_lt hs1)
    have hnn2 : 0 ≤ ‖D - P₃‖ * Real.sin α₂ := mul_nonneg (norm_nonneg _) (le_of_lt hs2)
    nlinarith
  rw [hdiff_S, hR_S, hPS_vec, smul_add, smul_smul, smul_smul]
  have hstep1 : (‖D - S₃‖ * Real.cos (ang3 (P₃ - S₃) (D - S₃))) • v +
      (‖D - S₃‖ * Real.sin (ang3 (P₃ - S₃) (D - S₃))) • rotCW v - ‖S₃ - P₃‖ • v =
      (-(‖D - P₃‖ * Real.cos α₂)) • v + (‖D - P₃‖ * Real.sin α₂) • rotCW v := by
    rw [← hc_v, hs_v, sub_smul]; abel
  rw [hstep1, hrotCW_v, hv_eq]
  simp only [g₁, smul_neg, neg_smul, smul_add, smul_smul, Real.cos_add, Real.sin_add]
  module

/-- Base triangle vs. outward-hinged lateral triangle have disjoint interiors across their shared edge. -/
private lemma base_lateral_disjoint {P₃ Q₃ D : Point3} {P₂ Q₂ S₂ u : Point2}
    (hi : ∀ a b : ℝ, a • (Q₃ - P₃) + b • (D - P₃) = 0 → a = 0 ∧ b = 0)
    (hu : u = ‖Q₂ - P₂‖⁻¹ • (Q₂ - P₂)) (hu_n : ‖u‖ = 1)
    (hpos : 0 < ⟪rotCCW (Q₂ - P₂), S₂ - P₂⟫) :
    Disjoint (interior (convexHull ℝ ({P₂, Q₂, S₂} : Set Point2)))
             (interior (convexHull ℝ ({P₂, Q₂, placeTri P₃ Q₃ D P₂ u (rotCW u) D} : Set Point2))) := by
  have hQ2_ne : Q₂ - P₂ ≠ 0 := fun h => by
    have h0 : rotCCW (Q₂ - P₂) = 0 := by rw [h]; ext i; fin_cases i <;> simp [rotCCW]
    rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  have hn_ne : rotCW u ≠ 0 := fun h => by
    have := norm_rotCW u; rw [h, norm_zero, hu_n] at this; norm_num at this
  have hQP_orth : ⟪rotCW u, Q₂ - P₂⟫ = 0 := by
    have hrew : Q₂ - P₂ = ‖Q₂ - P₂‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hQ2_ne), one_smul]
    rw [hrew, inner_smul_right, real_inner_comm, inner_self_rotCW, mul_zero]
  have hS_le : ⟪rotCW u, S₂ - P₂⟫ ≤ 0 := by
    rw [rotCW_eq_neg_rotCCW, hu, rotCCW_smul, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
    have : 0 < ‖Q₂ - P₂‖⁻¹ * ⟪rotCCW (Q₂ - P₂), S₂ - P₂⟫ :=
      mul_pos (inv_pos.mpr (norm_pos_iff.mpr hQ2_ne)) hpos
    linarith
  have hD_ge : 0 ≤ ⟪rotCW u, placeTri P₃ Q₃ D P₂ u (rotCW u) D - P₂⟫ := by
    have hcomm : ⟪rotCW u, u⟫ = 0 := by rw [real_inner_comm]; exact inner_self_rotCW u
    rw [placeTri_R_polar P₂ u (rotCW u) hi, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, hcomm, real_inner_self_eq_norm_sq, norm_rotCW, hu_n]
    have hα := ang3_mem_Ioo hi
    have hs : 0 < Real.sin (ang3 (Q₃ - P₃) (D - P₃)) := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
    have hd : 0 ≤ ‖D - P₃‖ := norm_nonneg _
    nlinarith
  refine disjoint_interior_convexHull_of_sep (c := ⟪rotCW u, P₂⟫) hn_ne ?_ ?_
  · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hP | hQ | hS
    · rw [hP]
    · rw [hQ]; rw [inner_sub_right] at hQP_orth; linarith
    · rw [hS]; rw [inner_sub_right] at hS_le; linarith
  · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hP | hQ | hD
    · rw [hP]
    · rw [hQ]; rw [inner_sub_right] at hQP_orth; linarith
    · rw [hD]; rw [inner_sub_right] at hD_ge; linarith

/-! ### Part 4: Tetrahedron Face/Edge Combinatorics and Complete Unfolding Proof -/

/-- For a convex polyhedron with 4 vertices `{A, B, C, D}`, the edge vectors from any vertex
are linearly independent in `ℝ³`. -/
private lemma tet_linIndep {P : ConvexPolyhedron} {A B C D : Point3}
    (hV : P.vertices = {A, B, C, D}) :
    ∀ a b c : ℝ, a • (B - A) + b • (C - A) + c • (D - A) = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  have htop : vectorSpan ℝ (P.vertices : Set Point3) = ⊤ := by
    by_contra hne
    have hlt : Module.finrank ℝ (vectorSpan ℝ (P.vertices : Set Point3)) < 3 := by
      have hle : Module.finrank ℝ (vectorSpan ℝ (P.vertices : Set Point3)) ≤ 3 := by
        simpa [finrank_euclideanSpace_fin] using
          Submodule.finrank_le (vectorSpan ℝ (P.vertices : Set Point3))
      have hne3 : Module.finrank ℝ (vectorSpan ℝ (P.vertices : Set Point3)) ≠ 3 := fun heq =>
        hne (Submodule.eq_top_of_finrank_eq (by simpa [finrank_euclideanSpace_fin] using heq))
      omega
    have horth_pos : 0 < Module.finrank ℝ (vectorSpan ℝ (P.vertices : Set Point3))ᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ (P.vertices : Set Point3))
      rw [finrank_euclideanSpace_fin] at hsum; omega
    have horth_ne : (vectorSpan ℝ (P.vertices : Set Point3))ᗮ ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at horth_pos; omega
    obtain ⟨n, hn_orth, hn_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hconst_V : ∀ x ∈ P.vertices, ⟪n, x⟫ = ⟪n, A⟫ := by
      intro x hx
      have hA : A ∈ P.vertices := by rw [hV]; simp
      have hmem : x - A ∈ vectorSpan ℝ (P.vertices : Set Point3) := vsub_mem_vectorSpan ℝ hx hA
      have h0 : ⟪x - A, n⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hn_orth
      rw [real_inner_comm, inner_sub_right] at h0; linarith
    have hconst_hull : ∀ x ∈ convexHull ℝ (P.vertices : Set Point3), ⟪n, x⟫ = ⟪n, A⟫ := by
      intro x hx
      rw [Finset.mem_convexHull'] at hx
      obtain ⟨w, _, hw1, hsum⟩ := hx
      rw [← hsum, inner_sum]
      calc ∑ y ∈ P.vertices, ⟪n, w y • y⟫
          = ∑ y ∈ P.vertices, w y * ⟪n, A⟫ := Finset.sum_congr rfl fun y hy => by
            rw [inner_smul_right, hconst_V y hy]
        _ = ⟪n, A⟫ := by rw [← Finset.sum_mul, hw1, one_mul]
    obtain ⟨p, hp⟩ := P.full_dimensional
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne0
    let q : Point3 := p + (ε / (2 * ‖n‖)) • n
    have hq_ball : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hrew : q - p = (ε / (2 * ‖n‖)) • n := by simp [q]
      rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : ε / (2 * ‖n‖) * ‖n‖ = ε / 2 := by field_simp [ne_of_gt hn_pos]
      linarith
    have hp_eq := hconst_hull p (hball (Metric.mem_ball_self hε))
    have hq_eq := hconst_hull q (hball hq_ball)
    have hcalc : ⟪n, q⟫ = ⟪n, p⟫ + (ε / (2 * ‖n‖)) * ‖n‖ ^ 2 := by
      simp only [q, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < (ε / (2 * ‖n‖)) * ‖n‖ ^ 2 := by positivity
    linarith
  let v : Fin 3 → Point3 := ![B - A, C - A, D - A]
  have hspan_top : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply le_antisymm le_top
    rw [← htop]
    rw [show vectorSpan ℝ (P.vertices : Set Point3) =
      Submodule.span ℝ ((P.vertices : Set Point3) -ᵥ (P.vertices : Set Point3)) from rfl,
      Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hmem_v : ∀ z ∈ P.vertices, z - A ∈ Submodule.span ℝ (Set.range v) := by
      intro z hz
      rw [hV] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h2 | h3 | h4
      · rw [h1, sub_self]; exact Submodule.zero_mem _
      · rw [h2]; exact Submodule.subset_span ⟨0, rfl⟩
      · rw [h3]; exact Submodule.subset_span ⟨1, rfl⟩
      · rw [h4]; exact Submodule.subset_span ⟨2, rfl⟩
    change x - y ∈ Submodule.span ℝ (Set.range v)
    rw [show x - y = (x - A) - (y - A) by abel]
    exact Submodule.sub_mem _ (hmem_v x hx) (hmem_v y hy)
  have hli : LinearIndependent ℝ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_top.symm)
      (by simp)
  intro a b c h
  have hsum : ∑ i : Fin 3, (![a, b, c] i) • v i = 0 := by
    simpa [Fin.sum_univ_three, v] using h
  have hall := Fintype.linearIndependent_iff.mp hli ![a, b, c] hsum
  exact ⟨hall 0, hall 1, hall 2⟩

/-- Linear independence is preserved under permuting the 4 vertices of a tetrahedron. -/
private lemma linIndep_perm {A B C D : Point3}
    (h : ∀ a b c : ℝ, a • (B - A) + b • (C - A) + c • (D - A) = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    (∀ a b c : ℝ, a • (C - B) + b • (A - B) + c • (D - B) = 0 → a = 0 ∧ b = 0 ∧ c = 0) ∧
    (∀ a b c : ℝ, a • (A - C) + b • (B - C) + c • (D - C) = 0 → a = 0 ∧ b = 0 ∧ c = 0) ∧
    (∀ a b c : ℝ, a • (B - A) + b • (D - A) + c • (C - A) = 0 → a = 0 ∧ b = 0 ∧ c = 0) := by
  refine ⟨fun a b c h0 => ?_, fun a b c h0 => ?_, fun a b c h0 => ?_⟩
  · have h' : (-(a + b + c)) • (B - A) + a • (C - A) + c • (D - A) = 0 := by
      have hrew : (-(a + b + c)) • (B - A) + a • (C - A) + c • (D - A) =
          a • (C - B) + b • (A - B) + c • (D - B) := by
        simp only [smul_sub, neg_add, add_smul, neg_smul]; abel
      rw [hrew, h0]
    obtain ⟨h1, h2, h3⟩ := h _ _ _ h'
    exact ⟨h2, by linarith, h3⟩
  · have h' : b • (B - A) + (-(a + b + c)) • (C - A) + c • (D - A) = 0 := by
      have hrew : b • (B - A) + (-(a + b + c)) • (C - A) + c • (D - A) =
          a • (A - C) + b • (B - C) + c • (D - C) := by
        simp only [smul_sub, neg_add, add_smul, neg_smul]; abel
      rw [hrew, h0]
    obtain ⟨h1, h2, h3⟩ := h _ _ _ h'
    exact ⟨by linarith, h1, h3⟩
  · have h' : a • (B - A) + c • (C - A) + b • (D - A) = 0 := by
      rw [← h0]; abel
    obtain ⟨h1, h2, h3⟩ := h _ _ _ h'
    exact ⟨h1, h3, h2⟩

/-- Every 3-element subset of a tetrahedron is a facet (`IsFacet P`). -/
private lemma tet_isFacet {P : ConvexPolyhedron} {X Y Z W : Point3}
    (hV : P.vertices = {X, Y, Z, W})
    (hind : ∀ a b c : ℝ, a • (Y - X) + b • (Z - X) + c • (W - X) = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    IsFacet P {X, Y, Z} := by
  have hXY : X ≠ Y := fun h => by have := (hind 1 0 0 (by simp [h])).1; norm_num at this
  have hXZ : X ≠ Z := fun h => by have := (hind 0 1 0 (by simp [h])).2.1; norm_num at this
  have hYZ : Y ≠ Z := fun h => by
    have h0 : (1 : ℝ) • (Y - X) + (-1 : ℝ) • (Z - X) + (0 : ℝ) • (W - X) = 0 := by
      rw [h]; simp
    have := (hind 1 (-1) 0 h0).1; norm_num at this
  have hcard3 : ({X, Y, Z} : Finset Point3).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hXY, hXZ]), Finset.card_pair hYZ]
  have hsub : ({X, Y, Z} : Finset Point3) ⊆ P.vertices := by
    rw [hV]; intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl <;> simp
  let U : Submodule ℝ Point3 := Submodule.span ℝ {Y - X, Z - X}
  have hU_le2 : Module.finrank ℝ U ≤ 2 := by
    have h1 : U = Submodule.span ℝ ({Y - X} : Set Point3) ⊔ Submodule.span ℝ ({Z - X} : Set Point3) := by
      rw [← Submodule.span_union]; rfl
    rw [h1]
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {Y - X}) (Submodule.span ℝ {Z - X})
    have h3 : Module.finrank ℝ (Submodule.span ℝ {Y - X}) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr hXY.symm)
    have h4 : Module.finrank ℝ (Submodule.span ℝ {Z - X}) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr hXZ.symm)
    omega
  have horth_pos : 0 < Module.finrank ℝ Uᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace_fin] at hsum; omega
  have horth_ne : Uᗮ ≠ ⊥ := fun h => by rw [h, finrank_bot] at horth_pos; omega
  obtain ⟨n₀, hn₀_orth, hn₀_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hn₀_Y : ⟪n₀, Y - X⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_insert (Y - X) _)) hn₀_orth
  have hn₀_Z : ⟪n₀, Z - X⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hn₀_orth
  have hn₀_W_ne : ⟪n₀, W - X⟫ ≠ 0 := by
    intro h0
    have hspan_top : Submodule.span ℝ {Y - X, Z - X, W - X} = ⊤ := by
      have hli : LinearIndependent ℝ ![Y - X, Z - X, W - X] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum : g 0 • (Y - X) + g 1 • (Z - X) + g 2 • (W - X) = 0 := by
          simpa [Fin.sum_univ_three] using hg
        obtain ⟨h1, h2, h3⟩ := hind _ _ _ hsum
        intro i; fin_cases i <;> assumption
      have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![Y - X, Z - X, W - X])) = 3 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have htop' := Submodule.eq_top_of_finrank_eq (by rw [hcard, finrank_euclideanSpace_fin])
      rw [← htop']; congr 1; ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
    have hn₀_top : n₀ ∈ (Submodule.span ℝ {Y - X, Z - X, W - X})ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hsub_ker : Submodule.span ℝ {Y - X, Z - X, W - X} ≤
          LinearMap.ker (innerSL ℝ n₀).toLinearMap := by
        rw [Submodule.span_le]
        rintro z (h1 | h2 | h3)
        · rw [h1]; exact hn₀_Y
        · rw [h2]; exact hn₀_Z
        · rw [h3]; exact h0
      rw [real_inner_comm]; exact hsub_ker hu
    rw [hspan_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hn₀_top
    exact hn₀_ne0 hn₀_top
  let v : Point3 := if ⟪n₀, W - X⟫ < 0 then n₀ else -n₀
  have hv_ne0 : v ≠ 0 := by dsimp only [v]; split_ifs <;> simp [hn₀_ne0]
  have hv_Y : ⟪v, Y - X⟫ = 0 := by dsimp only [v]; split_ifs <;> simp [hn₀_Y]
  have hv_Z : ⟪v, Z - X⟫ = 0 := by dsimp only [v]; split_ifs <;> simp [hn₀_Z]
  have hv_W : ⟪v, W - X⟫ < 0 := by
    dsimp only [v]; split_ifs with h
    · exact h
    · rw [inner_neg_left]; linarith [lt_of_le_of_ne (not_lt.mp h) hn₀_W_ne.symm]
  have hv_Y' : ⟪v, Y⟫ = ⟪v, X⟫ := by rw [inner_sub_right] at hv_Y; linarith
  have hv_Z' : ⟪v, Z⟫ = ⟪v, X⟫ := by rw [inner_sub_right] at hv_Z; linarith
  have hv_W' : ⟪v, W⟫ < ⟪v, X⟫ := by rw [inner_sub_right] at hv_W; linarith
  refine ⟨hsub, v, hv_ne0, ⟪v, X⟫, ?_, ?_, by omega, ?_⟩
  · intro p hp
    rw [hV] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h1 | h2 | h3 | h4
    · rw [h1]
    · rw [h2]; linarith
    · rw [h3]; linarith
    · rw [h4]; linarith
  · ext p
    rw [hV]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h1 | h2 | h3)
      · rw [h1]; exact ⟨Or.inl rfl, rfl⟩
      · rw [h2]; exact ⟨Or.inr (Or.inl rfl), hv_Y'⟩
      · rw [h3]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hv_Z'⟩
    · rintro ⟨h1 | h2 | h3 | h4, heq⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
      · exfalso; rw [h4] at heq; linarith
  · intro hcol
    have hXmem : X ∈ (({X, Y, Z} : Finset Point3) : Set Point3) := by simp
    rw [collinear_iff_of_mem hXmem] at hcol
    obtain ⟨d, hd⟩ := hcol
    obtain ⟨rY, hrY⟩ := hd Y (by simp)
    obtain ⟨rZ, hrZ⟩ := hd Z (by simp)
    have hYeq : Y - X = rY • d := by
      have : rY • d +ᵥ X = Y := hrY.symm
      rw [vadd_eq_add] at this; exact (eq_sub_of_add_eq this).symm
    have hZeq : Z - X = rZ • d := by
      have : rZ • d +ᵥ X = Z := hrZ.symm
      rw [vadd_eq_add] at this; exact (eq_sub_of_add_eq this).symm
    have hcomb : rZ • (Y - X) + (-rY) • (Z - X) + (0 : ℝ) • (W - X) = 0 := by
      rw [hYeq, hZeq, smul_smul, smul_smul, zero_smul, add_zero, neg_mul, neg_smul, mul_comm]
      exact add_neg_cancel _
    obtain ⟨hrZ0, _, _⟩ := hind _ _ _ hcomb
    rw [hrZ0, zero_smul] at hZeq
    exact hXZ (sub_eq_zero.mp hZeq).symm

/-- Every pair of vertices in a tetrahedron forms an edge (`IsEdge P`). -/
private lemma tet_isEdge {P : ConvexPolyhedron} {X Y Z W : Point3}
    (hV : P.vertices = {X, Y, Z, W})
    (hind : ∀ a b c : ℝ, a • (Y - X) + b • (Z - X) + c • (W - X) = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    IsEdge P X Y := by
  have hXY : X ≠ Y := fun h => by have := (hind 1 0 0 (by simp [h])).1; norm_num at this
  have hXZ : X ≠ Z := fun h => by have := (hind 0 1 0 (by simp [h])).2.1; norm_num at this
  have hXW : X ≠ W := fun h => by have := (hind 0 0 1 (by simp [h])).2.2; norm_num at this
  have hYZ : Y ≠ Z := fun h => by
    have h0 : (1 : ℝ) • (Y - X) + (-1 : ℝ) • (Z - X) + (0 : ℝ) • (W - X) = 0 := by rw [h]; simp
    have := (hind 1 (-1) 0 h0).1; norm_num at this
  have hYW : Y ≠ W := fun h => by
    have h0 : (1 : ℝ) • (Y - X) + (0 : ℝ) • (Z - X) + (-1 : ℝ) • (W - X) = 0 := by rw [h]; simp
    have := (hind 1 0 (-1) h0).1; norm_num at this
  have hZW : Z ≠ W := fun h => by
    have h0 : (0 : ℝ) • (Y - X) + (1 : ℝ) • (Z - X) + (-1 : ℝ) • (W - X) = 0 := by rw [h]; simp
    have := (hind 0 1 (-1) h0).2.1; norm_num at this
  have hF1 : IsFacet P {X, Y, Z} := tet_isFacet hV hind
  have hV2 : P.vertices = {X, Y, W, Z} := by
    rw [hV]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hF2 : IsFacet P {X, Y, W} := tet_isFacet hV2 (linIndep_perm hind).2.2
  have hFne : ({X, Y, Z} : Finset Point3) ≠ {X, Y, W} := by
    intro heq
    have hZ : Z ∈ ({X, Y, W} : Finset Point3) := heq ▸ (by simp : Z ∈ ({X, Y, Z} : Finset Point3))
    simp [hXZ.symm, hYZ.symm, hZW] at hZ
  refine ⟨by rw [hV]; simp, by rw [hV]; simp, hXY, {X, Y, Z}, {X, Y, W}, hF1, hF2, hFne,
    by simp, by simp, by simp, by simp, ?_⟩
  apply Set.Subset.antisymm
  · intro p ⟨hp1, hp2⟩
    rw [Finset.mem_convexHull'] at hp1 hp2
    obtain ⟨w₁, hw1_0, hw1_sum, hp1_eq⟩ := hp1
    obtain ⟨w₂, hw2_0, hw2_sum, hp2_eq⟩ := hp2
    have hp1' : p = w₁ X • X + w₁ Y • Y + w₁ Z • Z := by
      rw [← hp1_eq, Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_pair hYZ]; abel
    have hs1 : w₁ X + w₁ Y + w₁ Z = 1 := by
      rw [← hw1_sum, Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_pair hYZ]; ring
    have hp2' : p = w₂ X • X + w₂ Y • Y + w₂ W • W := by
      rw [← hp2_eq, Finset.sum_insert (by simp [hXY, hXW]), Finset.sum_pair hYW]; abel
    have hs2 : w₂ X + w₂ Y + w₂ W = 1 := by
      rw [← hw2_sum, Finset.sum_insert (by simp [hXY, hXW]), Finset.sum_pair hYW]; ring
    have hdiff1 : p - X = w₁ Y • (Y - X) + w₁ Z • (Z - X) := by
      have hX : w₁ X = 1 - w₁ Y - w₁ Z := by linarith
      rw [hp1', hX]; simp only [smul_sub, sub_smul, one_smul]; abel
    have hdiff2 : p - X = w₂ Y • (Y - X) + w₂ W • (W - X) := by
      have hX : w₂ X = 1 - w₂ Y - w₂ W := by linarith
      rw [hp2', hX]; simp only [smul_sub, sub_smul, one_smul]; abel
    have hcomb : (w₁ Y - w₂ Y) • (Y - X) + w₁ Z • (Z - X) + (-w₂ W) • (W - X) = 0 := by
      have h0 : (w₁ Y • (Y - X) + w₁ Z • (Z - X)) - (w₂ Y • (Y - X) + w₂ W • (W - X)) = 0 := by
        rw [← hdiff1, ← hdiff2, sub_self]
      rw [← h0]; simp only [sub_smul, neg_smul]; abel
    obtain ⟨_, hZ0, _⟩ := hind _ _ _ hcomb
    rw [segment_eq_image ℝ X Y]
    refine ⟨w₁ Y, ⟨hw1_0 Y (by simp), by linarith [hw1_0 X (by simp)]⟩, ?_⟩
    have hX : w₁ X = 1 - w₁ Y := by linarith
    rw [hp1', hZ0, zero_smul, add_zero, hX]
  · refine Set.subset_inter ?_ ?_
    · rw [← convexHull_pair]; exact convexHull_mono (by intro q hq; simp at hq ⊢; tauto)
    · rw [← convexHull_pair]; exact convexHull_mono (by intro q hq; simp at hq ⊢; tauto)

/-- The star `{{D, A}, {D, B}, {D, C}}` at vertex `D` is a spanning tree of a tetrahedron. -/
private lemma tet_star_tree {P : ConvexPolyhedron} {A B C D : Point3}
    (hV : P.vertices = {A, B, C, D})
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hDA : D ≠ A) (hDB : D ≠ B) (hDC : D ≠ C) :
    IsSpanningTree P {{D, A}, {D, B}, {D, C}} := by
  let Ccut : Finset (Finset Point3) := {{D, A}, {D, B}, {D, C}}
  have hD_mem : D ∈ P.vertices := by rw [hV]; simp
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · have hV' : P.vertices = {D, A, B, C} := by
        rw [hV]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact ⟨Finset.card_pair hDA, D, by simp, A, by simp, hDA, tet_isEdge hV' (tet_linIndep hV')⟩
    · have hV' : P.vertices = {D, B, A, C} := by
        rw [hV]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact ⟨Finset.card_pair hDB, D, by simp, B, by simp, hDB, tet_isEdge hV' (tet_linIndep hV')⟩
    · have hV' : P.vertices = {D, C, A, B} := by
        rw [hV]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact ⟨Finset.card_pair hDC, D, by simp, C, by simp, hDC, tet_isEdge hV' (tet_linIndep hV')⟩
  · intro x hx y hy
    have htoD : ∀ z ∈ P.vertices,
        Relation.ReflTransGen (fun a b => a ∈ P.vertices ∧ b ∈ P.vertices ∧ ({a, b} : Finset Point3) ∈ Ccut) z D := by
      intro z hz
      rw [hV] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h2 | h3 | h4
      · rw [h1]; exact Relation.ReflTransGen.single ⟨by rw [hV]; simp, hD_mem, by
          simp only [Ccut, Finset.mem_insert, Finset.mem_singleton]; left; exact Finset.pair_comm A D⟩
      · rw [h2]; exact Relation.ReflTransGen.single ⟨by rw [hV]; simp, hD_mem, by
          simp only [Ccut, Finset.mem_insert, Finset.mem_singleton]; right; left; exact Finset.pair_comm B D⟩
      · rw [h3]; exact Relation.ReflTransGen.single ⟨by rw [hV]; simp, hD_mem, by
          simp only [Ccut, Finset.mem_insert, Finset.mem_singleton]; right; right; exact Finset.pair_comm C D⟩
      · exact h4 ▸ Relation.ReflTransGen.refl
    have hfromD : ∀ z ∈ P.vertices,
        Relation.ReflTransGen (fun a b => a ∈ P.vertices ∧ b ∈ P.vertices ∧ ({a, b} : Finset Point3) ∈ Ccut) D z := by
      intro z hz
      rw [hV] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h2 | h3 | h4
      · rw [h1]; exact Relation.ReflTransGen.single ⟨hD_mem, by rw [hV]; simp, by simp [Ccut]⟩
      · rw [h2]; exact Relation.ReflTransGen.single ⟨hD_mem, by rw [hV]; simp, by simp [Ccut]⟩
      · rw [h3]; exact Relation.ReflTransGen.single ⟨hD_mem, by rw [hV]; simp, by simp [Ccut]⟩
      · exact h4 ▸ Relation.ReflTransGen.refl
    exact (htoD x hx).trans (hfromD y hy)
  · intro e he
    have hleaf : ∀ (X : Point3), X ≠ D → (∀ e' ∈ Ccut.erase {D, X}, X ∉ e') →
        ¬ Relation.ReflTransGen (fun a b => ({a, b} : Finset Point3) ∈ Ccut.erase {D, X}) D X := by
      intro X hXD hno hreach
      have hinv : ∀ z, Relation.ReflTransGen (fun a b => ({a, b} : Finset Point3) ∈ Ccut.erase {D, X}) D z → z ≠ X := by
        intro z hz
        induction hz with
        | refl => exact hXD.symm
        | tail _ hstep _ =>
          intro hEq; subst hEq; exact hno _ hstep (by simp)
      exact hinv X hreach rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨D, A, rfl, hDA, hleaf A hDA.symm fun e' he' => ?_⟩
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he'
      simp only [Ccut, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd rfl hne
      · simp [hDA.symm, hAB]
      · simp [hDA.symm, hAC]
    · refine ⟨D, B, rfl, hDB, hleaf B hDB.symm fun e' he' => ?_⟩
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he'
      simp only [Ccut, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · simp [hDB.symm, hAB.symm]
      · exact absurd rfl hne
      · simp [hDB.symm, hBC]
    · refine ⟨D, C, rfl, hDC, hleaf C hDC.symm fun e' he' => ?_⟩
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he'
      simp only [Ccut, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · simp [hDC.symm, hAC.symm]
      · simp [hDC.symm, hBC.symm]
      · exact absurd rfl hne

/-- Every facet of a tetrahedron `{A, B, C, D}` is one of its four 3-vertex subsets. -/
private lemma tet_facets_classify {P : ConvexPolyhedron} {A B C D : Point3}
    (hcard : P.vertices.card = 4) (hV : P.vertices = {A, B, C, D})
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hDA : D ≠ A) (hDB : D ≠ B) (hDC : D ≠ C)
    (hindA : ∀ a b c : ℝ, a • (B - A) + b • (C - A) + c • (D - A) = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    ∀ F ∈ facets P, F = {A, B, C} ∨ F = {A, B, D} ∨ F = {B, C, D} ∨ F = {C, A, D} := by
  classical
  intro F hF
  have hF' : IsFacet P F := (Finset.mem_filter.mp hF).2
  obtain ⟨hFsub, v, hv0, c, _, hFeq, hFcard, _⟩ := hF'
  have hFlt4 : F.card < 4 := by
    by_contra hge4
    have hFeqV : F = P.vertices := Finset.eq_of_subset_of_card_le hFsub (by omega)
    have hall_c : ∀ x ∈ P.vertices, ⟪v, x⟫ = c := fun x hx => by
      have hxF : x ∈ F := hFeqV ▸ hx
      rw [hFeq] at hxF; exact (Finset.mem_filter.mp hxF).2
    have hA_c := hall_c A (by rw [hV]; simp)
    have hB_c := hall_c B (by rw [hV]; simp)
    have hC_c := hall_c C (by rw [hV]; simp)
    have hD_c := hall_c D (by rw [hV]; simp)
    have hli : LinearIndependent ℝ ![B - A, C - A, D - A] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      obtain ⟨h1, h2, h3⟩ := hindA (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
      intro i; fin_cases i <;> assumption
    have htop' : Submodule.span ℝ (Set.range ![B - A, C - A, D - A]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin])
    have hv_orth : v ∈ (Submodule.span ℝ (Set.range ![B - A, C - A, D - A]))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have hsub_ker : Submodule.span ℝ (Set.range ![B - A, C - A, D - A]) ≤
          LinearMap.ker (innerSL ℝ v).toLinearMap := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        fin_cases i <;> change ⟪v, _ - _⟫ = 0 <;> rw [inner_sub_right] <;> linarith
      rw [real_inner_comm]; exact hsub_ker hu
    rw [htop', Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hv_orth
    exact hv0 hv_orth
  have hdiff_ne : (P.vertices \ F).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub2 : P.vertices ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have : P.vertices.card ≤ F.card := Finset.card_le_card hsub2
    omega
  obtain ⟨m, hm⟩ := hdiff_ne
  have hmV : m ∈ P.vertices := (Finset.mem_sdiff.mp hm).1
  have hmnF : m ∉ F := (Finset.mem_sdiff.mp hm).2
  have hF_eq_erase : F = P.vertices.erase m := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hmnF (h ▸ hx), hFsub hx⟩
    · rw [Finset.card_erase_of_mem hmV, hcard]; omega
  rw [hF_eq_erase, hV]
  rw [hV] at hmV; simp only [Finset.mem_insert, Finset.mem_singleton] at hmV
  rcases hmV with h1 | h2 | h3 | h4
  · rw [h1]; right; right; left; ext p
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpA, rfl | rfl | rfl | rfl⟩
      · exact absurd rfl hpA
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hAB.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hAC.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hDA, Or.inr (Or.inr (Or.inr rfl))⟩
  · rw [h2]; right; right; right; ext p
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpB, rfl | rfl | rfl | rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hpB
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hBC.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hAB, Or.inl rfl⟩
      · exact ⟨hDB, Or.inr (Or.inr (Or.inr rfl))⟩
  · rw [h3]; right; left; ext p
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpC, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hpC
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hAC, Or.inl rfl⟩
      · exact ⟨hBC, Or.inr (Or.inl rfl)⟩
      · exact ⟨hDC, Or.inr (Or.inr (Or.inr rfl))⟩
  · rw [h4]; left; ext p
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpD, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hpD
    · rintro (rfl | rfl | rfl)
      · exact ⟨hDA.symm, Or.inl rfl⟩
      · exact ⟨hDB.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hDC.symm, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Pairwise interior disjointness of the base triangle and three outward-hinged lateral triangles
in the star unfolding of a tetrahedron. -/
private lemma tet_six_disjoint {A B C D : Point3} {A₂ B₂ C₂ uAB uBC uCA : Point2}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hDA : D ≠ A) (hDB : D ≠ B) (hDC : D ≠ C)
    (hindA : ∀ a b c : ℝ, a • (B - A) + b • (C - A) + c • (D - A) = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hindB : ∀ a b c : ℝ, a • (C - B) + b • (A - B) + c • (D - B) = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hindC : ∀ a b c : ℝ, a • (A - C) + b • (B - C) + c • (D - C) = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hAB2 : ‖B₂ - A₂‖ = ‖B - A‖) (hBC2 : ‖C₂ - B₂‖ = ‖C - B‖) (hCA2 : ‖A₂ - C₂‖ = ‖A - C‖)
    (huAB : uAB = ‖B₂ - A₂‖⁻¹ • (B₂ - A₂))
    (huBC : uBC = ‖C₂ - B₂‖⁻¹ • (C₂ - B₂))
    (huCA : uCA = ‖A₂ - C₂‖⁻¹ • (A₂ - C₂))
    (huAB_n : ‖uAB‖ = 1) (huBC_n : ‖uBC‖ = 1) (huCA_n : ‖uCA‖ = 1)
    (hdet_pos : 0 < ⟪rotCCW (B₂ - A₂), C₂ - A₂⟫)
    (hdet_cyc : ⟪rotCCW (C₂ - B₂), A₂ - B₂⟫ = ⟪rotCCW (B₂ - A₂), C₂ - A₂⟫ ∧
                ⟪rotCCW (A₂ - C₂), B₂ - C₂⟫ = ⟪rotCCW (B₂ - A₂), C₂ - A₂⟫) :
    Disjoint (interior (convexHull ℝ ({A₂, B₂, C₂} : Set Point2)))
             (interior (convexHull ℝ ({A₂, B₂, placeTri A B D A₂ uAB (rotCW uAB) D} : Set Point2))) ∧
    Disjoint (interior (convexHull ℝ ({A₂, B₂, C₂} : Set Point2)))
             (interior (convexHull ℝ ({B₂, C₂, placeTri B C D B₂ uBC (rotCW uBC) D} : Set Point2))) ∧
    Disjoint (interior (convexHull ℝ ({A₂, B₂, C₂} : Set Point2)))
             (interior (convexHull ℝ ({C₂, A₂, placeTri C A D C₂ uCA (rotCW uCA) D} : Set Point2))) ∧
    Disjoint (interior (convexHull ℝ ({A₂, B₂, placeTri A B D A₂ uAB (rotCW uAB) D} : Set Point2)))
             (interior (convexHull ℝ ({C₂, A₂, placeTri C A D C₂ uCA (rotCW uCA) D} : Set Point2))) ∧
    Disjoint (interior (convexHull ℝ ({B₂, C₂, placeTri B C D B₂ uBC (rotCW uBC) D} : Set Point2)))
             (interior (convexHull ℝ ({A₂, B₂, placeTri A B D A₂ uAB (rotCW uAB) D} : Set Point2))) ∧
    Disjoint (interior (convexHull ℝ ({C₂, A₂, placeTri C A D C₂ uCA (rotCW uCA) D} : Set Point2)))
             (interior (convexHull ℝ ({B₂, C₂, placeTri B C D B₂ uBC (rotCW uBC) D} : Set Point2))) := by
  have hBA_ne : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hCB_ne : C - B ≠ 0 := sub_ne_zero.mpr hBC.symm
  have hAC_ne : A - C ≠ 0 := sub_ne_zero.mpr hAC
  have hB₂A₂_ne : B₂ - A₂ ≠ 0 := fun h => hBA_ne (norm_eq_zero.mp (hAB2 ▸ (by rw [h, norm_zero])))
  have hC₂B₂_ne : C₂ - B₂ ≠ 0 := fun h => hCB_ne (norm_eq_zero.mp (hBC2 ▸ (by rw [h, norm_zero])))
  have hA₂C₂_ne : A₂ - C₂ ≠ 0 := fun h => hAC_ne (norm_eq_zero.mp (hCA2 ▸ (by rw [h, norm_zero])))
  have hhind_ABC : ∀ a b : ℝ, a • (B - A) + b • (C - A) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindA a b 0 (by simpa using h); exact ⟨this.1, this.2.1⟩
  have hhind_ABD : ∀ a b : ℝ, a • (B - A) + b • (D - A) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindA a 0 b (by simpa using h); exact ⟨this.1, this.2.2⟩
  have hhind_BCD : ∀ a b : ℝ, a • (C - B) + b • (D - B) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindB a 0 b (by simpa using h); exact ⟨this.1, this.2.2⟩
  have hhind_CAD : ∀ a b : ℝ, a • (A - C) + b • (D - C) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindC a 0 b (by simpa using h); exact ⟨this.1, this.2.2⟩
  have hhind_BCA : ∀ a b : ℝ, a • (C - B) + b • (A - B) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindB a b 0 (by simpa using h); exact ⟨this.1, this.2.1⟩
  have hhind_CAB : ∀ a b : ℝ, a • (A - C) + b • (B - C) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindC a b 0 (by simpa using h); exact ⟨this.1, this.2.1⟩
  have h0C : Disjoint (interior (convexHull ℝ ({A₂, B₂, C₂} : Set Point2)))
                      (interior (convexHull ℝ ({A₂, B₂, placeTri A B D A₂ uAB (rotCW uAB) D} : Set Point2))) :=
    base_lateral_disjoint hhind_ABD huAB huAB_n hdet_pos
  have h0A : Disjoint (interior (convexHull ℝ ({A₂, B₂, C₂} : Set Point2)))
                      (interior (convexHull ℝ ({B₂, C₂, placeTri B C D B₂ uBC (rotCW uBC) D} : Set Point2))) := by
    have hset : ({A₂, B₂, C₂} : Set Point2) = {B₂, C₂, A₂} := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact base_lateral_disjoint hhind_BCD huBC huBC_n (hdet_cyc.1.symm ▸ hdet_pos)
  have h0B : Disjoint (interior (convexHull ℝ ({A₂, B₂, C₂} : Set Point2)))
                      (interior (convexHull ℝ ({C₂, A₂, placeTri C A D C₂ uCA (rotCW uCA) D} : Set Point2))) := by
    have hset : ({A₂, B₂, C₂} : Set Point2) = {C₂, A₂, B₂} := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact base_lateral_disjoint hhind_CAD huCA huCA_n (hdet_cyc.2.symm ▸ hdet_pos)
  have hpol_A := polar_base_vertex hhind_ABC hAB2
    (by rw [norm_sub_rev C₂ A₂, norm_sub_rev C A]; exact hCA2) hBC2 huAB hdet_pos
  have hpol_B := polar_base_vertex hhind_BCA hBC2
    (by rw [norm_sub_rev A₂ B₂, norm_sub_rev A B]; exact hAB2) hCA2 huBC (hdet_cyc.1.symm ▸ hdet_pos)
  have hpol_C := polar_base_vertex hhind_CAB hCA2
    (by rw [norm_sub_rev B₂ C₂, norm_sub_rev B C]; exact hBC2) hAB2 huCA (hdet_cyc.2.symm ▸ hdet_pos)
  have hCB : Disjoint (interior (convexHull ℝ ({A₂, B₂, placeTri A B D A₂ uAB (rotCW uAB) D} : Set Point2)))
                      (interior (convexHull ℝ ({C₂, A₂, placeTri C A D C₂ uCA (rotCW uCA) D} : Set Point2))) := by
    have hset : ({C₂, A₂, placeTri C A D C₂ uCA (rotCW uCA) D} : Set Point2) =
        {A₂, C₂, placeTri C A D C₂ uCA (rotCW uCA) D} := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    have hR1 : placeTri A B D A₂ uAB (rotCW uAB) D - A₂ = ‖D - A‖ • (Real.cos (ang3 (B - A) (D - A)) • uAB -
        Real.sin (ang3 (B - A) (D - A)) • rotCCW uAB) := by
      rw [placeTri_R_polar (P₃ := A) (Q₃ := B) (R₃ := D) A₂ uAB (rotCW uAB) hhind_ABD,
        rotCW_eq_neg_rotCCW, smul_neg, ← sub_eq_add_neg]
    have hhind_ACD : ∀ a b : ℝ, a • (C - A) + b • (D - A) = 0 → a = 0 ∧ b = 0 := fun a b h => by
      have := hindA 0 a b (by simpa using h); exact ⟨this.2.1, this.2.2⟩
    have hR2 := polar_incoming_lateral hhind_ABC hhind_CAD hhind_ACD
      (by rw [norm_sub_rev C₂ A₂, norm_sub_rev C A]; exact hCA2) huCA hpol_A
    refine sep_triangles_at_vertex huAB_n (by rw [norm_rotCCW, huAB_n]) (inner_self_rotCCW uAB)
      (norm_pos_iff.mpr hBA_ne) (norm_pos_iff.mpr (sub_ne_zero.mpr hAC.symm))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hDA)) (norm_pos_iff.mpr (sub_ne_zero.mpr hDA))
      (ang3_mem_Ioo hhind_ABC) (ang3_mem_Ioo hhind_ABD) (ang3_mem_Ioo hhind_ACD)
      (trihedral_angle_sum_lt_two_pi hindA) ?_ hpol_A hR1 hR2
    rw [← hAB2, huAB, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hB₂A₂_ne), one_smul]
  have hAC_disj : Disjoint (interior (convexHull ℝ ({B₂, C₂, placeTri B C D B₂ uBC (rotCW uBC) D} : Set Point2)))
                           (interior (convexHull ℝ ({A₂, B₂, placeTri A B D A₂ uAB (rotCW uAB) D} : Set Point2))) := by
    have hset : ({A₂, B₂, placeTri A B D A₂ uAB (rotCW uAB) D} : Set Point2) =
        {B₂, A₂, placeTri A B D A₂ uAB (rotCW uAB) D} := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    have hR1 : placeTri B C D B₂ uBC (rotCW uBC) D - B₂ = ‖D - B‖ • (Real.cos (ang3 (C - B) (D - B)) • uBC -
        Real.sin (ang3 (C - B) (D - B)) • rotCCW uBC) := by
      rw [placeTri_R_polar (P₃ := B) (Q₃ := C) (R₃ := D) B₂ uBC (rotCW uBC) hhind_BCD,
        rotCW_eq_neg_rotCCW, smul_neg, ← sub_eq_add_neg]
    have hhind_BAD : ∀ a b : ℝ, a • (A - B) + b • (D - B) = 0 → a = 0 ∧ b = 0 := fun a b h => by
      have := hindB 0 a b (by simpa using h); exact ⟨this.2.1, this.2.2⟩
    have hR2 := polar_incoming_lateral hhind_BCA hhind_ABD hhind_BAD
      (by rw [norm_sub_rev A₂ B₂, norm_sub_rev A B]; exact hAB2) huAB hpol_B
    refine sep_triangles_at_vertex huBC_n (by rw [norm_rotCCW, huBC_n]) (inner_self_rotCCW uBC)
      (norm_pos_iff.mpr hCB_ne) (norm_pos_iff.mpr (sub_ne_zero.mpr hAB))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hDB)) (norm_pos_iff.mpr (sub_ne_zero.mpr hDB))
      (ang3_mem_Ioo hhind_BCA) (ang3_mem_Ioo hhind_BCD) (ang3_mem_Ioo hhind_BAD)
      (trihedral_angle_sum_lt_two_pi hindB) ?_ hpol_B hR1 hR2
    rw [← hBC2, huBC, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hC₂B₂_ne), one_smul]
  have hBA_disj : Disjoint (interior (convexHull ℝ ({C₂, A₂, placeTri C A D C₂ uCA (rotCW uCA) D} : Set Point2)))
                           (interior (convexHull ℝ ({B₂, C₂, placeTri B C D B₂ uBC (rotCW uBC) D} : Set Point2))) := by
    have hset : ({B₂, C₂, placeTri B C D B₂ uBC (rotCW uBC) D} : Set Point2) =
        {C₂, B₂, placeTri B C D B₂ uBC (rotCW uBC) D} := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    have hR1 : placeTri C A D C₂ uCA (rotCW uCA) D - C₂ = ‖D - C‖ • (Real.cos (ang3 (A - C) (D - C)) • uCA -
        Real.sin (ang3 (A - C) (D - C)) • rotCCW uCA) := by
      rw [placeTri_R_polar (P₃ := C) (Q₃ := A) (R₃ := D) C₂ uCA (rotCW uCA) hhind_CAD,
        rotCW_eq_neg_rotCCW, smul_neg, ← sub_eq_add_neg]
    have hhind_CBD : ∀ a b : ℝ, a • (B - C) + b • (D - C) = 0 → a = 0 ∧ b = 0 := fun a b h => by
      have := hindC 0 a b (by simpa using h); exact ⟨this.2.1, this.2.2⟩
    have hR2 := polar_incoming_lateral hhind_CAB hhind_BCD hhind_CBD
      (by rw [norm_sub_rev B₂ C₂, norm_sub_rev B C]; exact hBC2) huBC hpol_C
    refine sep_triangles_at_vertex huCA_n (by rw [norm_rotCCW, huCA_n]) (inner_self_rotCCW uCA)
      (norm_pos_iff.mpr hAC_ne) (norm_pos_iff.mpr (sub_ne_zero.mpr hBC))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hDC)) (norm_pos_iff.mpr (sub_ne_zero.mpr hDC))
      (ang3_mem_Ioo hhind_CAB) (ang3_mem_Ioo hhind_CAD) (ang3_mem_Ioo hhind_CBD)
      (trihedral_angle_sum_lt_two_pi hindC) ?_ hpol_C hR1 hR2
    rw [← hCA2, huCA, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hA₂C₂_ne), one_smul]
  exact ⟨h0C, h0A, h0B, hCB, hAC_disj, hBA_disj⟩

/-- Unconditional proof that every tetrahedron (`P.vertices.card = 4`) has a nonoverlapping
edge unfolding via the star cut spanning tree at one vertex. -/
theorem tetrahedron_has_edge_unfolding (P : ConvexPolyhedron)
    (hcard : P.vertices.card = 4) :
    HasNonoverlappingEdgeUnfolding P := by
  classical
  have hne : P.vertices.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨D, hD_mem⟩ := hne
  have hT3_card : (P.vertices.erase D).card = 3 := by
    rw [Finset.card_erase_of_mem hD_mem, hcard]
  obtain ⟨A, B, C, hAB, hAC, hBC, hT3_abc⟩ := Finset.card_eq_three.mp hT3_card
  have hV : P.vertices = {A, B, C, D} := by
    have hins : insert D (P.vertices.erase D) = P.vertices := Finset.insert_erase hD_mem
    rw [← hins, hT3_abc]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hindA := tet_linIndep hV
  have hDA : D ≠ A := fun h => by have := (hindA 0 0 1 (by simp [h])).2.2; norm_num at this
  have hDB : D ≠ B := fun h => by
    have h0 : (1 : ℝ) • (B - A) + (0 : ℝ) • (C - A) + (-1 : ℝ) • (D - A) = 0 := by rw [h]; simp
    have := (hindA 1 0 (-1) h0).1; norm_num at this
  have hDC : D ≠ C := fun h => by
    have h0 : (0 : ℝ) • (B - A) + (1 : ℝ) • (C - A) + (-1 : ℝ) • (D - A) = 0 := by rw [h]; simp
    have := (hindA 0 1 (-1) h0).2.1; norm_num at this
  have hindB := (linIndep_perm hindA).1
  have hindC := (linIndep_perm hindA).2.1
  let Ccut : Finset (Finset Point3) := {{D, A}, {D, B}, {D, C}}
  have htree : IsSpanningTree P Ccut := tet_star_tree hV hAB hAC hBC hDA hDB hDC
  let F₀ : Finset Point3 := {A, B, C}
  let F_C : Finset Point3 := {A, B, D}
  let F_A : Finset Point3 := {B, C, D}
  let F_B : Finset Point3 := {C, A, D}
  have hfacets_mem : ∀ F ∈ facets P, F = F₀ ∨ F = F_C ∨ F = F_A ∨ F = F_B :=
    tet_facets_classify hcard hV hAB hAC hBC hDA hDB hDC hindA
  -- 2D placement frames
  let e1_2 : Point2 := WithLp.toLp 2 ![1, 0]
  let e2_2 : Point2 := WithLp.toLp 2 ![0, 1]
  have he1_2_n : ‖e1_2‖ = 1 := by
    have : ‖e1_2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e1_2, Fin.sum_univ_two]
    nlinarith [norm_nonneg e1_2]
  have he2_2_n : ‖e2_2‖ = 1 := by
    have : ‖e2_2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e2_2, Fin.sum_univ_two]
    nlinarith [norm_nonneg e2_2]
  have he12_2 : ⟪e1_2, e2_2⟫ = 0 := by
    simp [e1_2, e2_2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hrot_e1 : rotCCW e1_2 = e2_2 := by ext i; fin_cases i <;> simp [rotCCW, e1_2, e2_2]
  let pl0 : Point3 → Point2 := placeTri A B C 0 e1_2 e2_2
  let A₂ : Point2 := pl0 A
  let B₂ : Point2 := pl0 B
  let C₂ : Point2 := pl0 C
  have hhind_ABC : ∀ a b : ℝ, a • (B - A) + b • (C - A) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindA a b 0 (by simpa using h); exact ⟨this.1, this.2.1⟩
  have hhind_ABD : ∀ a b : ℝ, a • (B - A) + b • (D - A) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindA a 0 b (by simpa using h); exact ⟨this.1, this.2.2⟩
  have hhind_BCD : ∀ a b : ℝ, a • (C - B) + b • (D - B) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindB a 0 b (by simpa using h); exact ⟨this.1, this.2.2⟩
  have hhind_CAD : ∀ a b : ℝ, a • (A - C) + b • (D - C) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindC a 0 b (by simpa using h); exact ⟨this.1, this.2.2⟩
  have hhind_BCA : ∀ a b : ℝ, a • (C - B) + b • (A - B) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindB a b 0 (by simpa using h); exact ⟨this.1, this.2.1⟩
  have hhind_CAB : ∀ a b : ℝ, a • (A - C) + b • (B - C) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have := hindC a b 0 (by simpa using h); exact ⟨this.1, this.2.1⟩
  have hA₂ : A₂ = 0 := placeTri_P A B C 0 e1_2 e2_2
  have hB₂ : B₂ = ‖B - A‖ • e1_2 := by
    have := placeTri_Q (P₃ := A) (Q₃ := B) (R₃ := C) 0 e1_2 e2_2 hhind_ABC
    simpa [B₂, pl0] using this
  have hC₂_pol : C₂ - A₂ = ‖C - A‖ • (Real.cos (ang3 (B - A) (C - A)) • e1_2 +
      Real.sin (ang3 (B - A) (C - A)) • e2_2) := by
    have h := placeTri_R_polar (P₃ := A) (Q₃ := B) (R₃ := C) 0 e1_2 e2_2 hhind_ABC
    simpa [C₂, A₂, hA₂, pl0] using h
  have hiso0 : IsometryOn pl0 (convexHull ℝ ({A, B, C} : Set Point3)) :=
    placeTri_isometryOn hhind_ABC he1_2_n he2_2_n he12_2
  have hAB2 : ‖B₂ - A₂‖ = ‖B - A‖ := by
    simpa [dist_eq_norm, A₂, B₂] using hiso0 B (subset_convexHull ℝ _ (by simp)) A (subset_convexHull ℝ _ (by simp))
  have hBC2 : ‖C₂ - B₂‖ = ‖C - B‖ := by
    simpa [dist_eq_norm, B₂, C₂] using hiso0 C (subset_convexHull ℝ _ (by simp)) B (subset_convexHull ℝ _ (by simp))
  have hCA2 : ‖A₂ - C₂‖ = ‖A - C‖ := by
    simpa [dist_eq_norm, C₂, A₂] using hiso0 A (subset_convexHull ℝ _ (by simp)) C (subset_convexHull ℝ _ (by simp))
  have hBA_ne : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hCB_ne : C - B ≠ 0 := sub_ne_zero.mpr hBC.symm
  have hAC_ne : A - C ≠ 0 := sub_ne_zero.mpr hAC
  have hB₂A₂_ne : B₂ - A₂ ≠ 0 := fun h => hBA_ne (norm_eq_zero.mp (hAB2 ▸ (by rw [h, norm_zero])))
  have hC₂B₂_ne : C₂ - B₂ ≠ 0 := fun h => hCB_ne (norm_eq_zero.mp (hBC2 ▸ (by rw [h, norm_zero])))
  have hA₂C₂_ne : A₂ - C₂ ≠ 0 := fun h => hAC_ne (norm_eq_zero.mp (hCA2 ▸ (by rw [h, norm_zero])))
  let uAB : Point2 := ‖B₂ - A₂‖⁻¹ • (B₂ - A₂)
  let uBC : Point2 := ‖C₂ - B₂‖⁻¹ • (C₂ - B₂)
  let uCA : Point2 := ‖A₂ - C₂‖⁻¹ • (A₂ - C₂)
  have huAB_eq : uAB = e1_2 := by
    dsimp only [uAB]
    rw [hAB2, hB₂, hA₂, sub_zero, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hBA_ne), one_smul]
  have huAB_n : ‖uAB‖ = 1 := by rw [huAB_eq, he1_2_n]
  have huBC_n : ‖uBC‖ = 1 := by simp [uBC, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hC₂B₂_ne)]
  have huCA_n : ‖uCA‖ = 1 := by simp [uCA, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA₂C₂_ne)]
  let plC : Point3 → Point2 := placeTri A B D A₂ uAB (rotCW uAB)
  let plA : Point3 → Point2 := placeTri B C D B₂ uBC (rotCW uBC)
  let plB : Point3 → Point2 := placeTri C A D C₂ uCA (rotCW uCA)
  have hplC_A : plC A = A₂ := placeTri_P A B D A₂ uAB (rotCW uAB)
  have hplC_B : plC B = B₂ := by
    change placeTri A B D A₂ uAB (rotCW uAB) B = B₂
    rw [placeTri_Q A₂ uAB (rotCW uAB) hhind_ABD, ← hAB2]
    simp only [uAB, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hB₂A₂_ne), one_smul, add_sub_cancel]
  have hplA_B : plA B = B₂ := placeTri_P B C D B₂ uBC (rotCW uBC)
  have hplA_C : plA C = C₂ := by
    change placeTri B C D B₂ uBC (rotCW uBC) C = C₂
    rw [placeTri_Q B₂ uBC (rotCW uBC) hhind_BCD, ← hBC2]
    simp only [uBC, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hC₂B₂_ne), one_smul, add_sub_cancel]
  have hplB_C : plB C = C₂ := placeTri_P C A D C₂ uCA (rotCW uCA)
  have hplB_A : plB A = A₂ := by
    change placeTri C A D C₂ uCA (rotCW uCA) A = A₂
    rw [placeTri_Q C₂ uCA (rotCW uCA) hhind_CAD, ← hCA2]
    simp only [uCA, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hA₂C₂_ne), one_smul, add_sub_cancel]
  let placeFn : Finset Point3 → Point3 → Point2 := fun F =>
    if F = F₀ then pl0
    else if F = F_C then plC
    else if F = F_A then plA
    else plB
  have hF0_ne_FC : F₀ ≠ F_C := fun h => by
    have : D ∈ F₀ := h ▸ (by simp [F_C]); simp [F₀, hDA, hDB, hDC] at this
  have hF0_ne_FA : F₀ ≠ F_A := fun h => by
    have : D ∈ F₀ := h ▸ (by simp [F_A]); simp [F₀, hDA, hDB, hDC] at this
  have hF0_ne_FB : F₀ ≠ F_B := fun h => by
    have : D ∈ F₀ := h ▸ (by simp [F_B]); simp [F₀, hDA, hDB, hDC] at this
  have hFC_ne_FA : F_C ≠ F_A := fun h => by
    have : A ∈ F_A := h ▸ (by simp [F_C]); simp [F_A, hAB, hAC, hDA.symm] at this
  have hFC_ne_FB : F_C ≠ F_B := fun h => by
    have : B ∈ F_B := h ▸ (by simp [F_C]); simp [F_B, hAB.symm, hBC, hDB.symm] at this
  have hFA_ne_FB : F_A ≠ F_B := fun h => by
    have : B ∈ F_B := h ▸ (by simp [F_A]); simp [F_B, hAB.symm, hBC, hDB.symm] at this
  have hp0 : placeFn F₀ = pl0 := by simp [placeFn]
  have hpC : placeFn F_C = plC := by simp [placeFn, hF0_ne_FC.symm]
  have hpA : placeFn F_A = plA := by simp [placeFn, hF0_ne_FA.symm, hFC_ne_FA.symm]
  have hpB : placeFn F_B = plB := by simp [placeFn, hF0_ne_FB.symm, hFC_ne_FB.symm, hFA_ne_FB.symm]
  have hdet_pos : 0 < ⟪rotCCW (B₂ - A₂), C₂ - A₂⟫ := by
    have hα0 := ang3_mem_Ioo hhind_ABC
    have hsin : 0 < Real.sin (ang3 (B - A) (C - A)) := Real.sin_pos_of_pos_of_lt_pi hα0.1 hα0.2
    have hrot : rotCCW (B₂ - A₂) = ‖B - A‖ • e2_2 := by
      rw [hB₂, hA₂, sub_zero, rotCCW_smul, hrot_e1]
    have he21 : ⟪e2_2, e1_2⟫ = 0 := by rw [real_inner_comm]; exact he12_2
    rw [hrot, hC₂_pol, inner_smul_left, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, RCLike.conj_to_real,
      he21, real_inner_self_eq_norm_sq, he2_2_n]
    have h1 : 0 < ‖B - A‖ := norm_pos_iff.mpr hBA_ne
    have h2 : 0 < ‖C - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAC.symm)
    simp only [mul_zero, zero_add, one_pow, mul_one]
    positivity
  have hdet_cyc : ⟪rotCCW (C₂ - B₂), A₂ - B₂⟫ = ⟪rotCCW (B₂ - A₂), C₂ - A₂⟫ ∧
      ⟪rotCCW (A₂ - C₂), B₂ - C₂⟫ = ⟪rotCCW (B₂ - A₂), C₂ - A₂⟫ := by
    constructor <;>
    · simp only [rotCCW, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
  refine ⟨Ccut, htree, ⟨{
    place := placeFn
    rigid := by
      intro F hF
      rcases hfacets_mem F hF with rfl | rfl | rfl | rfl
      · rw [hp0]; simpa [F₀] using hiso0
      · rw [hpC]
        simpa [F_C] using placeTri_isometryOn hhind_ABD huAB_n (by rw [norm_rotCW, huAB_n]) (inner_self_rotCW uAB)
      · rw [hpA]
        simpa [F_A] using placeTri_isometryOn hhind_BCD huBC_n (by rw [norm_rotCW, huBC_n]) (inner_self_rotCW uBC)
      · rw [hpB]
        simpa [F_B] using placeTri_isometryOn hhind_CAD huCA_n (by rw [norm_rotCW, huCA_n]) (inner_self_rotCW uCA)
    agree_across_uncut_edges := by
      intro F hF G hG e he hedge hFG hnotC x hx
      have he_sub : e ⊆ F ∩ G := Finset.mem_powerset.mp he
      have hxF : x ∈ F := (Finset.mem_inter.mp (he_sub hx)).1
      have hxG : x ∈ G := (Finset.mem_inter.mp (he_sub hx)).2
      have hcut_check : ∀ (X : Point3), X ∈ ({A, B, C} : Finset Point3) →
          e ⊆ {D, X} → False := by
        intro X hX heDX
        have hcard2 : e.card = 2 := hedge.1
        have hDX_card : ({D, X} : Finset Point3).card = 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl | rfl
          · exact Finset.card_pair hDA
          · exact Finset.card_pair hDB
          · exact Finset.card_pair hDC
        have he_eq : e = {D, X} := Finset.eq_of_subset_of_card_le heDX (by omega)
        apply hnotC
        rw [he_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl <;> simp [Ccut]
      rcases hfacets_mem F hF with rfl | rfl | rfl | rfl <;>
      rcases hfacets_mem G hG with rfl | rfl | rfl | rfl
      · exact absurd rfl hFG
      · rw [hp0, hpC]
        simp only [F₀, F_C, Finset.mem_insert, Finset.mem_singleton] at hxF hxG
        rcases hxF with rfl | rfl | rfl
        · exact hplC_A.symm
        · exact hplC_B.symm
        · exfalso; rcases hxG with h | h | h
          · exact hAC h.symm
          · exact hBC h.symm
          · exact hDC h.symm
      · rw [hp0, hpA]
        simp only [F₀, F_A, Finset.mem_insert, Finset.mem_singleton] at hxF hxG
        rcases hxF with rfl | rfl | rfl
        · exfalso; rcases hxG with h | h | h
          · exact hAB h
          · exact hAC h
          · exact hDA h.symm
        · exact hplA_B.symm
        · exact hplA_C.symm
      · rw [hp0, hpB]
        simp only [F₀, F_B, Finset.mem_insert, Finset.mem_singleton] at hxF hxG
        rcases hxF with rfl | rfl | rfl
        · exact hplB_A.symm
        · exfalso; rcases hxG with h | h | h
          · exact hBC h
          · exact hAB h.symm
          · exact hDB h.symm
        · exact hplB_C.symm
      · rw [hpC, hp0]
        simp only [F₀, F_C, Finset.mem_insert, Finset.mem_singleton] at hxF hxG
        rcases hxG with rfl | rfl | rfl
        · exact hplC_A
        · exact hplC_B
        · exfalso; rcases hxF with h | h | h
          · exact hAC h.symm
          · exact hBC h.symm
          · exact hDC h.symm
      · exact absurd rfl hFG
      · exfalso; refine hcut_check B (by simp) fun p hp => ?_
        have h1 := (Finset.mem_inter.mp (he_sub hp)).1
        have h2 := (Finset.mem_inter.mp (he_sub hp)).2
        simp only [F_C, F_A, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
        rcases h1 with rfl | rfl | rfl
        · exfalso; rcases h2 with h | h | h; exact hAB h; exact hAC h; exact hDA h.symm
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exfalso; refine hcut_check A (by simp) fun p hp => ?_
        have h1 := (Finset.mem_inter.mp (he_sub hp)).1
        have h2 := (Finset.mem_inter.mp (he_sub hp)).2
        simp only [F_C, F_B, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
        rcases h1 with rfl | rfl | rfl
        · exact Or.inr rfl
        · exfalso; rcases h2 with h | h | h; exact hBC h; exact hAB h.symm; exact hDB h.symm
        · exact Or.inl rfl
      · rw [hpA, hp0]
        simp only [F₀, F_A, Finset.mem_insert, Finset.mem_singleton] at hxF hxG
        rcases hxG with rfl | rfl | rfl
        · exfalso; rcases hxF with h | h | h; exact hAB h; exact hAC h; exact hDA h.symm
        · exact hplA_B
        · exact hplA_C
      · exfalso; refine hcut_check B (by simp) fun p hp => ?_
        have h1 := (Finset.mem_inter.mp (he_sub hp)).1
        have h2 := (Finset.mem_inter.mp (he_sub hp)).2
        simp only [F_A, F_C, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
        rcases h2 with rfl | rfl | rfl
        · exfalso; rcases h1 with h | h | h; exact hAB h; exact hAC h; exact hDA h.symm
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact absurd rfl hFG
      · exfalso; refine hcut_check C (by simp) fun p hp => ?_
        have h1 := (Finset.mem_inter.mp (he_sub hp)).1
        have h2 := (Finset.mem_inter.mp (he_sub hp)).2
        simp only [F_A, F_B, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
        rcases h1 with rfl | rfl | rfl
        · exfalso; rcases h2 with h | h | h; exact hBC h; exact hAB h.symm; exact hDB h.symm
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rw [hpB, hp0]
        simp only [F₀, F_B, Finset.mem_insert, Finset.mem_singleton] at hxF hxG
        rcases hxG with rfl | rfl | rfl
        · exact hplB_A
        · exfalso; rcases hxF with h | h | h; exact hBC h; exact hAB h.symm; exact hDB h.symm
        · exact hplB_C
      · exfalso; refine hcut_check A (by simp) fun p hp => ?_
        have h1 := (Finset.mem_inter.mp (he_sub hp)).1
        have h2 := (Finset.mem_inter.mp (he_sub hp)).2
        simp only [F_B, F_C, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
        rcases h2 with rfl | rfl | rfl
        · exact Or.inr rfl
        · exfalso; rcases h1 with h | h | h; exact hBC h; exact hAB h.symm; exact hDB h.symm
        · exact Or.inl rfl
      · exfalso; refine hcut_check C (by simp) fun p hp => ?_
        have h1 := (Finset.mem_inter.mp (he_sub hp)).1
        have h2 := (Finset.mem_inter.mp (he_sub hp)).2
        simp only [F_B, F_A, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
        rcases h2 with rfl | rfl | rfl
        · exfalso; rcases h1 with h | h | h; exact hBC h; exact hAB h.symm; exact hDB h.symm
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact absurd rfl hFG
    interiors_disjoint := by
      have himg0 : ((F₀.image (fun x => placeFn F₀ x) : Finset Point2) : Set Point2) = {A₂, B₂, C₂} := by
        rw [hp0]
        simp only [F₀, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
          Set.image_insert_eq, Set.image_singleton, A₂, B₂, C₂]
      have himgC : ((F_C.image (fun x => placeFn F_C x) : Finset Point2) : Set Point2) = {A₂, B₂, plC D} := by
        rw [hpC]
        simp only [F_C, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
          Set.image_insert_eq, Set.image_singleton, hplC_A, hplC_B]
      have himgA : ((F_A.image (fun x => placeFn F_A x) : Finset Point2) : Set Point2) = {B₂, C₂, plA D} := by
        rw [hpA]
        simp only [F_A, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
          Set.image_insert_eq, Set.image_singleton, hplA_B, hplA_C]
      have himgB : ((F_B.image (fun x => placeFn F_B x) : Finset Point2) : Set Point2) = {C₂, A₂, plB D} := by
        rw [hpB]
        simp only [F_B, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
          Set.image_insert_eq, Set.image_singleton, hplB_C, hplB_A]
      obtain ⟨h0C, h0A, h0B, hCB, hAC_disj, hBA_disj⟩ :=
        tet_six_disjoint hAB hAC hBC hDA hDB hDC hindA hindB hindC hAB2 hBC2 hCA2
          rfl rfl rfl huAB_n huBC_n huCA_n hdet_pos hdet_cyc
      intro F hF G hG hFG
      rcases hfacets_mem F hF with rfl | rfl | rfl | rfl <;>
      rcases hfacets_mem G hG with rfl | rfl | rfl | rfl
      · exact absurd rfl hFG
      · rw [himg0, himgC]; exact h0C
      · rw [himg0, himgA]; exact h0A
      · rw [himg0, himgB]; exact h0B
      · rw [himgC, himg0]; exact h0C.symm
      · exact absurd rfl hFG
      · rw [himgC, himgA]; exact hAC_disj.symm
      · rw [himgC, himgB]; exact hCB
      · rw [himgA, himg0]; exact h0A.symm
      · rw [himgA, himgC]; exact hAC_disj
      · exact absurd rfl hFG
      · rw [himgA, himgB]; exact hBA_disj.symm
      · rw [himgB, himg0]; exact h0B.symm
      · rw [himgB, himgC]; exact hCB.symm
      · rw [himgB, himgA]; exact hBA_disj
      · exact absurd rfl hFG
  }⟩⟩

/-- Simplicial 3D convex polyhedra with exactly `5` vertices (triangular bipyramids). -/
def H1 : Prop :=
  ∀ P : ConvexPolyhedron,
    P.vertices.card = 5 →
    (∀ x y : Point3, IsEdge P x y → IsEdge P y x) →
    (∀ F ∈ facets P, F.card = 3) →
    HasNonoverlappingEdgeUnfolding P

/-- Simplicial 3D convex polyhedra with at least `6` vertices. -/
def H2 : Prop :=
  ∀ P : ConvexPolyhedron,
    6 ≤ P.vertices.card →
    (∀ x y : Point3, IsEdge P x y → IsEdge P y x) →
    (∀ F ∈ facets P, F.card = 3) →
    HasNonoverlappingEdgeUnfolding P

theorem main : H1 → H2 → OMA.R_opg_edge_unfolding_convex_polyhedra_R1.H1 := by
  intro h1 h2 P hv4 hsymm hsimp
  by_cases h4 : P.vertices.card = 4
  · exact tetrahedron_has_edge_unfolding P h4
  · by_cases h5 : P.vertices.card = 5
    · exact h1 P h5 hsymm hsimp
    · exact h2 P (by omega) hsymm hsimp

end OMA.R_opg_edge_unfolding_convex_polyhedra_R1_H1_R1
