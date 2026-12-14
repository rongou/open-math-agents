import OMAStatements.S_arxiv_2203_10687
import Mathlib

theorem OMA.a2203_unit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : ℝ} (hr : 0 < r)
    {x x' : V} (hx : r ≤ ‖x‖) (hx' : r ≤ ‖x'‖) :
    ‖‖x‖⁻¹ • x - ‖x'‖⁻¹ • x'‖ ≤ 2 / r * ‖x - x'‖ := by
  have h0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have h0' : 0 < ‖x'‖ := lt_of_lt_of_le hr hx'
  have e : ‖x‖⁻¹ • x - ‖x'‖⁻¹ • x' = ‖x‖⁻¹ • (x - x') + (‖x‖⁻¹ - ‖x'‖⁻¹) • x' := by
    rw [smul_sub, sub_smul]; abel
  have h1 : (‖x‖⁻¹ - ‖x'‖⁻¹) * ‖x'‖ = (‖x'‖ - ‖x‖) / ‖x‖ := by field_simp
  have h2 : ‖(‖x‖⁻¹ - ‖x'‖⁻¹) • x'‖ = |‖x'‖ - ‖x‖| / ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    rw [show |‖x‖⁻¹ - ‖x'‖⁻¹| * ‖x'‖ = |(‖x‖⁻¹ - ‖x'‖⁻¹) * ‖x'‖| by rw [abs_mul, abs_norm],
      h1, abs_div, abs_norm]
  have h3 : ‖‖x‖⁻¹ • (x - x')‖ = ‖x‖⁻¹ * ‖x - x'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  have he : |‖x'‖ - ‖x‖| ≤ ‖x - x'‖ := by
    rw [norm_sub_rev]; exact abs_norm_sub_norm_le x' x
  have hi : ‖x‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hx
  have hi0 : 0 ≤ ‖x‖⁻¹ := inv_nonneg.2 h0.le
  have hd := norm_nonneg (x - x')
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [h2, h3, div_eq_inv_mul, div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left he hi0, mul_le_mul_of_nonneg_right hi hd]

open OMA.S_arxiv_2203_10687 in
theorem OMA.a2203_lip (m : ℕ) {r : ℝ} (hr : 0 < r) :
    UniformContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      inner ℝ p.1 p.2 / (‖p.1‖ * ‖p.2‖)) (angleDomain m r) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (4 / r)) ?_).uniformContinuousOn
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
  simp only at hx hy hx' hy'
  have hx0 : x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hr hx)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hr hy)
  have hx0' : x' ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hr hx')
  have hy0' : y' ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hr hy')
  have key : ∀ a b : EuclideanSpace ℝ (Fin m), a ≠ 0 → b ≠ 0 →
      inner ℝ a b / (‖a‖ * ‖b‖) = inner ℝ (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) := by
    intro a b ha hb
    have := norm_pos_iff.2 ha
    have := norm_pos_iff.2 hb
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
  simp only
  rw [key x y hx0 hy0, key x' y' hx0' hy0', Real.dist_eq]
  set ux := ‖x‖⁻¹ • x
  set uy := ‖y‖⁻¹ • y
  set ux' := ‖x'‖⁻¹ • x'
  set uy' := ‖y'‖⁻¹ • y'
  have n1 : ‖uy‖ = 1 := norm_smul_inv_norm hy0
  have n2 : ‖ux'‖ = 1 := norm_smul_inv_norm hx0'
  have hdecomp : inner ℝ ux uy - inner ℝ ux' uy' = inner ℝ (ux - ux') uy + inner ℝ ux' (uy - uy') := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [hdecomp]
  have a1 := abs_real_inner_le_norm (ux - ux') uy
  have a2 := abs_real_inner_le_norm ux' (uy - uy')
  have b1 := OMA.a2203_unit hr hx hx'
  have b2 := OMA.a2203_unit hr hy hy'
  rw [n1] at a1
  rw [n2] at a2
  have c1 : ‖x - x'‖ ≤ dist (x, y) (x', y') := by
    rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
  have c2 : ‖y - y'‖ ≤ dist (x, y) (x', y') := by
    rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
  rw [Real.coe_toNNReal _ (by positivity)]
  have hr2 : 0 ≤ 2 / r := by positivity
  calc |inner ℝ (ux - ux') uy + inner ℝ ux' (uy - uy')|
      ≤ |inner ℝ (ux - ux') uy| + |inner ℝ ux' (uy - uy')| := abs_add_le _ _
    _ ≤ 2 / r * ‖x - x'‖ + 2 / r * ‖y - y'‖ := by linarith
    _ ≤ 2 / r * dist (x, y) (x', y') + 2 / r * dist (x, y) (x', y') := by
        gcongr
    _ = 4 / r * dist (x, y) (x', y') := by ring

open OMA.S_arxiv_2203_10687 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m _ r hr
  have hF := OMA.a2203_lip m hr
  have hmaps : Set.MapsTo (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      inner ℝ p.1 p.2 / (‖p.1‖ * ‖p.2‖)) (angleDomain m r) (Set.Icc (-1) 1) := by
    intro p _
    exact abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one p.1 p.2)
  constructor
  · have hg : UniformContinuousOn (fun t => Real.cos (Real.arccos t)) (Set.Icc (-1) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop)
    exact hg.comp hF hmaps
  · have hg : UniformContinuousOn (fun t => Real.sin (Real.arccos t)) (Set.Icc (-1) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop)
    exact hg.comp hF hmaps
