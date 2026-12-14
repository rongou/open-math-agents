import OMAReductions.R_wp_erdos_oler_conjecture_R1
import Mathlib

open OMA.S_wp_erdos_oler_conjecture

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma plane_dist (p q : Plane) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma triangle_inequalities {a : ℝ} (ha : 0 ≤ a) {p : Plane}
    (hp : p ∈ eqTriangle a) :
    0 ≤ p 1 ∧ p 1 - Real.sqrt 3 * p 0 ≤ 0 ∧ p 1 + Real.sqrt 3 * p 0 ≤ Real.sqrt 3 * a := by
  let r := Real.sqrt 3
  let x : Plane →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
  let y : Plane →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
  have hra : 0 ≤ r * a := mul_nonneg (Real.sqrt_nonneg _) ha
  have hsub : eqTriangle a ⊆ {q | 0 ≤ y q} ∩ ({q | (y - r • x) q ≤ 0} ∩
      {q | (y + r • x) q ≤ r * a}) := by
    refine convexHull_min ?_ ((convex_halfSpace_ge y.isLinear 0).inter
      ((convex_halfSpace_le (y - r • x).isLinear 0).inter
        (convex_halfSpace_le (y + r • x).isLinear (r * a))))
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, x, y, PiLp.projₗ_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      exact ⟨by linarith only [hra], by linarith only [hra], by linarith only [hra]⟩
  exact hsub hp

private lemma center_inequalities {a : ℝ} (ha : 0 ≤ a) {p : Plane}
    (hdisk : Metric.closedBall p 1 ⊆ eqTriangle a) :
    1 ≤ p 1 ∧ p 1 - Real.sqrt 3 * p 0 ≤ -2 ∧
      p 1 + Real.sqrt 3 * p 0 ≤ Real.sqrt 3 * a - 2 := by
  let r := Real.sqrt 3
  have hr_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have offset (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) : p + (!₂[u, v] : Plane) ∈ eqTriangle a := by
    apply hdisk
    rw [Metric.mem_closedBall, plane_dist]
    change Real.sqrt ((p 0 + u - p 0) ^ 2 + (p 1 + v - p 1) ^ 2) ≤ 1
    simp only [add_sub_cancel_left, huv, Real.sqrt_one, le_rfl]
  -- The displacements are the outward unit normals of the three sides.
  have hbase := (triangle_inequalities ha (offset 0 (-1) (by norm_num))).1
  have hleft := (triangle_inequalities ha (offset (-r / 2) (1 / 2)
    (by nlinarith only [hr_sq]))).2.1
  have hright := (triangle_inequalities ha (offset (r / 2) (1 / 2)
    (by nlinarith only [hr_sq]))).2.2
  simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hbase hleft hright
  exact ⟨by linarith only [hbase], by nlinarith only [hleft, hr_sq],
    by nlinarith only [hright, hr_sq]⟩

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1.H2 := by
  intro a ha ⟨c, hdisks, hsep⟩
  let r := Real.sqrt 3
  let b := a - 2 * r
  let p := c 0
  let q := c 1
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hscale : r * b = r * a - 6 := by
    dsimp only [b]
    nlinarith only [hr_sq]
  obtain ⟨hp_base, hp_left, hp_right⟩ := center_inequalities ha (hdisks 0)
  obtain ⟨hq_base, hq_left, hq_right⟩ := center_inequalities ha (hdisks 1)

  -- The inset triangle has side b and height r * b / 2.
  have hheight : |p 1 - q 1| ≤ r * b / 2 := abs_le.mpr
    ⟨by linarith only [hp_base, hq_left, hq_right, hscale],
      by linarith only [hq_base, hp_left, hp_right, hscale]⟩
  have hwidth : r * |p 0 - q 0| + |p 1 - q 1| ≤ r * b := by
    have hx : r * |p 0 - q 0| ≤ r * a - (p 1 + q 1 + 4) := calc
      r * |p 0 - q 0| = |r * (p 0 - q 0)| := by rw [abs_mul, abs_of_nonneg hr.le]
      _ ≤ _ := abs_le.mpr ⟨by linarith only [hp_left, hq_right],
        by linarith only [hq_left, hp_right]⟩
    have hy : |p 1 - q 1| ≤ p 1 + q 1 - 2 := abs_le.mpr
      ⟨by linarith only [hp_base], by linarith only [hq_base]⟩
    linarith only [hx, hy, hscale]

  have hsq : (r * |p 0 - q 0|) ^ 2 + 3 * |p 1 - q 1| ^ 2 ≤ (r * b) ^ 2 := by
    have hx : r * |p 0 - q 0| ≤ r * b - |p 1 - q 1| := by linarith only [hwidth]
    have hx_sq := pow_le_pow_left₀ (mul_nonneg hr.le (abs_nonneg _)) hx 2
    have hprod := mul_nonneg (abs_nonneg (p 1 - q 1))
      (show 0 ≤ r * b - 2 * |p 1 - q 1| by linarith only [hheight])
    nlinarith only [hx_sq, hprod]
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_right
    (by linarith only [hheight, abs_nonneg (p 1 - q 1)]) hr
  have hdist : dist p q ≤ b := by
    rw [plane_dist, Real.sqrt_le_left hb]
    simp only [mul_pow, hr_sq, sq_abs] at hsq
    linarith only [hsq]
  have hsep' : 2 ≤ dist p q := hsep 0 1 (by decide)
  have hside : 2 ≤ a - 2 * r := hsep'.trans hdist
  change 2 + 2 * r ≤ a
  linarith only [hside]
