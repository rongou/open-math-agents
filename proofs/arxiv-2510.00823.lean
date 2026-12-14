import OMAStatements.S_arxiv_2510_00823

open scoped BigOperators

namespace OMA.S_arxiv_2510_00823

theorem q1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D : Set E} (hf : ConvexOn ℝ D f) {x z : E}
    (hx : x ∈ D) (hz : z ∈ D) {a : ℝ} (ha : 0 ≤ a) (z3 : a ≤ 1) :
    x + a • (z - x) ∈ D ∧
      f (x + a • (z - x)) ≤ (1 - a) * f x + a * f z := by
  have z11 : x + a • (z - x) = (1 - a) • x + a • z := by module
  rw [z11]
  exact ⟨hf.1 hx hz (sub_nonneg.mpr z3) ha (by ring),
    hf.2 hx hz (sub_nonneg.mpr z3) ha (by ring)⟩

theorem q2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D : Set E} {x y z : E} {r : ℝ}
    (hf : ConvexOn ℝ D f) (hx : x ∈ D) (hz : z ∈ D) (z1 : IsMinOn f D z)
    (hr : 0 < r) (hstep : ballStep f D x y r) :
    ((∃ u ∈ D ∩ Metric.closedBall x r, f u = f z) → f y = f z) ∧
    ((¬ ∃ u ∈ D ∩ Metric.closedBall x r, f u = f z) → ‖y - x‖ = r) ∧
    f y - f z ≤ (1 + r / ‖y - z‖)⁻¹ * (f x - f z) := by
  have hy := hstep.1.1
  have z8 := mem_closedBall_iff_norm.mp hstep.1.2
  constructor
  · rintro ⟨u, hu, he⟩
    exact le_antisymm (he ▸ hstep.2 hu) (z1 hy)
  constructor
  · intro z13
    apply le_antisymm z8
    by_contra! hr'
    have z19 : f z < f y := lt_of_le_of_ne (z1 hy) (fun h => z13 ⟨y, hstep.1, h.symm⟩)
    let a := min 1 ((r - ‖y - x‖) / (‖z - y‖ + 1))
    have ha : 0 < a := lt_min one_pos (div_pos (sub_pos.mpr hr') (by positivity))
    have z3 : a ≤ 1 := min_le_left _ _
    have z25 : a * (‖z - y‖ + 1) ≤ r - ‖y - x‖ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have z4 : y + a • (z - y) ∈ Metric.closedBall x r := by
      rw [mem_closedBall_iff_norm, show y + a • (z - y) - x = (y - x) + a • (z - y) by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.le]
      linarith
    have z2 := q1 hf hy hz ha.le z3
    have z5 : f y ≤ f (y + a • (z - y)) := hstep.2 ⟨z2.1, z4⟩
    nlinarith [z5.trans z2.2, mul_pos ha (sub_pos.mpr z19)]
  · by_cases he : y = z
    · rw [he, sub_self, sub_self, norm_zero, div_zero, add_zero, inv_one, one_mul]
      exact sub_nonneg.mpr (z1 hx)
    · let d := ‖y - z‖
      let a := r / (d + r)
      have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have z6 : 0 < d + r := add_pos hd hr
      have ha : 0 ≤ a := (div_pos hr z6).le
      have z3 : a ≤ 1 := (div_le_one z6).2 (by linarith)
      have z18 : ‖z - x‖ ≤ d + r := by
        rw [show z - x = (z - y) + (y - x) by abel]
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_rev z y).le z8)
      have z4 : x + a • (z - x) ∈ Metric.closedBall x r := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ha]
        calc
          _ ≤ a * (d + r) := mul_le_mul_of_nonneg_left z18 ha
          _ = r := div_mul_cancel₀ _ z6.ne'
      have z2 := q1 hf hx hz ha z3
      have z5 := hstep.2 (show x + a • (z - x) ∈ D ∩ Metric.closedBall x r from ⟨z2.1, z4⟩)
      have z10 : (1 + r / d)⁻¹ = 1 - a := by
        dsimp [a]
        have z17 : 1 + r / d = (d + r) / d := by field_simp
        rw [z17, inv_div]
        field_simp
        <;> ring
      change _ ≤ (1 + r / d)⁻¹ * _
      rw [z10]
      linarith [z5.trans z2.2]

theorem q3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f) (x z : E) :
    fderiv ℝ f x (z - x) ≤ f z - f x := by
  let p := fun a : ℝ => x + a • (z - x)
  have hp : ConvexOn ℝ Set.univ (fun a : ℝ => f (p a)) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ s t hs ht z16
    have z11 : p (s • a + t • b) = s • p a + t • p b := by
      dsimp [p]
      calc
        _ = (s + t) • x + (s * a + t * b) • (z - x) := by rw [z16, one_smul]
        _ = _ := by module
    change f (p (s • a + t • b)) ≤ s • f (p a) + t • f (p b)
    rw [z11]
    exact hf.2 (Set.mem_univ _) (Set.mem_univ _) hs ht z16
  have z21 : HasDerivAt p (z - x) 0 := by
    change HasDerivAt ((fun _ : ℝ => x) + fun a : ℝ => a • (z - x)) (z - x) 0
    simpa only [id_eq, zero_add, one_smul] using
      ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)))
  have z22 := (hd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 z21 (by simp [p])
  have h := hp.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ 1) zero_lt_one z22
  simpa [slope_def_field, p] using h

theorem q4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    {x y : E} {r : ℝ} (hr : 0 < r) (hstep : ballStep f Set.univ x y r) :
    r * ‖fderiv ℝ f y‖ ≤ f x - f y ∧ ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f x‖ := by
  let g := fderiv ℝ f y
  have z1 : IsMinOn f (Metric.closedBall x r) y := fun z hz =>
    hstep.2 ⟨Set.mem_univ _, hz⟩
  have z0 (z : E) (hz : z ∈ Metric.closedBall x r) : 0 ≤ g (z - y) :=
    z1.localize.hasFDerivWithinAt_nonneg (hd y).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_closedBall x r).segment_subset hstep.1.2 hz))
  have z9 : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have z23 : 0 ≤ g (x - y) := z0 x z9
  have z24 : ‖g‖ ≤ g (x - y) / r := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg z23 hr.le)
    intro v hv
    have z15 : x + r • v ∈ Metric.closedBall x r := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr.le, hv, mul_one]
    have z12 : x + (-r) • v ∈ Metric.closedBall x r := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg hr.le, hv, mul_one]
    have hp := z0 _ z15
    have hm := z0 _ z12
    rw [show x + r • v - y = (x - y) + r • v by abel, map_add, map_smul, smul_eq_mul] at hp
    rw [show x + (-r) • v - y = (x - y) + (-r) • v by abel, map_add, map_smul, smul_eq_mul] at hm
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [← neg_div, div_le_iff₀ hr]
      linarith
    · rw [le_div_iff₀ hr]
      linarith
  have z7 : r * ‖g‖ ≤ f x - f y := by
    have h := (le_div_iff₀ hr).1 z24
    linarith [q3 hf hd y x]
  refine ⟨z7, ?_⟩
  have z14 := (fderiv ℝ f x).le_opNorm (y - x)
  have z20 := mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hstep.1.2)
    (norm_nonneg (fderiv ℝ f x))
  have z27 := neg_le_abs (fderiv ℝ f x (y - x))
  have z26 := q3 hf hd x y
  rw [Real.norm_eq_abs] at z14
  apply le_of_mul_le_mul_left _ hr
  linarith

end OMA.S_arxiv_2510_00823

open OMA.S_arxiv_2510_00823

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_00823.main := by
  intro E _ _ f D z x r hf _ hz z4 z7 hr z0
  have hx (k : ℕ) : x k ∈ D := by
    cases k with
    | zero => exact z7
    | succ k => exact (z0 k).1.1
  refine ⟨fun k => q2 hf (hx k) hz z4 (hr k) (z0 k), ?_⟩
  rintro rfl hd
  have z2 (k : ℕ) := q4 hf hd (hr k) (z0 k)
  refine ⟨fun k => (z2 k).2, ?_⟩
  intro K _
  have z5 := Finset.sum_le_sum (s := Finset.range K) (fun k _ => (z2 k).1)
  have z1 (n : ℕ) :
      (∑ k ∈ Finset.range n, (f (x k) - f (x (k + 1)))) = f (x 0) - f (x n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [z1] at z5
  have z6 := z5.trans (sub_le_sub_left (z4 (hx K)) _)
  have z3 : 0 ≤ (∑ k ∈ Finset.range K, r k) := Finset.sum_nonneg fun k _ => (hr k).le
  rw [Finset.sum_congr rfl (fun k _ =>
    show r k / (∑ j ∈ Finset.range K, r j) * ‖fderiv ℝ f (x (k + 1))‖ =
      (r k * ‖fderiv ℝ f (x (k + 1))‖) / (∑ j ∈ Finset.range K, r j) by ring),
    ← Finset.sum_div]
  exact div_le_div_of_nonneg_right z6 z3
