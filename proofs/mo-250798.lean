import OMAStatements.S_mo_250798

open OMA.S_mo_250798

theorem OMA.solution : type_of% @OMA.S_mo_250798.main := by
  intro E F G H _ _ _ _ _ _ _ _ A J D b α x y hα hx hy
  have hgap := hy x
  have hbase := hx y
  have hd : α * ‖D y‖ ^ 2 ≤ α * ‖D x‖ ^ 2 := by
    linarith only [hgap, hbase]
  have hds := (mul_le_mul_iff_of_pos_left hα).mp hd
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hds, ?_⟩
  have hm := hx ((1 / 2 : ℝ) • (x + y))
  have ha : A ((1 / 2 : ℝ) • (x + y)) - b =
      (1 / 2 : ℝ) • ((A x - b) + (A y - b)) := by
    simp only [map_smul, map_add]
    module
  have hj : J ((1 / 2 : ℝ) • (x + y)) =
      (1 / 2 : ℝ) • (J x + J y) := by
    simp only [map_smul, map_add]
  have hp := parallelogram_law_with_norm ℝ (A x - b) (A y - b)
  have hq := parallelogram_law_with_norm ℝ (J x) (J y)
  have hp' : (A x - b) - (A y - b) = A (x - y) := by
    rw [map_sub]
    abel
  rw [hp'] at hp
  rw [← map_sub] at hq
  have hq' := congrArg (fun r : ℝ => α * r) hq
  unfold l2Loss at hm hgap
  rw [ha, hj] at hm
  simp only [norm_smul, Real.norm_eq_abs] at hm
  norm_num at hm
  nlinarith only [hm, hp, hq', hgap]
