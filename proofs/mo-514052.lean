import OMAStatements.S_mo_514052

open Matrix OMA.S_mo_514052

private theorem key (x y r : Fin 4 → ℝ) (R : Mat) (hR : weight x y r * R = 1) :
    dotProduct (curvature r) (R *ᵥ curvature r) = 0 := by
  let A : Mat := fun i =>
    ![x i / r i, y i / r i, curvature r i, (r i ^ 2 - x i ^ 2 - y i ^ 2) / (2 * r i)]
  let B : Mat := fun m j =>
    ![x j / r j, y j / r j, (r j ^ 2 - x j ^ 2 - y j ^ 2) / (2 * r j), curvature r j] m
  have hA : weight x y r = A * B := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [A, B, weight, curvature, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    ring
  have h1 : B * (R * A) = 1 := by
    rw [← Matrix.mul_assoc, mul_eq_one_comm, ← Matrix.mul_assoc, ← hA]
    exact hR
  exact congrArg (fun M : Mat => M 3 2) h1

theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr
  dsimp only
  let L : Mat := completeLaplacian - (2 : ℝ) • (1 : Mat)
  refine ⟨fun hw => ?_, fun ht => ?_⟩
  · rw [show degree (weight x y r) - laplacian (weight x y r) = weight x y r by
      unfold laplacian
      rw [sub_sub_cancel]]
    exact key x y r _ (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hw))
  · have hW : weight x y r = L := by
      ext i j
      have hi := (hr i).ne'
      have hj := (hr j).ne'
      by_cases hij : i = j
      · subst hij
        simp [L, weight, completeLaplacian]
        field_simp
        ring
      · simp [L, weight, completeLaplacian, hij, ht i j hij]
        field_simp
        ring
    have hsq : L * L = (4 : ℝ) • (1 : Mat) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, completeLaplacian, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    have hk := key x y r ((1 / 4 : ℝ) • L) (by
      rw [hW, Matrix.mul_smul, hsq, smul_smul]
      norm_num)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hk
    exact (mul_eq_zero.mp hk).resolve_left (by norm_num)
