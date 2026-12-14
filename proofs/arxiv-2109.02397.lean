import OMAStatements.S_arxiv_2109_02397

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_02397.main := by
  intro φ ψ x hφ hψ hunit
  have hnorm : ‖φ x‖ = 1 := hunit.self_of_nhds
  have horth : ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ (φ x) (fderiv ℝ φ x v) = 0 := by
    intro v
    have h2 : (fun y => ‖φ y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [hunit] with y hy using by simp [hy]
    have h4 : fderiv ℝ (fun y => ‖φ y‖ ^ 2) x = 0 := by
      rw [h2.fderiv_eq]; simp
    rw [hφ.hasFDerivAt.norm_sq.fderiv] at h4
    have := congrArg (fun L => L v) h4
    simp at this
    linarith [this, real_inner_comm (φ x) (fderiv ℝ φ x v)]
  have hD : ∀ v, fderiv ℝ (fun y => Real.exp (ψ y) • φ y) x v =
      Real.exp (ψ x) • (fderiv ℝ ψ x v • φ x + fderiv ℝ φ x v) := by
    intro v
    have hE : HasFDerivAt (fun y => Real.exp (ψ y)) (Real.exp (ψ x) • fderiv ℝ ψ x) x :=
      hψ.hasFDerivAt.exp
    have h := (hE.smul hφ.hasFDerivAt).fderiv
    have h' : fderiv ℝ (fun y => Real.exp (ψ y) • φ y) x = _ := h
    rw [h']
    simp [smul_add, add_comm, mul_smul]
  have hsq : ∀ (w : EuclideanSpace ℝ (Fin 2)), ∑ i : Fin 2, (w i) ^ 2 = ‖w‖ ^ 2 := by
    intro w; rw [EuclideanSpace.norm_sq_eq]; simp
  have key : ∀ v : EuclideanSpace ℝ (Fin 2), ‖Real.exp (ψ x) • (fderiv ℝ ψ x v • φ x +
      fderiv ℝ φ x v)‖ ^ 2 =
      ‖Real.exp (ψ x) • φ x‖ ^ 2 * (‖fderiv ℝ φ x v‖ ^ 2 +
        (fderiv ℝ ψ x v) ^ 2) := by
    intro v
    rw [norm_smul, norm_smul, mul_pow, mul_pow, hnorm, norm_add_sq_real, norm_smul, inner_smul_left,
      mul_pow, hnorm, horth]
    simp [Real.norm_eq_abs, sq_abs]
    ring
  rw [Finset.sum_comm]
  simp_rw [hD, hsq, key]
  rw [Finset.sum_comm (f := fun i j => (fderiv ℝ φ x (EuclideanSpace.single j 1) i) ^ 2)]
  simp_rw [hsq]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]

