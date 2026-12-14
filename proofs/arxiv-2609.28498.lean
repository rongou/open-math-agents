import OMAStatements.S_arxiv_2609_28498

-- Problem: Affine Spherical Mass and a Gaussian Kinematic Formula for Tropical Two-Fans
-- Upstream: formal-conjectures statements/arxiv-2609.28498.lean:0 (declaration OMA.S_arxiv_2609_28498.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  set P : OMA.S_arxiv_2609_28498.Coord := ![r, s, ρ, a] with hP
  have hx' : HasDerivAt x t (P 1) := hx
  have hy' : HasDerivAt y u (P 3) := hy
  have hX := hx'.hasFDerivAt.comp P (hasFDerivAt_apply (𝕜 := ℝ) 1 P)
  have hY := hy'.hasFDerivAt.comp P (hasFDerivAt_apply (𝕜 := ℝ) 3 P)
  have hF := ((hasFDerivAt_apply (𝕜 := ℝ) 0 P).smul hX).sub
    ((hasFDerivAt_apply (𝕜 := ℝ) 2 P).smul hY)
  unfold OMA.S_arxiv_2609_28498.jacobian
  have hF' : HasFDerivAt (fun p : OMA.S_arxiv_2609_28498.Coord => p 0 • x (p 1) - p 2 • y (p 3)) _ P := hF
  rw [hF'.fderiv]
  rw [← abs_of_pos (mul_pos hr hρ), ← abs_mul]
  congr 1
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, LinearMap.toMatrix_apply, hP, Pi.single_apply]
  ring
