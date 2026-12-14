import OMAReductions.R_wp_nagata_s_conjecture_on_curves_R1

theorem dense_nonvanishing {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℂ) (hP : P ≠ 0) :
    Dense {x : ι → ℂ | MvPolynomial.eval x P ≠ 0} := by
  classical
  rw [Metric.dense_iff]
  intro x ε hε
  by_contra h
  apply hP
  apply MvPolynomial.funext_set (fun i => Metric.ball (x i) ε)
    (fun i => infinite_of_mem_nhds (x i) (Metric.ball_mem_nhds _ hε))
  intro y hy
  rw [map_zero]
  by_contra hn
  exact h ⟨y, Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr
    (fun i => Metric.mem_ball.mp (hy i (Set.mem_univ i)))), hn⟩

theorem OMA.solution : OMA.R_wp_nagata_s_conjecture_on_curves_R1.H1 := by
  classical
  intro r E hE
  -- The extra polynomials separate the first coordinates of the marked points.
  let F := Sum.elim E (fun ij : Fin r × Fin r =>
    if ij.1 = ij.2 then 1 else MvPolynomial.X (ij.1, 0) - MvPolynomial.X (ij.2, 0))
  have hF (k) : F k ≠ 0 := by
    cases k with
    | inl n => exact hE n
    | inr ij =>
      rcases ij with ⟨i, j⟩
      by_cases h : i = j
      · simp [F, h]
      · simp [F, h, sub_ne_zero]
  let U (k) := {x : (Fin r × Fin 2) → ℂ | MvPolynomial.eval x (F k) ≠ 0}
  have hd : Dense (⋂ k, U k) := dense_iInter_of_isOpen
    (fun k => isOpen_ne_fun (MvPolynomial.continuous_eval (F k)) continuous_const)
    (fun k => dense_nonvanishing (F k) (hF k))
  obtain ⟨x, hx⟩ := hd.nonempty
  refine ⟨fun i j => x (i, j), ?_, ?_⟩
  · intro i j hij
    by_contra hne
    apply Set.mem_iInter.mp hx (.inr (i, j))
    simp only [F, Sum.elim_inr, if_neg hne, map_sub, MvPolynomial.eval_X, congrFun hij 0, sub_self]
  · aesop
