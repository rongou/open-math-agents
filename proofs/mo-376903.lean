import OMAStatements.S_mo_376903

open OMA.S_mo_376903

theorem OMA.solution : type_of% @OMA.S_mo_376903.main := by
  refine ⟨Real.exp, Real.contDiff_exp, ?_, ?_, ?_⟩
  · intro x
    rw [Real.deriv_exp]
    exact (Real.exp_pos x).ne'
  · rintro ⟨x, hx⟩
    exact (Real.exp_pos x).ne' hx
  · intro ε hε
    refine ⟨fun x => Real.exp x - ε / 2, Real.contDiff_exp.sub contDiff_const, ?_, ?_, ?_, ?_⟩
    · intro x
      have h : deriv (fun x => Real.exp x - ε / 2) x = Real.exp x := by
        simp
      rw [h]
      exact (Real.exp_pos x).ne'
    · refine ⟨ε / 2, by linarith, by linarith, ?_⟩
      intro x
      rw [Real.dist_eq]
      have : Real.exp x - (Real.exp x - ε / 2) = ε / 2 := by ring
      rw [this, abs_of_pos (by linarith)]
    · refine ⟨Real.log (ε / 2), ?_⟩
      simp only
      rw [Real.exp_log (by linarith)]
      ring
    · rintro ⟨e⟩
      have hpos : (0 : ℝ) < ε / 2 := by linarith
      have hz : Real.exp (Real.log (ε / 2)) - ε / 2 = 0 := by
        rw [Real.exp_log hpos]; ring
      obtain ⟨y, hy⟩ := e.symm ⟨Real.log (ε / 2), hz⟩
      exact (Real.exp_pos y).ne' hy
