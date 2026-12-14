import OMAStatements.S_mo_504227

open OMA.S_mo_504227

namespace OMA.P_mo_504227

lemma dw (z w : ℝ) : deriv (fun w => Real.exp (z + w)) w = Real.exp (z + w) := by
  have h := ((hasDerivAt_id w).const_add z).exp
  simpa using h.deriv

lemma dz (z w : ℝ) : deriv (fun z => Real.exp (z + w)) z = Real.exp (z + w) := by
  have h := ((hasDerivAt_id z).add_const w).exp
  simpa using h.deriv

end OMA.P_mo_504227

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504227.main) := by
  intro H
  have hyp : ∃ L : ℝ → ℝ → ℝ, ContDiff ℝ ⊤ (Function.uncurry L) ∧
      ∃ m : ℝ → ℝ → ℝ, ∀ y v a, m y v ≠ 0 ∧ EL L y v a = m y v * (a + v - 1) := by
    refine ⟨fun y v => Real.exp (y + v), ?_, fun y v => Real.exp (y + v), ?_⟩
    · have : Function.uncurry (fun y v : ℝ => Real.exp (y + v))
          = fun p : ℝ × ℝ => Real.exp (p.1 + p.2) := by
        funext p; rfl
      rw [this]
      exact Real.contDiff_exp.comp (contDiff_fst.add contDiff_snd)
    · intro y v a
      refine ⟨(Real.exp_pos _).ne', ?_⟩
      unfold EL
      have e1 : (fun z => deriv (fun w => Real.exp (z + w)) v) = fun z => Real.exp (z + v) := by
        funext z; exact OMA.P_mo_504227.dw z v
      have e2 : (fun w => deriv (fun w => Real.exp (y + w)) w) = fun w => Real.exp (y + w) := by
        funext w; exact OMA.P_mo_504227.dw y w
      simp only []
      rw [e1, e2, OMA.P_mo_504227.dz y v, OMA.P_mo_504227.dw y v]
      ring
  obtain ⟨φ, hper, hd⟩ := H hyp
  have hc : ∀ x, deriv (fun t => φ t - t) x = 0 := by
    intro x
    have h : HasDerivAt (fun t => φ t - t) (1 - 1) x := (hd x).sub (hasDerivAt_id' x)
    rw [h.deriv]; ring
  have hdiff : Differentiable ℝ (fun t => φ t - t) := by
    intro x
    exact ((hd x).sub (hasDerivAt_id' x)).differentiableAt
  have := is_const_of_deriv_eq_zero hdiff hc 1 0
  have h1 : φ 1 = φ 0 := by simpa using hper 0
  simp only [h1] at this
  norm_num at this
