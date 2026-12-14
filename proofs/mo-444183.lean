import OMAStatements.S_mo_444183

open OMA.S_mo_444183

open Filter MeasureTheory Set

namespace OMA.P_mo_444183

lemma hasDerivAt_psi (x : ℝ) :
    HasDerivAt (fun y : ℝ => ((Real.exp y : ℝ) : ℂ)) ((Real.exp x : ℝ) : ℂ) x :=
  (Real.hasDerivAt_exp x).ofReal_comp

lemma deriv_psi :
    deriv (fun y : ℝ => ((Real.exp y : ℝ) : ℂ)) = fun y : ℝ => ((Real.exp y : ℝ) : ℂ) := by
  funext x
  exact (hasDerivAt_psi x).deriv

end OMA.P_mo_444183

open OMA.P_mo_444183 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444183.main) := by
  intro h
  have hint := h (fun _ => 0) (fun y : ℝ => ((Real.exp y : ℝ) : ℂ)) (-1) contDiff_const
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp)
    tendsto_const_nhds tendsto_const_nhds
    (by
      intro h0
      have := congrFun h0 0
      simp at this)
    (by
      intro x
      rw [deriv_psi, deriv_psi]
      push_cast
      ring)
    (by norm_num)
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) volume := by
    refine Integrable.mono' hint.integrableOn aestronglyMeasurable_const ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro x hx
    simp only [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    have : 1 ≤ Real.exp x := Real.one_le_exp (le_of_lt hx)
    nlinarith
  rw [integrableOn_const_iff] at h1
  simp [Real.volume_Ioi] at h1
