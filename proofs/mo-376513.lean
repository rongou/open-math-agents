import OMAStatements.S_mo_376513

open OMA.S_mo_376513

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_376513.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ _
    constructor
    · intro h
      haveI : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
      have h0 : Complex.exp 0 = charFun μ 0 := by simp [charFun_zero]
      exact Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
        ⟨charFun μ, continuous_charFun⟩ (a₀ := 0) h0 (fun a => h a)
    · rintro ⟨ψ, ⟨_, h⟩, _⟩ t
      rw [← h]
      exact Complex.exp_ne_zero _
  · intro μ _ ψ hψ
    constructor
    · intro h
      exact ⟨ψ, ⟨⟨hψ, h⟩, rfl⟩, fun χ hχ => hχ.2⟩
    · rintro ⟨χ, ⟨⟨_, h⟩, rfl⟩, _⟩
      exact h
  · refine ⟨(2⁻¹ : ENNReal) • (Measure.dirac (0:ℝ) + Measure.dirac Real.pi), ⟨?_⟩, 1, ?_⟩
    · simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
      rw [one_add_one_eq_two]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    · rw [charFun_apply_real, integral_smul_measure,
        integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
      simp [integral_dirac, Complex.exp_pi_mul_I]
