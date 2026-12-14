import OMAReductions.R_mo_6241_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_mo_6241_R1.H1 := by
  classical
  intro n Λ hΛ
  have hzero : IsOpen ({(0 : Λ)} : Set Λ) :=
    (discreteTopology_iff_isOpen_singleton.mp hΛ) 0
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp hzero) 0 (by simp)
  refine ⟨ε / 4, by positivity, ?_⟩
  intro a ha hne
  have hεle : ε ≤ ‖a‖ := by
    by_contra hn
    have hlt : ‖a‖ < ε := lt_of_not_ge hn
    have hmem : (⟨a, ha⟩ : Λ) ∈ Metric.ball (0 : Λ) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      simpa using hlt
    have hzero' := hball hmem
    have hval : a = 0 := by
      have h' : (⟨a, ha⟩ : Λ) = 0 := by simpa using hzero'
      exact congrArg Subtype.val h'
    exact hne hval
  nlinarith
