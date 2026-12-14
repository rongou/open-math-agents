import OMAStatements.S_mo_262560

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  obtain ⟨a, ha⟩ := (Complex.norm_eq_one_iff A).mp hA
  obtain ⟨b, hb⟩ := (Complex.norm_eq_one_iff B).mp hB
  refine ⟨fun t : ℝ => Complex.exp (↑((1 - t) * a + t * b) * Complex.I), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · simpa using ha
  · simpa using hb
  · intro t
    exact Complex.norm_exp_ofReal_mul_I _
