import OMAStatements.S_mo_258686

open OMA.S_mo_258686 in
theorem OMA.solution : type_of% @OMA.S_mo_258686.main := by
  have hpi : Circle.exp Real.pi ≠ 1 := by
    intro h
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num [Complex.exp_pi_mul_I] at h2
  have hsq : Circle.exp Real.pi ^ 2 = 1 := by
    rw [pow_two, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have key : ∀ U : Set G, IsOpen U → 1 ∈ U → ∃ z : G, z ∈ U ∧ z ≠ 1 ∧ z ^ 2 = 1 := by
    intro U hU h1
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU 1 h1
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset I
    refine ⟨Function.update 1 j (Circle.exp Real.pi), hsub ?_, ?_, ?_⟩
    · intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne hij]
      exact (hu i hi).2
    · intro h
      exact hpi (by simpa using congrFun h j)
    · funext i
      rw [Pi.pow_apply]
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, hsq]
        rfl
      · rw [Function.update_of_ne hij]
        exact one_pow 2
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro hd
    obtain ⟨z, hz, hne, -⟩ := key {1} (isOpen_discrete _) rfl
    exact hne hz
  · rintro ⟨U, hU, h1, huniq⟩
    obtain ⟨z, hz, hne, hzsq⟩ := key U hU h1
    obtain ⟨y, -, hy⟩ := huniq 1 h1 2 (by decide)
    exact hne ((hy z ⟨hz, hzsq⟩).trans (hy 1 ⟨h1, one_pow 2⟩).symm)

