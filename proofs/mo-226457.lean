import OMAStatements.S_mo_226457

open Polynomial Ideal

theorem OMA.solution : type_of% @OMA.S_mo_226457.main := by
  intro R _ f
  constructor
  · intro M
    constructor
    · rintro ⟨hM, hf⟩
      letI := Quotient.field M
      let π := Ideal.Quotient.mk M
      have hπ : eval₂RingHom (π.comp C) (π X) = π := by
        ext <;> simp [π]
      refine ⟨R[X] ⧸ M, inferInstance, π.comp C, π X, ?_⟩
      rw [hπ]
      exact ⟨Quotient.mk_surjective, Quotient.eq_zero_iff_mem.mpr hf,
        mk_ker.symm⟩
    · rintro ⟨K, _, ι, x, hs, hf, rfl⟩
      exact ⟨RingHom.ker_isMaximal_of_surjective _ hs, hf⟩
  · intro g
    let J : Ideal R[X] := span {f}
    have hj : g ∈ J.jacobson ↔ ∀ M : Ideal R[X], M.IsMaximal → f ∈ M → g ∈ M := by
      simp only [J, jacobson, mem_sInf, Set.mem_setOf_eq,
        span_singleton_le_iff_mem]
      constructor
      · intro h M hm hf
        exact h ⟨hf, hm⟩
      · intro h M hm
        exact h M hm.2 hm.1
    rw [← hj, mem_jacobson_iff]
    simp only [J, mem_span_singleton, mul_add, mul_one, mul_assoc, add_comm]

