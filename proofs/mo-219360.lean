import OMAStatements.S_mo_219360

theorem OMA.solution : type_of% @OMA.S_mo_219360.main := by
  intro R S _ _ _ _ A I J
  have hI : ∀ s : S, s ∈ I ↔ ∀ t : S, s * t ∈ A := fun s => Iff.rfl
  have hJ : J = Module.annihilator R (S ⧸ A) := by
    ext r
    rw [Module.mem_annihilator]
    show (algebraMap R S r) ∈ I ↔ _
    rw [hI]
    constructor
    · intro h m
      induction m using Submodule.Quotient.induction_on with
      | H t =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
        exact h t
    · intro h t
      have := h (Submodule.Quotient.mk t)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def] at this
      exact this
  refine ⟨fun D => ⟨fun hD x hx => ?_, fun hD s hs t => hD _ (D.mul_mem_right t hs)⟩, hJ, ?_⟩
  · have := (hI x).mp (hD hx) 1
    rwa [mul_one] at this
  · rw [hJ, Module.support_eq_zeroLocus]
