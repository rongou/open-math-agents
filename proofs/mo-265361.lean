import OMAStatements.S_mo_265361

open OMA.S_mo_265361

theorem OMA.solution : type_of% @OMA.S_mo_265361.main := by
  intro A _ _ _ eval z hRefl
  ext φ
  constructor
  · intro hφ a ha
    let K : Submodule ℂ (StrongDual ℂ A) :=
      LinearMap.ker ((NormedSpace.inclusionInDoubleDual ℂ A a : StrongDual ℂ A →L[ℂ] ℂ) :
        StrongDual ℂ A →ₗ[ℂ] ℂ)
    have hK : IsClosed (K : Set (StrongDual ℂ A)) :=
      ContinuousLinearMap.isClosed_ker (NormedSpace.inclusionInDoubleDual ℂ A a)
    have hspan : Submodule.span ℂ (Set.range (eval ∘ z)) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      simpa [K] using ha n
    have h2 := Submodule.topologicalClosure_minimal _ hspan hK hφ
    simpa [K] using h2
  · intro hφ
    by_contra hnot
    set M := (Submodule.span ℂ (Set.range (eval ∘ z))).topologicalClosure with hM
    obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℂ (Submodule.Quotient.mk φ : StrongDual ℂ A ⧸ M)
    obtain ⟨a, ha⟩ := hRefl (g.comp M.mkQL)
    have hΨ : ∀ ψ : StrongDual ℂ A, g (M.mkQ ψ) = ψ a := fun ψ => by
      have := congrArg (fun F => F ψ) ha
      simpa using this.symm
    have hza : ∀ n, eval (z n) a = 0 := fun n => by
      rw [← hΨ]
      have hmem : eval (z n) ∈ M :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).2 hmem, map_zero]
    have h0 : φ a = 0 := hφ a hza
    rw [← hΨ] at h0
    have hn : ‖(Submodule.Quotient.mk φ : StrongDual ℂ A ⧸ M)‖ = 0 := by
      have : g (Submodule.Quotient.mk φ) = 0 := h0
      rw [hg] at this
      exact Complex.ofReal_eq_zero.1 this
    have hcl : φ ∈ closure (M : Set (StrongDual ℂ A)) :=
      QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure.1 hn
    have hMc : IsClosed (M : Set (StrongDual ℂ A)) := by
      rw [hM]; exact Submodule.isClosed_topologicalClosure _
    rw [hMc.closure_eq] at hcl
    exact hnot hcl
