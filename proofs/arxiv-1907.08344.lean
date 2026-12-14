import OMAStatements.S_arxiv_1907_08344

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  let J := IsLocalRing.maximalIdeal R ^ N
  let p1 : R ⧸ (I ⊓ J) →ₗ[R] R ⧸ I := Submodule.factor inf_le_left
  let p2 : R ⧸ (I ⊓ J) →ₗ[R] R ⧸ J := Submodule.factor inf_le_right
  let φ : R ⧸ (I ⊓ J) →ₗ[R] (R ⧸ I) × (R ⧸ J) := p1.prod p2
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 : Submodule.Quotient.mk (p := I) r = 0 := congr_arg Prod.fst hx
    have h2 : Submodule.Quotient.mk (p := J) r = 0 := congr_arg Prod.snd hx
    rw [Submodule.Quotient.mk_eq_zero] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  calc Module.length R (R ⧸ (I ⊓ J))
      ≤ Module.length R ((R ⧸ I) × (R ⧸ J)) := Module.length_le_of_injective φ hφ_inj
    _ = Module.length R (R ⧸ I) + Module.length R (R ⧸ J) := Module.length_prod R (R ⧸ I) (R ⧸ J)
