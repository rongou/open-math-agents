import OMAStatements.S_mo_359145

open OMA.S_mo_359145

theorem OMA.solution : type_of% @OMA.S_mo_359145.main := by
  intro X H _ _ _ eval _ hinf ε hε hε1 C
  let K : Submodule ℝ H := Submodule.span ℝ (C : Set H)
  have hfin : FiniteDimensional ℝ K := Module.Finite.span_finset ℝ C
  have hK : K ≠ ⊤ := by
    intro h
    apply hinf
    have h2 : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := h ▸ hfin
    exact LinearEquiv.finiteDimensional (Submodule.topEquiv)
  have hKo : Kᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
  have hn : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  refine ⟨(‖v‖⁻¹ : ℝ) • v, hn.le, ?_⟩
  · intro c hc
    have hcK : c ∈ K := Submodule.subset_span hc
    have hfK : (‖v‖⁻¹ : ℝ) • v ∈ Kᗮ := Submodule.smul_mem _ _ hvK
    have hin : inner ℝ ((‖v‖⁻¹ : ℝ) • v) c = 0 :=
      Submodule.inner_left_of_mem_orthogonal hcK hfK
    have hp := norm_sub_sq_eq_norm_sq_add_norm_sq_real hin
    rw [hn] at hp
    rw [dist_eq_norm]
    have h0 : 0 ≤ ‖(‖v‖⁻¹ : ℝ) • v - c‖ := norm_nonneg _
    nlinarith [mul_self_nonneg ‖c‖]
