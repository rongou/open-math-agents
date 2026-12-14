import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3

/-! The first projection on the subspace admits a linear left inverse. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3.H2 := by
  intro ι _ W hW
  let p := (LinearMap.fst ℝ (ι → ℝ) ℝ).comp W.subtype
  have hk : LinearMap.ker p = ⊥ := by
    apply le_antisymm _ bot_le
    rintro ⟨⟨v, r⟩, hw⟩ hv
    change v = 0 at hv
    subst v
    have hr : r = 0 := by
      by_contra hn
      apply hW
      simpa [Prod.smul_mk, smul_eq_mul, hn] using W.smul_mem r⁻¹ hw
    subst r
    exact (⊥ : Submodule ℝ W).zero_mem
  obtain ⟨g, hg⟩ := p.exists_leftInverse_of_injective hk
  refine ⟨((LinearMap.snd ℝ (ι → ℝ) ℝ).comp W.subtype).comp g, ?_⟩
  intro v r hw
  let w : W := ⟨(v, r), hw⟩
  have h : g v = w := LinearMap.congr_fun hg w
  exact congrArg (fun x : W => x.val.2) h
