import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
noncomputable section


/-- This isolated existential leaf permits changing the centered-trace tag.
The zero tag does not establish the stress Ward identity or UV trace test. -/
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1.H1 := by
  intro g _ _ h
  obtain ⟨C, hc, o, ho, T, hW, hR, hO⟩ := h
  let T₀ : Hierarchy C := { T with centeredTrace := 0 }
  have hr : T₀.Reconstructed :=
    ⟨hR.wightman,hR.faithful,hR.injective,hR.acts,hR.covers,hR.represents,hR.normalized,
      hR.fullSupport,hR.permutation,hR.smooth,hR.characterContinuity,hR.mixture,hR.analytic,
      hR.root,hR.boundary⟩
  have hop : T₀.OperatorProductExpansion := ⟨hO.coefficients,hO.remainder⟩
  refine ⟨C, hc, o, ho, T₀, hW, hr, hop, ?_⟩
  intro f
  change inner ℂ T.theory.fields.vacuum.1
    (T.theory.fields.field (T.toLabel 4 0) f T.theory.fields.vacuum).1 = 0
  simp


