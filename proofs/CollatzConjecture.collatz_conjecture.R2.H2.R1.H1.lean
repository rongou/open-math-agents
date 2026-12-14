import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1

/-! Check the bounded existential directly over the registered residue conditions.
First proof by @Genbox. Prior shorter proof by @romechenko. -/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1.H1 := by
  intro r hr hc hs
  refine Exists.imp (fun m (h : m < 17 ∧ _) => ⟨by omega, h.2⟩) ?_
  revert hs hc hr r
  decide +kernel
