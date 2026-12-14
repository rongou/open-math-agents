import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2.H2 := by
  intro I _ _ S hS
  have hn (i : I) : S.mkQ (Pi.single i (1 : ℝ)) ≠ 0 := by
    exact fun h => hS i ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : I => S.mkQ (Pi.single i (1 : ℝ))) hn
  refine ⟨g.comp S.mkQ, ?_, hg⟩
  intro r hr
  change g (S.mkQ r) = 0
  have h : S.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hr
  rw [h, map_zero]
