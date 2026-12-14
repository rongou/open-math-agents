import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2

/-! A covering bound for a finite family of progression-free sets. -/

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R13

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2.H2 := by
  classical
  intro k N q hk B hsub hfree
  have hdouble : r k (2 * N) ≤ 2 * r k N := by
    simpa only [two_mul] using r_add_le hk N N
  calc
    _ ≤ ∑ i, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin q, 2 * r k N :=
      Finset.sum_le_sum fun i _ => (card_le_r (hsub i) (hfree i)).trans hdouble
    _ = _ := by
      simp
      ring
