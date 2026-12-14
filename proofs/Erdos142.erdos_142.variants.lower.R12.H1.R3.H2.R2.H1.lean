import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2.H1 := by
  classical
  intro k N q f hfree
  let fiber (j : Fin q) := (Finset.Icc 1 N).filter (fun x => f x = j)
  have bound (j : Fin q) : (fiber j).card ≤ Erdos142.r k N := by
    apply le_csSup
    · refine ⟨N, ?_⟩
      rintro _ ⟨U, hU, _, rfl⟩
      exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
    · refine ⟨fiber j, Finset.filter_subset _ _, ?_, rfl⟩
      simpa [fiber] using hfree j
  calc
    N = ∑ j : Fin q, (fiber j).card := by
      simpa [fiber, Nat.card_Icc] using
        (Finset.sum_card_fiberwise_eq_card_filter (Finset.Icc 1 N) Finset.univ f).symm
    _ ≤ ∑ _j : Fin q, Erdos142.r k N := Finset.sum_le_sum (fun j _ => bound j)
    _ = q * Erdos142.r k N := by simp
