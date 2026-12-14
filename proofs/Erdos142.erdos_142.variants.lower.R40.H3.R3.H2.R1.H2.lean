import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R1

/-! A largest color class contains at least the average share of the interval. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R1.H2 := by
  intro N q c
  let count (t : Fin q) := ((Finset.Icc 1 N).filter (fun x => c x = t)).card
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ count
    ⟨c 0, Finset.mem_univ _⟩
  refine ⟨t, ?_⟩
  calc
    N = (Finset.Icc 1 N).card := by simp
    _ = ∑ u : Fin q, count u :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _u : Fin q, count t := Finset.sum_le_sum ht
    _ = q * count t := by simp
