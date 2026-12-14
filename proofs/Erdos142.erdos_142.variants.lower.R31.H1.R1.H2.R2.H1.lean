import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2.H1 := by
  intro N r hr c
  let s := Finset.Icc 1 N
  let count := fun t : Fin r => (s.filter fun x => c x = t).card
  obtain ⟨t, _, ht⟩ := Finset.univ.exists_max_image count
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  refine ⟨t, ?_⟩
  calc
    N = s.card := by simp [s, Nat.card_Icc]
    _ = ∑ u : Fin r, count u :=
      Finset.card_eq_sum_card_fiberwise (f := c) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _u : Fin r, count t := Finset.sum_le_sum ht
    _ = count t * r := by simp [Nat.mul_comm]
