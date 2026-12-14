import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3.H3 := by
  intro S a d M hd
  have hf : Function.Injective (fun j : ℕ => a + j * d) := by
    intro j1 j2 h
    have h1 : j1 * d = j2 * d := Nat.add_left_cancel h
    exact Nat.mul_right_cancel hd h1
  have himg :
      ((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).image (fun j => a + j * d) =
        ((Finset.Icc 1 M).image (fun j => a + j * d)) ∩ S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hmem⟩
    · rintro ⟨⟨j, hj, rfl⟩, hmem⟩
      exact ⟨j, ⟨hj, hmem⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hf]
