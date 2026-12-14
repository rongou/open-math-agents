import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1

/-!
The Conway-Guy set has 512 distinct subset sums.
-/

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1.H1 :=
  ⟨{77, 117, 137, 148, 154, 157, 159, 160, 161}, ⟨by decide, fun ⟨S, hS⟩ ⟨T, hT⟩ h =>
    Subtype.ext ((Finset.card_image_iff (f := (·.sum id))).mp (by decide +kernel) hS hT h)⟩, by decide⟩
