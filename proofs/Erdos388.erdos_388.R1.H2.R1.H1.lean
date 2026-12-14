import OMAReductions.R_Erdos388_erdos_388_R1_H2_R1
open Finset

-- Step Erdos388.erdos_388.R1.H2.R1.H1: hypothesis H1 of reduction Erdos388.erdos_388.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H2_R1.H1 := by
  intro m₁ k₁ m₂ k₂ hk₁ hk₂ hp heq
  by_contra hle
  push_neg at hle
  have hne : (Icc 1 k₁).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hlt : ∏ i ∈ Icc 1 k₁, (m₁ + i) < ∏ i ∈ Icc 1 k₁, (m₂ + i) := by
    apply prod_lt_prod_of_nonempty
    · grind
    · omega
    · exact hne
  have hsub : ∏ i ∈ Icc 1 k₁, (m₂ + i) ≤ ∏ j ∈ Icc 1 k₂, (m₂ + j) := by
    apply prod_le_prod_of_subset_of_one_le'
    · grind
    · omega
  omega
