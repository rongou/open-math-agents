import OMAReductions.R_Erdos388_erdos_388_variants_general_R1_H2_R1

-- Step Erdos388.erdos_388.variants.general.R1.H2.R1.H1: hypothesis H1 of reduction Erdos388.erdos_388.variants.general.R1.H2.R1
-- Credit: @dogaozden

open Finset in
theorem OMA.solution : OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1.H1 := by
  intro a b m₁ k₁ m₂ k₂ _ hb _ _ hm ham hlt he
  have hsub : insert k₂ (Icc 1 k₁) ⊆ Icc 1 k₂ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · have := Finset.mem_Icc.mp hx
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  have hU : (m₂ + k₂) * ∏ i ∈ Icc 1 k₁, (m₂ + i) ≤ ∏ j ∈ Icc 1 k₂, (m₂ + j) := by
    rw [← Finset.prod_insert (fun h => by have := (Finset.mem_Icc.mp h).2; omega)]
    apply Finset.prod_le_prod_of_subset_of_one_le' hsub
    intro i _ _; omega
  have h1 : (m₂ + k₂) * ∏ i ∈ Icc 1 k₁, (m₁ + i) ≤ ∏ j ∈ Icc 1 k₂, (m₂ + j) :=
    le_trans (Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun i _ => by omega))) hU
  have h2 : ∏ j ∈ Icc 1 k₂, (m₂ + j) ≤ b * ∏ j ∈ Icc 1 k₂, (m₂ + j) :=
    Nat.le_mul_of_pos_left _ hb
  have h3 : a * ∏ i ∈ Icc 1 k₁, (m₁ + i) < (m₂ + k₂) * ∏ i ∈ Icc 1 k₁, (m₁ + i) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Finset.prod_pos (fun i hi => by
      have := (Finset.mem_Icc.mp hi).1; omega))
  have h4 := lt_of_lt_of_le h3 (le_trans h1 h2)
  rw [he] at h4
  exact lt_irrefl _ h4
