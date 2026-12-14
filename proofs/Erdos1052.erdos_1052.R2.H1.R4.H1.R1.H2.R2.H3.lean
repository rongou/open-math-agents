import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2.H3 := by
  intro P A
  refine ⟨∏ q ∈ (Finset.range (P + 1)).filter Nat.Prime, q ^ A q, fun E f hE => ?_⟩
  calc (∏ q ∈ E, q ^ f q) ≤ ∏ q ∈ E, q ^ A q :=
        Finset.prod_le_prod' (fun q hq => Nat.pow_le_pow_right (hE q hq).1.pos (hE q hq).2.2)
    _ ≤ ∏ q ∈ (Finset.range (P + 1)).filter Nat.Prime, q ^ A q := by
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro q hq
          have h1 := (hE q hq).2.1
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, (hE q hq).1⟩
        · intro q hq _
          rw [Finset.mem_filter] at hq
          exact Nat.one_le_pow _ _ hq.2.pos
