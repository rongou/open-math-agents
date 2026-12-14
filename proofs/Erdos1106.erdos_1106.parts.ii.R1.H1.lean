import OMAReductions.R_Erdos1106_erdos_1106_parts_ii_R1
open Finset

-- READY step Erdos1106.erdos_1106.parts.ii.R1.H1 | PR 73751 | by LD (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos1106_erdos_1106_parts_ii_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨S, hS, hSp⟩ := hN n hn
  have hne : ∏ i ∈ Icc 1 n, Nat.partitionNumber i ≠ 0 := by simp [Nat.partitionNumber, prod_ne_zero_iff]
  have hsub : S ⊆ (∏ i ∈ Icc 1 n, Nat.partitionNumber i).primeFactors := by
    intro p hp
    obtain ⟨hpp, i, hi1, hin, hdvd⟩ := hSp p hp
    rw [Nat.mem_primeFactors]
    exact ⟨hpp, hdvd.trans (dvd_prod_of_mem _ (mem_Icc.mpr ⟨hi1, hin⟩)), hne⟩
  exact lt_of_lt_of_le hS (card_le_card hsub)
