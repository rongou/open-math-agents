import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3

-- Credit: @SulkBash, first proof, and @harrisonsmoove, previous shorter proof.

/-! Only the index equal to the remainder of `n` modulo `p` can contribute. -/

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro k n p m hp hkn hkp h
  calc
    _ ≤ ∑ i ∈ range (k + 1), if i = n % p then m else 0 := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      split_ifs with he
      · exact h i (by omega)
      · rw [padicValNat.eq_zero_of_not_dvd]
        intro hd
        have hm := (Nat.modEq_iff_dvd' (show i ≤ n by omega)).2 hd
        exact he (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (show i < p by omega)] using hm)
    _ ≤ _ := by rw [sum_ite_eq']; split_ifs <;> omega
