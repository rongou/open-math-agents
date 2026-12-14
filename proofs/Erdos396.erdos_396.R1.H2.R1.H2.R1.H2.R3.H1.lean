import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3

/-! Previous proof credited @harrisonsmoove; shortened by @P46V using Codex.
Select min (n mod p) k, so a single index suffices even if no term is divisible by p. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro k n p m hp hkn hkp h
  let r := min (n % p) k
  have hr : r ≤ k := min_le_right _ _
  rw [Finset.sum_eq_single_of_mem r (by simp only [Finset.mem_range]; omega)
    fun j hj hji => padicValNat.eq_zero_of_not_dvd fun hd => ?_]
  · exact h r hr
  simp only [Finset.mem_range] at hj
  have he := Nat.modEq_of_dvd' (show j ≤ n by omega) hd
  change j % p = n % p at he
  rw [Nat.mod_eq_of_lt (by omega)] at he
  exact hji (by dsimp [r]; omega)
