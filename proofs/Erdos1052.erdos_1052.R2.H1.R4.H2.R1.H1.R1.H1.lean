import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1.H1 := by
  intro K
  let C := (K + 1) ^ 2
  refine ⟨C ^ (K + 1), ?_⟩
  intro T e h
  have bounds (q : ℕ) (hq : q ∈ T) : q ≤ K ∧ q ^ e q ≤ C := by
    obtain ⟨hq2, he, _, hdiv⟩ := h q hq
    have hpos : 0 < 1 + q := by omega
    have hcub : q ^ 3 ≤ q ^ e q := Nat.pow_le_pow_right (by omega) he
    have hbase : q ≤ K := by
      apply le_trans _ hdiv
      apply (Nat.le_div_iff_mul_le hpos).2
      nlinarith [Nat.mul_le_mul_left (q * q) hq2]
    have hlt := (Nat.div_lt_iff_lt_mul hpos).1 (Nat.lt_succ_of_le hdiv)
    change 1 + q ^ e q < (K + 1) * (1 + q) at hlt
    refine ⟨hbase, ?_⟩
    calc
      q ^ e q ≤ (K + 1) * (1 + q) := by omega
      _ ≤ (K + 1) * (K + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = C := by simp [C, pow_two]
  have hsub : T ⊆ Finset.range (K + 1) := by
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bounds q hq).1)
  have hcard : T.card ≤ K + 1 := by simpa using Finset.card_le_card hsub
  calc
    ∏ q ∈ T, q ^ e q ≤ ∏ _q ∈ T, C := Finset.prod_le_prod' fun q hq => (bounds q hq).2
    _ = C ^ T.card := by simp
    _ ≤ C ^ (K + 1) := Nat.pow_le_pow_right (by dsimp [C]; positivity) hcard
