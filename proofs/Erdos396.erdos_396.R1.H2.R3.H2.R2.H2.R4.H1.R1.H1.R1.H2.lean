import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4.H1.R1.H1.R1
-- H2 := a carry across p^j when adding m + m in base p puts p into centralBinom m.
-- Proof: Kummer's theorem (Nat.factorization_choose') counts carries; j is one of them.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1.H2 := by
  intro m p j hp hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp [Nat.mod_one] at hj
  have hm2 : p ^ j ≤ m + m := by
    have := Nat.mod_le m (p ^ j)
    omega
  have hjb : j < Nat.log p (m + m) + 1 :=
    Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hm2)
  have hfac := @Nat.factorization_choose' p m m (Nat.log p (m + m) + 1) hp (Nat.lt_succ_self _)
  have hpos : 0 < (Nat.choose (m + m) m).factorization p := by
    rw [hfac]
    apply Finset.card_pos.mpr
    refine ⟨j, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hj0, hjb⟩, by omega⟩
  have hc : Nat.centralBinom m = Nat.choose (m + m) m := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hc]
  exact Nat.dvd_of_factorization_pos (ne_of_gt hpos)
