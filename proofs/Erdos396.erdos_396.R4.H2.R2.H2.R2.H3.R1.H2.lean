import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2_H3_R1.H2 := by
  intro p q e i hp hi
  induction q using Nat.strong_induction_on generalizing e i with
  | h q ih =>
    by_cases hq : q = 0
    · subst q
      exact ⟨∅, by simp, by simp⟩
    have hp' : 1 < p := by omega
    have hpos : 0 < p ^ e := pow_pos (by omega) _
    have hrem := Nat.mod_lt q (by omega : 0 < p)
    have hlow : i + p ^ e * (q % p) < p ^ (e + 1) := by
      rw [pow_succ]
      calc
        _ < p ^ e + p ^ e * (q % p) := by omega
        _ = p ^ e * (q % p + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hrem
    obtain ⟨J, hcard, hJ⟩ := ih (q / p) (Nat.div_lt_self (by omega) hp')
      (e + 1) (i + p ^ e * (q % p)) hlow
    have hsplit : i + p ^ e * (q % p) + p ^ (e + 1) * (q / p) = i + p ^ e * q := by
      rw [pow_succ, mul_assoc, add_assoc, ← Nat.mul_add, Nat.mod_add_div]
    rw [hsplit] at hJ
    have hnext : e + 1 ∉ J := fun hj => by have := (hJ _ hj).1; omega
    rw [Nat.digits_def' hp' (by omega : 0 < q)]
    by_cases hd : p ≤ 2 * (q % p)
    · refine ⟨insert (e + 1) J, ?_, ?_⟩
      · simpa [List.filter_cons, hd, hnext] using Nat.succ_le_succ hcard
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · refine ⟨le_rfl, ?_⟩
          simpa [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hi] using hd
        · exact ⟨by have := (hJ r hr).1; omega, (hJ r hr).2⟩
    · refine ⟨J, ?_, ?_⟩
      · simpa [List.filter_cons, hd] using hcard
      · intro r hr
        exact ⟨by have := (hJ r hr).1; omega, (hJ r hr).2⟩
