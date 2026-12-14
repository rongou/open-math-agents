import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H2_R1_H1_R1

/-! A uniform bound comparing binary and base-p logarithmic weights. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H2_R1_H1_R1.H2 := by
  intro c
  refine ⟨4 * c + 1, ?_⟩
  intro s hs T p hp hroot
  let a := Nat.log 2 p
  let d := Nat.log p T
  have hpow := (Nat.le_nthRoot_iff (by omega : s ≠ 0)).mp hroot
  have hsd : s ≤ d := Nat.le_log_of_pow_le (by omega) hpow
  have ha : 1 ≤ a := Nat.le_log_of_pow_le (by decide) (by simpa using hp)
  have hT : T < 2 ^ ((a + 1) * (d + 1)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self (by omega : 1 < p) T).trans_le
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le _)
  have hlog := Nat.log_lt_of_lt_pow' (by positivity : (a + 1) * (d + 1) ≠ 0) hT
  have hbound : Nat.log 2 T ≤ (2 * a) * (2 * d) :=
    hlog.le.trans (Nat.mul_le_mul (by omega) (by omega))
  calc
    c * Nat.log 2 T ≤ c * ((2 * a) * (2 * d)) := Nat.mul_le_mul_left _ hbound
    _ = a * ((4 * c) * d) := by ring
    _ ≤ a * (d * d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = a * d ^ 2 := by ring
