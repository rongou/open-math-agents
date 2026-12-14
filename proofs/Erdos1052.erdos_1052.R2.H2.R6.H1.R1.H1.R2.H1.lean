import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R2.H1 := by
  intro p a hp hmod hpow hd
  let n := (p + 1).log2
  change p + 1 = 2 ^ n at hpow
  have hn : Odd n := by
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k, hk⟩ := he
      have eq : (p : ZMod 3) + 1 = 2 ^ n := by simpa using congrArg (fun t : ℕ => (t : ZMod 3)) hpow
      have cp : (p : ZMod 3) = 1 := by
        exact (ZMod.natCast_eq_natCast_iff p 1 3).mpr hmod
      rw [cp, hk, ← two_mul k, pow_mul] at eq
      have four : (2 : ZMod 3) ^ 2 = 1 := by decide
      rw [four, one_pow] at eq
      exact False.elim ((by decide : (1 : ZMod 3) + 1 ≠ 1) eq)
    · exact ho
  have eq : (2 : ZMod p) ^ n = 1 := by
    have e : (p : ZMod p) + 1 = 2 ^ n := by simpa using congrArg (fun t : ℕ => (t : ZMod p)) hpow
    simpa using e.symm
  have zero : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at zero
  have neg : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left zero
  have contra : (1 : ZMod p) = -1 := calc
    (1 : ZMod p) = ((2 : ZMod p) ^ n) ^ a := by rw [eq, one_pow]
    _ = ((2 : ZMod p) ^ a) ^ n := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = -1 := by rw [neg, hn.neg_one_pow]
  have z : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination contra
  have le := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff ..).mp z)
  have := hp.two_le
  omega
