import OMAReductions.R_oeis_a327468_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a327468_R1_H2_R1.H1 := by
  intro k p e u hk hp hodd he hbase hunit
  have hk1 : 1 ≤ k := by omega
  have hInt : (p : ℤ) ∣ (k : ℤ) ^ u - (1 - k) := by
    have h : (p : ℤ) ∣ ((k ^ u + (k - 1) : ℕ) : ℤ) := by exact_mod_cast hbase
    push_cast [Nat.cast_sub hk1] at h
    convert h using 1
    ring
  have hLift := (pow_dvd_pow (p : ℤ) (Nat.le_succ e)).trans (dvd_sub_pow_of_dvd_sub hInt e)
  have hcong : ((k : ZMod (p ^ e)) ^ u) ^ (p ^ e) = (1 - k) ^ (p ^ e) := by
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub
      ((1 - (k : ℤ)) ^ p ^ e) (((k : ℤ) ^ u) ^ p ^ e) (p ^ e)).2 (by simpa using hLift)
    simpa using h.symm
  have heven : Even (p - 1) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
  have hpos : 1 ≤ (k - 1) ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hu := (ZMod.natCast_eq_zero_iff ..).2 hunit
  rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hu
  let x : ZMod (p ^ e) := 1 - k
  have hx : x ^ (p - 1) = 1 := by
    rw [show x = -((k - 1 : ℕ) : ZMod (p ^ e)) by simp [x, Nat.cast_sub hk1], heven.neg_pow]
    exact hu
  have hxp : x ^ p = x := by
    calc
      x ^ p = x ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_le]
      _ = x := by rw [pow_succ, hx, one_mul]
  have hall (j : ℕ) : x ^ p ^ j = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ p, pow_mul, ih, hxp]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.mul_comm (p ^ e) u, pow_mul,
    hcong, Nat.cast_sub hk1, Nat.cast_one]
  change x ^ p ^ e + ((k : ZMod (p ^ e)) - 1) = 0
  rw [hall]
  dsimp [x]
  ring
