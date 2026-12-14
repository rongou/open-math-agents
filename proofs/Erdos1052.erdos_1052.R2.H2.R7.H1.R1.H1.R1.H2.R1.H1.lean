import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2.H1,
-- solved in proofs/Erdos1052.erdos_1052.R2.H2.R7.H1.R1.H1.R1.H2.R2.H1.lean (LTS 8df6f28). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R2.H2.R7.H1.R1.H1.R1.H2.R2.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R1.H1 := by
  intro p a hp hmod hd
  by_contra! hall
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p + 1 = 2 ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
      (fun {q} hq hdiv => hall q (Nat.mem_primeFactors.mpr ⟨hq, hdiv, by omega⟩))⟩
  have hodd : Odd k := by
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ho
    · have he : 2 ^ k % 3 = 1 := by
        rw [hj, ← two_mul, pow_mul, Nat.pow_mod]
        simp
      omega
    · exact ho
  have hkz := congrArg (fun n : ℕ => (n : ZMod p)) hk
  push_cast at hkz
  simp at hkz
  have haz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at haz
  have ha : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left haz
  have he : (1 : ZMod p) = -1 := calc
    1 = ((2 : ZMod p)^k)^a := by rw [← hkz, one_pow]
    _ = ((2 : ZMod p)^a)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = -1 := by rw [ha, hodd.neg_one_pow]
  have hz : ((2 : ℕ) : ZMod p) = 0 := by
    change (2 : ZMod p) = 0
    linear_combination he
  have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have := hp.two_le
  omega
