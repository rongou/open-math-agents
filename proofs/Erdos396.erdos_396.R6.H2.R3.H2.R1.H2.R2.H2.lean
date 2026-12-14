import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2

private lemma quadratic_bound (d : ℕ) (hd : 8 ≤ d) :
    (d+1)^2 * 3^d ≤ 100 * 4^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have h : (d+2)^2 * 3 ≤ 4 * (d+1)^2 := by
      nlinarith [Nat.mul_le_mul_right d hd]
    calc
      (d+1+1)^2 * 3^(d+1) = ((d+2)^2 * 3) * 3^d := by ring
      _ ≤ (4 * (d+1)^2) * 3^d := Nat.mul_le_mul_right _ h
      _ = 4 * ((d+1)^2 * 3^d) := by ring
      _ ≤ 4 * (100 * 4^d) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R2.H2 := by
  intro A M
  refine ⟨4*(3200*A+8), M, by omega, ?_⟩
  intro T hMT p hp hpow
  let n := Nat.log p T
  let b := Nat.log 2 p
  let d := n / 4
  have hn : 4*(3200*A+8) ≤ n := Nat.le_log_of_pow_le (by omega) hpow
  have hd : 3200*A+8 ≤ d := by dsimp [d]; omega
  have hb : 0 < b := Nat.log_pos (by decide) hp
  have hT : T ≤ 2^((b+1)*(n+1)) := by
    rw [pow_mul]
    calc
      T ≤ p^(n+1) := (Nat.lt_pow_succ_log_self (by omega : 1 < p) T).le
      _ ≤ _ := by
        gcongr
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have hprod : M*T ≤ 2^(((b+1)*(n+1))*2) := by
    rw [pow_mul, pow_two]
    exact Nat.mul_le_mul (hMT.trans hT) hT
  have hw : Nat.log 2 (M*T) ≤ 16*b*(d+1) := by
    calc
      Nat.log 2 (M*T) ≤ _ := Nat.log_mono_right hprod
      _ = ((b+1)*(n+1))*2 := Nat.log_pow (by decide) _
      _ ≤ ((2*b)*(4*(d+1)))*2 := by
        gcongr
        · omega
        · dsimp [d]; omega
      _ = _ := by ring
  have hdec : (32*A)*(d+1)*3^d ≤ 4^d := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 100)
    calc
      100*((32*A)*(d+1)*3^d) = (3200*A)*(d+1)*3^d := by ring
      _ ≤ (d+1)*(d+1)*3^d := by gcongr <;> omega
      _ = (d+1)^2*3^d := by ring
      _ ≤ _ := quadratic_bound d (by omega)
  change Nat.log 2 (M*T)*A*(2*3^d) ≤ b*4^d
  calc
    _ ≤ (16*b*(d+1))*A*(2*3^d) := by gcongr
    _ = b*((32*A)*(d+1)*3^d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hdec
