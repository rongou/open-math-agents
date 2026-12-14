import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1

private lemma mersenne_not_dvd {q k a : ℕ} (hq : 3 < q) (hk : 2^k = 1+q) :
    ¬ q ∣ 2^a + 1 := by
  intro hd
  have kp : 0 < k := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hk
    omega
  have step : 2^k ≡ 1 [MOD q] := by simp [hk, Nat.ModEq]
  let r := a % k
  have hr : r < k := Nat.mod_lt _ kp
  have red : 2^a ≡ 2^r [MOD q] := by
    conv_lhs => rw [← Nat.mod_add_div a k, pow_add, pow_mul]
    simpa [r] using (step.pow (a/k)).mul_left (2^r)
  have small := Nat.modEq_zero_iff_dvd.mp ((red.add_right 1).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr hd))
  have lower := Nat.le_of_dvd (by positivity : 0 < 2^r+1) small
  have upper : (2:ℕ)^(r+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) hr
  rw [pow_succ] at upper
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1.H1 := by
  intro a d f y ha hd hf x h D F hx hy factors
  have xp : 0 < x := by dsimp [x]; positivity
  have hp : 0 < h := by dsimp [h]; positivity
  have e := Nat.div_mul_cancel (Nat.gcd_dvd_left D F)
  rw [hx] at e
  change x * D.gcd F = d*x at e
  have g : D.gcd F = d := by nlinarith
  have eqn := Nat.div_mul_cancel (Nat.gcd_dvd_right D F)
  rw [hy, g] at eqn
  change y*d = f*h at eqn
  have yp : y ≠ 0 := by intro hz; rw [hz, zero_mul] at eqn; nlinarith
  have cop : h.Coprime y := by
    by_contra bad
    obtain ⟨q, pq, qh, qy⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    obtain ⟨big, oddPart⟩ := factors q (Nat.mem_primeFactors.mpr ⟨pq,qy,yp⟩)
    have power := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    rw [oddPart, mul_one] at power
    exact mersenne_not_dvd big power qh
  have hdiv : h ∣ y*d := eqn ▸ dvd_mul_left _ _
  obtain ⟨t, rfl⟩ := cop.dvd_of_dvd_mul_left hdiv
  have ft : f = y*t := by nlinarith
  subst f
  have tp : 0 < t := Nat.pos_of_ne_zero fun hz => by simp [hz] at hd
  rw [Nat.gcd_mul_right, cop.gcd_eq_one, one_mul]
  simp [Nat.mul_div_cancel _ tp]
