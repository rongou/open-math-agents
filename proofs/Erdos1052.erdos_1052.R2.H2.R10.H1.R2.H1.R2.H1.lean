import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2.H1 := by
  intro q a _ hq hcompl hd
  let k := (q + 1).factorization 2
  have hk : 2 ^ k = q + 1 := by
    simpa [hcompl] using Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
  have hkpos : 0 < k := by
    by_contra! hz
    have : k = 0 := by omega
    rw [this, pow_zero] at hk
    omega
  have cycle : 2 ^ k ≡ 1 [MOD q] := by
    rw [hk]
    simpa using (Nat.modulus_modEq_zero (n := q)).add_right 1
  let r := a % k
  have reduce : 2 ^ a ≡ 2 ^ r [MOD q] := calc
    2 ^ a = 2 ^ r * (2 ^ k) ^ (a / k) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ r * 1 ^ (a / k) [MOD q] := (cycle.pow _).mul_left _
    _ = 2 ^ r := by simp
  have smallDvd := ((reduce.add_right 1).dvd_iff (dvd_refl q)).mp hd
  have hr : r < k := Nat.mod_lt _ hkpos
  have bound : 2 ^ (r + 1) ≤ (2 : ℕ) ^ k :=
    Nat.pow_le_pow_right (by decide) hr
  rw [pow_succ, hk] at bound
  have := Nat.le_of_dvd (by positivity) smallDvd
  omega
