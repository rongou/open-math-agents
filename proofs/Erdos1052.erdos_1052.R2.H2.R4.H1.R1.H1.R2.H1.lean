import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2.H1 := by
  intro T htwo hs k hk
  have lower (n : ℕ) : n ≤ T n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ 2
      · interval_cases n <;> simp [htwo]
      by_cases hp : Nat.Prime n
      · rw [hs n hp (by omega),
            OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1.half_eq hp (by omega),
            map_mul, htwo]
        have := ih ((1+n)/2) (by omega)
        exact Nat.le_mul_of_pos_right n (by omega)
      · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
        have he := Nat.mul_div_cancel' hd
        calc n = d*(n/d) := he.symm
             _ ≤ T d * T (n/d) := Nat.mul_le_mul (ih _ hdn)
               (ih _ (Nat.div_lt_self (by omega) (by omega)))
             _ = T n := by rw [← map_mul, he]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let y := 2^(2^(j+1)-1 : ℕ)+1
  have he : 2^(j+1)-1 = 2*(2^j-1)+1 := by
    rw [pow_succ]
    have : 0 < 2^j := by positivity
    omega
  have hm : (4 : ℕ) ^ (2^j-1) ≡ 1 [MOD 3] := by
    simpa using (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow (2^j-1)
  have hd : 3 ∣ y := by
    dsimp [y]
    rw [he, pow_succ, pow_mul]
    change 3 ∣ 4^(2^j-1)*2+1
    exact Nat.dvd_of_mod_eq_zero (by
      change 4^(2^j-1) % 3 = 1 at hm
      omega)
  have hy : y = 3 * (y/3) := (Nat.mul_div_cancel' hd).symm
  have hypos : 0 < y := by dsimp [y]; positivity
  have hnz : T (y/3) ≠ 0 := by have := lower (y/3); omega
  have hthree := hs 3 (by decide) (by decide)
  change T 3 = 3 * T (2*2) at hthree
  rw [map_mul, htwo] at hthree
  dsimp only
  intro r
  change (T y).factorization r = _ + (T (y/3)).factorization r
  conv_lhs => rw [hy, map_mul, hthree]
  rw [Nat.factorization_mul (by decide) hnz, Finsupp.add_apply]
