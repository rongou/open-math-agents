import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H1_R2

private lemma small_common_divisor {p e a : ℕ} (he : 2^e = 1+p)
    (hd : p ∣ 2^a+1) : p ≤ 3 := by
  by_contra! hp
  have hepos : 0 < e := by
    by_contra! hz
    have : e = 0 := by omega
    simp [this] at he
    omega
  have hm : 2^e ≡ 1 [MOD p] := by
    rw [he]
    simp [Nat.ModEq]
  have hr : 2^a ≡ 2^(a%e) [MOD p] := by
    calc
      2^a = 2^(a%e + e*(a/e)) := by rw [Nat.mod_add_div]
      _ = 2^(a%e) * (2^e)^(a/e) := by rw [pow_add, pow_mul]
      _ ≡ 2^(a%e) * 1^(a/e) [MOD p] := (hm.pow _).mul_left _
      _ = _ := by simp
  have hdiv : p ∣ 2^(a%e)+1 :=
    Nat.modEq_zero_iff_dvd.mp ((hr.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hle := Nat.le_of_dvd (by positivity : 0 < 2^(a%e)+1) hdiv
  have hexp : a%e+1 ≤ e := Nat.mod_lt _ hepos
  have hpow : (2:ℕ)^(a%e+1) ≤ 2^e := Nat.pow_le_pow_right (by decide) hexp
  rw [pow_succ] at hpow
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H1_R2.H1 := by
  classical
  intro a K n S hK hbal hprime
  calc
    _ ≤ (Finset.Icc 1 (K+3)).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpS, htwo, hnone⟩ := Finset.mem_filter.mp hp
      have pp := hprime p hpS
      have hd : p ∣ (2^a+1)*K*(∏ q ∈ S, (1+q)) := by
        rw [hbal]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpS) _
      have hleft := (pp.dvd_mul.mp hd).resolve_right
        (fun h => hnone ((pp.prime.dvd_finsetProd_iff _).mp h))
      apply Finset.mem_Icc.mpr
      refine ⟨pp.pos, ?_⟩
      rcases pp.dvd_mul.mp hleft with h | h
      · have he := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
        rw [htwo, mul_one] at he
        have := small_common_divisor he h
        omega
      · have := Nat.le_of_dvd hK h
        omega
    _ = _ := by simp

