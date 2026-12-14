import OMAReductions.R_Erdos200_erdos_200_R1

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1.H1 := fun hyp => Asymptotics.isLittleO_iff.2 fun c hc => by
  have l2 := Real.log_pos one_lt_two
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (c * Real.log 2))
  obtain ⟨N, hN⟩ := hyp (K + 1) (by omega)
  refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
  have : Erdos200.longestPrimeArithmeticProgressions n * (K + 1) ≤ Nat.log 2 n := by
    rw [← Nat.le_div_iff_mul_le (by omega)]
    refine csSup_le' fun k ⟨s, hs, ⟨a, d, hc, he⟩, hp⟩ => ?_
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    refine Nat.le_log_of_pow_le one_lt_two (hN n (by omega) a (max d 1) k (by omega) fun i hi => ?_)
    have : a + i * max d 1 ∈ s := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · have := Set.encard_le_encard (show s ⊆ {a} by rw [he]; rintro _ ⟨_, _, rfl⟩; simp)
        rw [Set.encard_singleton, show s.encard = k from hc] at this
        have : k ≤ 1 := by exact_mod_cast this
        obtain rfl : i = 0 := by omega
        rw [he]
        exact ⟨0, by exact_mod_cast hi, by simp⟩
      · rw [max_eq_left h, he]
        exact ⟨i, by exact_mod_cast hi, by simp⟩
    exact ⟨(hs this).2, hp _ this⟩
  have L := Real.natLog_le_logb n 2
  rw [Real.logb, Nat.cast_ofNat, le_div_iff₀ l2] at L
  rw [div_lt_iff₀ (by positivity)] at hK
  have : (Erdos200.longestPrimeArithmeticProgressions n : ℝ) * (K + 1) ≤ Nat.log 2 n := by exact_mod_cast this
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))]
  nlinarith [mul_le_mul_of_nonneg_left L hc.le, mul_nonneg (mul_nonneg hc.le l2.le) (by positivity : (0 : ℝ) ≤ Erdos200.longestPrimeArithmeticProgressions n), mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ c * Real.log 2), mul_le_mul_of_nonneg_right hK.le (by positivity : (0 : ℝ) ≤ Erdos200.longestPrimeArithmeticProgressions n)]
