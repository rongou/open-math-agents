import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1

/-! The first `k + 1` powers of the prime give carry positions, and none of the shifts
is divisible by the last power. Small-prime argument from the imported reduction
by @idyllize (Apache-2.0). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1.H1 := by
  intro p k n hp hpk hkn hdiv i hi
  have hd : p ^ (k + 1) ∣ n + 1 :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) _).trans hdiv
  have hv : (n - i).factorization p < k + 1 := by
    by_contra! h
    have ht := (hp.pow_dvd_iff_le_factorization (show n - i ≠ 0 by omega)).2 h
    have hs : p ^ (k + 1) ∣ (n + 1) - (n - i) := Nat.dvd_sub hd ht
    rw [show (n + 1) - (n - i) = i + 1 by omega] at hs
    have := Nat.le_of_dvd (Nat.succ_pos i) hs
    have : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
    omega
  have hsub : Finset.Icc 1 (k + 1) ⊆
      ((Finset.Ico 1 (2 * n + 1)).filter fun j ↦ p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj₁, by omega⟩, ?_⟩
    have hjd : p ^ j ∣ n + 1 := (pow_dvd_pow p hj₂).trans hd
    have hm := Nat.mod_eq_zero_of_dvd hjd
    rw [Nat.add_mod] at hm
    have hpow : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
    rw [Nat.mod_eq_of_lt hpow] at hm
    have hlt := Nat.mod_lt n (by omega : 0 < p ^ j)
    by_contra! h
    rw [Nat.mod_eq_of_lt (by omega)] at hm
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  omega
