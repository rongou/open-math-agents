import OMAReductions.R_oeis_a308691_R1

open OMA.S_oeis_a308691

theorem OMA.solution : OMA.R_oeis_a308691_R1.H1 := by
  intro j _ hj hz
  have hpow : (2 : ℕ) ^ j ≤ 2 ^ 229 := by
    apply Nat.pow_le_pow_right <;> omega
  have hlog : Nat.log 10 (2 ^ j) ≤ Nat.log 10 (2 ^ 229) := by
    apply Nat.log_mono_right
    exact hpow
  have hlen_eq (k : ℕ) : len k = Nat.log 10 (2 ^ k) + 1 := by
    exact Nat.length_digits 10 (2 ^ k) (by norm_num)
      (pow_ne_zero k (by norm_num))
  have hlen_le : len j ≤ len 229 := by
    rw [hlen_eq j, hlen_eq 229]
    exact Nat.add_le_add_right hlog 1
  have hlen_bound : len j ≤ 69 := by
    simpa only [OMA.R_oeis_a308691_R1.len_229] using hlen_le
  have hlen_pos : 0 < len j := by
    rw [hlen_eq j]
    exact Nat.succ_pos _
  have hz_one : 1 ≤ zeros j := hz
  have hlen_bound_q : (len j : ℚ) ≤ 69 := by
    exact_mod_cast hlen_bound
  have hlen_pos_q : (0 : ℚ) < (len j : ℚ) := by
    exact_mod_cast hlen_pos
  have hz_one_q : (1 : ℚ) ≤ (zeros j : ℚ) := by
    exact_mod_cast hz_one
  change (1 : ℚ) / 69 ≤ (zeros j : ℚ) / (len j : ℚ)
  apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 69) hlen_pos_q).2
  linarith
