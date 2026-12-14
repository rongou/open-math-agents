import OMAReductions.R_Erdos933_erdos_933_R1_H2_R1

/-! Real and discrete logarithm comparison for the merged Erdos933.erdos_933.R1.H2.R1 reduction
(Apache-2.0). -/

private theorem log_three_lower {n : ℕ} (hn : 0 < n) :
    (Nat.log 3 n : ℝ) ≤ Real.log n := by
  have hpow : (3 : ℝ) ^ Nat.log 3 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 3 hn.ne'
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hbase := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).2 Real.exp_one_lt_three
  calc
    _ = (Nat.log 3 n : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase.le (by positivity)
    _ ≤ _ := hlog

private theorem log_two_upper {n : ℕ} (hn : 0 < n) :
    Real.log n ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hpow : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  have hlog := Real.log_le_log (by exact_mod_cast hn) hpow.le
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  calc
    _ ≤ _ := hlog
    _ ≤ ((Nat.log 2 n : ℝ) + 1) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
    _ = _ := mul_one _

theorem OMA.solution : OMA.R_Erdos933_erdos_933_R1_H2_R1.H1 := by
  intro amplify C hC hInf
  let M := ⌊C⌋₊
  have hfloor : (M : ℝ) ≤ C := Nat.floor_le hC.le
  have hceil : C + 1 ≤ (M : ℝ) + 2 := by
    dsimp [M]
    linarith [Nat.lt_floor_add_one C]
  have hweak : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      M * n * Nat.log 3 n < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n := by
    intro N
    obtain ⟨n, hn, hN⟩ := hInf.exists_gt N
    refine ⟨n, hN.le, ?_⟩
    have hnpos : 0 < n := Nat.zero_lt_of_lt hN
    have hcomp : (M : ℝ) * n * Nat.log 3 n ≤ C * n * Real.log n :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfloor (by positivity)) (log_three_lower hnpos)
        (by positivity) (by positivity)
    exact_mod_cast hcomp.trans_lt hn
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨n, hN, hn⟩ := amplify M hweak (N + 1)
  have hnpos : 0 < n := by omega
  refine ⟨n, ?_, by omega⟩
  have hcomp : (C + 1) * n * Real.log n ≤ ((M : ℝ) + 2) * n * ((Nat.log 2 n : ℝ) + 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hceil (by positivity)) (log_two_upper hnpos)
      (Real.log_nonneg (by exact_mod_cast hnpos)) (by positivity)
  exact hcomp.trans_lt (by exact_mod_cast hn)
