import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1.H2 := by
  classical
  intro q D hq hlt hD
  let b := (1 + 1 / q) / 2
  have hb : 1 < b := by
    dsimp [b]
    have := (lt_div_iff₀ hq).2 (show 1 * q < 1 by simpa)
    linarith
  have hb0 : 0 < b := by linarith
  let s := Real.log b / Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 0 < s := div_pos (Real.log_pos hb) hl
  have hpow : (2 : ℝ) ^ s = b := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    dsimp [s]
    rw [mul_comm, div_mul_cancel₀ _ hl.ne', Real.exp_log hb0]
  let r := b * q
  have hr : r < 1 := by
    dsimp [r, b]
    field_simp
    linarith
  let C := b * D / (1 - r)
  have hC : C * (1 - r) = b * D := div_mul_cancel₀ _ (by linarith)
  refine ⟨s, C, hs, ?_⟩
  intro A hA
  let e (j : ℕ) := 2 ^ (2 ^ j : ℕ)
  let P (j : ℕ) := A.filter (fun n => n < e j)
  let w (n : ℕ) := (Real.log (n : ℝ)) ^ s / n
  have bound (j : ℕ) : ∑ n ∈ P j, w n ≤ C * (1 - r ^ j) := by
    induction j with
    | zero =>
      simp only [pow_zero, sub_self, mul_zero]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro n hn
      have hn' : n < 2 := (Finset.mem_filter.mp hn).2
      interval_cases n <;> simp [w, Real.zero_rpow hs.ne']
    | succ j ih =>
      let B := A ∩ Finset.Ico (e j) (e (j+1))
      have he : e j ≤ e (j+1) := by
        dsimp [e]
        gcongr <;> norm_num
      have hu : P (j+1) = P j ∪ B := by
        ext n
        simp only [P, B, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_Ico]
        by_cases ha : n ∈ A <;> simp [ha] <;> omega
      have hd : Disjoint (P j) B := by
        simp [Finset.disjoint_left, P, B]
        omega
      have hw (n : ℕ) (hn : n ∈ B) : w n ≤ b ^ (j+1) * (1 / (n : ℝ)) := by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp hn).2
        have hn1 : 1 ≤ n := le_trans (Nat.succ_le_of_lt (pow_pos (by decide) _)) hlo
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hx : (n : ℝ) ≤ (2 : ℝ) ^ (2 ^ (j+1) : ℕ) := by exact_mod_cast hhi.le
        have hlog := Real.log_le_log (by linarith : (0 : ℝ) < n) hx
        rw [Real.log_pow] at hlog
        push_cast at hlog
        have hsmall := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have hlog' : Real.log n ≤ (2 : ℝ) ^ (j+1) :=
          hlog.trans (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (j+1),
            mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (2 : ℝ) ^ (j+1))])
        have hp := Real.rpow_le_rpow (Real.log_nonneg hnR) hlog' hs.le
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hpow, Real.rpow_natCast] at hp
        simpa [w, div_eq_mul_inv] using mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (n : ℝ)⁻¹)
      have hB : ∑ n ∈ B, w n ≤ b ^ (j+1) * (D * q ^ j) := calc
        _ ≤ ∑ n ∈ B, b ^ (j+1) * (1 / (n : ℝ)) := Finset.sum_le_sum hw
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hA j) (by positivity)
      rw [hu, Finset.sum_union hd]
      calc
        _ ≤ _ := add_le_add ih hB
        _ = C * (1 - r ^ (j+1)) := by
          rw [pow_succ, pow_succ]
          have heq : b ^ j * q ^ j = r ^ j := (mul_pow b q j).symm
          linear_combination (b * D) * heq - r ^ j * hC
  let J := A.sup id
  have hfull : P J = A := by
    apply Finset.filter_true_of_mem
    intro n hn
    have hle : n ≤ J := Finset.le_sup (f := id) hn
    exact hle.trans_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (Nat.lt_two_pow_self.le)))
  have hC0 : 0 ≤ C := div_nonneg (mul_nonneg hb0.le hD) (by linarith)
  have hr0 : 0 ≤ r := mul_nonneg hb0.le hq.le
  simpa [hfull, w] using (bound J).trans (show C * (1 - r ^ J) ≤ C by
    nlinarith [mul_nonneg hC0 (pow_nonneg hr0 J)])
