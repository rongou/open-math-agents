import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1

/-! Dyadic block counts bound the harmonic mass of square windows. -/

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1.H2 := by
  intro A inst count ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (count (ε / 3) (by positivity))
  apply eventually_atTop.2
  refine ⟨2 ^ (J + 1), fun X hX => ?_⟩
  let m := Nat.log 2 X
  have hm : J + 1 ≤ m := Nat.le_log_of_pow_le (by decide) hX
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let f := A.indicator (fun t : ℕ => (t : ℝ)⁻¹)
  have block (j : ℕ) (hj : m ≤ j) :
      ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f x ≤ ε / 3 / m := by
    let S := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)
    have hc := hJ j (by omega)
    change (j : ℝ) * S.card ≤ ε / 3 * 2 ^ j at hc
    have hmc : (m : ℝ) * S.card ≤ ε / 3 * 2 ^ j :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)).trans hc
    dsimp only [f]
    rw [Finset.sum_indicator_eq_sum_filter]
    calc
      _ ≤ ∑ x ∈ S, ((2 : ℝ) ^ j)⁻¹ := by
        apply Finset.sum_le_sum
        intro x hx
        apply inv_anti₀ (by positivity)
        exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
      _ = (S.card : ℝ) / 2 ^ j := by simp [div_eq_mul_inv]
      _ ≤ ε / 3 / m := by
        apply (div_le_div_iff₀ (by positivity) hmpos).2
        linarith only [hmc]
  have span (n : ℕ) : ∑ x ∈ Finset.Ico (2 ^ m) (2 ^ (m + n)), f x ≤
      n * (ε / 3 / m) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Finset.sum_Ico_consecutive f
        (show (2 : ℕ) ^ m ≤ 2 ^ (m + n) by gcongr <;> omega)
        (show (2 : ℕ) ^ (m + n) ≤ 2 ^ (m + n.succ) by gcongr <;> omega)]
      push_cast
      rw [add_mul, one_mul]
      exact add_le_add ih (block (m + n) (by omega))
  have hlo := Nat.pow_log_le_self 2 (show X ≠ 0 from Nat.ne_of_gt
    (lt_of_lt_of_le (by positivity) hX))
  have hhi : X < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have hend : X ^ 2 < 2 ^ (m + (m + 2)) := by
    rw [show m + (m + 2) = (m + 1) * 2 by omega, pow_mul]
    exact Nat.pow_lt_pow_left hhi (by decide)
  calc
    _ ≤ ∑ x ∈ Finset.Ico (2 ^ m) (2 ^ (m + (m + 2))), f x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hx
        exact Finset.mem_Ico.mpr ⟨hlo.trans ha, hb.trans_lt hend⟩
      · intro x _ _
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
    _ ≤ _ := span (m + 2)
    _ ≤ ε := by
      push_cast
      rw [← mul_div_assoc, div_le_iff₀ hmpos]
      have h : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hε.le]
