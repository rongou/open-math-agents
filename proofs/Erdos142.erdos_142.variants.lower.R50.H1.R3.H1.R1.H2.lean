import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1

/-! A dyadic shell estimate for the logarithmically weighted sum. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1.H2 := by
  classical
  refine ⟨2, ?_⟩
  intro D hD A hcount
  let w := fun a : ℕ => Real.log (a : ℝ) ^ 3 / a
  have shell (j : ℕ) :
      ∑ a ∈ A ∩ Finset.Ico (2 ^ j) (2 ^ (j+1)), w a ≤ D / (j + 1 : ℝ)^2 := by
    let S := A ∩ Finset.Ico (2 ^ j) (2 ^ (j+1))
    have hb (a : ℕ) (ha : a ∈ S) : w a ≤ (j + 1 : ℝ)^3 / 2^j := by
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp ha).2
      have hl' : (2 : ℝ)^j ≤ a := by exact_mod_cast hl
      have hu' : (a : ℝ) ≤ (2 : ℝ)^(j+1) := by exact_mod_cast hu.le
      have hp : 0 < (a : ℝ) := lt_of_lt_of_le (by positivity) hl'
      have hlog := Real.log_le_log hp hu'
      rw [Real.log_pow] at hlog
      have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h : Real.log (a : ℝ) ≤ (j + 1 : ℝ) := by
        push_cast at hlog
        nlinarith [mul_nonneg (by positivity : 0 ≤ (j + 1 : ℝ)) (sub_nonneg.mpr htwo)]
      exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hl'
    calc
      _ ≤ ∑ a ∈ S, (j + 1 : ℝ)^3 / 2^j := Finset.sum_le_sum hb
      _ = (S.card : ℝ) * ((j + 1 : ℝ)^3 / 2^j) := by simp
      _ ≤ (D * 2^j / (j+1 : ℝ)^5) * ((j+1 : ℝ)^3 / 2^j) :=
        mul_le_mul_of_nonneg_right (hcount j) (by positivity)
      _ = _ := by field_simp
  have bound (n : ℕ) :
      ∑ a ∈ A.filter (fun a => a < 2^n), w a ≤ 2 * D - 2 * D / (n+1 : ℝ) := by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_add, div_one, sub_self]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro a ha
      have := (Finset.mem_filter.mp ha).2
      have : a = 0 := by omega
      simp [this, w]
    | succ n ih =>
      have hsplit : A.filter (fun a => a < 2^(n+1)) =
          A.filter (fun a => a < 2^n) ∪ (A ∩ Finset.Ico (2^n) (2^(n+1))) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_Ico]
        have hp : 2^n ≤ 2^(n+1) := by simp [pow_succ]
        by_cases ha : a ∈ A <;> simp [ha] <;> omega
      have hd : Disjoint (A.filter (fun a => a < 2^n)) (A ∩ Finset.Ico (2^n) (2^(n+1))) := by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        exact (not_lt_of_ge (Finset.mem_Ico.mp (Finset.mem_inter.mp hb).2).1) (Finset.mem_filter.mp ha).2
      rw [hsplit, Finset.sum_union hd]
      refine (add_le_add ih (shell n)).trans ?_
      push_cast
      field_simp
      nlinarith [mul_nonneg hD (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  let n := A.sup id + 1
  have hall : A.filter (fun a => a < 2^n) = A := by
    apply Finset.filter_true_of_mem
    intro a ha
    have h : a ≤ A.sup id := Finset.le_sup (f := id) ha
    exact lt_of_le_of_lt (h.trans (Nat.le_succ _)) (Nat.lt_two_pow_self)
  have hh := bound n
  rw [hall] at hh
  exact hh.trans (sub_le_self _ (by positivity))
