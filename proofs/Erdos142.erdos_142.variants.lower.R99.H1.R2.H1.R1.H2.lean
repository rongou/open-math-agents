import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R99.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R99.H1.R2.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R99.H1.R2.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R99.H1.R2.H1.R2.H2.lean

/-! A uniform bound for the sum of logarithmic weights over dyadic shells. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R1.H2 := by
  classical
  refine ⟨2, ?_⟩
  intro D hD B hcount
  let w := fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / n
  have partialBound (m : ℕ) :
      (∑ n ∈ B.filter (fun n => n < 2 ^ m), w n) ≤
        2 * D - 2 * D / ((m : ℝ) + 1) := by
    induction m with
    | zero =>
      simp [w]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro n hn
      simp [(Finset.mem_filter.mp hn).2]
    | succ j ih =>
      let S := B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j+1))
      let L := B.filter (fun n => n < 2 ^ j)
      have hu : B.filter (fun n => n < 2 ^ (j+1)) = L ∪ S := by
        ext n
        simp only [L, S, Finset.mem_filter, Finset.mem_union, pow_succ]
        by_cases hn : n ∈ B <;> simp [hn] <;> omega
      have hd : Disjoint L S := by
        rw [Finset.disjoint_left]
        intro n hn hs
        exact (Nat.not_le_of_lt (Finset.mem_filter.mp hn).2) (Finset.mem_filter.mp hs).2.1
      let a := (j : ℝ) + 1
      have ha : 0 < a := by dsimp [a]; positivity
      have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hp : 0 < (2:ℝ)^j := by positivity
      have hw (n : ℕ) (hn : n ∈ S) : w n ≤ a^2 / 2^j := by
        obtain ⟨lo, hi⟩ := (Finset.mem_filter.mp hn).2
        have hlow : (2:ℝ)^j ≤ n := by exact_mod_cast lo
        have hone : 1 ≤ (n:ℝ) := le_trans (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^j) hlow
        have hhi : (n:ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast hi.le
        have hlog := Real.log_le_log (by linarith : 0 < (n:ℝ)) hhi
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
        have hupper : Real.log n ≤ a := hlog.trans (mul_le_of_le_one_right ha.le (by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
        exact div_le_div₀ (sq_nonneg a)
          (pow_le_pow_left₀ (Real.log_nonneg hone) hupper 2) hp hlow
      have shell : (∑ n ∈ S, w n) ≤ D / a^2 := calc
        _ ≤ ∑ _n ∈ S, a^2 / 2^j := Finset.sum_le_sum hw
        _ = (S.card : ℝ) * (a^2 / 2^j) := by simp
        _ ≤ (D * 2^j / a^4) * (a^2 / 2^j) :=
          mul_le_mul_of_nonneg_right (hcount j) (by positivity)
        _ = _ := by field_simp
      rw [hu, Finset.sum_union hd]
      change (∑ n ∈ L, w n) + _ ≤ _
      refine (add_le_add ih shell).trans ?_
      push_cast
      change 2*D - 2*D/a + D/a^2 ≤ 2*D - 2*D/(a+1)
      have hab : 0 < a+1 := by positivity
      field_simp
      nlinarith [mul_nonneg hD (sub_nonneg.mpr ha1), mul_nonneg (mul_nonneg hD (sub_nonneg.mpr ha1)) ha.le]
  let m := B.sup id + 1
  have hall : B.filter (fun n => n < 2^m) = B := by
    apply Finset.filter_true_of_mem
    intro n hn
    have h : n ≤ B.sup id := Finset.le_sup (f := id) hn
    exact lt_trans (by dsimp [m]; omega : n < m) (Nat.lt_two_pow_self)
  have h := partialBound m
  rw [hall] at h
  exact h.trans (sub_le_self _ (by positivity))
