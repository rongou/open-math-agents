import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R60.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H2.R3.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H2.R3.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R60.H2.R3.H1.R2.H2.lean

/-! A dyadic tail estimate for the half-exponent logarithmic moment. -/
open Real Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R1.H2 := by
  classical
  intro d B hd hB
  let w := fun n : ℕ => log (n : ℝ) ^ (d / 2)
  let K := ∑ n ∈ range (⌈exp 1⌉₊ + 1), w n / n
  have hw (n : ℕ) : 0 ≤ log (n : ℝ) := by
    cases n with
    | zero => simp
    | succ n => apply log_nonneg; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hpos (n : ℕ) : 0 ≤ w n / n :=
    div_nonneg (rpow_nonneg (hw n) _) (Nat.cast_nonneg _)
  have hK : 0 ≤ K := sum_nonneg fun n _ => hpos n
  refine ⟨K + 4 * B, by linarith, ?_⟩
  intro A ht
  let S := fun j : ℕ => A.filter fun n => w n < (2 : ℝ)^j
  have bound (j : ℕ) : ∑ n ∈ S j, w n / n ≤ K + 4 * B * (1 - 1 / (2 : ℝ)^j) := by
    induction j with
    | zero =>
      simp only [pow_zero, div_one, sub_self, mul_zero, add_zero]
      apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hpos n)
      intro n hn
      have hn' := (mem_filter.mp hn).2
      simp only [pow_zero] at hn'
      have hl : log (n : ℝ) < 1 := by
        by_contra! h
        exact (not_le_of_gt hn') (one_le_rpow h (by linarith))
      apply mem_range.mpr
      have hh : (n : ℝ) ≤ exp 1 := by
        by_cases hz : n = 0
        · subst n; simpa using (exp_pos (1 : ℝ)).le
        · exact ((log_lt_iff_lt_exp (by exact_mod_cast Nat.pos_of_ne_zero hz)).mp hl).le
      have := Nat.le_ceil (exp 1)
      have : n ≤ ⌈exp 1⌉₊ := by exact_mod_cast hh.trans this
      omega
    | succ j ih =>
      let x : ℝ := 2^j
      have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
      have hxp : 0 < x := by linarith
      let t := x ^ (2 / d)
      have ht1 : 1 ≤ t := one_le_rpow hx (by positivity)
      have htd : t ^ d = x ^ (2 : ℕ) := by
        dsimp [t]
        rw [← rpow_mul hxp.le, div_mul_cancel₀ _ hd.ne', rpow_two]
      have sub : S j ⊆ S (j+1) := by
        intro n hn
        obtain ⟨ha, hw'⟩ := mem_filter.mp hn
        apply mem_filter.mpr
        refine ⟨ha, ?_⟩
        change w n < x * 2
        change w n < x at hw'
        linarith
      let D := S (j+1) \ S j
      have ds : D ⊆ A.filter (fun n : ℕ => t ≤ log (n : ℝ)) := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := mem_sdiff.mp hn
        have ha := (mem_filter.mp hn1).1
        have hh : x ≤ w n := le_of_not_gt fun h => hn2 (mem_filter.mpr ⟨ha,h⟩)
        refine mem_filter.mpr ⟨ha, ?_⟩
        have h := rpow_le_rpow hxp.le hh (show 0 ≤ 2 / d by positivity)
        dsimp [w] at h
        rwa [← rpow_mul (hw n), show d / 2 * (2 / d) = 1 by field_simp, rpow_one] at h
      have mass : ∑ n ∈ D, (n : ℝ)⁻¹ ≤ B / x^2 := by
        rw [← htd]
        exact (sum_le_sum_of_subset_of_nonneg ds (fun n _ _ => by positivity)).trans (ht t ht1)
      have shell : ∑ n ∈ D, w n / n ≤ (x*2) * (B / x^2) := by
        calc
          _ ≤ ∑ n ∈ D, (x*2) * (n : ℝ)⁻¹ := by
            apply sum_le_sum
            intro n hn
            rw [div_eq_mul_inv]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact (mem_filter.mp (mem_sdiff.mp hn).1).2.le
          _ = _ * ∑ n ∈ D, (n : ℝ)⁻¹ := by rw [mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left mass (by positivity)
      rw [← sum_sdiff sub]
      change _ ≤ K + 4 * B * (1 - 1 / (x*2))
      change _ ≤ K + 4 * B * (1 - 1 / x) at ih
      apply (add_le_add shell ih).trans
      apply le_of_eq
      field_simp
      <;> ring
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (∑ n ∈ A, w n) (show (1 : ℝ) < 2 by norm_num)
  have heq : S j = A := by
    apply filter_eq_self.mpr
    intro n hn
    exact (single_le_sum (fun i _ => rpow_nonneg (hw i) _) hn).trans_lt hj
  have hh := bound j
  rw [heq] at hh
  apply hh.trans
  have : 0 ≤ 4 * B * (1 / (2 : ℝ)^j) := by positivity
  linarith
