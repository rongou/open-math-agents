import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2

open Finset Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2.H2 := by
  intro K hK
  refine ⟨2 * K, ?_⟩
  intro T hc
  let w (x : ℕ) := (log (x : ℝ)) ^ 2 / x
  let S (n : ℕ) := T.filter fun x => x < 2 ^ n
  have partialBound (n : ℕ) : ∑ x ∈ S n, w x ≤ 2 * K - 2 * K / (n + 1 : ℝ) := by
    induction n with
    | zero =>
      have hz (x) (hx : x ∈ S 0) : x = 0 := by
        have := (mem_filter.mp hx).2
        simp_all [S]
      have he : ∑ x ∈ S 0, w x = 0 := sum_eq_zero fun x hx => by simp [hz x hx, w]
      simp [he]
    | succ n ih =>
      let B := T ∩ Ico (2 ^ n) (2 ^ (n + 1))
      have hu : S (n+1) = S n ∪ B := by
        ext x
        simp only [S, B, mem_filter, mem_union, mem_inter, mem_Ico]
        have : 2 ^ n ≤ 2 ^ (n+1) := Nat.pow_le_pow_right (by decide) (by omega)
        by_cases ht : x ∈ T <;> simp [ht] <;> omega
      have hd : Disjoint (S n) B := by
        apply disjoint_left.mpr
        intro x hx hb
        exact (Nat.not_lt_of_ge (mem_Ico.mp (mem_inter.mp hb).2).1) (mem_filter.mp hx).2
      let u : ℝ := n + 1
      let p : ℝ := 2 ^ n
      have hp : 0 < p := by dsimp [p]; positivity
      have h_one : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < u := by linarith
      have hw (x) (hx : x ∈ B) : w x ≤ u ^ 2 / p := by
        obtain ⟨hl, hr⟩ := mem_Ico.mp (mem_inter.mp hx).2
        have hl' : p ≤ (x : ℝ) := by dsimp [p]; exact_mod_cast hl
        have hr' : (x : ℝ) ≤ 2 ^ (n+1) := by exact_mod_cast hr.le
        have hxpos : 0 < (x : ℝ) := hp.trans_le hl'
        have hxone : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
        have hlog := Real.log_le_log hxpos hr'
        rw [Real.log_pow] at hlog
        have hupper : Real.log x ≤ u := by
          calc
            _ ≤ _ := hlog
            _ ≤ u := by
              push_cast
              exact mul_le_of_le_one_right hpos.le (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
        exact div_le_div₀ (sq_nonneg u) (by nlinarith [Real.log_nonneg hxone, sq_nonneg (u - log x)]) hp hl'
      have hblock : ∑ x ∈ B, w x ≤ K / u ^ 2 := by
        calc
          _ ≤ ∑ _x ∈ B, u ^ 2 / p := sum_le_sum hw
          _ = (B.card : ℝ) * (u ^ 2 / p) := by simp
          _ ≤ K / u ^ 2 := by
            apply (le_div_iff₀ (sq_pos_of_pos hpos)).2
            have h := hc n
            change (B.card : ℝ) * u ^ 4 ≤ K * p at h
            field_simp [hp.ne']
            nlinarith only [h]
      rw [hu, sum_union hd]
      push_cast
      change _ ≤ 2*K - 2*K/(u+1)
      change _ ≤ 2*K - 2*K/u at ih
      have htel : K / u ^ 2 ≤ 2*K/u - 2*K/(u+1) := by
        field_simp
        nlinarith [mul_nonneg hK (sub_nonneg.mpr h_one), mul_nonneg (mul_nonneg hK (sub_nonneg.mpr h_one)) hpos.le]
      linarith
  let n := T.sup id
  have hn : n < 2 ^ (n+1) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have heq : S (n+1) = T := by
    apply filter_true_of_mem
    intro x hx
    have := T.le_sup (f := id) hx
    simp only [id_eq] at this
    exact lt_of_le_of_lt this hn
  have h := partialBound (n+1)
  rw [heq] at h
  exact h.trans (sub_le_self _ (by positivity))
