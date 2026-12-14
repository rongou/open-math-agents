import OMAReductions.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1

-- Step Green40.green_40.f_eq_one_for_all.R1.H2.R1.H1: hypothesis H1 of reduction Green40.green_40.f_eq_one_for_all.R1.H2.R1
-- Credit: @ryanchard

open Filter
open scoped ENNReal

theorem OMA.solution : OMA.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1.H1 := by
  intro h r hr
  have step : ∀ k : ℕ, 1 ≤ k → Green40.f r ≤ ((k + 1 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) := by
    intro k hk
    unfold Green40.f
    apply Filter.liminf_le_of_frequently_le'
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, V, hN, hV, hle⟩ := h r k N hr hk
    refine ⟨n, hN, ?_⟩
    refine (iInf₂_le V hV).trans ?_
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h2 : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2t : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    rw [ENNReal.div_le_iff h2 h2t]
    have e : ((k + 1 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) * 2 ^ n = ((k + 1 : ℕ) : ℝ≥0∞) * 2 ^ n / (k : ℝ≥0∞) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [e, ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl (ENNReal.natCast_ne_top k))]
    have : ((Nat.card V * Nat.card (Green40.hammingBall n r) * k : ℕ) : ℝ≥0∞) ≤ (((k + 1) * 2 ^ n : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by rw [mul_comm]; exact hle)
    push_cast at this ⊢
    exact this
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
  refine (step (k + 1) (by omega)).trans ?_
  have hk1 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  rw [show ((k + 1 + 1 : ℕ) : ℝ≥0∞) = ((k + 1 : ℕ) : ℝ≥0∞) + 1 by push_cast; ring, ENNReal.add_div,
    ENNReal.div_self hk1 (ENNReal.natCast_ne_top _)]
  gcongr
  have : (1 : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp; norm_cast
  rw [this, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hk.le
