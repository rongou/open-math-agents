import OMAReductions.R_mo_512924_R1
-- Step mo-512924.R1.H1: hypothesis H1 of reduction mo-512924.R1
-- Credit: @muhuuh

open Filter

theorem OMA.solution : OMA.R_mo_512924_R1.H1 := by
  intro h p _
  obtain ⟨a, b, c⟩ := h p
  refine ⟨a, ?_, b, c⟩
  intro ε j
  have d : 2 ≤ p := (Fact.out : p.Prime).two_le
  have e : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have f : (p : ℝ) ≠ 0 := e.ne'
  obtain ⟨M, g⟩ := exists_nat_gt (2 / ((p : ℝ) * ε))
  filter_upwards [eventually_gt_atTop M] with n i G hG
  have w := a G hG
  rw [Fintype.card_fin] at w
  have v : (p : ℝ) * (OMA.S_mo_512924.nullity p G : ℝ) ≤ ((p : ℝ) - 1) * n + 2 := by
    have x : ((p * OMA.S_mo_512924.nullity p G : ℕ) : ℝ) ≤ (((p - 1) * n + 2 : ℕ) : ℝ) := by
      exact_mod_cast w
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at x
    linarith
  have k : (M : ℝ) < n := by exact_mod_cast i
  have l : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have m : (0 : ℝ) < n := by linarith
  have o : (0 : ℝ) < (p : ℝ) * ε := mul_pos e j
  have q : 2 < (p : ℝ) * ε * n := by
    have r : 2 / ((p : ℝ) * ε) < n := g.trans k
    rw [div_lt_iff₀ o] at r
    linarith
  rw [div_le_iff₀ m]
  apply le_of_mul_le_mul_left _ e
  have s : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel f
  have t : (p : ℝ) * ((1 - 1 / p + ε) * n) = (p - 1) * n + p * ε * n := by
    have u : (p : ℝ) * ((1 - 1 / p + ε) * n) = (p - p * (1 / p) + p * ε) * n := by ring
    rw [u, s]
    ring
  rw [t]
  linarith
