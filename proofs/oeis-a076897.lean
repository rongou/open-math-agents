import OMAStatements.S_oeis_a076897

-- Credit: @oh-meh
open OMA.S_oeis_a076897 Filter Real
open scoped Topology

private theorem z (n : ℕ) (b : 2 ≤ n) :
    |(a n : ℝ) - 4 * n / 7| ≤ 2 * log n := by
  induction n using Nat.strong_induction_on with
  | h n l =>
    by_cases c : n = 2
    · subst n
      norm_num [a]; linarith [log_two_gt_d9]
    let q := 3*n/4
    have d := l q (by omega) (by omega)
    have f : (a n : ℝ) = n - a q := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' b
      rw [a]
      push_cast
      rfl
    have g : (0 : ℝ) < n := mod_cast (by omega : 0 < n)
    have h : (0 : ℝ) < q := mod_cast (by omega : 0 < q)
    have i : (4 : ℝ)*q ≤ 3*n := mod_cast (by omega : 4*q ≤ 3*n)
    have j : (3 : ℝ)*n ≤ 4*q + 3 := mod_cast (by omega : 3*n ≤ 4*q + 3)
    have k : (q : ℝ)/n ≤ 3/4 := (div_le_iff₀ g).2 (by linarith)
    have o := log_le_sub_one_of_pos (div_pos h g)
    rw [log_div h.ne' g.ne'] at o
    rw [abs_le] at d ⊢
    constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a076897.main := by
  refine ⟨?_, 2, z⟩
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by
    simpa using (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 2)
  filter_upwards [eventually_ge_atTop 2] with n b
  have p : 0 < (n : ℝ) := mod_cast (by omega : 0 < n)
  rw [Real.norm_eq_abs]
  rw [(by field_simp : (a n : ℝ)/n - 4/7 = ((a n : ℝ) - 4*n/7)/n),
    abs_div, abs_of_pos p, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (z n b) p.le

