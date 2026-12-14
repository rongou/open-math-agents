import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2

/-! A telescoping lower bound for the cubic logarithmic harmonic sum. -/
open Filter Real

private lemma fourth_increment {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ 4 - a ^ 4 ≤ (b - a) * (4 * b ^ 3) := by
  have hb := ha.trans hab
  calc
    _ = (b - a) * (b*b*b + a*b*b + a*a*b + a*a*a) := by ring
    _ ≤ (b - a) * (b*b*b + b*b*b + b*b*b + b*b*b) := by gcongr
    _ = _ := by ring

private lemma mass_bound (p : ℕ) (hp : 1 ≤ p) :
    log (p : ℝ) ^ 4 ≤ 8 * ∑ n ∈ Finset.Icc 1 p, log (n : ℝ) ^ 3 / n := by
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hp' : (0 : ℝ) < p := by linarith
    have hs : (0 : ℝ) < p + 1 := by linarith
    have ha := Real.log_nonneg h
    have hab := Real.log_le_log hp' (show (p : ℝ) ≤ p + 1 by linarith)
    have hd := Real.log_le_sub_one_of_pos (div_pos hs hp')
    rw [Real.log_div hs.ne' hp'.ne'] at hd
    have hd' : log (p + 1 : ℝ) - log (p : ℝ) ≤ 2 / (p + 1) := by
      apply hd.trans
      field_simp
      nlinarith
    have hb := ha.trans hab
    have hi := (fourth_increment ha hab).trans
      (mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ 4 * log (p + 1 : ℝ) ^ 3))
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1)]
    push_cast
    simp only [div_eq_mul_inv] at ih hi ⊢
    linarith only [ih, hi]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2.H3 := by
  intro C
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (8*C), eventually_ge_atTop (1 : ℕ)] with p h hp
  change 8*C ≤ log (p : ℝ) at h
  have hn := Real.log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hp)
  have hm := mul_le_mul_of_nonneg_right h (pow_nonneg hn 3)
  nlinarith only [hm, mass_bound p hp]
