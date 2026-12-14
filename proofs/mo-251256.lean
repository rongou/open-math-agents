import OMAStatements.S_mo_251256
import Mathlib.Analysis.PSeries

-- Problem: Absolute convergence of the spectral zeta function (MathOverflow 251256)
-- Upstream: statements/mo-251256.lean (declaration OMA.S_mo_251256.main)
-- Credit: @yhay81

open OMA.S_mo_251256 in
theorem OMA.solution : type_of% @OMA.S_mo_251256.main := by
  intro d c lam s hd hc hlam hs
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hs_pos : 0 < s.re := by linarith [div_pos hd_pos two_pos]
  have hp : 1 < 2 * s.re / (d : ℝ) := by
    rw [one_lt_div hd_pos]
    linarith
  have hpser : Summable (fun n : ℕ => ((n : ℝ) ^ (2 * s.re / (d : ℝ)))⁻¹) :=
    Real.summable_nat_rpow_inv.2 hp
  have hpser1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 * s.re / (d : ℝ)))⁻¹) :=
    (summable_nat_add_iff 1).2 hpser
  have hmaj : Summable (fun n : ℕ => c ^ (-s.re) * (((n + 1 : ℕ) : ℝ) ^ (2 * s.re / (d : ℝ)))⁻¹) :=
    hpser1.mul_left (c ^ (-s.re))
  have hbound : ∀ n : ℕ, ‖(lam n : ℂ) ^ (-s)‖ ≤
      c ^ (-s.re) * (((n + 1 : ℕ) : ℝ) ^ (2 * s.re / (d : ℝ)))⁻¹ := by
    intro n
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hbase_pos : 0 < c * ((n + 1 : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :=
      mul_pos hc (Real.rpow_pos_of_pos hn1_pos _)
    have hlam_pos : 0 < lam n := lt_of_lt_of_le hbase_pos (hlam n)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam_pos (-s), Complex.neg_re]
    have hle : (lam n) ^ (-s.re) ≤ (c * ((n + 1 : ℝ) ^ ((2 : ℝ) / (d : ℝ)))) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos (hlam n) (by linarith)
    refine hle.trans_eq ?_
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn1_pos.le _), ← Real.rpow_mul hn1_pos.le]
    congr 1
    have hexp : (2 : ℝ) / (d : ℝ) * (-s.re) = -(2 * s.re / (d : ℝ)) := by ring
    rw [hexp, Real.rpow_neg hn1_pos.le]
    push_cast
    rfl
  have hnorm_sum : Summable (fun n : ℕ => ‖(lam n : ℂ) ^ (-s)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hmaj
  exact ⟨hnorm_sum, hnorm_sum.of_norm⟩
