import OMAStatements.S_arxiv_1903_08779
import Mathlib

-- Problem: Effective upper bound of analytic torsion under Arakelov metric
-- Upstream: formal-conjectures statements/arxiv-1903.08779.lean:0 (declaration OMA.S_arxiv_1903_08779.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)

/-!
Write `y = Im τ > 0`, `q = e^{2πiτ}` and `η τ = q^{1/24} · P` with `P = ∏' n, (1 - q^(n+1))`
(Mathlib's definition). Then `‖q^{1/24}‖ = e^{-πy/12}` and `‖q‖ = e^{-2πy} < 1`.

* Every finite partial product of `P` has norm at most `∏ (1 + ‖q‖^(n+1)) ≤ exp (∑' ‖q‖^(n+1))`,
  so the same bound holds for `‖P‖` in the limit.
* `∑' ‖q‖^(n+1) = ‖q‖ / (1 - ‖q‖) = 1 / (e^{2πy} - 1) ≤ 1 / (πy)`, using `e^t ≥ 1 + t`.
* Hence `log (y² ‖η τ‖⁶) = 2 log y - πy/2 + 6 log ‖P‖ ≤ 2 log y - πy/2 + 6/(πy)`.
-/

open Real

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08779.main := by
  show ∀ τ : ℂ, 0 < τ.im →
    Real.log (τ.im ^ 2 * ‖ModularForm.eta τ‖ ^ 6) ≤
      2 * Real.log τ.im - π * τ.im / 2 + 6 / (π * τ.im)
  intro τ hy
  have hq1 : ‖Function.Periodic.qParam 1 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos hy
  have hq1' : ‖Function.Periodic.qParam 1 τ‖ = Real.exp (-2 * π * τ.im) := by
    rw [Function.Periodic.norm_qParam]; congr 1; ring
  have h24 : ‖Function.Periodic.qParam 24 τ‖ = Real.exp (-(π * τ.im / 12)) := by
    rw [Function.Periodic.norm_qParam]; congr 1; ring
  have hη : ModularForm.eta τ = Function.Periodic.qParam 24 τ *
      ∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (n + 1)) := rfl
  have hne : ∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (n + 1)) ≠ 0 :=
    ModularForm.eta_tprod_ne_zero hy
  generalize hqdef : Function.Periodic.qParam 1 τ = q at hq1 hq1' hη hne
  have hr0 : 0 ≤ ‖q‖ := norm_nonneg _
  have hmult : Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) :=
    ModularForm.multipliable_one_sub_pow hq1
  have hsum : Summable (fun n : ℕ => ‖q‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hq1)
  have hS : ∑' n : ℕ, ‖q‖ ^ (n + 1) = ‖q‖ * (1 - ‖q‖)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hq1, ← tsum_mul_left]
    congr 1; funext n; ring
  have hy' : 0 < π * τ.im := mul_pos pi_pos hy
  have hexp : 2 * π * τ.im + 1 ≤ Real.exp (2 * π * τ.im) := Real.add_one_le_exp _
  have he : ‖q‖ * Real.exp (2 * π * τ.im) = 1 := by
    rw [hq1', ← Real.exp_add, show -2 * π * τ.im + 2 * π * τ.im = 0 by ring, Real.exp_zero]
  have hS_le : ‖q‖ * (1 - ‖q‖)⁻¹ ≤ 1 / (π * τ.im) := by
    have h1 : 0 < 1 - ‖q‖ := by linarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ h1 hy']
    have h2 : 1 + π * τ.im ≤ Real.exp (2 * π * τ.im) := by nlinarith [pi_pos]
    have h3 := mul_le_mul_of_nonneg_left h2 hr0
    nlinarith
  have hpart : ∀ N, ‖∏ i ∈ Finset.range N, (1 - q ^ (i + 1))‖ ≤
      Real.exp (∑' n : ℕ, ‖q‖ ^ (n + 1)) := by
    intro N
    rw [norm_prod]
    calc ∏ i ∈ Finset.range N, ‖1 - q ^ (i + 1)‖
        ≤ ∏ i ∈ Finset.range N, Real.exp (‖q‖ ^ (i + 1)) := by
          apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
          intro i _
          calc ‖1 - q ^ (i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (i + 1)‖ := norm_sub_le _ _
            _ = ‖q‖ ^ (i + 1) + 1 := by rw [norm_one, norm_pow]; ring
            _ ≤ Real.exp (‖q‖ ^ (i + 1)) := Real.add_one_le_exp _
      _ = Real.exp (∑ i ∈ Finset.range N, ‖q‖ ^ (i + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' n : ℕ, ‖q‖ ^ (n + 1)) :=
          Real.exp_le_exp.mpr (hsum.sum_le_tsum _ (fun i _ => pow_nonneg hr0 _))
  have hP : ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ≤ Real.exp (∑' n : ℕ, ‖q‖ ^ (n + 1)) :=
    le_of_tendsto' hmult.hasProd.tendsto_prod_nat.norm hpart
  have hB : 0 < ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ := norm_pos_iff.mpr hne
  have hlogB : Real.log ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ≤ 1 / (π * τ.im) := by
    calc Real.log ‖∏' n : ℕ, (1 - q ^ (n + 1))‖
        ≤ Real.log (Real.exp (∑' n : ℕ, ‖q‖ ^ (n + 1))) := Real.log_le_log hB hP
      _ = ∑' n : ℕ, ‖q‖ ^ (n + 1) := Real.log_exp _
      _ = ‖q‖ * (1 - ‖q‖)⁻¹ := hS
      _ ≤ 1 / (π * τ.im) := hS_le
  have hA : 0 < Real.exp (-(π * τ.im / 12)) := Real.exp_pos _
  rw [hη, norm_mul, h24, Real.log_mul (pow_pos hy 2).ne' (pow_pos (mul_pos hA hB) 6).ne',
    Real.log_pow, Real.log_pow, Real.log_mul hA.ne' hB.ne', Real.log_exp]
  have h6 : 6 * Real.log ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ≤ 6 / (π * τ.im) := by
    rw [show (6 : ℝ) / (π * τ.im) = 6 * (1 / (π * τ.im)) by ring]
    linarith
  push_cast
  linarith
