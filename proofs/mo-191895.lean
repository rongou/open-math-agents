-- Upstream: statements/mo-191895.lean (declaration OMA.S_mo_191895.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_191895
import Mathlib

open OMA.S_mo_191895

theorem OMA.solution : type_of% @OMA.S_mo_191895.main := by
  intro E _ _ T n hT hn
  have hp : ∀ j : ℕ, ‖T ^ j‖ ≤ 1 := by
    intro j
    induction j with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ j ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (T ^ j), norm_nonneg T])
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : ‖cesaroAvg E T n‖ ≤ 1 := by
    unfold cesaroAvg
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    have hs : ‖∑ j ∈ Finset.range n, T ^ j‖ ≤ n := (norm_sum_le _ _).trans
      (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => hp j)
    calc (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n, T ^ j‖ ≤ (n : ℝ)⁻¹ * n := by gcongr
      _ = 1 := inv_mul_cancel₀ hn'.ne'
  have hc : Commute T (cesaroAvg E T n) := by
    unfold cesaroAvg
    exact (Commute.sum_right _ _ _ fun j _ => (Commute.refl T).pow_right j).smul_right _
  have h3 : (T - 1) * cesaroAvg E T n = ((n : ℝ)⁻¹) • (T ^ n - 1) := by
    rw [cesaroAvg, mul_smul_comm, mul_geom_sum]
  refine ⟨hA, hc.eq, h3, ?_⟩
  rw [h3, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul]
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by simpa using hp 0
  gcongr
  calc ‖T ^ n - 1‖ ≤ ‖T ^ n‖ + ‖(1 : E →L[ℝ] E)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (hp n) h1
    _ = 2 := by norm_num
