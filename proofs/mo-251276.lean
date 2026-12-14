import OMAStatements.S_mo_251276
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_251276.main := by
  refine ⟨by simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => by positivity]
  have p (N : ℕ) : ∑ i ∈ Finset.range N, 1 / (((i : ℝ) + 1) ^ 2 + (i + 1)) = 1 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  simp_rw [p]; simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
