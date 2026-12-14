import OMAStatements.S_mo_268889
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_268889.main := by
  constructor
  · intro S hS
    exact hS.measure_zero volume
  · intro Y hY
    have hnoIoo : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Y := by
      intro a b hab hsub
      have hle : Cardinal.mk (Set.Ioo a b) ≤ Cardinal.mk Y :=
        Cardinal.mk_le_mk_of_subset hsub
      rw [Cardinal.mk_Ioo_real hab] at hle
      exact not_lt_of_ge hle hY
    refine ⟨hnoIoo, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    apply hnoIoo (x - ε) (x + ε) (by linarith)
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
