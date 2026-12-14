import OMAStatements.S_arxiv_2507_15589
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := by
  intro Ω _ μ _ N X p r hN hr hmeas h01 hp
  set A := {w | r * N ≤ ∑ i, X i w} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => hmeas i)
  have hXi : ∀ i, X i = {w | X i w = 1}.indicator 1 := by
    intro i; ext w; rcases h01 i w with h | h <;> simp [Set.indicator_apply, Set.mem_setOf_eq, h]
  have hXm : ∀ i, MeasurableSet {w | X i w = 1} := fun i => hmeas i (measurableSet_singleton 1)
  have hint : ∀ i, ∫ w, X i w ∂μ = μ.real {w | X i w = 1} := by
    intro i
    calc ∫ w, X i w ∂μ = ∫ w, {w | X i w = 1}.indicator (1 : Ω → ℝ) w ∂μ := by rw [← hXi i]
      _ = _ := integral_indicator_one (hXm i)
  have hXint : ∀ i, Integrable (X i) μ := by
    intro i; rw [hXi i]; exact (integrable_const 1).indicator (hXm i)
  have hpt : ∀ w, ∑ i, X i w ≤ (N:ℝ) * A.indicator 1 w + r * N := by
    intro w
    have hle : ∑ i, X i w ≤ N := by
      calc ∑ i, X i w ≤ ∑ i : Fin N, (1:ℝ) :=
            Finset.sum_le_sum fun i _ => by rcases h01 i w with h | h <;> simp [h]
        _ = N := by simp
    by_cases hw : w ∈ A
    · simp only [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
      nlinarith [hr, (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    · simp only [Set.indicator_of_notMem hw, mul_zero, zero_add]
      simp only [hA, Set.mem_setOf_eq, not_le] at hw; linarith
  have hI2 : Integrable (fun w => (N:ℝ) * A.indicator 1 w) μ :=
    ((integrable_const (1:ℝ)).indicator hAm).const_mul _
  have h1 : ∫ w, ∑ i, X i w ∂μ ≤ ∫ w, ((N:ℝ) * A.indicator 1 w + r * N) ∂μ :=
    integral_mono (integrable_finset_sum _ fun i _ => hXint i) (hI2.add (integrable_const _)) hpt
  rw [integral_finset_sum _ (fun i _ => hXint i), integral_add hI2 (integrable_const _),
    integral_const_mul, integral_indicator_one hAm, integral_const] at h1
  simp only [hint, probReal_univ, smul_eq_mul, one_mul] at h1
  have h2 : (N:ℝ) * p ≤ ∑ i, μ.real {w | X i w = 1} := by
    calc (N:ℝ) * p = ∑ i : Fin N, p := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hp i
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  nlinarith
