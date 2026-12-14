import OMAStatements.S_mo_442547
import Mathlib.Probability.UniformOn

open MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442547.main) := by
  intro h
  have := h (Fin 2) (uniformOn .univ) 2 0 ![1, 0] ![0, 1] (by norm_num)
    (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
    (by intro i; fin_cases i <;> norm_num) Integrable.of_finite
    (by norm_num [uniformOn, ProbabilityTheory.cond, Fin.sum_univ_two])
  norm_num [uniformOn, ProbabilityTheory.cond, Fin.sum_univ_two, Real.rpow_two] at this

