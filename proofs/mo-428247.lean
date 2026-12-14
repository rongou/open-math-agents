import OMAStatements.S_mo_428247

open MeasureTheory
open scoped ENNReal
open OMA.S_mo_428247

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428247.main) := by
  intro h
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.count_univ]
    norm_num [ENNReal.inv_mul_cancel]
  letI : IsProbabilityMeasure μ := hprob
  let a : ℕ → ℝ := fun _ => 0
  let e (t : ℤ) (ω : Bool) : ℝ := if t = 0 then (if ω then 1 else -1) else 0
  have hmean (t : ℤ) : (∫ ω, e t ω ∂μ) = 0 := by
    by_cases ht : t = 0
    · subst t
      simp [e, μ, integral_smul_measure]
    · simp [e, ht]
  have hcov (s t : ℤ) (hst : s ≠ t) : (∫ ω, e s ω * e t ω ∂μ) = 0 := by
    by_cases hs : s = 0
    · have ht : t ≠ 0 := fun ht => hst (hs.trans ht.symm)
      simp [e, ht]
    · simp [e, hs]
  have hY : stationary μ (movingAverage a e) := by
    intro n times shift
    simp [movingAverage, a]
  have he : stationary μ e :=
    (h Bool μ hprob a e (by simp [a]) (fun _ => measurable_of_finite _)
      (fun _ => Integrable.of_finite) hmean hcov (by intro t; simp [a])).mp hY
  let A : Set (Fin 1 → ℝ) := {v | v 0 = 0}
  have hA : MeasurableSet A := measurable_pi_apply 0 (measurableSet_singleton 0)
  have hz := congrArg (fun ν : Measure (Fin 1 → ℝ) => ν A) (he 1 (fun _ => 0) 1)
  change Measure.map (fun ω (_ : Fin 1) => e 1 ω) μ A =
    Measure.map (fun ω (_ : Fin 1) => e 0 ω) μ A at hz
  simp only [Measure.map_apply (measurable_of_finite _) hA] at hz
  have hone : (fun ω (_ : Fin 1) => e 1 ω) ⁻¹' A = Set.univ := by
    ext ω
    simp [A, e]
  have hzero : (fun ω (_ : Fin 1) => e 0 ω) ⁻¹' A = ∅ := by
    ext ω
    cases ω <;> simp [A, e]
  rw [hone, hzero, hprob.measure_univ, measure_empty] at hz
  exact one_ne_zero hz