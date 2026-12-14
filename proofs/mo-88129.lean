import OMAStatements.S_mo_88129

-- Problem: Continuity of E^x[f(X_t)] via weak convergence and dominated convergence
-- Credit: @pankajarm

open MeasureTheory Topology

theorem OMA.solution : type_of% @OMA.S_mo_88129.main := by
  intro E _ _ _ _
  letI : MeasurableSpace (OnePoint E) := borel _
  haveI : BorelSpace (OnePoint E) := ⟨rfl⟩
  constructor
  · intro μ
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    constructor
    · intro h f _
      exact h f
    · intro h f
      let c : ℝ := f OnePoint.infty
      let g : BoundedContinuousFunction (OnePoint E) ℝ :=
        f - BoundedContinuousFunction.const (OnePoint E) c
      have hg0 : g OnePoint.infty = 0 := by simp [g, c]
      have hcont_g : Continuous (fun x : E => ∫ y, g y ∂(μ x : Measure (OnePoint E))) :=
        h g hg0
      have heq : (fun x : E => ∫ y, f y ∂(μ x : Measure (OnePoint E))) =
          fun x : E => (∫ y, g y ∂(μ x : Measure (OnePoint E))) + c := by
        funext x
        have hg_int : Integrable (fun y => g y) (μ x : Measure (OnePoint E)) :=
          g.integrable (μ x : Measure (OnePoint E))
        have hc_int : Integrable (fun _ : OnePoint E => c) (μ x : Measure (OnePoint E)) :=
          integrable_const c
        have hfg : (fun y => f y) = fun y => g y + c := by
          funext y
          simp [g]
        rw [hfg, integral_add hg_int hc_int, integral_const, smul_eq_mul]
        simp
      rw [heq]
      exact hcont_g.add continuous_const
  · intro Ω _ P _ X hmeas hcont f _
    refine continuous_of_dominated (bound := fun _ : Ω => ‖f‖) ?_ ?_ (integrable_const ‖f‖) ?_
    · intro p
      exact (f.continuous.measurable.comp (hmeas p.1 p.2)).aestronglyMeasurable
    · intro p
      exact Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm (X p.1 p.2 ω)
    · exact hcont.mono fun ω hω => f.continuous.comp hω
