import OMAStatements.S_mo_196134

namespace OMA.R_mo_196134_R1

open MeasureTheory
open OMA.S_mo_196134 (measureEvalSigmaAlgebra IsBarycenter IsUniversallyMeasurable)

-- Credit: @bigdegenenergy.

/-- The countable case gives a Borel representative using only absolute-continuity
closure and consistency. In particular it requires no barycenter hypotheses. -/
def H1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (I : Set (Measure X)) (f : Measure X → X → ℝ),
    (∀ μ ∈ I, ∀ ν : Measure X, IsFiniteMeasure ν → ν ≪ μ → ν ∈ I) →
    (∀ μ ∈ I, ∀ ν ∈ I, ν ≪ μ → f ν =ᵐ[ν] f μ) →
    ∃ F : X → ℝ, Measurable F ∧ ∀ μ ∈ I, F =ᵐ[μ] f μ

/-- The open remainder: aggregation on an uncountable Polish space. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (I : Set (Measure X)) (f : Measure X → X → ℝ),
    ¬ Countable X →
    (∀ μ ∈ I, IsFiniteMeasure μ) →
    @MeasurableSet (Measure X) (measureEvalSigmaAlgebra X) I →
    (∀ μ ∈ I, ∀ ν : Measure X, IsFiniteMeasure ν → ν ≪ μ → ν ∈ I) →
    (∀ (μ : ℝ → Measure X) (ν : Measure X),
      @Measurable ℝ (Measure X) _ (measureEvalSigmaAlgebra X) μ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, μ t ∈ I) →
      (∫⁻ t in Set.Icc (0 : ℝ) 1, μ t Set.univ) < ⊤ →
      IsBarycenter μ ν → ν ∈ I) →
    (∀ μ ∈ I, Measurable (f μ)) →
    (∀ μ ∈ I, ∀ ν ∈ I, ν ≪ μ → f ν =ᵐ[ν] f μ) →
    (∀ (μ : ℝ → Measure X) (ν : Measure X),
      @Measurable ℝ (Measure X) _ (measureEvalSigmaAlgebra X) μ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, μ t ∈ I) →
      (∫⁻ t in Set.Icc (0 : ℝ) 1, μ t Set.univ) < ⊤ →
      IsBarycenter μ ν →
      ∃ g : X → ℝ, Measurable g ∧ g =ᵐ[ν] f ν ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), g =ᵐ[μ t] f (μ t)) →
    ∃ F : X → ℝ, IsUniversallyMeasurable F ∧ ∀ μ ∈ I, F =ᵐ[μ] f μ

/-- Take the value specified by the Dirac measure wherever that measure belongs to
`I`. For each `μ ∈ I`, every singleton where this version disagrees is `μ`-null. -/
theorem countable_dirac_gluing : H1 := by
  classical
  intro X _ _ _ I f hclosed hconsistent
  let F : X → ℝ := fun x => if Measure.dirac x ∈ I then f (Measure.dirac x) x else 0
  refine ⟨F, measurable_of_countable F, ?_⟩
  intro μ hμ
  rw [Filter.EventuallyEq, ae_iff]
  apply (measure_null_iff_singleton (Set.to_countable _)).2
  intro x hx
  by_contra hmass
  have hac : Measure.dirac x ≪ μ := by
    intro s hs
    apply (dirac_eq_zero_iff_not_mem (MeasurableSet.of_discrete : MeasurableSet s)).2
    intro hxs
    exact hmass (measure_mono_null (Set.singleton_subset_iff.mpr hxs) hs)
  have hdirac : Measure.dirac x ∈ I := hclosed μ hμ _ inferInstance hac
  have h := hconsistent μ hμ _ hdirac hac
  have hx_eq : f (Measure.dirac x) x = f μ x := by
    change ∀ᵐ y ∂(Measure.dirac x), f (Measure.dirac x) y = f μ y at h
    simpa only [ae_dirac_eq, Filter.eventually_pure] using h
  exact hx (by simpa only [F, if_pos hdirac] using hx_eq)

/-- In the countable case the Borel representative is null-measurable for every
finite measure. In the uncountable case all the original assumptions pass to H2. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_196134.main := by
  intro h1 h2 X _ _ _ _ I f hfinite hI hclosed hbary hf hconsistent hfamily
  by_cases hX : Countable X
  · obtain ⟨F, hF, hversions⟩ := h1 X I f hclosed hconsistent
    exact ⟨F, fun η _ => hF.nullMeasurable, hversions⟩
  · exact h2 X I f hX hfinite hI hclosed hbary hf hconsistent hfamily

end OMA.R_mo_196134_R1
