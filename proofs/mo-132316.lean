import OMAStatements.S_mo_132316

/-!
# Importance sampling for a finite history-dependent path

Credit: @hristovassilev. Source: SBF, MathOverflow 132316.
The path calculation applies one change of measure in the outer integral
and another in the conditional transition. Pushing the law through a
simulator averages the likelihood ratio over histories with the same output.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open OMA.S_mo_132316

private theorem extend_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P Q : Kernel A B} [IsMarkovKernel P] [IsMarkovKernel Q]
    {f : A → ℝ≥0∞} {g : A → B → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable fun z : A × B => g z.1 z.2)
    (hμ : μ = ν.withDensity f) (hP : ∀ x, P x = (Q x).withDensity (g x)) :
    Measure.compProd μ P = (Measure.compProd ν Q).withDensity (fun z => f z.1 * g z.1 z.2) := by
  have hfg : Measurable (fun z : A × B => f z.1 * g z.1 z.2) := (hf.comp measurable_fst).mul hg
  ext s hs
  rw [Measure.compProd_apply hs, hμ,
    lintegral_withDensity_eq_lintegral_mul _ hf (Kernel.measurable_kernel_prodMk_left hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.lintegral_compProd (hfg.indicator hs)]
  apply lintegral_congr
  intro x
  have hs' : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  have hg' : Measurable (g x) := hg.comp measurable_prodMk_left
  change f x * (P x) (Prod.mk x ⁻¹' s) = _
  rw [hP x, withDensity_apply _ hs', ← lintegral_indicator hs',
    ← lintegral_const_mul (f x) (hg'.indicator hs')]
  apply lintegral_congr
  intro y
  by_cases h : (x, y) ∈ s <;> simp [Set.indicator, h]

theorem OMA.solution : type_of% @OMA.S_mo_132316.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E mE μ ν hμ hν P Q hP hQ w₀ w h₀ hw eq₀ eqK
    have lawProb (ρ : Measure E) [IsProbabilityMeasure ρ]
        (K : ∀ n, Kernel (History E n) E) [∀ n, IsMarkovKernel (K n)] (n : ℕ) :
        IsProbabilityMeasure (pathLaw ρ K n) := by
      induction n with
      | zero => exact ‹IsProbabilityMeasure ρ›
      | succ n ih =>
        let := ih
        change IsProbabilityMeasure (Measure.compProd (pathLaw ρ K n) (K n))
        infer_instance
    have meas (n : ℕ) : Measurable (pathWeight w₀ w n) := by
      induction n with
      | zero => exact h₀
      | succ n ih => exact (ih.comp measurable_fst).mul (hw n)
    have density (n : ℕ) : pathLaw μ P n = (pathLaw ν Q n).withDensity (pathWeight w₀ w n) := by
      induction n with
      | zero => exact eq₀
      | succ n ih =>
        let := lawProb μ P n
        let := lawProb ν Q n
        exact extend_density (meas n) (hw n) ih (eqK n)
    intro n
    let := lawProb ν Q n
    refine ⟨density n, ?_⟩
    rw [density n]
    exact Measure.rnDeriv_withDensity _ (meas n)
  · intro E mE ρ p q hp hq hsupport hfinite
    change (ρ.withDensity q).withDensity (p / q) = ρ.withDensity p
    rw [← withDensity_mul ρ hq (hp.div hq)]
    congr 1
    funext x
    exact ENNReal.mul_div_cancel' (hsupport x) (fun h => (hfinite x h).elim)
  · intro A B mA mB μ ν hμ hν R w hR hw heq
    have hac : μ ≪ ν := heq ▸ withDensity_absolutelyContinuous ν w
    have hd : μ.rnDeriv ν =ᵐ[ν] w := by rw [heq]; exact Measure.rnDeriv_withDensity _ hw
    exact ⟨(Measure.withDensity_rnDeriv_eq _ _ (hac.map hR)).symm,
      (rnDeriv_map hac hR).trans (condLExp_congr_ae hd)⟩
