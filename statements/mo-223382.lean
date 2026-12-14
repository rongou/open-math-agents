import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Martingale.Basic

namespace OMA.S_mo_223382

open MeasureTheory Filter Topology

/-- A path `f : Set.Icc (0 : ℝ) 1 → ℝ` is càdlàg if it is right-continuous everywhere on `[0, 1]`
and admits a finite left limit at every `t ∈ (0, 1]`. -/
def IsCadlag (f : Set.Icc (0 : ℝ) 1 → ℝ) : Prop :=
  (∀ t : Set.Icc (0 : ℝ) 1, ContinuousWithinAt f (Set.Ici t) t) ∧
  (∀ t : Set.Icc (0 : ℝ) 1, (0 : ℝ) < t.1 →
    ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l))

/-- The finite-dimensional law of a real-valued stochastic process `X` on `[0, 1]` at a finite
tuple of times `t : Fin m → Set.Icc (0 : ℝ) 1`. -/
noncomputable def finDimLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Set.Icc (0 : ℝ) 1 → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) 1) : ProbabilityMeasure (Fin m → ℝ) :=
  ⟨P.map (fun ω i => X (t i) ω),
    Measure.isProbabilityMeasure_map (measurable_pi_lambda _ fun i => hX (t i)).aemeasurable⟩

/-- Every sequence of càdlàg martingales `(X n)_{n ∈ ℕ}` on `[0, 1]` having common one-dimensional
marginal distributions `μ t` admits a subsequence converging in all finite-dimensional
distributions to a càdlàg martingale `X'` with the same marginals. -/
theorem main :
    ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
      (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
      (ℱ : ∀ n, Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace (Ω n)))
      (X : ∀ n, Set.Icc (0 : ℝ) 1 → Ω n → ℝ)
      (hX : ∀ n t, Measurable (X n t)),
      (∀ n ω, IsCadlag (fun t => X n t ω)) →
      (∀ n, Martingale (X n) (ℱ n) (P n)) →
      ∀ (μ : Set.Icc (0 : ℝ) 1 → ProbabilityMeasure ℝ),
      (∀ n t, (P n).map (X n t) = (μ t : Measure ℝ)) →
      ∃ (φ : ℕ → ℕ) (_ : StrictMono φ)
        (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ')
        (hP' : @IsProbabilityMeasure Ω' mΩ' P')
        (ℱ' : Filtration (Set.Icc (0 : ℝ) 1) mΩ')
        (X' : Set.Icc (0 : ℝ) 1 → Ω' → ℝ),
        let : MeasurableSpace Ω' := mΩ'
        let : IsProbabilityMeasure P' := hP'
        ∃ (hX' : ∀ t, Measurable (X' t)),
          (∀ ω, IsCadlag (fun t => X' t ω)) ∧
          Martingale X' ℱ' P' ∧
          (∀ t, P'.map (X' t) = (μ t : Measure ℝ)) ∧
          (∀ (m : ℕ) (t : Fin m → Set.Icc (0 : ℝ) 1),
            Tendsto
              (fun k => finDimLaw (P (φ k)) (X (φ k)) (hX (φ k)) t)
              atTop
              (𝓝 (finDimLaw P' X' hX' t))) := by
  sorry

end OMA.S_mo_223382
