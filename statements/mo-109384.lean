import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Stopping

/-!
# Wald-type bounds for a process with two randomly labeled laws

Source: https://mathoverflow.net/questions/109384
Credit: @NicholasWierenga

We use zero-based sequence indices, so time j means that observations with indices less than j
have been seen. The question's future-independence condition is stated separately from its
stopping-time hypothesis. A common law within a class is expressed by multiplying that law
by the probability of the class event, including when the event has probability zero.
-/

namespace OMA.S_mo_109384

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

def labeledCount {Ω : Type} (label : ℕ → Ω → Bool) (T : Ω → ℕ) (b : Bool) (ω : Ω) : ℕ :=
  ((Finset.range (T ω)).filter fun i => label i ω = b).card

def stoppedSum {Ω : Type} (X : ℕ → Ω → ℝ) (T : Ω → ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (T ω), X i ω

def observed {Ω : Type} (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | j + 1 => X j

def past {Ω : Type} [m : MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) : Filtration ℕ m :=
  Filtration.natural (observed X) (by
    intro i
    cases i with
    | zero => exact stronglyMeasurable_const
    | succ j => exact (hX j).stronglyMeasurable)

def classLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (label : ℕ → Ω → Bool) (b : Bool) (ν : Measure ℝ) : Prop :=
  ∀ i (s : Set ℝ), MeasurableSet s →
    μ {ω | label i ω = b ∧ X i ω ∈ s} = μ {ω | label i ω = b} * ν s

def survivalIndependentOfFuture {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (T : Ω → ℕ) : Prop :=
  ∀ j (s : Set (ℕ → ℝ)), MeasurableSet s →
    let event : Set Ω := {ω | j ≤ T ω}
    let tail := fun ω k => X (j + k) ω
    μ (event ∩ tail ⁻¹' s) = μ event * μ (tail ⁻¹' s)

/-- The two strict bounds proposed in the question. -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (label : ℕ → Ω → Bool) (T : Ω → ℕ)
    (lawA lawB : Measure ℝ) [IsProbabilityMeasure lawA] [IsProbabilityMeasure lawB]
    (c : ℝ) (hX : ∀ i, Measurable (X i)) (hLabel : ∀ i, Measurable (label i))
    (hBounded : ∀ i ω, |X i ω| ≤ c)
    (hDependent : ¬ iIndepFun X μ)
    (hDifferentMarginals : ∃ i j, μ.map (X i) ≠ μ.map (X j))
    (hT : IsStoppingTime (past X hX) (fun ω => (T ω : WithTop ℕ)))
    (hIntegrableT : Integrable (fun ω => (T ω : ℝ)) μ)
    (hFuture : survivalIndependentOfFuture μ X T)
    (hDifferentClasses : lawA ≠ lawB)
    (hLawA : classLaw μ X label true lawA) (hLawB : classLaw μ X label false lawB)
    (hIntegrableA : Integrable (fun x : ℝ => x) lawA)
    (hIntegrableB : Integrable (fun x : ℝ => x) lawB)
    (hMeanA : (∫ x : ℝ, x ∂lawA) < -2) (hMeanB : (∫ x : ℝ, x ∂lawB) < 1)
    (hBalance : ∀ᵐ ω ∂μ, labeledCount label T false ω ≤ labeledCount label T true ω),
    (∫ ω, stoppedSum X T ω ∂μ) < -(∫ ω, (T ω : ℝ) ∂μ) / 2 ∧
      (∫ ω, stoppedSum X T ω ∂μ) <
        (∫ ω, (labeledCount label T true ω : ℝ) ∂μ) * (∫ x : ℝ, x ∂lawA) +
          (∫ ω, (labeledCount label T false ω : ℝ) ∂μ) * (∫ x : ℝ, x ∂lawB) := by
  sorry

end

end OMA.S_mo_109384
