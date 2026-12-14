import Mathlib

/-!
# Decomposition of the space according to the Ergodic Theorem

Source: https://mathoverflow.net/questions/212622
Credit: @bufoproover

Let X be a measurable space and T a self-map. All measures under consideration
are probability measures, and invariance means that T is measure preserving.
The source leaves the class of nice observables unspecified, so let F be the
chosen class of real-valued functions, integrable against each invariant
ergodic probability measure ν.

For each such ν, choose a set Eν whose complement is ν-null and on which
the time average of every f in F converges to its integral against ν.
The sets for distinct ν are disjoint and need not be maximal. For a positive
integer n, the time average uses the iterates i = 0, …, n − 1, with T⁰ the
identity. The value at n = 0 does not affect the limit.

Let E be the union of the chosen sets. When E is not all of X, the source asks
how to complete the almost-everywhere limit formula outside E for an arbitrary
invariant probability measure μ, not necessarily ergodic. For each fixed f in
F integrable against μ, the completion is the conditional expectation of f
under μ given the sigma-algebra of measurable sets whose preimage under T is
the set itself. Thus for μ-almost every x the limit is the integral against ν
if x belongs to Eν, and the conditional expectation evaluated at x if x lies
outside E. The exceptional null set may depend on f. The formula does not
assume that E is measurable or conull and does not assert convergence at
every point outside E.
-/

namespace OMA.S_mo_212622

open Filter MeasureTheory

abbrev ErgodicProbability {X : Type*} [MeasurableSpace X] (T : X → X) :=
  {ν : ProbabilityMeasure X // Ergodic T (ν : Measure X)}

def invariantSigma {X : Type*} [MeasurableSpace X] (T : X → X) : MeasurableSpace X :=
  MeasurableSpace.generateFrom {s : Set X | MeasurableSet s ∧ T ⁻¹' s = s}

theorem main :
    ∀ {X : Type*} [MeasurableSpace X] (T : X → X) (F : Set (X → ℝ))
      (Eν : ErgodicProbability T → Set X),
      (∀ ν : ErgodicProbability T, (ν.val : Measure X) (Eν ν)ᶜ = 0) →
      (∀ (ν : ErgodicProbability T) (f : X → ℝ), f ∈ F →
        Integrable f (ν.val : Measure X) ∧
          ∀ x ∈ Eν ν, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop
            (nhds (MeasureTheory.integral (ν.val : Measure X) f))) →
      Pairwise (fun ν₁ ν₂ => Disjoint (Eν ν₁) (Eν ν₂)) →
      (⋃ ν, Eν ν) ≠ Set.univ →
      ∀ μ : ProbabilityMeasure X,
        MeasurePreserving T (μ : Measure X) (μ : Measure X) →
        ∀ f : X → ℝ, f ∈ F → Integrable f (μ : Measure X) →
          ∀ᵐ x ∂(μ : Measure X),
            (∀ ν : ErgodicProbability T, x ∈ Eν ν →
              Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop
                (nhds (MeasureTheory.integral (ν.val : Measure X) f))) ∧
            (x ∉ (⋃ ν, Eν ν) →
              Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop
                (nhds (MeasureTheory.condExp (invariantSigma T) (μ : Measure X) f x))) := by
  sorry

end OMA.S_mo_212622
