import Mathlib

/-!
# Weak compactness of likelihood ratios along a filtration

Source: Jerry, MathOverflow https://mathoverflow.net/questions/134432
Credit: @Eloitor

The question asks for a characterization of Assumption 2 under Assumption 1.
The Dunford–Pettis criterion gives relative weak compactness in L¹. For compactness
itself one must also require weak closedness. No convexity of the family is assumed.
See https://sites.math.rutgers.edu/courses/592/dunfordpettis.pdf.

For the question about compactness of Q, use setwise convergence on the events
observable at each time. At a fixed time this tests the likelihoods against
indicators. Bounded measurable tests follow by uniform approximation, and ambient
tests can first be conditioned on that time's σ-algebra.
-/

namespace OMA.S_mo_134432

open MeasureTheory

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Take both restrictions before differentiating. The reference law need not
dominate P on the full σ-algebra. -/
noncomputable def likelihood (μ : Measure Ω) (F : Filtration ℕ m) (n : ℕ)
    (P : ProbabilityMeasure Ω) (ω : Ω) : ℝ :=
  ((P.toMeasure.trim (F.le n)).rnDeriv (μ.trim (F.le n)) ω).toReal

/-- The source's D_n in the weak topology of the ambient real L¹ space. -/
noncomputable def densities (μ : Measure Ω) (F : Filtration ℕ m)
    (Q : Set (ProbabilityMeasure Ω)) (n : ℕ) : Set (WeakSpace ℝ (Lp ℝ 1 μ)) :=
  (fun P : ProbabilityMeasure Ω =>
    toWeakSpace ℝ (Lp ℝ 1 μ) (Integrable.toL1 (likelihood μ F n P)
      (integrable_of_integrable_trim (F.le n)
        (Measure.integrable_toReal_rnDeriv (μ := P.toMeasure.trim (F.le n)))))) '' Q

/-- Coordinates of the restricted probability law, with the product topology. -/
noncomputable def marginal (F : Filtration ℕ m) (n : ℕ) (P : ProbabilityMeasure Ω)
    (A : {s : Set Ω // MeasurableSet[F n] s}) : ℝ :=
  P.toMeasure.real A.val

/-- The topology of pointwise convergence on all finite-time events. -/
noncomputable abbrev observationTopology (F : Filtration ℕ m) : TopologicalSpace (ProbabilityMeasure Ω) :=
  TopologicalSpace.induced (fun P : ProbabilityMeasure Ω => fun n : ℕ => marginal F n P)
    inferInstance

/-- Every compatible sequence of restrictions from Q has a single representative in Q. -/
def realizesLimits (F : Filtration ℕ m) (Q : Set (ProbabilityMeasure Ω)) : Prop :=
  ∀ P : ℕ → Q, (∀ n, marginal F n (P (n + 1)).val = marginal F n (P n).val) →
    ∃ R ∈ Q, ∀ n, marginal F n R = marginal F n (P n).val

theorem main :
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℕ m) (Q : Set (ProbabilityMeasure Ω)),
    Cardinal.mk ↥Q = Cardinal.continuum →
    (∀ P ∈ Q, ∀ n : ℕ,
      P.toMeasure.trim (F.le n) ≪ μ.trim (F.le n) ∧
      μ.trim (F.le n) ≪ P.toMeasure.trim (F.le n)) →
    (∀ n : ℕ,
      (IsCompact (densities μ F Q n) ↔
        IsClosed (densities μ F Q n) ∧
          UniformIntegrable (fun P : Q => likelihood μ F n P.val) 1 μ) ∧
      (IsCompact (densities μ F Q n) ↔ IsCompact (marginal F n '' Q))) ∧
    (@IsCompact _ (observationTopology F) Q ↔
      (∀ n : ℕ, IsCompact (densities μ F Q n)) ∧ realizesLimits F Q) := by
  sorry

end OMA.S_mo_134432

