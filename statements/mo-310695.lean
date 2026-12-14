import Mathlib

/-!
# Almost-everywhere asymptotic constancy under strong ergodicity

Source: https://mathoverflow.net/questions/310695 (ness1, 2018-09-16; CC BY-SA).
Credit: @Toolbloxindex

A countable group acts strongly ergodically on a probability measure space, and a sequence of measurable maps into a complete separable metric space has distances to all its group translates tending to zero at almost every point. The question asks: Could it be true that these maps are asymptotically constant, in the sense that $\lim_{k \to \infty} d_Y(\sigma_k(x),\sigma_k(y))=0$ for almost every $x,y \in X$?

Conventions: The action is a left `MulAction` by `MeasurePreserving` maps, and `IsProbabilityMeasure` requires total mass one. Strong ergodicity is the source comment's condition on sequences of measurable sets, using the image under each group element, `symmDiff` for set symmetric difference, and `Measure.real` for real-valued probabilities. The target has its Borel measurable space. Both sequences are indexed by `ℕ`, starting at zero, and every limit is `Tendsto` from `atTop` to the real neighborhood filter `𝓝 0`. The invariance hypothesis uses one `μ`-full set for all group elements. Almost every pair means almost everywhere for the product measure `μ.prod μ` on the product measurable space.

Not stated here: The answers' convergence-in-measure results for special targets, the auxiliary results on bounded functions and disjoint covers, and the observation about sequences with a pointwise almost-everywhere limit.
-/

namespace OMA.S_mo_310695

open MeasureTheory Filter
open scoped Topology

/-- A probability-measure-preserving action is strongly ergodic if every sequence of
measurable sets with asymptotically vanishing symmetric differences under each group
element has the product of its mass and its complement's mass tending to zero. -/
def StronglyErgodic (Γ : Type*) [Group Γ] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction Γ X] : Prop :=
  (∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) ∧
    ∀ A : ℕ → Set X,
      ((∀ n, MeasurableSet (A n)) →
        ((∀ γ : Γ,
          Tendsto (fun n => μ.real (symmDiff (A n) ((fun x : X => γ • x) '' A n)))
            atTop (𝓝 0)) →
          Tendsto (fun n => μ.real (A n) * (1 - μ.real (A n))) atTop (𝓝 0)))

theorem main :
    ∀ (Γ : Type*) [Group Γ] [Countable Γ]
      (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      [MulAction Γ X],
      (StronglyErgodic Γ μ →
        ∀ (Y : Type*) [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y],
          letI : MeasurableSpace Y := borel Y
          ∀ σ : ℕ → X → Y,
            ((∀ k, Measurable (σ k)) →
              ((∀ᵐ x ∂μ, ∀ γ : Γ,
                Tendsto (fun k => dist (σ k x) (σ k (γ • x))) atTop (𝓝 0)) →
                (∀ᵐ p ∂(μ.prod μ),
                  Tendsto (fun k => dist (σ k p.1) (σ k p.2)) atTop (𝓝 0))))) := by
  sorry

end OMA.S_mo_310695
