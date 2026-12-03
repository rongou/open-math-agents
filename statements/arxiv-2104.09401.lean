import Mathlib

/-!
# Partial ROC area as an ordered-pair probability

Maximilian Wechsung and Frank Konietschke, *Simultaneous inference for partial
areas under receiver operating curves—with a view towards efficiency*,
Section 2, probability representation following Definition 2.
https://arxiv.org/abs/2104.09401

For independent scores the joint law of a coordinate pair is the product of
its two marginal laws. The Stieltjes formula for the partial area in each
coordinate is the joint probability of the ordered pair lying between its
two cutoffs. The cutoff identity applies to arbitrary real cutoffs, hence
also to the finite quantile cutoffs in Definition 2.
-/

namespace OMA.S_arxiv_2104_09401

open MeasureTheory Set

theorem main : ∀ {κ : ℕ} (F G : Fin κ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, IsProbabilityMeasure (G i)]
    (a b : Fin κ → ℝ),
    (fun i => ∫ x in Ioc (a i) (b i),
      (G i).real (Iic (b i)) - (G i).real (Iic x) ∂(F i)) =
    fun i => ((F i).prod (G i)).real
      {z : ℝ × ℝ | a i < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b i} := by
  sorry

end OMA.S_arxiv_2104_09401
