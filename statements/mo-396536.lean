import Mathlib

/-! # Constants in Meyer inequalities
Source: https://mathoverflow.net/questions/396536

The Sobolev quantity here is the sum of the two moments as written in the
question, without a `1/p` power. To test the proposed inequality take the
isonormal process `W(h)(x) = h * x` on `H = ℝ` with the standard Gaussian
law. On smooth integrands the Malliavin derivative is the ordinary derivative
and the Skorohod integral is `x * u x - deriv u x`, the Gaussian adjoint of
the derivative. In dimension one the norms on `H` and `H ⊗ H` are both
absolute values. Even on the subclass of smooth integrands with all three
functions in `L^p`, there is no finite constant at any real `p > 1`.
Thus neither a large-`p` growth estimate nor a Hilbert-space-independent
constant can hold for the displayed inequality.
-/

open MeasureTheory ProbabilityTheory
namespace OMA.S_mo_396536

theorem main :
    ∀ p : NNReal, 1 < p → ¬ ∃ C : ℝ, ∀ u : ℝ → ℝ,
      ContDiff ℝ ⊤ u →
      MemLp u (p : ENNReal) (gaussianReal 0 1) →
      MemLp (deriv u) (p : ENNReal) (gaussianReal 0 1) →
      MemLp (fun x => x * u x - deriv u x) (p : ENNReal) (gaussianReal 0 1) →
      lpNorm (fun x => x * u x - deriv u x) (p : ENNReal) (gaussianReal 0 1) ≤
        C * ((∫ x, ‖u x‖ ^ (p : ℝ) ∂gaussianReal 0 1) +
             (∫ x, ‖deriv u x‖ ^ (p : ℝ) ∂gaussianReal 0 1)) := by
  sorry

end OMA.S_mo_396536
