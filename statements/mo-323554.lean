import Mathlib

/-! # Equivalence of Sobolev spaces for different metrics
Source: https://mathoverflow.net/questions/323554

The claimed implication specialized to the manifold ℝ, in coordinates.
A positive smooth function a represents the metric a dx². Its Christoffel
symbol is a'/(2a). For a covariant rank-r tensor with coefficient f, the
coefficient of its covariant derivative is f'-r Γ f. Tensor lengths are
|f| a^(-r/2), and Riemannian volume is sqrt(a) dx.

We allow bounds on *every* derivative through k (stronger than just at k).
The conclusion compares the tensor norms in both directions and the squared
Sobolev norms up to each order. No relative lower bound on b is in the
source inequality: its asserted identification with quasi-isometry is false.
-/
open scoped ContDiff
open MeasureTheory
namespace OMA.S_mo_323554

noncomputable def tensorDer (a : ℝ → ℝ) (r : ℕ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => fun x => deriv (tensorDer a r n f) x -
      (r + n : ℝ) * (deriv a x / (2 * a x)) * tensorDer a r n f x

noncomputable def tensorLength (a : ℝ → ℝ) (r : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (1 / a x) ^ r * |f x|

noncomputable def sobolevSq (a : ℝ → ℝ) (m : ℕ) (u : ℝ → ℝ) : ENNReal :=
  ∑ i ∈ Finset.range (m + 1), ∫⁻ x : ℝ,
    ENNReal.ofReal ((tensorLength a i (tensorDer a 0 i u) x)^2 * Real.sqrt (a x))

theorem main : ∀ a b : ℝ → ℝ, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
    (∀ x, 0 < a x ∧ 0 < b x) → ∀ k : ℕ,
    (∃ K : ℝ, ∀ j ≤ k, ∀ x,
      tensorLength a (j + 2) (tensorDer a 2 j (fun y => a y - b y)) x ≤ K) →
    ∃ C : ℝ, 0 < C ∧
      (∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ x,
        tensorLength b i (tensorDer b 0 i u) x ≤ C * tensorLength a i (tensorDer a 0 i u) x ∧
        tensorLength a i (tensorDer a 0 i u) x ≤ C * tensorLength b i (tensorDer b 0 i u) x) ∧
      (∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → ∀ m ≤ k+1,
        sobolevSq b m u ≤ ENNReal.ofReal C * sobolevSq a m u ∧
        sobolevSq a m u ≤ ENNReal.ofReal C * sobolevSq b m u) := by sorry

end OMA.S_mo_323554
