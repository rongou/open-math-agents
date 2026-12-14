import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Quantitative multivariate normal approximation from linear projections

Source: https://mathoverflow.net/questions/483855
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The question leaves the metric on joint laws open. Here it is the bounded
Lipschitz distance for the Euclidean metric in each dimension. The statement
asks whether the superpolynomial Kolmogorov control of every linear projection
forces even convergence to the Gaussian with matching covariance, and gives
the negative formulation. Dimensions are indexed by `k + 1`.
-/

namespace OMA.S_mo_483855

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section

abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin (k + 1))

def coordProduct {k : ℕ} (μ : Measure (Space k)) (i j : Fin (k + 1)) : ℝ :=
  ∫ x, x i * x j ∂μ

/-- The coordinate means vanish, the second moments exist, and the two laws
have the same covariance matrix. The coordinate variances are all one. -/
def MatchingCovariance {k : ℕ} (μ ν : Measure (Space k)) : Prop :=
  (∀ i : Fin (k + 1),
    Integrable (fun x : Space k => (x i) ^ 2) μ ∧
    Integrable (fun x : Space k => (x i) ^ 2) ν ∧
    (∫ x : Space k, x i ∂μ) = 0 ∧ (∫ x : Space k, x i ∂ν) = 0 ∧
    coordProduct μ i i = 1) ∧
  ∀ i j : Fin (k + 1), coordProduct μ i j = coordProduct ν i j

def halfspace {k : ℕ} (c : Space k) (t : ℝ) : Set (Space k) :=
  {x | (∑ i, c i * x i) ≤ t}

def SuperpolynomialProjections (μ ν : (k : ℕ) → Measure (Space k)) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (c : Space k) (t : ℝ),
      |(μ k (halfspace c t)).toReal - (ν k (halfspace c t)).toReal| ≤
        C / (1 + (k : ℝ)) ^ A

def VanishingCorrelations (μ : (k : ℕ) → Measure (Space k)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ i j : Fin (k + 1), i ≠ j → |coordProduct (μ k) i j| ≤ ε

def JointConvergence (μ ν : (k : ℕ) → Measure (Space k)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ f : Space k → ℝ, LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
      |(∫ x, f x ∂(μ k)) - (∫ x, f x ∂(ν k))| ≤ ε

theorem main :
    ¬ (∀ μ ν : (k : ℕ) → Measure (Space k),
      (∀ k, IsProbabilityMeasure (μ k) ∧ IsGaussian (ν k) ∧
        MatchingCovariance (μ k) (ν k)) →
      VanishingCorrelations μ → SuperpolynomialProjections μ ν →
      JointConvergence μ ν) := by
  sorry

end

end OMA.S_mo_483855
