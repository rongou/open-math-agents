import Mathlib

/-!
# Spectrum of the Hadamard square of a sample Gram matrix

Source: https://mathoverflow.net/questions/388606 (dohmatob)
Credit: @Eloitor

The two questions concern the empirical spectral distribution and the smallest
eigenvalue. We take convergence in probability, so samples in different dimensions
need no coupling. The Gaussian example suggests the limits below: for the kernel
f(t) = t², El Karoui, Theorem 2.1 (https://arxiv.org/abs/1001.0492), gives the
approximation by the identity plus the all-ones matrix divided by d in that case.
We state the conjecture for the full class of row laws in the question.
-/

namespace OMA.S_mo_388606

open MeasureTheory Filter
open scoped Topology Pointwise BoundedContinuousFunction

/-- Log-concavity in the compact-set formulation, with the weighted Minkowski sum. -/
def LogConcaveLaw {d : ℕ} (μ : Measure (Fin d → ℝ)) : Prop :=
  ∀ S T : Set (Fin d → ℝ), IsCompact S → IsCompact T →
    ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      μ.real S ^ a * μ.real T ^ b ≤ μ.real (a • S + b • T)

/-- Centered isotropy with covariance I/d, so the expected squared Euclidean norm
is one. Coordinates of a single row may be dependent. -/
def RowLaw {d : ℕ} (μ : Measure (Fin d → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ LogConcaveLaw μ ∧
  (∀ i, Integrable (fun x => x i) μ ∧ (∫ x, x i ∂μ) = 0) ∧
  (∀ i j, Integrable (fun x => x i * x j) μ ∧
    (∫ x, x i * x j ∂μ) = if i = j then 1 / (d : ℝ) else 0)

/-- Real eigenvalues, with multiplicity, of W ⊙ W for W = X Xᵀ. -/
noncomputable def eigenvalues {n d : ℕ} (X : Fin n → Fin d → ℝ) : Fin n → ℝ :=
  let hW := Matrix.isHermitian_mul_conjTranspose_self (Matrix.of X)
  (hW.hadamard hW).eigenvalues

/-- Convergence in probability for a statistic of iid rows of varying dimensions. -/
def ConvergesInProbability {n d : ℕ → ℕ} (μ : ∀ k, Measure (Fin (d k) → ℝ))
    (stat : ∀ k, (Fin (n k) → Fin (d k) → ℝ) → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k => (Measure.pi fun _ : Fin (n k) => μ k)
      {X | ε < |stat k X - c|}) atTop (𝓝 0)

/-- The empirical law converges weakly in probability to the point mass at one,
and even for aspect ratios above one the least eigenvalue tends to one. -/
theorem main :
    ∀ (n d : ℕ → ℕ) (γ : ℝ), 0 < γ →
      (∀ k, 0 < n k ∧ 0 < d k) →
      Tendsto n atTop atTop → Tendsto d atTop atTop →
      Tendsto (fun k => (n k : ℝ) / (d k : ℝ)) atTop (𝓝 γ) →
      ∀ μ : ∀ k, Measure (Fin (d k) → ℝ), (∀ k, RowLaw (μ k)) →
        (∀ f : ℝ →ᵇ ℝ, ConvergesInProbability (n := n) μ
          (fun k X => (∑ i, f (eigenvalues X i)) / (n k : ℝ)) (f 1)) ∧
        ConvergesInProbability (n := n) μ
          (fun _ X => sInf (Set.range (eigenvalues X))) 1 := by
  sorry

end OMA.S_mo_388606
