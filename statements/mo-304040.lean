import Mathlib

/-!
# The contour prescription for an iterated-exponential normalization

Source: https://mathoverflow.net/questions/304040

For real `x`, the logarithmic derivative of the Gamma quotient of order `n`
has unit residues at `0, …, n - 1`. The multiplier supplies the values
`exp (S j x)` at these poles. A fixed closed contour eventually gives a
constant integral as `n` grows, while the required normalizer is strictly increasing.
On the increasing circles, the integrals of all partial sums are independent
of the choice of holomorphic interpolant, including when an interpolant for
a larger circle is restricted to a smaller one. With termwise integration
justified, the limit as the circles grow exists exactly when the original
series converges.
-/

noncomputable section

namespace OMA.S_mo_304040

open Filter Finset MeasureTheory Set
open scoped Topology

/-- The iterates of the real exponential, starting with the input itself. -/
def tower (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => Real.exp (tower x n)

/-- The residue of the unnormalized kernel at the integer `j`. -/
def residue (x : ℝ) (j : ℕ) : ℝ :=
  Real.exp (∑ i ∈ range j, tower x i)

/-- The sum of the first `n` residues, equal to the derivative of `S n x`. -/
def weight (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, residue x j

/-- The coefficient at the pole `j` after summing the normalized kernels. -/
def tail (x : ℝ) (a : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑'[SummationFilter.conditional ℕ] i : ℕ, a (i + j) / (weight x (i + j + 1) : ℂ)

/-- The normalized contour value after enclosing the first `m` poles. -/
def contour (x : ℝ) (a : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ range m, (residue x j : ℂ) * tail x a j

/-- The integrand in the question, truncated to its first `N` normalized kernels. -/
def integrand (x : ℝ) (a : ℕ → ℂ) (F : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  F z * ∑ n ∈ range N,
    (a n / (weight x (n + 1) : ℂ)) * ∑ j ∈ range (n + 1), (z - j)⁻¹

/-- The unnormalized kernel integral for a single term on a fixed circle. -/
def kernelIntegral (F : ℂ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) : ℂ :=
  ∮ z in C(c, R), F z * ∑ j ∈ range n, (z - (j : ℂ))⁻¹

/-- The same kernel integrated along a parametrized contour. -/
def pathKernelIntegral (F : ℂ → ℂ) (γ : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, deriv γ t * (F (γ t) * ∑ j ∈ range n, (γ t - (j : ℂ))⁻¹)

/-- The polynomial continuation of the Gamma quotient of order `n`. -/
def fallingProduct (n : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ range n, (z - (j : ℂ))

/-- Uniform convergence is sufficient to integrate the kernel series termwise.
Whenever the interchange is justified on each circle, the exhaustion converges
exactly when the original series converges, with the same limit. The alternating
geometric series has Borel value `1/2` and analytic continuation to `z = 1`,
while the contour exhaustion has no value there. -/
theorem main :
    (∀ (n : ℕ) (z : ℂ), Complex.Gamma (z + 1 - (n : ℂ)) ≠ 0 →
      (∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) →
      Complex.Gamma (z + 1) / Complex.Gamma (z + 1 - (n : ℂ)) = fallingProduct n z) ∧
    (∀ (n : ℕ) (z : ℂ), (∀ j : ℕ, j < n → z - (j : ℂ) ≠ 0) →
      deriv (fallingProduct n) z / fallingProduct n z = ∑ j ∈ range n, (z - (j : ℂ))⁻¹) ∧
    (∀ (n : ℕ) (x : ℝ),
      HasDerivAt (fun y => ∑ j ∈ range n, tower y j) (weight x n) x) ∧
    (∀ x : ℝ, StrictMono (weight x)) ∧
    (∀ (x : ℝ) (m : ℕ),
      ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
        ∀ j : ℕ, j ≤ m → Complex.exp (E j) = (residue x j : ℂ)) ∧
    (∀ (x : ℝ) (F : ℂ → ℂ) (m n : ℕ),
      Differentiable ℂ F → (∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ)) →
      kernelIntegral F 0 ((m : ℝ) + 1 / 2) n =
        (2 * (Real.pi : ℂ) * Complex.I) * (weight x (min n (m + 1)) : ℂ)) ∧
    (∀ (x : ℝ) (F : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R →
      Differentiable ℂ F → (∀ j : ℕ, (j : ℂ) ∉ Metric.sphere c R) →
      ∃ N : ℕ,
        (∀ n ≥ N, kernelIntegral F c R n = kernelIntegral F c R N) ∧
        (∃ n ≥ N, kernelIntegral F c R n ≠
          (2 * (Real.pi : ℂ) * Complex.I) * (weight x n : ℂ))) ∧
    (∀ (x : ℝ) (F : ℂ → ℂ) (γ : ℝ → ℂ), Differentiable ℂ F → ContDiff ℝ 1 γ →
      γ 0 = γ 1 → (∀ t ∈ uIcc (0 : ℝ) 1, ∀ j : ℕ, γ t ≠ (j : ℂ)) →
      ∃ N : ℕ,
        (∀ n ≥ N, pathKernelIntegral F γ n = pathKernelIntegral F γ N) ∧
        (∃ n ≥ N, pathKernelIntegral F γ n ≠
          (2 * (Real.pi : ℂ) * Complex.I) * (weight x n : ℂ))) ∧
    (∀ (x : ℝ) (a : ℕ → ℂ) (F G : ℂ → ℂ) (m k : ℕ), m ≤ k →
      Differentiable ℂ F → Differentiable ℂ G →
      (∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ)) →
      (∀ j : ℕ, j ≤ k → G j = (residue x j : ℂ)) →
      ∀ N : ℕ, (∮ z in C(0, (m : ℝ) + 1 / 2), integrand x a F N z) =
        (∮ z in C(0, (m : ℝ) + 1 / 2), integrand x a G N z)) ∧
    (∀ (x : ℝ) (a : ℕ → ℂ) (F : ℂ → ℂ) (m : ℕ),
      Differentiable ℂ F →
      ((∃ K : ℝ, ∀ n, ‖a n‖ ≤ K) ∨
        Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖a n / (weight x (n + 1) : ℂ)‖)) →
      TendstoUniformlyOn (integrand x a F)
        (fun z => ∑' n : ℕ, F z * ((a n / (weight x (n + 1) : ℂ)) *
          ∑ j ∈ range (n + 1), (z - (j : ℂ))⁻¹))
        atTop (Metric.sphere 0 ((m : ℝ) + 1 / 2))) ∧
    (∀ (x : ℝ) (a : ℕ → ℂ) (L : ℂ),
      Tendsto (fun m => ∑ j ∈ range m, a j) atTop (𝓝 L) ↔
        Summable (fun n => a n / (weight x (n + 1) : ℂ)) (SummationFilter.conditional ℕ) ∧
          Tendsto (contour x a) atTop (𝓝 L)) ∧
    (∀ (x : ℝ) (a : ℕ → ℂ) (F G : ℂ → ℂ) (m : ℕ),
      Differentiable ℂ F → (∀ j : ℕ, j ≤ m → F j = (residue x j : ℂ)) →
      Summable (fun n => a n / (weight x (n + 1) : ℂ)) (SummationFilter.conditional ℕ) →
      TendstoUniformlyOn (integrand x a F) G atTop (Metric.sphere 0 ((m : ℝ) + 1 / 2)) →
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, (m : ℝ) + 1 / 2), G z) = contour x a (m + 1)) ∧
    (∀ (x : ℝ) (a : ℕ → ℂ) (F G : ℕ → ℂ → ℂ) (L : ℂ),
      (∀ m, Differentiable ℂ (F m)) →
      (∀ m j : ℕ, j ≤ m → F m j = (residue x j : ℂ)) →
      (∀ m : ℕ, Tendsto (fun N => ∮ z in C(0, (m : ℝ) + 1 / 2), integrand x a (F m) N z)
        atTop (𝓝 (∮ z in C(0, (m : ℝ) + 1 / 2), G m z))) →
      (Tendsto (fun m : ℕ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, (m : ℝ) + 1 / 2), G m z)) atTop (𝓝 L) ↔
        Tendsto (fun m => ∑ j ∈ range m, a j) atTop (𝓝 L))) ∧
    (∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun n : ℕ => (-z) ^ n) (1 + z)⁻¹) ∧
    (AnalyticAt ℂ (fun z : ℂ => (1 + z)⁻¹) 1 ∧ ((1 + (1 : ℂ))⁻¹ = 1 / 2)) ∧
    (∀ t : ℝ, HasSum (fun n : ℕ => (-t) ^ n / n.factorial) (Real.exp (-t))) ∧
    ((∫ t : ℝ in Ioi 0, Real.exp (-t) * Real.exp (-t)) = 1 / 2) ∧
    (∀ x : ℝ, ¬ ∃ L : ℂ, Tendsto (contour x (fun n => (-1 : ℂ) ^ n)) atTop (𝓝 L)) := by
  sorry

end OMA.S_mo_304040
