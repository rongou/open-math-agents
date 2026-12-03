import Mathlib

/-!
# Gaussian shifts of arbitrary norms

Source: https://mathoverflow.net/questions/483919/inequalities-for-norm-of-centered-gaussian-and-uncentered-gaussian

Let (G) be a standard Gaussian and (N) a norm. The question asks for an analogue,
for general norms, of the dimension-independent characterization of
(F_N(x)=mathbb E[N(G+x)-N(G)]) for the Euclidean norm, especially near zero.

Choose orthogonal coordinates along the shift and its perpendicular space, writing
(G=(Z,W)). The first conclusion gives the exact directional formula using the
unshifted joint law: the Gaussian likelihood factor is (exp(t Z-t^2/2)) for
a shift ((t,0)). Orthogonal invariance lets these coordinates represent any
direction in a finite-dimensional Euclidean space. As the shift tends to
zero, the quadratic coefficient is half the expectation of
\(N(G)(Z^2-1)\), with the linear coefficient vanishing by symmetry.

The second conclusion gives an obstruction to a characterization from just
(N(x)) and (mathbb E N(G)). At any fixed positive shift size, two directions
in one norm on three-dimensional space can have an arbitrarily large ratio
of increments even though both scalar inputs agree.
-/

namespace OMA.S_mo_483919

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- A norm given by its real-valued function, independent of the Euclidean
norm used to specify the Gaussian. -/
def IsNorm {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (N : V → ℝ) : Prop :=
  Continuous N ∧ (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
    (∀ x y, N (x + y) ≤ N x + N y) ∧ (∀ (a : ℝ) x, N (a • x) = |a| * N x)

/-- The expected increase of the norm after a deterministic shift. -/
noncomputable def increment {V : Type*} [MeasurableSpace V] [Add V]
    (μ : Measure V) (N : V → ℝ) (x : V) : ℝ :=
  (∫ g, N (g + x) ∂μ) - ∫ g, N g ∂μ

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
      (N : (ℝ × E) → ℝ), IsNorm N →
      let μ := (gaussianReal 0 1).prod (stdGaussian E)
      (∀ t : ℝ, increment μ N (t, 0) =
        (∫ g, Real.exp (t * g.1 - t ^ 2 / 2) * N g ∂μ) - ∫ g, N g ∂μ) ∧
      Tendsto (fun t : ℝ => increment μ N (t, 0) / t ^ 2)
        (nhdsWithin 0 {0}ᶜ) (𝓝 ((∫ g, (g.1 ^ 2 - 1) * N g ∂μ) / 2))) ∧
    (∀ t K : ℝ, 0 < t → 0 < K →
      let γ := gaussianReal 0 1
      let μ := γ.prod (γ.prod γ)
      ∃ N : (ℝ × ℝ × ℝ) → ℝ, IsNorm N ∧
        N (t, 0, 0) = t ∧ N (0, t, 0) = t ∧
        0 < increment μ N (t, 0, 0) ∧ 0 ≤ increment μ N (0, t, 0) ∧
        K * increment μ N (0, t, 0) < increment μ N (t, 0, 0)) := by
  sorry

end OMA.S_mo_483919
