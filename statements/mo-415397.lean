import Mathlib

/-!
# Why right-endpoint stochastic integrals have a reversibility interpretation

The MathOverflow question asks what fixes the Hänggi–Klimontovich lift at the
level of the iterated Brownian integral, and why it yields the Gibbs-reversible
drift for a scalar state-dependent noise amplitude.
Source: https://mathoverflow.net/questions/415397.

Reversing both sampled paths takes the weighted endpoint sum with parameter u
to the negative of the sum with parameter 1−u. Right endpoints are the unique
adjoint of the forward left-endpoint rule for all meshes and integrands. For a
Brownian path sampled between s and t, the diagonal sum therefore tends to
(B_t²−B_s²)/2+(u−1/2)(t−s). The exact finite-mesh mean-square error is
2(u−1/2)² times the sum of squared mesh lengths, at most
2(u−1/2)²(t−s) times the mesh size. The proof derives the fourth Gaussian
moment and uses independent Brownian increments.

For the question’s SDE put U=βV and D=σ²/β. Its Itô drift at endpoint weight u
is −DU′+uD′. The Gibbs current for density exp(−U) is (u−1)D′exp(−U).
A nearest-neighbor walk with positive D and edge conductance D exp(−U) at the
midpoint satisfies detailed balance exactly. Its local drift and diffusivity
converge to −DU′+D′ and D. Thus the right-end convention supplies exactly
the drift required by microscopic balance when the bare drift is held fixed.
Integration by parts establishes the corresponding symmetric generator
identity for smooth compactly supported test functions. If D is constant,
all endpoint conventions give the same current.

For the established diffusion convention and thermodynamic interpretation see
A. W. C. Lau and T. C. Lubensky, Physical Review E 76, 011123 (2007),
https://doi.org/10.1103/PhysRevE.76.011123.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace OMA.S_mo_415397

def quadrature (u : ℝ) (y b : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, ((1-u)*y i + u*y (i+1)) * (b (i+1) - b i)

def reversePath (N : ℕ) (b : ℕ → ℝ) (i : ℕ) : ℝ := b (N-i)

def variation (b : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (b (i+1)-b i)^2

def density (U : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-U x)

def generator (u : ℝ) (D U f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-D x * deriv U x + u * deriv D x) * deriv f x + D x * deriv (deriv f) x

def current (u : ℝ) (D U : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-D x * deriv U x + u * deriv D x) * density U x -
    deriv (fun y => D y * density U y) x

/-- Jump rate from x to x+2h, determined by the conductance at the midpoint. -/
def rate (D U : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (D (x+h) * density U (x+h)) / (density U x * (2*h)^2)

theorem main :
    (∀ u : ℝ, (∀ (y b : ℕ → ℝ) N, quadrature u (reversePath N y) (reversePath N b) N =
      -quadrature 0 y b N) ↔ u = 1) ∧
    (∀ (u : ℝ) (b : ℕ → ℝ) N, quadrature u b b N =
      (b N^2 - b 0^2)/2 + (u-1/2)*variation b N) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {B : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal B P →
        ∀ (τ : ℕ → ℝ≥0), Monotone τ → ∀ (N : ℕ) (u δ : ℝ),
        (∀ i < N, (τ (i+1):ℝ) - τ i ≤ δ) →
        (∫ w, (quadrature u (fun i => B (τ i) w) (fun i => B (τ i) w) N -
          ((B (τ N) w ^ 2 - B (τ 0) w ^ 2)/2 + (u-1/2)*((τ N:ℝ) - τ 0)))^2 ∂P) ≤
          2*(u-1/2)^2 * (((τ N:ℝ)-τ 0)*δ)) ∧
    (∀ (D U : ℝ → ℝ), ContDiff ℝ 1 D → ContDiff ℝ 1 U →
      (∀ u, (∀ x, current u D U x = 0) ↔ u = 1 ∨ ∀ x, deriv D x = 0) ∧
      (∀ (f g : ℝ → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 1 g → HasCompactSupport g →
        (∫ x : ℝ, g x * generator 1 D U f x * density U x) =
          -(∫ x : ℝ, deriv g x * (D x * density U x * deriv f x))) ∧
      (∀ x h, density U x * rate D U x h = density U (x+2*h) * rate D U (x+2*h) (-h)) ∧
      (∀ x, Tendsto (fun h => (2*h)*(rate D U x h-rate D U x (-h))) (𝓝[≠] 0)
        (𝓝 (-D x * deriv U x + deriv D x)) ∧
        Tendsto (fun h => (2*h)^2 / 2 * (rate D U x h+rate D U x (-h))) (𝓝[≠] 0)
          (𝓝 (D x)))) := by
  sorry

end OMA.S_mo_415397
